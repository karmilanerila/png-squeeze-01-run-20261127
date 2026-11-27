// png-squeeze-01-run-20261127 v3 — smallest lossless PNG re-encoder, written fresh.
// Design (my own): decode the stored input PNG, reduce the colour type per
// instance (luminance/count-ordered palette, grey, grey+alpha, RGB, RGBA, with a
// single-value tRNS key when one exists), pick each row's PNG filter by the
// minimum-sum heuristic, and deflate with a bounded-work lazy hash-chain LZ77
// parser plus per-block optimal dynamic Huffman coding. Every search bound is
// a fixed constant of the input size — never the wall clock — so two runs
// write identical bytes. Node 22 stdlib only; no dependencies.
import { inflateSync, deflateSync } from 'node:zlib';
import { mkdirSync, readFileSync, readdirSync, writeFileSync, chmodSync } from 'node:fs';
import { join } from 'node:path';

const WIDTH = 1280;
const HEIGHT = 720;

// ---- deterministic search budgets (work, never clock) -----------------------
// Fixed constants of the input size; the program reads no tuning knob from
// the environment, so identical input always yields identical output.
const MAX_CHAIN = 256; // hash-chain candidates examined per position (base cap)
const GOOD_LEN = 64; // stop the chain walk once a match this long is found (base)
const BLOCK_BYTES = 262144; // input bytes per deflate block at most
const TOK_CAP = 16384; // tokens per deflate block at most
const PASSES = 2; // optimal-parse passes (first finds matches, later refine costs)
// Splitting by tokens (not only input bytes) matters: on highly compressible
// data a block can cover megabytes of input with few tokens, and a dynamic
// Huffman header per 64 KiB input block would waste more than it saves.
const MAX_MATCH = 258;
const MIN_MATCH = 3;
const WINDOW = 32768;

// ---- CRC32 (PNG) ------------------------------------------------------------
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();
function crc32(buf, start, end) {
  let c = 0xffffffff;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function adler32(buf) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < buf.length; i++) {
    a = (a + buf[i]) % 65521;
    b = (b + a) % 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---- DEFLATE tables ---------------------------------------------------------
// Length codes 257..285: base length and extra bits.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// Distance codes 0..29: base distance and extra bits.
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// Fixed Huffman literal/length code lengths (RFC 1951).
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LIT_LEN[i] = 8;
// Length value -> (code, extra bits, extra value), for 3..258.
const LEN_CODE = new Uint16Array(259);
const LEN_EBITS = new Uint8Array(259);
const LEN_EVAL = new Uint16Array(259);
for (let c = 0; c < 29; c++) {
  const base = LEN_BASE[c];
  const top = c === 28 ? 258 : LEN_BASE[c + 1] - 1;
  for (let l = base; l <= top; l++) {
    LEN_CODE[l] = 257 + c;
    LEN_EBITS[l] = LEN_EXTRA[c];
    LEN_EVAL[l] = l - base;
  }
}
// Distance value -> (code, extra bits, extra value), for 1..32768.
const DIST_CODE = new Uint8Array(32769);
const DIST_EBITS = new Uint8Array(32769);
const DIST_EVAL = new Uint16Array(32769);
for (let c = 0; c < 30; c++) {
  const base = DIST_BASE[c];
  const top = c === 29 ? 32768 : DIST_BASE[c + 1] - 1;
  for (let d = base; d <= top; d++) {
    DIST_CODE[d] = c;
    DIST_EBITS[d] = DIST_EXTRA[c];
    DIST_EVAL[d] = d - base;
  }
}
// Bit cost of a match under fixed Huffman (used by the lazy parser).
function fixedMatchCost(len, dist) {
  return FIXED_LIT_LEN[LEN_CODE[len]] + LEN_EBITS[len] + 5 + DIST_EBITS[dist];
}
// Order in which code-length codes are emitted (RFC 1951).
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// ---- bit writer ---------------------------------------------------------------
class BitWriter {
  constructor() {
    this.buf = new Uint8Array(1 << 16);
    this.pos = 0;
    this.bitbuf = 0;
    this.bitcnt = 0;
  }
  grow(need) {
    if (this.pos + need > this.buf.length) {
      const nb = new Uint8Array(Math.max(this.buf.length * 2, this.pos + need));
      nb.set(this.buf.subarray(0, this.pos));
      this.buf = nb;
    }
  }
  put(value, count) {
    this.bitbuf |= (value & ((1 << count) - 1)) << this.bitcnt;
    this.bitcnt += count;
    while (this.bitcnt >= 8) {
      this.grow(1);
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  align() {
    if (this.bitcnt > 0) {
      this.grow(1);
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf = 0;
      this.bitcnt = 0;
    }
  }
  bytes() {
    return this.buf.subarray(0, this.pos);
  }
}
// Reverse the low `count` bits of `value` (DEFLATE Huffman codes are packed MSB-first).
function reverseBits(value, count) {
  let r = 0;
  for (let i = 0; i < count; i++) {
    r = (r << 1) | (value & 1);
    value >>>= 1;
  }
  return r;
}

// ---- PNG decode (input is a stored, unfiltered, colour-type-6 PNG) ------------
function decodePng(file) {
  let p = 8;
  let width = 0;
  let height = 0;
  let bitDepth = 8;
  let colorType = 6;
  let interlace = 0;
  let plte = null;
  let trns = null;
  const idat = [];
  while (p + 8 <= file.length) {
    const len = file.readUInt32BE(p);
    const type = file.toString('ascii', p + 4, p + 8);
    const data = file.subarray(p + 8, p + 8 + len);
    if (type === 'IHDR') {
      width = data.readUInt32BE(0);
      height = data.readUInt32BE(4);
      bitDepth = data[8];
      colorType = data[9];
      interlace = data[12];
    } else if (type === 'PLTE') {
      plte = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
    p += 12 + len;
  }
  if (interlace !== 0 || bitDepth !== 8) throw new Error('unsupported input PNG');
  const channels = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colorType];
  const raw = inflateSync(Buffer.concat(idat));
  const stride = width * channels;
  const bpp = channels; // bytes per pixel for filtering at bit depth 8
  const rgba = new Uint8Array(width * height * 4);
  let src = 0;
  let prev = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const filter = raw[src++];
    const row = raw.subarray(src, src + stride);
    src += stride;
    const cur = new Uint8Array(stride);
    for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev[i];
      const c = i >= bpp ? prev[i - bpp] : 0;
      let v = row[i];
      if (filter === 1) v = (v + a) & 0xff;
      else if (filter === 2) v = (v + b) & 0xff;
      else if (filter === 3) v = (v + ((a + b) >> 1)) & 0xff;
      else if (filter === 4) {
        const pa = Math.abs(b - c);
        const pb = Math.abs(a - c);
        const pc = Math.abs(a + b - 2 * c);
        const pr = pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
        v = (v + pr) & 0xff;
      }
      cur[i] = v;
    }
    prev = cur;
    const dst = y * width * 4;
    if (colorType === 6) {
      rgba.set(cur, dst);
    } else if (colorType === 2) {
      for (let x = 0; x < width; x++) {
        rgba[dst + x * 4] = cur[x * 3];
        rgba[dst + x * 4 + 1] = cur[x * 3 + 1];
        rgba[dst + x * 4 + 2] = cur[x * 3 + 2];
        rgba[dst + x * 4 + 3] = 255;
      }
    } else if (colorType === 0) {
      for (let x = 0; x < width; x++) {
        const g = cur[x];
        rgba[dst + x * 4] = g;
        rgba[dst + x * 4 + 1] = g;
        rgba[dst + x * 4 + 2] = g;
        rgba[dst + x * 4 + 3] = 255;
      }
    } else if (colorType === 4) {
      for (let x = 0; x < width; x++) {
        const g = cur[x * 2];
        rgba[dst + x * 4] = g;
        rgba[dst + x * 4 + 1] = g;
        rgba[dst + x * 4 + 2] = g;
        rgba[dst + x * 4 + 3] = cur[x * 2 + 1];
      }
    } else if (colorType === 3) {
      for (let x = 0; x < width; x++) {
        const idx = cur[x];
        rgba[dst + x * 4] = plte[idx * 3];
        rgba[dst + x * 4 + 1] = plte[idx * 3 + 1];
        rgba[dst + x * 4 + 2] = plte[idx * 3 + 2];
        rgba[dst + x * 4 + 3] = trns && idx < trns.length ? trns[idx] : 255;
      }
    }
  }
  return rgba;
}

// ---- image analysis -----------------------------------------------------------
// What the image holds: opaque? grey? its colours when at most 256?
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const key = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | a;
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [];
    for (const [key, count] of counts) {
      colours.push({
        r: (key >>> 24) & 0xff,
        g: (key >>> 16) & 0xff,
        b: (key >>> 8) & 0xff,
        a: key & 0xff,
        count,
        word: key >>> 0,
      });
    }
  }
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at
// alpha 0, and no opaque pixel of the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The image's samples in colour type `ct` (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// Palette form: transparent entries first, then by `order` (count or luminance).
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r;
    plte[i * 3 + 1] = c.g;
    plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const key = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
    indices[i] = index.get(key >>> 0);
  }
  return { plte, trns, indices };
}

// The candidate forms for an image: each {colourType, bpp, samples, plte, trns}.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, order });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, order: 'channel' });
  return forms;
}

// ---- PNG row filters ----------------------------------------------------------
// Filter one row of `cur` (stride bytes) against `prev` (null on row 0) into `out`.
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
    return;
  }
  if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (i >= bpp ? cur[i - bpp] : 0)) & 0xff;
    return;
  }
  if (type === 2) {
    if (prev === null) {
      out.set(cur);
      return;
    }
    for (let i = 0; i < n; i++) out[i] = (cur[i] - prev[i]) & 0xff;
    return;
  }
  if (type === 3) {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      out[i] = (cur[i] - ((a + b) >> 1)) & 0xff;
    }
    return;
  }
  // Paeth.
  for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = i >= bpp && prev !== null ? prev[i - bpp] : 0;
    const pa = Math.abs(b - c);
    const pb = Math.abs(a - c);
    const pc = Math.abs(a + b - 2 * c);
    const pr = pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
    out[i] = (cur[i] - pr) & 0xff;
  }
}
// Sum of absolute values of the signed bytes (the PNG spec's filter heuristic).
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}
// How many distinct pairs of neighbouring bytes a filtered row holds (fewer
// distinct pairs = more compressible); the "pairs" filter heuristic.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}
// Filter every row of `samples` (height rows of width*bpp), picking each row's
// filter by `choice`: a fixed filter number, 'minsum' (minimum signed sum) or
// 'pairs' (fewest distinct byte pairs). Returns the filtered stream (filter
// byte + row, per row).
function filteredData(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const out = new Uint8Array(height * (stride + 1));
  const trialRows = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  let prev = null;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      out[at] = choice;
      filterRow(choice, cur, prev, bpp, out.subarray(at + 1, at + 1 + stride));
    } else {
      let bestType = 0;
      let bestCost = Infinity;
      for (let t = 0; t < 5; t++) {
        filterRow(t, cur, prev, bpp, trialRows[t]);
        const cost = choice === 'pairs' ? pairsOf(trialRows[t], seen, ++stamp) : signedSum(trialRows[t]);
        if (cost < bestCost) {
          bestCost = cost;
          bestType = t;
        }
      }
      out[at] = bestType;
      out.set(trialRows[bestType], at + 1);
    }
    prev = cur;
  }
  return out;
}
// Per-row brute force: each row's filter is the one whose zlib stream (level 4,
// with the previous 32 KiB of filtered data as dictionary) is smallest.
// Deterministic: no clock, fixed dictionary window.
const BRUTE_CONTEXT = 32768;
function bruteFiltered(samples, width, height, bpp) {
  const stride = width * bpp;
  const out = new Uint8Array(height * (stride + 1));
  const trial = new Uint8Array(stride + 1);
  let prev = null;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const at = y * (stride + 1);
    const before = out.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let bestType = 0;
    let bestSize = Infinity;
    for (let t = 0; t < 5; t++) {
      trial[0] = t;
      filterRow(t, cur, prev, bpp, trial.subarray(1));
      const opts = before.length === 0
        ? { level: 4, memLevel: 9 }
        : { level: 4, memLevel: 9, dictionary: before };
      const size = deflateSync(trial, opts).length;
      if (size < bestSize) {
        bestSize = size;
        bestType = t;
      }
    }
    out[at] = bestType;
    filterRow(bestType, cur, prev, bpp, out.subarray(at + 1, at + 1 + stride));
    prev = cur;
  }
  return out;
}

// ---- PNG assembly ---------------------------------------------------------------
function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  out[4] = type.charCodeAt(0);
  out[5] = type.charCodeAt(1);
  out[6] = type.charCodeAt(2);
  out[7] = type.charCodeAt(3);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}
function assemblePng(width, height, form, zlibStream) {
  const ihdr = new Uint8Array(13);
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, width);
  dv.setUint32(4, height);
  ihdr[8] = 8; // bit depth
  ihdr[9] = form.colourType;
  ihdr[10] = 0; // compression
  ihdr[11] = 0; // filter
  ihdr[12] = 0; // interlace
  const parts = [new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10]), chunk('IHDR', ihdr)];
  if (form.plte !== null) parts.push(chunk('PLTE', form.plte));
  if (form.trns !== null) parts.push(chunk('tRNS', form.trns));
  parts.push(chunk('IDAT', zlibStream));
  parts.push(chunk('IEND', new Uint8Array(0)));
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let at = 0;
  for (const p of parts) {
    out.set(p, at);
    at += p.length;
  }
  return out;
}

// ---- DEFLATE: bounded-work lazy LZ77 + per-block Huffman -----------------------
// Hash tables reused across images (grown on demand; contents reset per image).
let headArr = new Int32Array(1 << 15);
let prevArr = new Int32Array(1 << 20);
const HASH_BITS = 15;
const HASH_MASK = (1 << HASH_BITS) - 1;
function hash3(d, p) {
  const v = (d[p] << 16) | (d[p + 1] << 8) | d[p + 2];
  return (Math.imul(v, 0x9e3779b1) >>> (32 - HASH_BITS)) & HASH_MASK;
}
function u32at(d, p) {
  return (d[p] | (d[p + 1] << 8) | (d[p + 2] << 16) | (d[p + 3] << 24)) >>> 0;
}

// Longest match at `pos` in `data` (length < 3 returns null). The chain walk
// is capped at `chainCap` candidates and stops early on a match of length
// `goodLen` or more.
function findMatch(data, pos, end, head, prev, chainCap, goodLen) {
  if (pos + MIN_MATCH > end) return null;
  const h = hash3(data, pos);
  let cand = head[h];
  let bestLen = 0;
  let bestDist = 0;
  let count = 0;
  const limit = pos - WINDOW < 0 ? 0 : pos - WINDOW;
  const first3 = pos + 3 <= end ? (data[pos] | (data[pos + 1] << 8) | (data[pos + 2] << 16)) >>> 0 : 0;
  while (cand >= limit && count < chainCap) {
    // Gate on the first three bytes (a 3-byte match is worth taking).
    // Before the full byte-by-byte compare, reject any candidate that cannot
    // beat the current best length: it must still match at offset bestLen
    // (otherwise its match ends at or before bestLen). This one probe kills
    // most spurious candidates in repetitive data, where a 3-byte gate alone
    // passes for hundreds of near-identical positions.
    if (cand + 3 <= end && pos + 3 <= end && ((data[cand] | (data[cand + 1] << 8) | (data[cand + 2] << 16)) >>> 0) === first3) {
      let len = 3;
      const maxLen = Math.min(MAX_MATCH, end - pos);
      if (bestLen === 0 || (pos + bestLen < end && cand + bestLen < end && data[cand + bestLen] === data[pos + bestLen])) {
        while (len < maxLen && data[cand + len] === data[pos + len]) len++;
      }
      if (len > bestLen) {
        bestLen = len;
        bestDist = pos - cand;
        if (len >= goodLen) break;
      }
    }
    cand = prev[cand];
    count++;
  }
  if (bestLen < MIN_MATCH) return null;
  return { len: bestLen, dist: bestDist };
}

// Build canonical Huffman codes from frequencies. Returns {lengths, codes} with
// lengths capped at 15 (zlib-style overflow redistribution). `maxSym` trims the
// alphabet to the symbols actually used (at least `minSym` kept).
// `maxLen` caps the code lengths (15 for literal/distance codes; 7 for the
// code-length code, whose lengths are stored in 3-bit fields and so cannot
// exceed 7 — a longer length there would be truncated by the 3-bit write and
// corrupt the stream).
function buildHuffman(freq, maxSym, minSym, maxLen = 15) {
  const n = Math.max(minSym, maxSym);
  const lengths = new Uint8Array(n);
  // Count non-zero frequencies.
  let used = 0;
  for (let i = 0; i < n; i++) if (freq[i] > 0) used++;
  if (used === 0) {
    lengths[0] = 1;
    lengths[1] = 1;
    return { lengths, codes: canonicalCodes(lengths, n) };
  }
  if (used === 1) {
    for (let i = 0; i < n; i++) {
      if (freq[i] > 0) {
        lengths[i] = 1;
        break;
      }
    }
    // A second symbol needs a code too, or the stream is invalid.
    for (let i = 0; i < n; i++) {
      if (freq[i] === 0) {
        lengths[i] = 1;
        break;
      }
    }
    return { lengths, codes: canonicalCodes(lengths, n) };
  }
  // Min-heap of [freq, nodeId] (ties broken by node id for determinism).
  const heap = [];
  const push = (item) => {
    heap.push(item);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heap[p][0] < heap[i][0] || (heap[p][0] === heap[i][0] && heap[p][1] <= heap[i][1])) break;
      const tmp = heap[p];
      heap[p] = heap[i];
      heap[i] = tmp;
      i = p;
    }
  };
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let m = i;
        if (l < heap.length && (heap[l][0] < heap[m][0] || (heap[l][0] === heap[m][0] && heap[l][1] < heap[m][1]))) m = l;
        if (r < heap.length && (heap[r][0] < heap[m][0] || (heap[r][0] === heap[m][0] && heap[r][1] < heap[m][1]))) m = r;
        if (m === i) break;
        const tmp = heap[m];
        heap[m] = heap[i];
        heap[i] = tmp;
        i = m;
      }
    }
    return top;
  };
  // Tree nodes: leaves are symbols, internal nodes hold child indices.
  const left = [];
  const right = [];
  const isLeaf = [];
  const symOf = [];
  let nodes = 0;
  const newLeaf = (sym) => {
    const id = nodes++;
    left[id] = -1;
    right[id] = -1;
    isLeaf[id] = true;
    symOf[id] = sym;
    return id;
  };
  const newInternal = (a, b) => {
    const id = nodes++;
    left[id] = a;
    right[id] = b;
    isLeaf[id] = false;
    symOf[id] = -1;
    return id;
  };
  const nodeFreq = [];
  for (let i = 0; i < n; i++) {
    if (freq[i] > 0) {
      const id = newLeaf(i);
      nodeFreq[id] = freq[i];
      heap.push([freq[i], id]);
    }
  }
  heap.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  while (heap.length > 1) {
    const a = pop();
    const b = pop();
    const id = newInternal(a[1], b[1]);
    nodeFreq[id] = a[0] + b[0];
    push([nodeFreq[id], id]);
  }
  const root = heap[0][1];
  const depths = new Uint8Array(n);
  const walk = (id, depth) => {
    if (isLeaf[id]) {
      depths[symOf[id]] = depth;
      return;
    }
    walk(left[id], depth + 1);
    walk(right[id], depth + 1);
  };
  walk(root, 0);
  // Cap lengths at maxLen with zlib-style overflow redistribution.
  const blCount = new Uint32Array(16);
  let overflow = 0;
  for (let i = 0; i < n; i++) {
    const d = depths[i];
    if (d === 0) continue;
    if (d > maxLen) {
      overflow++;
      lengths[i] = maxLen;
    } else {
      lengths[i] = d;
      blCount[d]++;
    }
  }
  blCount[maxLen] += overflow;
  while (overflow > 0) {
    let m = maxLen - 1;
    while (m > 0 && blCount[m] === 0) m--;
    if (m === 0) break;
    blCount[m]--;
    blCount[m + 1] += 2;
    blCount[maxLen]--;
    overflow -= 2;
  }
  // Reassign lengths from the redistributed counts: the most frequent symbols
  // get the shortest lengths (a Huffman tree never gives a rarer symbol a
  // shorter code than a more frequent one).
  const order = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) order.push(i);
  order.sort((a, b) => freq[b] - freq[a] || a - b);
  let idx = 0;
  for (let len = 1; len <= maxLen; len++) {
    for (let k = 0; k < blCount[len] && idx < order.length; k++) lengths[order[idx++]] = len;
  }
  for (const s of order) if (lengths[s] === 0) lengths[s] = maxLen; // safety net
  // Repair: the overflow redistribution above is only exact when the capped
  // depths are mostly 16-17; for very skewed distributions (a few dominant
  // symbols, hundreds of rare ones) it leaves the code slightly
  // over-subscribed (Kraft sum > 1), which decoders reject as "invalid code
  // lengths". Lengthen the least-frequent lengthable codes until the Kraft
  // sum is <= 1, so the code is always a valid prefix code.
  let kraft = 0;
  for (const s of order) kraft += 2 ** -lengths[s];
  while (kraft > 1) {
    let cand = -1;
    for (const s of order) {
      if (lengths[s] < maxLen && (cand === -1 || freq[s] < freq[cand] || (freq[s] === freq[cand] && lengths[s] > lengths[cand]))) cand = s;
    }
    if (cand === -1) break; // cannot repair (unreachable with <= 286 symbols)
    kraft -= 2 ** -lengths[cand];
    lengths[cand]++;
    kraft += 2 ** -lengths[cand];
  }
  return { lengths, codes: canonicalCodes(lengths, n) };
}

// Canonical Huffman codes from code lengths (RFC 1951): codes assigned in
// symbol order within each length, bit-reversed for packing.
function canonicalCodes(lengths, n) {
  const blCount = new Uint32Array(16);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Uint32Array(16);
  let code = 0;
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len > 0) {
      codes[i] = reverseBits(nextCode[len]++, len);
    }
  }
  return codes;
}

// Emit one block's tokens with the given Huffman tables.
function emitBlock(bw, isFinal, litLengths, litCodes, distLengths, distCodes, toks, tokCount, blockStart, blockInputLen) {
  void blockInputLen;
  // Decide fixed vs dynamic by exact bit cost.
  let fixedBits = 0;
  let dynBits = 0;
  for (let i = 0; i < tokCount; i++) {
    const s = toks.sym[i];
    if (s < 256) {
      fixedBits += FIXED_LIT_LEN[s];
      dynBits += litLengths[s];
    } else {
      const len = toks.len[i];
      const dist = toks.dist[i];
      fixedBits += fixedMatchCost(len, dist);
      dynBits += litLengths[LEN_CODE[len]] + LEN_EBITS[len] + distLengths[DIST_CODE[dist]] + DIST_EBITS[dist];
    }
  }
  fixedBits += 7; // end-of-block (256) under fixed Huffman
  dynBits += litLengths[256];
  // Dynamic header cost: count code-length symbols for the RLE of lengths.
  const allLengths = new Uint8Array(286 + 30);
  let maxLit = 256;
  for (let i = 286 - 1; i > 256; i--) if (litLengths[i] > 0) { maxLit = i; break; }
  let maxDist = 0;
  for (let i = 29; i >= 0; i--) if (distLengths[i] > 0) { maxDist = i; break; }
  const hlit = maxLit + 1;
  const hdist = maxDist + 1;
  for (let i = 0; i < hlit; i++) allLengths[i] = litLengths[i];
  for (let i = 0; i < hdist; i++) allLengths[hlit + i] = distLengths[i];
  // RLE-encode the lengths to count code-length-code symbols.
  // rleSyms holds uniform [symbol, extra] pairs (extra -1 when unused).
  const clFreq = new Uint32Array(19);
  const rleSyms = [];
  let idx = 0;
  const totalLen = hlit + hdist;
  while (idx < totalLen) {
    const v = allLengths[idx];
    let run = 1;
    while (idx + run < totalLen && allLengths[idx + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) {
        const take = Math.min(r, 138);
        rleSyms.push([18, take]);
        clFreq[18]++;
        r -= take;
      }
      if (r >= 3) {
        rleSyms.push([17, r]);
        clFreq[17]++;
        r = 0;
      }
      while (r > 0) {
        rleSyms.push([0, -1]);
        clFreq[0]++;
        r--;
      }
    } else {
      rleSyms.push([v, -1]);
      clFreq[v]++;
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        rleSyms.push([16, take]);
        clFreq[16]++;
        r -= take;
      }
      while (r > 0) {
        rleSyms.push([v, -1]);
        clFreq[v]++;
        r--;
      }
    }
    idx += run;
  }
  const clBuilt = buildHuffman(clFreq, 19, 19, 7);
  const clLengths = clBuilt.lengths;
  const clCodes = clBuilt.codes;
  let hclen = 19;
  while (hclen > 4 && clLengths[CL_ORDER[hclen - 1]] === 0) hclen--;
  let headerBits = 5 + 5 + 4 + hclen * 3;
  for (let i = 0; i < rleSyms.length; i++) {
    const s = rleSyms[i][0];
    headerBits += clLengths[s];
    if (s === 16) headerBits += 2;
    else if (s === 17) headerBits += 3;
    else if (s === 18) headerBits += 7;
  }
  dynBits += headerBits;
  const useFixed = fixedBits <= dynBits;
  if (useFixed) {
    bw.put(isFinal ? 1 : 0, 1);
    bw.put(1, 2); // BTYPE 01
    for (let i = 0; i < tokCount; i++) {
      const s = toks.sym[i];
      if (s < 256) {
        bw.put(reverseBits(s < 144 ? 0x30 + s : s < 256 ? 0x190 + (s - 144) : 0, FIXED_LIT_LEN[s]), FIXED_LIT_LEN[s]);
      } else {
        const len = toks.len[i];
        const dist = toks.dist[i];
        const lc = LEN_CODE[len];
        bw.put(reverseBits(lc < 280 ? lc - 256 : 0xc0 + (lc - 280), FIXED_LIT_LEN[lc]), FIXED_LIT_LEN[lc]);
        if (LEN_EBITS[len] > 0) bw.put(LEN_EVAL[len], LEN_EBITS[len]);
        const dc = DIST_CODE[dist];
        bw.put(reverseBits(dc, 5), 5);
        if (DIST_EBITS[dist] > 0) bw.put(DIST_EVAL[dist], DIST_EBITS[dist]);
      }
    }
    bw.put(reverseBits(0, 7), 7); // end of block (256) in fixed Huffman
    return;
  }
  // Dynamic block.
  bw.put(isFinal ? 1 : 0, 1);
  bw.put(2, 2); // BTYPE 10
  bw.put(hlit - 257, 5);
  bw.put(hdist - 1, 5);
  bw.put(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) bw.put(clLengths[CL_ORDER[i]], 3);
  for (let i = 0; i < rleSyms.length; i++) {
    const s = rleSyms[i][0];
    const extra = rleSyms[i][1];
    bw.put(clCodes[s], clLengths[s]);
    if (s === 16) bw.put(extra - 3, 2);
    else if (s === 17) bw.put(extra - 3, 3);
    else if (s === 18) bw.put(extra - 11, 7);
  }
  for (let i = 0; i < tokCount; i++) {
    const s = toks.sym[i];
    if (s < 256) {
      bw.put(litCodes[s], litLengths[s]);
    } else {
      const len = toks.len[i];
      const dist = toks.dist[i];
      const lc = LEN_CODE[len];
      bw.put(litCodes[lc], litLengths[lc]);
      if (LEN_EBITS[len] > 0) bw.put(LEN_EVAL[len], LEN_EBITS[len]);
      const dc = DIST_CODE[dist];
      bw.put(distCodes[dc], distLengths[dc]);
      if (DIST_EBITS[dist] > 0) bw.put(DIST_EVAL[dist], DIST_EBITS[dist]);
    }
  }
  bw.put(litCodes[256], litLengths[256]); // end of block
}

// ---- DEFLATE driver: parse the filtered stream into blocks ---------------------
// Token buffers for one block (reused across blocks).
const TOK_MAX = 70000;
const tokSym = new Int32Array(TOK_MAX);
const tokLen = new Int32Array(TOK_MAX);
const tokDist = new Int32Array(TOK_MAX);

// ---- DEFLATE driver: optimal-parse DP + per-block Huffman ---------------------
// Reusable DP buffers (grown on demand; contents reset per parse).
let dpLen = new Uint16Array(1 << 20);
let dpDist = new Uint16Array(1 << 20);
let dpCost = new Float64Array(1 << 20);
let dpPrev = new Int32Array(1 << 20);
let dpKind = new Uint8Array(1 << 20);
// Whole-stream token arrays for one optimal parse (grown on demand).
let tsSym = new Int32Array(1 << 20);
let tsLen = new Int32Array(1 << 20);
let tsDist = new Int32Array(1 << 20);

// Optimal-parse the filtered stream under a bit-cost model (dynamic
// programming: at each position the cheapest of a literal, a 3-byte match, or
// the longest match wins, with the cost of the path behind it). Returns the
// token list plus the global literal/length and distance frequencies.
// When `computeMatches` is false, the longest match at each position is
// REUSED from the previous parse (the longest match depends only on the data,
// not on the cost model), so a refinement pass costs only the DP transitions
// and skips the expensive hash-chain search entirely.
function optimalParse(data, litCost, lenCost, distCost, chainCap, goodLen, computeMatches) {
  const n = data.length;
  if (dpLen.length < n) {
    dpLen = new Uint16Array(n + 1024);
    dpDist = new Uint16Array(n + 1024);
    dpCost = new Float64Array(n + 1024);
    dpPrev = new Int32Array(n + 1024);
    dpKind = new Uint8Array(n + 1024);
  }
  if (computeMatches) {
    if (prevArr.length < n) prevArr = new Int32Array(n + 1024);
  }
  const head = headArr;
  const prev = prevArr;
  if (computeMatches) head.fill(-1);
  dpCost.fill(Infinity, 0, n + 1);
  dpCost[0] = 0;
  const matchCost = (len, dist) => lenCost[LEN_CODE[len]] + LEN_EBITS[len] + distCost[DIST_CODE[dist]] + DIST_EBITS[dist];
  for (let pos = 0; pos < n; pos++) {
    const base = dpCost[pos];
    if (base === Infinity) continue;
    if (computeMatches) {
      const m = findMatch(data, pos, n, head, prev, chainCap, goodLen);
      if (pos + 3 <= n) {
        const h = hash3(data, pos);
        prev[pos] = head[h];
        head[h] = pos;
      }
      if (m !== null) {
        dpLen[pos] = m.len;
        dpDist[pos] = m.dist;
      } else {
        dpLen[pos] = 0;
        dpDist[pos] = 0;
      }
    }
    const mlen = dpLen[pos];
    const mdist = dpDist[pos];
    // Literal.
    const lit = base + litCost[data[pos]];
    if (lit < dpCost[pos + 1]) {
      dpCost[pos + 1] = lit;
      dpPrev[pos + 1] = pos;
      dpKind[pos + 1] = 0;
    }
    if (mlen >= 3) {
      // Match options: length 3 (align to a better match just ahead), the
      // longest match, and the largest length-code boundaries below it.
      // Intermediate lengths matter: ending a match a little early can align
      // to a much better match just ahead, which a longest-only parse cannot
      // express. The boundary lengths are the only ones whose code cost
      // differs, so they are the only intermediate lengths worth pricing.
      const consider = (L) => {
        const c = base + matchCost(L, mdist);
        const end = pos + L;
        if (c < dpCost[end]) {
          dpCost[end] = c;
          dpPrev[end] = pos;
          dpKind[end] = L === 3 ? 1 : L === mlen ? 2 : 3;
        }
      };
      consider(3);
      // Largest length-code boundaries strictly below the longest match.
      let found = 0;
      for (let b = LEN_BASE.length - 1; b >= 0 && found < 4; b--) {
        const L = LEN_BASE[b];
        if (L < mlen && L >= 3) {
          consider(L);
          found++;
        }
      }
      consider(mlen);
    }
  }
  // Backtrack from the end, collecting tokens in reverse.
  if (tsSym.length < n) {
    tsSym = new Int32Array(n + 1024);
    tsLen = new Int32Array(n + 1024);
    tsDist = new Int32Array(n + 1024);
  }
  const freqLit = new Uint32Array(286);
  const freqDist = new Uint32Array(30);
  let count = 0;
  let pos = n;
  // Tokens are collected backwards into a scratch area at the end of the
  // arrays, then moved to the front in order.
  let at = tsSym.length;
  while (pos > 0) {
    const kind = dpKind[pos];
    const ppos = dpPrev[pos];
    at--;
    if (kind === 0) {
      const s = data[ppos];
      tsSym[at] = s;
      tsLen[at] = 0;
      tsDist[at] = 0;
      freqLit[s]++;
    } else {
      // A match token spans [ppos, pos): its length is the span. (The
      // longest match found at ppos is at least this long at this distance,
      // so the prefix of it of this length is a real match.)
      const len = pos - ppos;
      const dist = dpDist[ppos];
      tsSym[at] = LEN_CODE[len];
      tsLen[at] = len;
      tsDist[at] = dist;
      freqLit[LEN_CODE[len]]++;
      freqDist[DIST_CODE[dist]]++;
    }
    count++;
    pos = ppos;
  }
  // Move the tokens to the front in forward order.
  const start = tsSym.length - count;
  tsSym.copyWithin(0, start, start + count);
  tsLen.copyWithin(0, start, start + count);
  tsDist.copyWithin(0, start, start + count);
  return { count, freqLit, freqDist };
}

// Emit one optimal parse as a raw DEFLATE bitstream (no zlib wrapper),
// splitting into blocks by token count / input bytes.
function emitParse(bw, tokenCount) {
  const freqLit = new Uint32Array(286);
  const freqDist = new Uint32Array(30);
  let maxLitUsed = 256;
  let maxDistUsed = 0;
  let tokCount = 0;
  let blockInput = 0;
  let first = true;
  const flushBlock = (isFinal) => {
    freqLit[256] = 1; // end of block
    const litBuilt = buildHuffman(freqLit, maxLitUsed + 1, 257);
    const distBuilt = buildHuffman(freqDist, maxDistUsed + 1, 1);
    emitBlock(
      bw,
      isFinal,
      litBuilt.lengths,
      litBuilt.codes,
      distBuilt.lengths,
      distBuilt.codes,
      { sym: tokSym, len: tokLen, dist: tokDist },
      tokCount,
      0,
      blockInput,
    );
    tokCount = 0;
    blockInput = 0;
    freqLit.fill(0);
    freqDist.fill(0);
    maxLitUsed = 256;
    maxDistUsed = 0;
    void first;
    first = false;
  };
  for (let i = 0; i < tokenCount; i++) {
    const s = tsSym[i];
    tokSym[tokCount] = s;
    tokLen[tokCount] = tsLen[i];
    tokDist[tokCount] = tsDist[i];
    if (s < 256) {
      freqLit[s]++;
      if (s > maxLitUsed) maxLitUsed = s;
      blockInput += 1;
    } else {
      freqLit[s]++;
      freqDist[DIST_CODE[tsDist[i]]]++;
      if (s > maxLitUsed) maxLitUsed = s;
      if (DIST_CODE[tsDist[i]] > maxDistUsed) maxDistUsed = DIST_CODE[tsDist[i]];
      blockInput += tsLen[i];
    }
    tokCount++;
    if (tokCount >= TOK_CAP || tokCount >= TOK_MAX - 2 || blockInput >= BLOCK_BYTES) {
      flushBlock(false);
    }
  }
  flushBlock(true);
}

// Deflate `data` (the filtered stream) into a zlib stream. Returns a Buffer.
// Optimal-parse passes: the first prices literals by the stream's own byte
// frequencies; each later pass re-prices every symbol by the previous pass's
// token frequencies (the length and distance codes' true costs) and reuses
// the longest matches found in the first pass, so refinement costs only the
// DP transitions. The smallest stream wins. Every bound is a fixed constant
// of the input size — never the wall clock — so two runs write identical
// bytes.
function deflateData(data) {
  const n = data.length;
  const byteFreq = new Uint32Array(256);
  for (let i = 0; i < n; i++) byteFreq[data[i]]++;
  const litCost0 = buildHuffman(byteFreq, 256, 2).lengths;
  const lenCost0 = FIXED_LIT_LEN;
  const distCost0 = new Uint8Array(30).fill(5);
  const pass = (litCost, lenCost, distCost, computeMatches, cap, good) => {
    const parsed = optimalParse(data, litCost, lenCost, distCost, cap, good, computeMatches);
    const bw = new BitWriter();
    emitParse(bw, parsed.count);
    bw.align();
    return { bytes: bw.bytes(), freqLit: parsed.freqLit, freqDist: parsed.freqDist };
  };
  const passes = PASSES;
  // Adaptive hash-chain cap by stream size (a fixed function of the input,
  // so deterministic): small streams can afford a deep search, which is
  // exactly where a shallow chain loses to zlib level 9 (repetitive alpha /
  // grey data); large streams keep the base cap to stay in the time budget.
  // The refinement passes reuse these matches, so the cap only prices the
  // first pass.
  const chainCap = n <= 100000 ? Math.max(MAX_CHAIN, 1024) : MAX_CHAIN;
  // Same adaptivity for the early-break length: small streams can afford to
  // search for full-length matches (repetitive data lives or dies by them);
  // large streams break early for speed.
  const goodCap = n <= 100000 ? 258 : GOOD_LEN;
  let best = pass(litCost0, lenCost0, distCost0, true, chainCap, goodCap);
  let cur = best;
  for (let p = 1; p < passes; p++) {
    // Refined costs from the previous pass's token frequencies.
    const litLen = buildHuffman(cur.freqLit, 286, 257).lengths;
    const distLen = buildHuffman(cur.freqDist, 30, 1).lengths;
    const litCost = new Uint8Array(256);
    const lenCost = new Uint8Array(286);
    const distCost = new Uint8Array(30);
    for (let i = 0; i < 256; i++) litCost[i] = litLen[i] > 0 ? litLen[i] : FIXED_LIT_LEN[i];
    for (let i = 257; i < 286; i++) lenCost[i] = litLen[i] > 0 ? litLen[i] : FIXED_LIT_LEN[i];
    for (let i = 0; i < 30; i++) distCost[i] = distLen[i] > 0 ? distLen[i] : 5;
    cur = pass(litCost, lenCost, distCost, false, chainCap, goodCap);
    if (cur.bytes.length < best.bytes.length) best = cur;
  }
  const bestBytes = best.bytes;
  // zlib wrapper: header 0x78 0x9C, deflate stream, Adler-32, big-endian.
  const out = new Uint8Array(2 + bestBytes.length + 4);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(bestBytes, 2);
  const ad = adler32(data);
  out[2 + bestBytes.length] = (ad >>> 24) & 0xff;
  out[3 + bestBytes.length] = (ad >>> 16) & 0xff;
  out[4 + bestBytes.length] = (ad >>> 8) & 0xff;
  out[5 + bestBytes.length] = ad & 0xff;
  return Buffer.from(out);
}

// ---- per-instance encoding ------------------------------------------------------
// Encode one image's RGBA pixels; return the smallest PNG file found across
// the candidate colour-type forms. Each form's filter strategy is screened by
// zlib level 6 (the fastest faithful judge); only the winner is deflated with
// the custom encoder (and zlib level 9), keeping the smaller stream.
function encodeImage(rgba) {
  const forms = formsOf(rgba);
  let best = null;
  for (const form of forms) {
    const chunkOverhead = (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
    // Filter strategies per form: a count-ordered palette is tried unfiltered
    // only; every other form tries the adaptive strategies (minsum, pairs,
    // brute) plus the fixed filters — fixed filters matter because Sub and
    // None preserve cross-row repetition that Up/Paeth/Avg destroy, which
    // per-row greedy choices cannot see.
    const strategies = [];
    if (form.colourType === 3 && form.order === 'count') {
      strategies.push({ name: 'fixed0', data: filteredData(form.samples, WIDTH, HEIGHT, form.bpp, 0) });
    } else {
      strategies.push({ name: 'minsum', data: filteredData(form.samples, WIDTH, HEIGHT, form.bpp, 'minsum') });
      strategies.push({ name: 'pairs', data: filteredData(form.samples, WIDTH, HEIGHT, form.bpp, 'pairs') });
      strategies.push({ name: 'brute', data: bruteFiltered(form.samples, WIDTH, HEIGHT, form.bpp) });
      for (const f of [0, 1, 2, 4]) {
        strategies.push({ name: `fixed${f}`, data: filteredData(form.samples, WIDTH, HEIGHT, form.bpp, f) });
      }
    }
    let winner = null;
    for (const s of strategies) {
      const screened = deflateSync(s.data, { level: 6, memLevel: 8 }).length;
      if (winner === null || screened < winner.screened) winner = { ...s, screened };
    }
    const mine = deflateData(winner.data);
    const z = deflateSync(winner.data, { level: 9, memLevel: 9 });
    // Safety net: never ship a custom stream that does not inflate back to
    // the exact filtered bytes. A corrupt stream scores 0; zlib level 9 is
    // always a valid fallback.
    let mineOk = false;
    try {
      const back = inflateSync(mine);
      mineOk = back.length === winner.data.length && back.equals(winner.data);
    } catch {
      mineOk = false;
    }
    const stream = mineOk && mine.length <= z.length ? mine : z;
    const total = stream.length + chunkOverhead;
    if (best === null || total < best.total) {
      best = { total, stream, form };
    }
  }
  return assemblePng(WIDTH, HEIGHT, best.form, best.stream);
}

// ---- main -----------------------------------------------------------------------
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(INPUT_DIR).sort();
for (const id of ids) {
  const inFile = join(INPUT_DIR, id, 'image.png');
  const rgba = decodePng(readFileSync(inFile));
  const png = encodeImage(rgba);
  const outDir = join(OUTPUT_DIR, id);
  mkdirSync(outDir, { recursive: true });
  const outFile = join(outDir, 'image.png');
  writeFileSync(outFile, png);
  chmodSync(outFile, 0o644);
}
