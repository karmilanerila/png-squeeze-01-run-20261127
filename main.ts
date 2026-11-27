// png-squeeze-01 v2 — lossless PNG re-encoder, written from scratch.
// One program (Node 22, stdlib only) answers all 8 screenshots of a set:
// decode each stored input PNG, reduce the colour type per instance
// (palette by count / by luminance, grey / grey+alpha, RGB, RGBA with a
// tRNS key when it applies), pick the per-row PNG filter by brute-force
// trial (each filter of a row weighed by its real deflated size, with the
// previous 32 KiB as dictionary) or by minimum-sum / fewest-pairs cost,
// and deflate with Node's zlib level 9 (default + filtered strategies)
// and a hand-written LZ77 + dynamic-Huffman compressor, keeping the
// smallest stream. Every pixel decodes byte-identical, including the
// colour of fully transparent pixels; two runs write identical bytes.
// No clock, no environment variation, no network, no temp files.
import { inflateSync, deflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync, chmodSync } from 'node:fs';
import { join } from 'node:path';

const WIDTH = 1280;
const HEIGHT = 720;
const DEBUG = process.env.PNGSQ_DEBUG === '1';

// ---------- CRC32 / Adler32 ----------
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();
function crc32(buf: Uint8Array): number {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function adler32(buf: Uint8Array): number {
  let a = 1;
  let b = 0;
  for (let i = 0; i < buf.length; i++) {
    a = (a + buf[i]) % 65521;
    b = (b + a) % 65521;
  }
  return ((b << 16) | a) >>> 0;
}
function u32be(n: number): Uint8Array {
  const b = new Uint8Array(4);
  b[0] = (n >>> 24) & 0xff; b[1] = (n >>> 16) & 0xff; b[2] = (n >>> 8) & 0xff; b[3] = n & 0xff;
  return b;
}
function chunk(type: string, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(12 + data.length);
  out.set(u32be(data.length), 0);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  const crcData = new Uint8Array(4 + data.length);
  for (let i = 0; i < 4; i++) crcData[i] = type.charCodeAt(i);
  crcData.set(data, 4);
  out.set(u32be(crc32(crcData)), 8 + data.length);
  return out;
}
function pngOf(chunks: [string, Uint8Array][]): Uint8Array {
  const sig = new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10]);
  const parts: Uint8Array[] = [sig];
  let total = sig.length;
  for (const [t, d] of chunks) {
    const c = chunk(t, d);
    parts.push(c);
    total += c.length;
  }
  const out = new Uint8Array(total);
  let at = 0;
  for (const p of parts) { out.set(p, at); at += p.length; }
  return out;
}
function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  d.set(u32be(width), 0);
  d.set(u32be(height), 4);
  d[8] = 8; // bit depth
  d[9] = colourType;
  d[10] = 0; // compression
  d[11] = 0; // filter
  d[12] = 0; // interlace
  return d;
}

// ---------- PNG decode (stored RGBA input; general unfilter) ----------
function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}
function decodePng(bytes: Uint8Array): { width: number; height: number; rgba: Uint8Array } {
  let pos = 8;
  let width = 0;
  let height = 0;
  let colourType = 6;
  let bitDepth = 8;
  const idat: Uint8Array[] = [];
  let idatLen = 0;
  let plte: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  while (pos + 8 <= bytes.length) {
    const len = (bytes[pos] << 24) | (bytes[pos + 1] << 16) | (bytes[pos + 2] << 8) | bytes[pos + 3];
    const type = String.fromCharCode(bytes[pos + 4], bytes[pos + 5], bytes[pos + 6], bytes[pos + 7]);
    const data = bytes.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = (data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3];
      height = (data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7];
      bitDepth = data[8];
      colourType = data[9];
    } else if (type === 'PLTE') {
      plte = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
      idatLen += data.length;
    } else if (type === 'IEND') {
      break;
    }
    pos += 12 + len;
  }
  if (bitDepth !== 8) throw new Error('bit depth ' + bitDepth);
  const raw = new Uint8Array(idatLen);
  let at = 0;
  for (const d of idat) { raw.set(d, at); at += d.length; }
  const inflated = inflateSync(raw);
  const ch = colourType === 0 ? 1 : colourType === 2 ? 3 : colourType === 3 ? 1 : colourType === 4 ? 2 : 4;
  const stride = width * ch;
  const samples = new Uint8Array(width * height * ch);
  let p = 0;
  for (let y = 0; y < height; y++) {
    const f = inflated[p++];
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    for (let x = 0; x < stride; x++) {
      const v = inflated[p++];
      const a = x >= ch ? cur[x - ch] : 0;
      const b = prev ? prev[x] : 0;
      const c = prev && x >= ch ? prev[x - ch] : 0;
      if (f === 0) cur[x] = v;
      else if (f === 1) cur[x] = (v + a) & 0xff;
      else if (f === 2) cur[x] = (v + b) & 0xff;
      else if (f === 3) cur[x] = (v + ((a + b) >> 1)) & 0xff;
      else cur[x] = (v + paeth(a, b, c)) & 0xff;
    }
  }
  // Expand to RGBA.
  const rgba = new Uint8Array(width * height * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    for (let i = 0, s = 0; i < rgba.length; i += 4, s += 3) {
      rgba[i] = samples[s]; rgba[i + 1] = samples[s + 1]; rgba[i + 2] = samples[s + 2]; rgba[i + 3] = 255;
    }
  } else if (colourType === 0) {
    for (let i = 0, s = 0; i < rgba.length; i += 4, s += 1) {
      rgba[i] = samples[s]; rgba[i + 1] = samples[s]; rgba[i + 2] = samples[s]; rgba[i + 3] = 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0; i < rgba.length; i += 4, s += 2) {
      rgba[i] = samples[s]; rgba[i + 1] = samples[s]; rgba[i + 2] = samples[s]; rgba[i + 3] = samples[s + 1];
    }
  } else if (colourType === 3 && plte) {
    for (let i = 0, s = 0; i < rgba.length; i += 4, s += 1) {
      const idx = samples[s];
      rgba[i] = plte[idx * 3]; rgba[i + 1] = plte[idx * 3 + 1]; rgba[i + 2] = plte[idx * 3 + 2];
      rgba[i + 3] = trns && idx < trns.length ? trns[idx] : 255;
    }
  }
  return { width, height, rgba };
}

// ---------- Image analysis ----------
type Colour = { r: number; g: number; b: number; a: number; count: number };
function analyse(rgba: Uint8Array): { opaque: boolean; grey: boolean; colours: Colour[] | null } {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const key = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  let colours: Colour[] | null = null;
  if (!many) {
    colours = [];
    for (const [key, count] of counts) {
      colours.push({ r: (key >>> 24) & 0xff, g: (key >>> 16) & 0xff, b: (key >>> 8) & 0xff, a: key & 0xff, count });
    }
  }
  return { opaque, grey, colours };
}
// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at
// alpha 0, and no opaque pixel of the same value.
function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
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
function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
// Palette entries: transparent ones first (by alpha), then by order.
function paletteForm(rgba: Uint8Array, colours: Colour[], order: string): { plte: Uint8Array; trns: Uint8Array | null; indices: Uint8Array } {
  const lum = (c: Colour) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0;
    const tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || (x.r - y.r) || (x.g - y.g) || (x.b - y.b);
    return y.count - x.count || (x.r - y.r) || (x.g - y.g) || (x.b - y.b);
  });
  const index = new Map<number, number>();
  entries.forEach((c, i) => index.set((c.r << 24) | (c.g << 16) | (c.b << 8) | c.a, i));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) as number;
  }
  return { plte, trns, indices };
}

// ---------- PNG row filters ----------
function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (i >= bpp ? cur[i - bpp] : 0)) & 0xff;
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (prev ? prev[i] : 0)) & 0xff;
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      out[i] = (cur[i] - ((a + b) >> 1)) & 0xff;
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      const c = prev && i >= bpp ? prev[i - bpp] : 0;
      out[i] = (cur[i] - paeth(a, b, c)) & 0xff;
    }
  }
}
function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}
type FilterChoice = number | 'minsum' | 'pairs' | 'brute';
// Filtered data for samples (height rows of width*bpp), one filter byte a row.
function filtered(samples: Uint8Array, width: number, height: number, bpp: number, choice: FilterChoice): Uint8Array {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) trial.push(new Uint8Array(stride + 1));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0;
    if (choice === 'brute') {
      // Each filter of the row weighed by its real deflated size at level 4,
      // with the previous 32 KiB of filtered data as dictionary.
      const before = raw.subarray(Math.max(0, at - 32768), at);
      let best = Infinity;
      for (let t = 0; t < 5; t++) {
        trial[t][0] = t;
        filterRow(t, cur, prev, bpp, trial[t].subarray(1));
        const len = deflateSync(trial[t], before.length === 0
          ? { level: 4, memLevel: 9 }
          : { level: 4, memLevel: 9, dictionary: before }).length;
        if (len < best) { best = len; type = t; }
      }
    } else {
      let best = Infinity;
      for (let t = 0; t < 5; t++) {
        filterRow(t, cur, prev, bpp, trial[t].subarray(1));
        let cost: number;
        if (choice === 'minsum') {
          cost = signedSum(trial[t].subarray(1));
        } else {
          // Fewest distinct neighbouring byte pairs.
          let n = 0;
          const row = trial[t].subarray(1);
          stamp++;
          for (let i = 1; i < row.length; i++) {
            const pair = (row[i - 1] << 8) | row[i];
            if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
          }
          cost = n;
        }
        if (cost < best) { best = cost; type = t; }
      }
    }
    raw[at] = type;
    filterRow(type, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
  }
  return raw;
}

// ---------- Custom DEFLATE: optimal-parsing LZ77 + dynamic Huffman ----------
// Written from the DEFLATE format (RFC 1951) from first principles: hash
// chains find matches, a dynamic-programming pass picks the cheapest
// literal/match sequence under the current Huffman costs (iterated twice,
// starting from fixed-Huffman costs), and each block is emitted with the
// cheapest of stored / fixed / dynamic Huffman, chosen by exact bit count.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
function lenCodeOf(len: number): [number, number, number] {
  for (let c = 0; c < 29; c++) {
    const base = LEN_BASE[c];
    const top = c === 28 ? 258 : LEN_BASE[c + 1] - 1;
    if (len >= base && len <= top) return [257 + c, LEN_EXTRA[c], len - base];
  }
  return [285, 0, 0];
}
function distCodeOf(dist: number): [number, number, number] {
  for (let c = 0; c < 30; c++) {
    const base = DIST_BASE[c];
    const top = c === 29 ? 32768 : DIST_BASE[c + 1] - 1;
    if (dist >= base && dist <= top) return [c, DIST_EXTRA[c], dist - base];
  }
  return [29, 13, dist - 24577];
}
// Fixed-Huffman code lengths (RFC 1951).
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);
// Huffman code lengths from frequencies: optimal Huffman tree when it fits
// in maxBits, otherwise Shannon lengths completed to Kraft == 1 (valid
// prefix code, near-optimal). Throws if the result is not a valid code.
function huffmanLengths(freq: ArrayLike<number>, maxBits: number): Uint8Array {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const syms: number[] = [];
  let total = 0;
  for (let i = 0; i < n; i++) if (freq[i] > 0) { syms.push(i); total += freq[i]; }
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  // Huffman tree (heap by frequency, small alphabet so a sorted array is fine).
  type HNode = { freq: number; sym: number; left: number; right: number };
  const nodes: HNode[] = syms.map((s) => ({ freq: freq[s], sym: s, left: -1, right: -1 }));
  let heap: number[] = nodes.map((_, i) => i);
  heap.sort((a, b) => nodes[a].freq - nodes[b].freq || a - b);
  while (heap.length > 1) {
    const a = heap.shift() as number;
    const b = heap.shift() as number;
    const ni = nodes.length;
    nodes.push({ freq: nodes[a].freq + nodes[b].freq, sym: -1, left: a, right: b });
    let pos = heap.findIndex((i) => nodes[i].freq > nodes[ni].freq);
    if (pos === -1) heap.push(ni); else heap.splice(pos, 0, ni);
  }
  const depth = new Uint8Array(n);
  const stack: [number, number][] = [[heap[0], 0]];
  while (stack.length > 0) {
    const [idx, d] = stack.pop() as [number, number];
    const nd = nodes[idx];
    if (nd.sym >= 0) depth[nd.sym] = d;
    else { stack.push([nd.left, d + 1]); stack.push([nd.right, d + 1]); }
  }
  let maxLen = 0;
  for (const s of syms) if (depth[s] > maxLen) maxLen = depth[s];
  if (maxLen <= maxBits) {
    for (const s of syms) lengths[s] = depth[s];
  } else {
    // Shannon lengths, clamped, then Kraft-completed with exact integer
    // steps: lengthening a code of length l cuts Kraft by 2^(maxBits-l-1),
    // shortening one of length l adds 2^(maxBits-l). Each step picks a
    // power of two that fits the remaining gap (rarest eligible when
    // lengthening, most frequent eligible when shortening); when no step
    // fits, the longest code's step divides the gap, so the loop always
    // lands exactly on Kraft == 1.
    const K = 1 << maxBits;
    let kraft = 0;
    for (const s of syms) {
      let l = Math.ceil(Math.log2(total / freq[s]));
      if (l < 1) l = 1;
      if (l > maxBits) l = maxBits;
      lengths[s] = l;
      kraft += 1 << (maxBits - l);
    }
    let guard = 0;
    while (kraft !== K) {
      if (++guard > 100000) throw new Error('Huffman completion did not converge');
      if (kraft > K) {
        const excess = kraft - K;
        const floorLog = 31 - Math.clz32(excess);
        let pick = -1;
        let pickFreq = Infinity;
        let longest = -1;
        let longestLen = -1;
        for (const s of syms) {
          const l = lengths[s];
          if (l >= maxBits) continue;
          if (l > longestLen) { longestLen = l; longest = s; }
          if (l >= maxBits - 1 - floorLog && freq[s] < pickFreq) { pickFreq = freq[s]; pick = s; }
        }
        const use = pick === -1 ? longest : pick;
        if (use === -1) throw new Error('cannot complete Huffman code');
        kraft -= 1 << (maxBits - lengths[use] - 1);
        lengths[use]++;
      } else {
        const gap = K - kraft;
        const floorLog = 31 - Math.clz32(gap);
        let pick = -1;
        let pickFreq = -1;
        let longest = -1;
        let longestLen = -1;
        for (const s of syms) {
          const l = lengths[s];
          if (l <= 1) continue;
          if (l > longestLen) { longestLen = l; longest = s; }
          if (l >= maxBits - floorLog && freq[s] > pickFreq) { pickFreq = freq[s]; pick = s; }
        }
        const use = pick === -1 ? longest : pick;
        if (use === -1) throw new Error('cannot complete Huffman code');
        kraft += 1 << (maxBits - lengths[use]);
        lengths[use]--;
      }
    }
  }
  // Verify: Kraft sum == 1 (exact integers) and every length in 1..maxBits.
  let kraft = 0;
  for (const s of syms) {
    if (lengths[s] < 1 || lengths[s] > maxBits) throw new Error('bad Huffman length');
    kraft += 1 << (maxBits - lengths[s]);
  }
  if (kraft !== 1 << maxBits) throw new Error('Huffman code is not complete');
  return lengths;
}
// Canonical Huffman codes from lengths; also bit-reversed for LSB-first output.
function canonicalCodes(lengths: Uint8Array): { code: Uint32Array; rev: Uint32Array } {
  const n = lengths.length;
  const blens = new Array(16).fill(0);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blens[lengths[i]]++;
  const nextCode = new Array(16).fill(0);
  for (let b = 1; b <= 15; b++) nextCode[b] = (nextCode[b - 1] + blens[b - 1]) << 1;
  const code = new Uint32Array(n);
  const rev = new Uint32Array(n);
  for (let s = 0; s < n; s++) {
    const l = lengths[s];
    if (l === 0) continue;
    const c = nextCode[l]++;
    code[s] = c;
    let r = 0;
    for (let i = 0; i < l; i++) r = (r << 1) | ((c >> i) & 1);
    rev[s] = r;
  }
  return { code, rev };
}
function reverseBits(v: number, len: number): number {
  let r = 0;
  for (let i = 0; i < len; i++) r = (r << 1) | ((v >> i) & 1);
  return r;
}
class BitWriter {
  bytes: number[] = [];
  bitBuf = 0;
  bitCnt = 0;
  writeBits(value: number, len: number): void {
    // LSB-first: value's low `len` bits.
    if (len === 0) return;
    this.bitBuf |= (value & ((1 << len) - 1)) << this.bitCnt;
    this.bitCnt += len;
    while (this.bitCnt >= 8) {
      this.bytes.push(this.bitBuf & 0xff);
      this.bitBuf >>>= 8;
      this.bitCnt -= 8;
    }
  }
  writeCode(revCode: number, len: number): void {
    // Huffman code, already bit-reversed, written LSB-first.
    this.writeBits(revCode, len);
  }
  align(): void {
    if (this.bitCnt > 0) {
      this.bytes.push(this.bitBuf & 0xff);
      this.bitBuf = 0;
      this.bitCnt = 0;
    }
  }
  bitLength(): number {
    return this.bytes.length * 8 + this.bitCnt;
  }
  finish(): Uint8Array {
    this.align();
    return Uint8Array.from(this.bytes);
  }
}
// LZ77 matcher: hash chains over 3-byte sequences.
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const MAX_CHAIN = 512;
const NICE_LEN = 258;
const GOOD_LEN = 32;
const MAX_MATCH = 258;
const MIN_MATCH = 3;
const WINDOW = 32768;
class Matcher {
  head = new Int32Array(HASH_SIZE).fill(-1);
  prev: Int32Array;
  data: Uint8Array;
  u32: Uint32Array;
  n: number;
  inserted = 0;
  constructor(data: Uint8Array) {
    this.data = data;
    this.n = data.length;
    this.prev = new Int32Array(this.n).fill(-1);
    this.u32 = new Uint32Array(data.buffer, data.byteOffset, data.length >>> 2);
  }
  hashAt(i: number): number {
    const d = this.data;
    const h = Math.imul(((d[i] << 16) ^ (d[i + 1] << 8) ^ d[i + 2]) | 0, 0x9e3779b1);
    return (h >>> (32 - HASH_BITS)) & (HASH_SIZE - 1);
  }
  insert(i: number): void {
    if (i + 2 >= this.n) return;
    const h = this.hashAt(i);
    this.prev[i] = this.head[h];
    this.head[h] = i;
  }
  // Length of the match between positions a and b, capped at maxLen.
  matchLen(a: number, b: number, maxLen: number): number {
    const d = this.data;
    let len = 0;
    if ((a & 3) === (b & 3)) {
      while (len < maxLen && (a + len) % 4 !== 0) {
        if (d[a + len] !== d[b + len]) return len;
        len++;
      }
      while (len + 4 <= maxLen) {
        if (this.u32[(a + len) >> 2] !== this.u32[(b + len) >> 2]) break;
        len += 4;
      }
    }
    while (len < maxLen && d[a + len] === d[b + len]) len++;
    return len;
  }
  // Longest match at i, and the closest (smallest-distance) match of length >= 3.
  // limit caps the chain walk (defaults to MAX_CHAIN).
  find(i: number, limit = MAX_CHAIN): { longLen: number; longDist: number; closeLen: number; closeDist: number } {
    let longLen = 0;
    let longDist = 0;
    let closeLen = 0;
    let closeDist = 0;
    if (i + MIN_MATCH > this.n) return { longLen, longDist, closeLen, closeDist };
    const maxLen = Math.min(MAX_MATCH, this.n - i);
    const h = this.hashAt(i);
    let cand = this.head[h];
    let chain = 0;
    let lim = limit;
    const minPos = i > WINDOW ? i - WINDOW : 0;
    while (cand >= minPos && cand !== -1 && chain < lim) {
      chain++;
      // Quick reject: the byte after the current best length must match.
      if (longLen > 0 && this.data[cand + longLen] !== this.data[i + longLen]) {
        cand = this.prev[cand];
        continue;
      }
      const len = this.matchLen(i, cand, maxLen);
      if (len >= MIN_MATCH) {
        const dist = i - cand;
        if (len > longLen || (len === longLen && dist < longDist)) {
          longLen = len;
          longDist = dist;
          if (len >= NICE_LEN) break;
          if (len >= GOOD_LEN) lim = Math.min(lim, 128);
        }
        if (closeDist === 0 || dist < closeDist) {
          closeLen = len;
          closeDist = dist;
        }
      }
      cand = this.prev[cand];
    }
    return { longLen, longDist, closeLen, closeDist };
  }
}
// Candidates for one block, computed once and reused by every DP
// iteration: per position, the longest match and the closest (smallest
// distance) match of length >= 3. A position is inserted into the table
// only AFTER its matches are found, so a match can only reference an
// earlier position (distance >= 1). Run extension: when the previous
// position matched prevLen bytes at prevDist, the same match shifted by
// one covers this position with length prevLen - 1, so the chain walk is
// skipped while the extension stays long (>= 32); the walk re-anchors
// once it decays below that. seedLen/seedDist carry the extension across
// block boundaries; endLen/endDist return it for the next block.
type Candidates = { longLen: Int16Array; longDist: Int32Array; closeLen: Int16Array; closeDist: Int32Array; endLen: number; endDist: number };
function computeCandidates(data: Uint8Array, start: number, end: number, matcher: Matcher, seedLen = 0, seedDist = 0): Candidates {
  const m = end - start;
  const longLen = new Int16Array(m);
  const longDist = new Int32Array(m);
  const closeLen = new Int16Array(m);
  const closeDist = new Int32Array(m);
  let prevLen = seedLen;
  let prevDist = seedDist;
  for (let i = start; i < end; i++) {
    if (i + MIN_MATCH <= end) {
      if (prevLen >= 33) {
        // Extension of the previous match, re-anchored by a cheap short
        // chain walk: take whichever is longer (tie -> smaller distance).
        const extLen = prevLen - 1;
        const f = matcher.find(i, 64);
        if (f.longLen > extLen || (f.longLen === extLen && f.longDist < prevDist)) {
          longLen[i - start] = f.longLen;
          longDist[i - start] = f.longDist;
          closeLen[i - start] = f.closeLen;
          closeDist[i - start] = f.closeDist;
          prevLen = f.longLen;
          prevDist = f.longDist;
        } else {
          longLen[i - start] = extLen;
          longDist[i - start] = prevDist;
          closeLen[i - start] = extLen;
          closeDist[i - start] = prevDist;
          prevLen = extLen;
        }
      } else {
        const f = matcher.find(i);
        longLen[i - start] = f.longLen;
        longDist[i - start] = f.longDist;
        closeLen[i - start] = f.closeLen;
        closeDist[i - start] = f.closeDist;
        prevLen = f.longLen;
        prevDist = f.longDist;
      }
    } else {
      prevLen = 0;
      prevDist = 0;
    }
    matcher.insert(i);
  }
  return { longLen, longDist, closeLen, closeDist, endLen: prevLen, endDist: prevDist };
}
// One block's parse: ops as parallel arrays (kind 0 = literal byte in val,
// kind 1 = match with length in val and distance in dist).
type Parse = { kind: Uint8Array; val: Int32Array; dist: Int32Array; count: number };
function parseOptimal(data: Uint8Array, start: number, end: number, cand: Candidates, litCost: Uint16Array, lenCost: Uint16Array, distCost: Uint16Array): Parse {
  const m = end - start;
  const dp = new Int32Array(m + 1).fill(1e9);
  const chLen = new Int16Array(m + 1);
  const chDist = new Int32Array(m + 1);
  dp[0] = 0;
  const { longLen, longDist, closeLen, closeDist } = cand;
  for (let i = 0; i < m; i++) {
    const base = dp[i];
    if (base >= 1e9) continue;
    // Literal.
    const lc = base + litCost[data[start + i]];
    if (lc < dp[i + 1]) { dp[i + 1] = lc; chLen[i + 1] = 0; chDist[i + 1] = 0; }
    // Matches at the longest distance. Try the top of its range plus a
    // spread of mid lengths: a shorter match at this distance can align
    // better with the match that follows it. (Duplicates with the top
    // range are harmless; they just recompute the same cost.)
    const ll = longLen[i];
    const ld = longDist[i];
    if (ll >= MIN_MATCH && ld >= 1) {
      const dc = distCost[distCodeOf(ld)[0]];
      const top = Math.min(ll, m - i);
      const tryLen = (l: number) => {
        if (l < MIN_MATCH || l > top) return;
        const c = base + lenCost[l] + dc;
        if (c < dp[i + l]) { dp[i + l] = c; chLen[i + l] = l; chDist[i + l] = ld; }
      };
      for (const l of [8, 16, 32, 64, 128]) tryLen(l);
      for (let l = Math.max(MIN_MATCH, top - 3); l <= top; l++) tryLen(l);
    }
    // Matches at the closest distance (cheap distances can beat long ones).
    // Try short lengths and the top of its range: a near match is often a
    // long run, and capping it at 8 hid most of its value.
    const cl = closeLen[i];
    const cd = closeDist[i];
    if (cl >= MIN_MATCH && cd >= 1 && cd !== ld) {
      const dc = distCost[distCodeOf(cd)[0]];
      const top = Math.min(cl, m - i);
      for (let l = MIN_MATCH; l <= Math.min(8, top); l++) {
        const c = base + lenCost[l] + dc;
        if (c < dp[i + l]) { dp[i + l] = c; chLen[i + l] = l; chDist[i + l] = cd; }
      }
      for (let l = Math.max(MIN_MATCH, top - 3); l <= top; l++) {
        if (l <= 8) continue;
        const c = base + lenCost[l] + dc;
        if (c < dp[i + l]) { dp[i + l] = c; chLen[i + l] = l; chDist[i + l] = cd; }
      }
    }
  }
  // Backtrack.
  const kind: number[] = [];
  const val: number[] = [];
  const dist: number[] = [];
  let i = m;
  while (i > 0) {
    const l = chLen[i];
    if (l === 0) {
      kind.push(0); val.push(data[start + i - 1]); dist.push(0);
      i -= 1;
    } else {
      kind.push(1); val.push(l); dist.push(chDist[i]);
      i -= l;
    }
  }
  kind.reverse(); val.reverse(); dist.reverse();
  if (DEBUG && start === 0) {
    let matches = 0;
    let matchBytes = 0;
    for (let k = 0; k < kind.length; k++) if (kind[k] === 1) { matches++; matchBytes += val[k]; }
    console.log('parseOptimal block', start, 'm', m, 'dp[m]', dp[m], 'ops', kind.length, 'matches', matches, 'matchBytes', matchBytes, 'longLen[0..7]', Array.from(cand.longLen.slice(0, 8)), 'longDist[0..7]', Array.from(cand.longDist.slice(0, 8)));
  }
  return { kind: Uint8Array.from(kind), val: Int32Array.from(val), dist: Int32Array.from(dist), count: kind.length };
}
function parseFreqs(parse: Parse): { litFreq: Uint32Array; distFreq: Uint32Array } {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  for (let i = 0; i < parse.count; i++) {
    if (parse.kind[i] === 0) litFreq[parse.val[i]]++;
    else {
      litFreq[lenCodeOf(parse.val[i])[0]]++;
      distFreq[distCodeOf(parse.dist[i])[0]]++;
    }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}
// Cost tables (in bits) from Huffman lengths: literal, length-by-length,
// distance-by-code. A symbol the previous parse never used gets a moderate
// estimate (12 bits) instead of 0, so the DP never thinks it is free.
function costTables(litLen: Uint8Array, distLen: Uint8Array): { litCost: Uint16Array; lenCost: Uint16Array; distCost: Uint16Array } {
  const litCost = new Uint16Array(256);
  for (let i = 0; i < 256; i++) litCost[i] = litLen[i] > 0 ? litLen[i] : 12;
  const lenCost = new Uint16Array(MAX_MATCH + 1);
  for (let l = MIN_MATCH; l <= MAX_MATCH; l++) {
    const [code, extra] = lenCodeOf(l);
    lenCost[l] = (litLen[code] > 0 ? litLen[code] : 12) + extra;
  }
  const distCost = new Uint16Array(30);
  for (let c = 0; c < 30; c++) distCost[c] = (distLen[c] > 0 ? distLen[c] : 12) + DIST_EXTRA[c];
  return { litCost, lenCost, distCost };
}
function fixedCosts(): { litCost: Uint16Array; lenCost: Uint16Array; distCost: Uint16Array } {
  return costTables(FIXED_LIT_LEN, FIXED_DIST_LEN);
}
// Emit one dynamic block's Huffman table; returns its bit length.
function emitDynamicTable(bw: BitWriter, litLen: Uint8Array, distLen: Uint8Array): void {
  let hlit = 29; // lit/len codes 257..286: HLIT = count - 257
  while (hlit > 0 && litLen[256 + hlit] === 0) hlit--;
  let hdist = 29; // dist codes 0..29: HDIST = count - 1
  while (hdist > 0 && distLen[hdist] === 0) hdist--;
  const total = 286 - 0; // lengths array: litLen[0..256+hlit] then distLen[0..hdist]
  const lens: number[] = [];
  for (let i = 0; i <= 256 + hlit; i++) lens.push(litLen[i]);
  for (let i = 0; i <= hdist; i++) lens.push(distLen[i]);
  // RLE-encode the lengths with 16/17/18.
  const rleSyms: number[] = [];
  const rleExtra: number[] = [];
  const rleExtraBits: number[] = [];
  let i = 0;
  while (i < lens.length) {
    const v = lens[i];
    let run = 1;
    while (i + run < lens.length && lens[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) {
        const take = Math.min(left, 138);
        rleSyms.push(18); rleExtra.push(take - 11); rleExtraBits.push(7);
        left -= take;
      }
      if (left >= 3) {
        rleSyms.push(17); rleExtra.push(left - 3); rleExtraBits.push(3);
        left = 0;
      }
      while (left > 0) { rleSyms.push(0); rleExtra.push(0); rleExtraBits.push(0); left--; }
    } else {
      rleSyms.push(v); rleExtra.push(0); rleExtraBits.push(0);
      let left = run - 1;
      while (left >= 3) {
        const take = Math.min(left, 6);
        rleSyms.push(16); rleExtra.push(take - 3); rleExtraBits.push(2);
        left -= take;
      }
      while (left > 0) { rleSyms.push(v); rleExtra.push(0); rleExtraBits.push(0); left--; }
    }
    i += run;
  }
  // Code-length code lengths (max 7 bits) from RLE symbol frequencies.
  const clFreq = new Uint32Array(19);
  for (const s of rleSyms) clFreq[s]++;
  const clLen = huffmanLengths(clFreq, 7);
  const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let hclen = 15; // codes 4..19: HCLEN = count - 4
  while (hclen > 0 && clLen[CL_ORDER[3 + hclen]] === 0) hclen--;
  bw.writeBits(hlit, 5);
  bw.writeBits(hdist, 5);
  bw.writeBits(hclen, 4);
  for (let k = 0; k < 4 + hclen; k++) bw.writeBits(clLen[CL_ORDER[k]], 3);
  const { rev: clRev } = canonicalCodes(clLen);
  for (let k = 0; k < rleSyms.length; k++) {
    bw.writeCode(clRev[rleSyms[k]], clLen[rleSyms[k]]);
    bw.writeBits(rleExtra[k], rleExtraBits[k]);
  }
  void total;
}
// Emit a block's ops with the given tables; returns nothing (writes into bw).
function emitOps(bw: BitWriter, parse: Parse, litRev: Uint32Array, litLen: Uint8Array, distRev: Uint32Array, distLen: Uint8Array): void {
  for (let i = 0; i < parse.count; i++) {
    if (parse.kind[i] === 0) {
      bw.writeCode(litRev[parse.val[i]], litLen[parse.val[i]]);
    } else {
      const [lc, le, lv] = lenCodeOf(parse.val[i]);
      bw.writeCode(litRev[lc], litLen[lc]);
      bw.writeBits(lv, le);
      const [dc, de, dv] = distCodeOf(parse.dist[i]);
      bw.writeCode(distRev[dc], distLen[dc]);
      bw.writeBits(dv, de);
    }
  }
  bw.writeCode(litRev[256], litLen[256]);
}
// Full custom deflate of data: one zlib stream's raw DEFLATE part, built
// from 128 KiB blocks, each emitted stored / fixed / dynamic by exact size.
const BLOCK_INPUT = 128 * 1024;
function deflateCustom(data: Uint8Array): Uint8Array {
  const matcher = new Matcher(data);
  const out = new BitWriter();
  let pos = 0;
  let first = true;
  let seedLen = 0;
  let seedDist = 0;
  while (pos < data.length || first) {
    first = false;
    const end = Math.min(data.length, pos + BLOCK_INPUT);
    const isLast = end === data.length;
    // Candidates computed once per block; three optimal-parsing iterations:
    // fixed costs, then two refined-cost passes.
    const cand = computeCandidates(data, pos, end, matcher, seedLen, seedDist);
    seedLen = cand.endLen;
    seedDist = cand.endDist;
    let costs = fixedCosts();
    let parse: Parse | null = null;
    let litLen: Uint8Array = FIXED_LIT_LEN;
    let distLen: Uint8Array = FIXED_DIST_LEN;
    for (let iter = 0; iter < 4; iter++) {
      parse = parseOptimal(data, pos, end, cand, costs.litCost, costs.lenCost, costs.distCost);
      const { litFreq, distFreq } = parseFreqs(parse);
      litLen = huffmanLengths(litFreq, 15);
      distLen = huffmanLengths(distFreq, 15);
      costs = costTables(litLen, distLen);
    }
    const p = parse as Parse;
    // Exact bit costs of the three block types.
    const { litFreq, distFreq } = parseFreqs(p);
    let dynBits = 3; // BFINAL + BTYPE, then table
    {
      const probe = new BitWriter();
      emitDynamicTable(probe, litLen, distLen);
      dynBits += probe.bitLength();
    }
    const { rev: dynLitRev } = canonicalCodes(litLen);
    const { rev: dynDistRev } = canonicalCodes(distLen);
    for (let i = 0; i < p.count; i++) {
      if (p.kind[i] === 0) dynBits += litLen[p.val[i]];
      else {
        const [lc, le] = lenCodeOf(p.val[i]);
        const [dc, de] = distCodeOf(p.dist[i]);
        dynBits += litLen[lc] + le + distLen[dc] + de;
      }
    }
    dynBits += litLen[256];
    const { rev: fixLitRev } = canonicalCodes(FIXED_LIT_LEN);
    const { rev: fixDistRev } = canonicalCodes(FIXED_DIST_LEN);
    let fixBits = 3;
    for (let i = 0; i < p.count; i++) {
      if (p.kind[i] === 0) fixBits += FIXED_LIT_LEN[p.val[i]];
      else {
        const [lc, le] = lenCodeOf(p.val[i]);
        const [dc, de] = distCodeOf(p.dist[i]);
        fixBits += FIXED_LIT_LEN[lc] + le + FIXED_DIST_LEN[dc] + de;
      }
    }
    fixBits += FIXED_LIT_LEN[256];
    const storedBits = 3 + ((8 - ((out.bitLength() + 3) % 8)) % 8) + 32 + (end - pos) * 8;
    void litFreq; void distFreq; void dynLitRev; void dynDistRev; void fixLitRev; void fixDistRev;
    if (storedBits <= dynBits && storedBits <= fixBits) {
      out.writeBits(isLast ? 1 : 0, 1);
      out.writeBits(0, 2); // stored
      out.align();
      const len = end - pos;
      out.bytes.push(len & 0xff, (len >> 8) & 0xff, (~len) & 0xff, ((~len) >> 8) & 0xff);
      for (let i = pos; i < end; i++) out.bytes.push(data[i]);
    } else if (fixBits <= dynBits) {
      out.writeBits(isLast ? 1 : 0, 1);
      out.writeBits(1, 2); // fixed
      emitOps(out, p, fixLitRev, FIXED_LIT_LEN, fixDistRev, FIXED_DIST_LEN);
    } else {
      out.writeBits(isLast ? 1 : 0, 1);
      out.writeBits(2, 2); // dynamic
      emitDynamicTable(out, litLen, distLen);
      emitOps(out, p, dynLitRev, litLen, dynDistRev, distLen);
    }
    pos = end;
    if (data.length === 0) break;
  }
  return out.finish();
}
function wrapZlib(raw: Uint8Array, data: Uint8Array): Uint8Array {
  const out = new Uint8Array(2 + raw.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(raw, 2);
  out.set(u32be(adler32(data)), 2 + raw.length);
  return out;
}

// ---------- Per-image encoding ----------
type Form = { colourType: number; bpp: number; samples: Uint8Array; plte: Uint8Array | null; trns: Uint8Array | null; filters: FilterChoice[] };
function formsOf(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', [0]], ['luminance', [0, 'minsum', 'brute']]] as [string, FilterChoice[]][]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct] as number;
  // Fixed filters 0, 2, 4 first: a uniform filter often beats per-row
  // selection on alpha/flat data (i007: ct6/0 ~60870 vs minsum/brute
  // ~77-78k); filters 1 and 3 never won on the practice set, so they are
  // dropped to save zlib passes. Then minsum and per-row brute.
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 2, 4, 'minsum', 'brute'] });
  return forms;
}
function chunkBytes(form: Form): number {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}
function encodeImage(rgba: Uint8Array, id: string): Uint8Array {
  // Pass 1: pick each form's best filter by Node zlib level 9 size (fast).
  // Pass 2: run the custom optimal parser only on the two best forms —
  // a form that trails by a wide margin on zlib-9 never wins after the
  // custom pass, and each custom run costs seconds on 922 KiB+ of data.
  type Scored = { form: Form; data: Uint8Array; stream: Uint8Array; total: number; note: string };
  const scored: Scored[] = [];
  for (const form of formsOf(rgba)) {
    const overhead = chunkBytes(form);
    let formBest: Scored | null = null;
    for (const choice of form.filters) {
      const data = filtered(form.samples, WIDTH, HEIGHT, form.bpp, choice);
      const z9 = deflateSync(data, { level: 9, memLevel: 9 });
      const total = z9.length + overhead + 25 + 12; // IHDR 25 + IEND 12
      if (DEBUG) console.log(id, 'ct' + form.colourType, String(choice), 'zlib9', z9.length, 'total', total);
      if (formBest === null || total < formBest.total) {
        formBest = { form, data, stream: z9, total, note: `ct${form.colourType}/${choice}/zlib9` };
      }
    }
    if (formBest !== null) scored.push(formBest);
  }
  scored.sort((a, b) => a.total - b.total);
  let best: { bytes: Uint8Array; total: number; note: string } | null = null;
  for (const cand of scored.slice(0, 2)) {
    const overhead = chunkBytes(cand.form);
    let cur = cand;
    const custom = wrapZlib(deflateCustom(cand.data), cand.data);
    const ctotal = custom.length + overhead + 25 + 12;
    if (DEBUG) console.log(id, 'ct' + cand.form.colourType, 'custom', custom.length, 'total', ctotal);
    if (ctotal < cur.total) {
      cur = { form: cand.form, data: cand.data, stream: custom, total: ctotal, note: `ct${cand.form.colourType}/custom` };
    }
    if (best === null || cur.total < best.total) {
      const chunks: [string, Uint8Array][] = [['IHDR', ihdrOf(WIDTH, HEIGHT, cur.form.colourType)]];
      if (cur.form.plte !== null) chunks.push(['PLTE', cur.form.plte]);
      if (cur.form.trns !== null) chunks.push(['tRNS', cur.form.trns]);
      chunks.push(['IDAT', cur.stream]);
      chunks.push(['IEND', new Uint8Array(0)]);
      best = { bytes: pngOf(chunks), total: cur.total, note: cur.note };
    }
  }
  if (DEBUG) console.log(id, 'best', best?.total, best?.note);
  return best?.bytes as Uint8Array;
}

// ---------- Main ----------
const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ONLY = process.env.PNGSQ_ONLY ?? '';
for (const id of readdirSync(INPUT).sort()) {
  if (ONLY !== '' && id !== ONLY) continue;
  const { width, height, rgba } = decodePng(readFileSync(join(INPUT, id, 'image.png')));
  if (width !== WIDTH || height !== HEIGHT) throw new Error(id + ' is ' + width + 'x' + height);
  const out = encodeImage(rgba, id);
  mkdirSync(join(OUTPUT, id), { recursive: true });
  const path = join(OUTPUT, id, 'image.png');
  writeFileSync(path, out);
  chmodSync(path, 0o644);
}
