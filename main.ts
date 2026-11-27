// png-squeeze-01: a from-scratch lossless PNG re-encoder for screenshots.
// Strategy, in one run over the 8 instances:
//   1. Decode the stored input PNG with a small own decoder (inflate + unfilter).
//   2. Reduce the colour type per instance: palette (<=256 colours, tRNS when
//      alpha varies), grey / grey+alpha when R=G=B, RGB when alpha is all 255,
//      RGBA otherwise. The smallest representation wins on its own bytes.
//   3. Pick the per-row PNG filter per row by two cheap cost models (sum of
//      absolute signed bytes, and zero-order entropy), plus fixed-None and
//      fixed-Paeth candidates; keep whichever filtered stream deflates smallest.
//   4. Deflate with a hand-written optimal-ish compressor: lazy LZ77 over a
//      hash chain plus dynamic Huffman with fixed-size blocks, and take the
//      smaller of it and Node's zlib level 9 on the same stream.
// Everything is deterministic: fixed work budgets, no wall clock, no random
// source. Node builtins only (fs, path, zlib). No network, no temp files.
import { readFileSync, writeFileSync, mkdirSync, readdirSync, chmodSync } from 'node:fs';
import { join } from 'node:path';
import { inflateSync, deflateSync, constants as zlibConstants } from 'node:zlib';

const W = 1280;
const H = 720;

// ---------------------------------------------------------------- CRC-32 / Adler
const CRC_TABLE = new Uint32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[n] = c >>> 0;
}
function crc32(buf, start, end) {
  let c = 0xffffffff;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function adler32(buf) {
  let a = 1, b = 0;
  const MOD = 65521;
  for (let i = 0; i < buf.length; i++) {
    a = (a + buf[i]) % MOD;
    b = (b + a) % MOD;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------- PNG decode
// Reads a stored (or any) 8-bit non-interlaced PNG into RGBA pixels.
// Only the chunks the contest accepts are expected; anything else throws.
function decodePng(buf) {
  if (buf[0] !== 0x89 || buf[1] !== 0x50 || buf[2] !== 0x4e || buf[3] !== 0x47) {
    throw new Error('bad png signature');
  }
  let pos = 8;
  let width = 0, height = 0, bitDepth = 0, colourType = 0;
  let palette = null; // Uint8Array RGB triples
  let trns = null;    // Uint8Array alpha per palette entry
  const idat = [];
  while (pos + 8 <= buf.length) {
    const len = buf.readUInt32BE(pos);
    const type = buf.toString('latin1', pos + 4, pos + 8);
    const data = buf.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = data.readUInt32BE(0); height = data.readUInt32BE(4);
      bitDepth = data[8]; colourType = data[9];
      if (bitDepth !== 8 || data[12] !== 0) throw new Error('unsupported png');
    } else if (type === 'PLTE') {
      palette = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
    pos += 12 + len;
  }
  if (width !== W || height !== H) throw new Error('unexpected size ' + width + 'x' + height);
  const raw = inflateSync(Buffer.concat(idat));
  const channels = colourType === 0 ? 1 : colourType === 2 ? 3 : colourType === 3 ? 1
    : colourType === 4 ? 2 : 4;
  const stride = W * channels;
  const out = new Uint8Array(W * H * 4);
  const prev = new Uint8Array(stride);
  let p = 0;
  for (let y = 0; y < H; y++) {
    const f = raw[p++];
    const row = raw.subarray(p, p + stride);
    p += stride;
    const bpp = channels;
    for (let x = 0; x < stride; x++) {
      const a = x >= bpp ? row[x - bpp] : 0;
      const b = prev[x];
      const c = x >= bpp ? prev[x - bpp] : 0;
      let v = row[x];
      if (f === 1) v = (v + a) & 0xff;
      else if (f === 2) v = (v + b) & 0xff;
      else if (f === 3) v = (v + ((a + b) >> 1)) & 0xff;
      else if (f === 4) {
        const pa = Math.abs(b - c), pb = Math.abs(a - c), pc = Math.abs(a + b - 2 * c);
        const pr = (pa <= pb && pa <= pc) ? a : (pb <= pc ? b : c);
        v = (v + pr) & 0xff;
      }
      row[x] = v;
    }
    // Expand the unfiltered row into RGBA.
    let o = y * W * 4;
    if (colourType === 6) {
      out.set(row, o);
    } else if (colourType === 2) {
      for (let x = 0; x < W; x++) {
        out[o] = row[x * 3]; out[o + 1] = row[x * 3 + 1]; out[o + 2] = row[x * 3 + 2]; out[o + 3] = 255;
        o += 4;
      }
    } else if (colourType === 0) {
      for (let x = 0; x < W; x++) {
        const g = row[x];
        out[o] = g; out[o + 1] = g; out[o + 2] = g; out[o + 3] = 255;
        o += 4;
      }
    } else if (colourType === 4) {
      for (let x = 0; x < W; x++) {
        const g = row[x * 2];
        out[o] = g; out[o + 1] = g; out[o + 2] = g; out[o + 3] = row[x * 2 + 1];
        o += 4;
      }
    } else if (colourType === 3) {
      for (let x = 0; x < W; x++) {
        const idx = row[x] * 3;
        out[o] = palette[idx]; out[o + 1] = palette[idx + 1]; out[o + 2] = palette[idx + 2];
        out[o + 3] = trns && idx / 3 < trns.length ? trns[idx / 3] : 255;
        o += 4;
      }
    }
    prev.set(row);
  }
  return out;
}

// ---------------------------------------------------------------- PNG filters
// Applies filter f to one raw scanline (bpp bytes per pixel), writing into dst.
function filterRow(f, row, prev, bpp, dst) {
  const n = row.length;
  if (f === 0) {
    dst.set(row);
    return;
  }
  for (let x = 0; x < n; x++) {
    const a = x >= bpp ? row[x - bpp] : 0;
    const b = prev ? prev[x] : 0;
    const c = prev && x >= bpp ? prev[x - bpp] : 0;
    let pred = 0;
    if (f === 1) pred = a;
    else if (f === 2) pred = b;
    else if (f === 3) pred = (a + b) >> 1;
    else {
      const pa = Math.abs(b - c), pb = Math.abs(a - c), pc = Math.abs(a + b - 2 * c);
      pred = (pa <= pb && pa <= pc) ? a : (pb <= pc ? b : c);
    }
    dst[x] = (row[x] - pred) & 0xff;
  }
}

// ---------------------------------------------------------------- Image analysis
// One pass over the RGBA pixels: unique colour count (with first-seen order),
// whether every pixel is grey, whether alpha is always 255, and per-colour
// frequency for palette ordering. Returns null palette when >256 colours.
function analyze(rgba) {
  const n = W * H;
  const seen = new Map();
  const order = [];
  let allGrey = true;
  let allOpaque = true;
  for (let i = 0; i < n; i++) {
    const o = i * 4;
    const r = rgba[o], g = rgba[o + 1], b = rgba[o + 2], a = rgba[o + 3];
    if (r !== g || g !== b) allGrey = false;
    if (a !== 255) allOpaque = false;
    const key = (r << 24) | (g << 16) | (b << 8) | a;
    const hit = seen.get(key);
    if (hit === undefined) {
      if (order.length >= 256) { /* keep counting grey/alpha, palette dead */ }
      else order.push(key);
      seen.set(key, 1);
    } else {
      seen.set(key, hit + 1);
    }
  }
  const unique = seen.size;
  return { unique, allGrey, allOpaque, order, counts: seen };
}

// Builds the packed scanlines (no filter byte) for the chosen representation.
// kind: 'pal' | 'grey' | 'greya' | 'rgb' | 'rgba'. Returns { data, bpp, plte, trns }.
function packScanlines(rgba, kind, order) {
  const stride = kind === 'pal' ? W : kind === 'grey' ? W : kind === 'greya' ? W * 2
    : kind === 'rgb' ? W * 3 : W * 4;
  const bpp = kind === 'pal' ? 1 : kind === 'grey' ? 1 : kind === 'greya' ? 2
    : kind === 'rgb' ? 3 : 4;
  const data = new Uint8Array(stride * H);
  const n = W * H;
  if (kind === 'rgba') {
    data.set(rgba);
  } else if (kind === 'rgb') {
    for (let i = 0, o = 0; i < n; i++, o += 3) {
      const s = i * 4;
      data[o] = rgba[s]; data[o + 1] = rgba[s + 1]; data[o + 2] = rgba[s + 2];
    }
  } else if (kind === 'grey') {
    for (let i = 0; i < n; i++) data[i] = rgba[i * 4];
  } else if (kind === 'greya') {
    for (let i = 0, o = 0; i < n; i++, o += 2) {
      data[o] = rgba[i * 4]; data[o + 1] = rgba[i * 4 + 3];
    }
  } else { // palette: sort entries by luminance first, so neighbouring pixels
    // with similar colours get similar indices and the row filters can work.
    // (First-seen order is near-random and makes Sub/Paeth useless.)
    const sorted = [...order].sort((a, b) => {
      const la = 0.299 * ((a >>> 24) & 0xff) + 0.587 * ((a >>> 16) & 0xff) + 0.114 * ((a >>> 8) & 0xff);
      const lb = 0.299 * ((b >>> 24) & 0xff) + 0.587 * ((b >>> 16) & 0xff) + 0.114 * ((b >>> 8) & 0xff);
      return la - lb || a - b;
    });
    const idx = new Map();
    for (let i = 0; i < sorted.length; i++) idx.set(sorted[i], i);
    for (let i = 0; i < n; i++) {
      const s = i * 4;
      const key = (rgba[s] << 24) | (rgba[s + 1] << 16) | (rgba[s + 2] << 8) | rgba[s + 3];
      data[i] = idx.get(key);
    }
    // Rebuild PLTE/tRNS in the sorted order.
    const plte = new Uint8Array(sorted.length * 3);
    let trns = new Uint8Array(sorted.length);
    let lastNonOpaque = -1;
    for (let i = 0; i < sorted.length; i++) {
      const k = sorted[i];
      plte[i * 3] = (k >>> 24) & 0xff;
      plte[i * 3 + 1] = (k >>> 16) & 0xff;
      plte[i * 3 + 2] = (k >>> 8) & 0xff;
      trns[i] = k & 0xff;
      if (trns[i] !== 255) lastNonOpaque = i;
    }
    const trnsOut = lastNonOpaque < 0 ? null : trns.subarray(0, lastNonOpaque + 1);
    return { data, bpp, stride, plte, trns: trnsOut };
  }
  let plte = null, trns = null;
  if (kind === 'pal') {
    plte = new Uint8Array(order.length * 3);
    trns = new Uint8Array(order.length);
    let lastNonOpaque = -1;
    for (let i = 0; i < order.length; i++) {
      const k = order[i];
      plte[i * 3] = (k >>> 24) & 0xff;
      plte[i * 3 + 1] = (k >>> 16) & 0xff;
      plte[i * 3 + 2] = (k >>> 8) & 0xff;
      trns[i] = k & 0xff;
      if (trns[i] !== 255) lastNonOpaque = i;
    }
    trns = lastNonOpaque < 0 ? null : trns.subarray(0, lastNonOpaque + 1);
  }
  return { data, bpp, stride, plte, trns };
}

// ---------------------------------------------------------------- Filter choice
// Cost of a filtered row under the sum-of-absolute-signed-bytes model.
function rowCostAbs(filt) {
  let s = 0;
  for (let i = 0; i < filt.length; i++) {
    const v = filt[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}
// Cost under a zero-order entropy model (bits, via a 256-bin histogram).
// LOG2 must cover row lengths and counts up to the widest stride (5120).
const LOG2 = new Float64Array(8192);
for (let i = 1; i < 8192; i++) LOG2[i] = Math.log2(i);
function rowCostEntropy(filt) {
  const hist = new Uint32Array(256);
  for (let i = 0; i < filt.length; i++) hist[filt[i]]++;
  const n = filt.length;
  let bits = 0;
  for (let v = 0; v < 256; v++) {
    const c = hist[v];
    if (c) bits += c * (LOG2[n] - LOG2[c]);
  }
  return bits;
}

// Produces a filtered stream (filter byte + row, per row) for one strategy:
// 'none' | 'paeth' | 'sub' | 'up' | 'avg' (fixed) | 'abs' (per-row min
// abs-sum) | 'ent' (per-row min entropy).
function applyStrategy(data, stride, bpp, strategy) {
  const out = new Uint8Array((stride + 1) * H);
  const tmp = new Uint8Array(stride);
  const prev = new Uint8Array(stride);
  let hasPrev = false;
  for (let y = 0; y < H; y++) {
    const row = data.subarray(y * stride, (y + 1) * stride);
    const o = y * (stride + 1);
    let f;
    if (strategy === 'none') f = 0;
    else if (strategy === 'paeth') f = 4;
    else if (strategy === 'sub') f = 1;
    else if (strategy === 'up') f = 2;
    else if (strategy === 'avg') f = 3;
    else {
      let bestF = 0, bestCost = Infinity;
      for (let cand = 0; cand < 5; cand++) {
        filterRow(cand, row, hasPrev ? prev : null, bpp, tmp);
        const cost = strategy === 'abs' ? rowCostAbs(tmp) : rowCostEntropy(tmp);
        if (cost < bestCost) { bestCost = cost; bestF = cand; }
      }
      f = bestF;
    }
    filterRow(f, row, hasPrev ? prev : null, bpp, tmp);
    out[o] = f;
    out.set(tmp, o + 1);
    prev.set(row);
    hasPrev = true;
  }
  return out;
}

// ---------------------------------------------------------------- Custom deflate
// A hand-written DEFLATE encoder: lazy LZ77 over a hash chain plus dynamic
// Huffman, split into fixed blocks. Written from the DEFLATE format (RFC 1951)
// as I know it; no kit code is used or copied.
const LEN_BASE = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const LEN_EXT  = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const DIST_BASE = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const DIST_EXT  = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
const CL_ORDER = [16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
const MAX_CHAIN = 256;
const GOOD_LEN = 64;

// Bit writer: LSB-first packing into a growing byte array.
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  writeBits(value, count) {
    this.acc |= (value & ((count === 32 ? 0xffffffff : (1 << count) - 1))) << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  align() {
    if (this.nbits > 0) {
      this.bytes.push(this.acc & 0xff);
      this.acc = 0; this.nbits = 0;
    }
  }
  toUint8() { return new Uint8Array(this.bytes); }
}

// Huffman code lengths from frequencies, capped at maxBits by zlib's
// overflow adjustment: only the deepest codes move, so the frequent symbols
// keep their short codes. (Halving all frequencies instead would flatten
// the whole tree and cost several percent on skewed distributions.)
function huffmanLengths(freq, maxBits) {
  const n = freq.length;
  const lens = treeLengths(freq);
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lens[i] > maxLen) maxLen = lens[i];
  if (maxLen <= maxBits) return lens;
  const blCount = new Array(maxLen + 1).fill(0);
  for (let i = 0; i < n; i++) if (lens[i]) blCount[lens[i]]++;
  let overflow = 0;
  for (let l = maxBits + 1; l <= maxLen; l++) overflow += blCount[l];
  while (overflow > 0) {
    let bits = maxBits - 1;
    while (blCount[bits] === 0) bits--;
    blCount[bits]--;
    blCount[bits + 1] += 2;
    blCount[maxBits]--;
    overflow -= 2;
  }
  // Reassign lengths by frequency: most frequent symbols get the shortest
  // available lengths.
  const order = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) order.push(i);
  order.sort((a, b) => (freq[b] - freq[a]) || (a - b));
  const out = new Uint8Array(n);
  let idx = 0;
  for (let l = 1; l <= maxBits; l++) {
    for (let k = 0; k < blCount[l]; k++) {
      if (idx >= order.length) break;
      out[order[idx++]] = l;
    }
  }
  if (idx !== order.length) {
    // Fallback (should not happen): plain length-limited rebuild.
    const work = new Uint32Array(freq);
    for (;;) {
      const l2 = treeLengths(work);
      let mx = 0;
      for (let i = 0; i < n; i++) if (l2[i] > mx) mx = l2[i];
      if (mx <= maxBits) return l2;
      for (let i = 0; i < n; i++) if (work[i] > 1) work[i] >>= 1;
    }
  }
  return out;
}
function treeLengths(freq) {
  const n = freq.length;
  const lens = new Uint8Array(n);
  // Min-heap of node indexes; nodes hold {f, left, right, sym}.
  const nodes = [];
  const heap = [];
  const less = (a, b) => nodes[a].f < nodes[b].f || (nodes[a].f === nodes[b].f && a < b);
  const push = (x) => {
    heap.push(x);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!less(heap[i], heap[p])) break;
      const t = heap[i]; heap[i] = heap[p]; heap[p] = t;
      i = p;
    }
  };
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heap.length && less(heap[l], heap[m])) m = l;
        if (r < heap.length && less(heap[r], heap[m])) m = r;
        if (m === i) break;
        const t = heap[i]; heap[i] = heap[m]; heap[m] = t;
        i = m;
      }
    }
    return top;
  };
  for (let s = 0; s < n; s++) {
    if (freq[s] > 0) { nodes.push({ f: freq[s], left: -1, right: -1, sym: s }); push(nodes.length - 1); }
  }
  if (heap.length === 0) return lens;
  if (heap.length === 1) { lens[nodes[heap[0]].sym] = 1; return lens; }
  while (heap.length > 1) {
    const a = pop(), b = pop();
    nodes.push({ f: nodes[a].f + nodes[b].f, left: a, right: b, sym: -1 });
    push(nodes.length - 1);
  }
  const root = heap[0];
  const walk = (idx, depth) => {
    const nd = nodes[idx];
    if (nd.sym >= 0) { lens[nd.sym] = depth; return; }
    walk(nd.left, depth + 1);
    walk(nd.right, depth + 1);
  };
  walk(root, 0);
  return lens;
}
// Canonical Huffman codes from code lengths. Returns {codes, lens} where
// codes[s] is the bit-reversed code value to write LSB-first.
function canonicalCodes(lens) {
  const n = lens.length;
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lens[i] > maxLen) maxLen = lens[i];
  const blCount = new Uint32Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lens[i]) blCount[lens[i]]++;
  const nextCode = new Uint32Array(maxLen + 1);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) {
    code = (code + blCount[b - 1]) << 1;
    nextCode[b] = code;
  }
  const codes = new Uint32Array(n);
  for (let s = 0; s < n; s++) {
    const len = lens[s];
    if (!len) continue;
    // Reverse the bits of nextCode[len] over len bits (deflate writes codes
    // with the first bit as the most significant of the code).
    let c = nextCode[len]++;
    let rev = 0;
    for (let i = 0; i < len; i++) { rev = (rev << 1) | (c & 1); c >>= 1; }
    codes[s] = rev;
  }
  return { codes, lens };
}
function writeSymbol(bw, codes, lens, sym) {
  bw.writeBits(codes[sym], lens[sym]);
}

// Length / distance symbol lookup for a match.
function lengthSymbol(len) {
  for (let s = 28; s >= 0; s--) if (len >= LEN_BASE[s]) return s;
  return 0;
}
function distSymbol(dist) {
  for (let s = 29; s >= 0; s--) if (dist >= DIST_BASE[s]) return s;
  return 0;
}

// Lazy LZ77 parse of one block. Returns arrays of tokens:
//   lit[i] >= 0 -> literal byte; lit[i] === -1 -> match (len[i], dist[i]).
function parseBlock(data, start, end) {
  const n = end - start;
  const lits = [];
  const lens = [];
  const dists = [];
  const HASH_BITS = 15;
  const HASH_SIZE = 1 << HASH_BITS;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const hashAt = (p) => {
    const v = ((data[start + p] << 16) ^ (data[start + p + 1] << 8) ^ data[start + p + 2]) >>> 0;
    // Math.imul keeps the 32-bit product exact; a plain * overflows the
    // 53-bit double mantissa and wrecks the hash distribution.
    return (Math.imul(v, 2654435761) >>> (32 - HASH_BITS)) & (HASH_SIZE - 1);
  };
  const findMatch = (p, chainLimit) => {
    // Longest match at block-relative position p; 0 length means none.
    if (p + 3 > n) return { len: 0, dist: 0 };
    const h = hashAt(p);
    let bestLen = 2, bestDist = 0;
    let cand = prev[p];
    const limit = p > 32768 ? p - 32768 : 0;
    let chain = chainLimit;
    const maxLen = Math.min(258, n - p);
    while (cand >= limit && chain-- > 0) {
      // Quick reject on the first 3 bytes, then extend.
      const cp = start + cand, pp = start + p;
      if (data[cp] === data[pp] && data[cp + 1] === data[pp + 1]
          && data[cp + 2] === data[pp + 2]) {
        let l = 3;
        while (l < maxLen && data[cp + l] === data[pp + l]) l++;
        if (l > bestLen) {
          bestLen = l; bestDist = p - cand;
          if (l >= GOOD_LEN) break;
          if (l >= maxLen) break;
        }
      }
      cand = prev[cand];
    }
    return bestLen >= 3 ? { len: bestLen, dist: bestDist } : { len: 0, dist: 0 };
  };
  let p = 0;
  // insertOnce: every position is chained exactly once, in increasing order.
  // (The lazy lookahead inserts p+1 early; a second insert of the same
  // position would point prev[] at itself and loop the matcher forever.)
  let insertedThrough = -1;
  const insertOnce = (q) => {
    if (q <= insertedThrough) return;
    insertedThrough = q;
    if (q + 2 < n) {
      const h = hashAt(q);
      prev[q] = head[h];
      head[h] = q;
    }
  };
  insertOnce(0);
  let prevLen = 0;
  while (p < n) {
    // After a good match the next search needs only a short chain (the
    // zlib trick): long matches cluster, so a deep search rarely pays.
    const chainLimit = prevLen >= 32 ? 64 : MAX_CHAIN;
    const m = findMatch(p, chainLimit);
    if (m.len >= 3 && p + 1 < n && m.len < 16) {
      // Lazy: is the match one byte later longer?
      insertOnce(p + 1);
      const m2 = findMatch(p + 1, chainLimit);
      if (m2.len > m.len) {
        lits.push(data[start + p]); lens.push(0); dists.push(0);
        prevLen = 0;
        p++;
        continue;
      }
    }
    if (m.len >= 3) {
      lits.push(-1); lens.push(m.len); dists.push(m.dist);
      prevLen = m.len;
      for (let k = 1; k < m.len; k++) insertOnce(p + k);
      p += m.len;
      if (p < n) insertOnce(p);
    } else {
      lits.push(data[start + p]); lens.push(0); dists.push(0);
      prevLen = 0;
      p++;
      if (p < n) insertOnce(p);
    }
  }
  return { lits, lens, dists };
}

// Encodes one block as a dynamic-Huffman deflate block into bw.
// Returns the byte size the block occupied (for the stored-block fallback).
function writeDynamicBlock(bw, data, start, end, isFinal) {
  const { lits, lens, dists } = parseBlock(data, start, end);
  const litFreq = new Uint32Array(286);
  const distFreq = new Uint32Array(30);
  for (let i = 0; i < lits.length; i++) {
    if (lits[i] >= 0) litFreq[lits[i]]++;
    else {
      litFreq[257 + lengthSymbol(lens[i])]++;
      distFreq[distSymbol(dists[i])]++;
    }
  }
  litFreq[256]++; // end of block
  const litLens = huffmanLengths(litFreq, 15);
  const distLens = huffmanLengths(distFreq, 15);
  // Trim trailing zero lengths (at least one litlen code must remain).
  let hlit = 286;
  while (hlit > 257 && litLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLens[hdist - 1] === 0) hdist--;
  // RLE the combined code-length sequence.
  const seq = [];
  const allLens = new Uint8Array(hlit + hdist);
  allLens.set(litLens.subarray(0, hlit), 0);
  allLens.set(distLens.subarray(0, hdist), hlit);
  let i = 0;
  while (i < allLens.length) {
    const v = allLens[i];
    let run = 1;
    while (i + run < allLens.length && allLens[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const c = Math.min(left, 138); seq.push([18, c - 11]); left -= c; }
      if (left >= 3) { seq.push([17, left - 3]); left = 0; }
      while (left-- > 0) seq.push([0, 0]);
    } else {
      seq.push([v, 0]);
      let left = run - 1;
      while (left >= 3) { const c = Math.min(left, 6); seq.push([16, c - 3]); left -= c; }
      while (left-- > 0) seq.push([v, 0]);
    }
    i += run;
  }
  const clFreq = new Uint32Array(19);
  for (const [s] of seq) clFreq[s]++;
  const clLens = huffmanLengths(clFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  const clCodes = canonicalCodes(clLens);
  const litCodes = canonicalCodes(litLens);
  const distCodes = canonicalCodes(distLens);
  const before = bw.bytes.length * 8 + bw.nbits;
  bw.writeBits(isFinal ? 1 : 0, 1);
  bw.writeBits(2, 2); // dynamic Huffman
  bw.writeBits(hlit - 257, 5);
  bw.writeBits(hdist - 1, 5);
  bw.writeBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.writeBits(clLens[CL_ORDER[k]], 3);
  for (const [sym, extra] of seq) {
    writeSymbol(bw, clCodes.codes, clCodes.lens, sym);
    if (sym === 16) bw.writeBits(extra, 2);
    else if (sym === 17) bw.writeBits(extra, 3);
    else if (sym === 18) bw.writeBits(extra, 7);
  }
  for (let t = 0; t < lits.length; t++) {
    if (lits[t] >= 0) {
      writeSymbol(bw, litCodes.codes, litCodes.lens, lits[t]);
    } else {
      const ls = lengthSymbol(lens[t]);
      writeSymbol(bw, litCodes.codes, litCodes.lens, 257 + ls);
      if (LEN_EXT[ls]) bw.writeBits(lens[t] - LEN_BASE[ls], LEN_EXT[ls]);
      const ds = distSymbol(dists[t]);
      writeSymbol(bw, distCodes.codes, distCodes.lens, ds);
      if (DIST_EXT[ds]) bw.writeBits(dists[t] - DIST_BASE[ds], DIST_EXT[ds]);
    }
  }
  writeSymbol(bw, litCodes.codes, litCodes.lens, 256);
  const after = bw.bytes.length * 8 + bw.nbits;
  return Math.ceil((after - before) / 8);
}

// Wraps raw filtered data in a zlib stream using the custom deflate above.
// Falls back to a stored block per chunk when the dynamic block is not smaller.
// blockSize is the deflate block size: larger blocks amortise the Huffman
// tables better on homogeneous data, smaller ones adapt to mixed content.
function customDeflate(data, blockSize) {
  const out = new BitWriter();
  let pos = 0;
  while (pos < data.length) {
    const end = Math.min(data.length, pos + blockSize);
    const isFinal = end === data.length;
    // Try dynamic first into a scratch writer.
    const scratch = new BitWriter();
    const dynBytes = writeDynamicBlock(scratch, data, pos, end, isFinal);
    const storedBytes = (end - pos) + 5;
    if (dynBytes < storedBytes) {
      out.bytes = out.bytes.concat(scratch.bytes);
      out.acc = scratch.acc; out.nbits = scratch.nbits;
    } else {
      out.align();
      out.writeBits(isFinal ? 1 : 0, 1);
      out.writeBits(0, 2); // stored
      out.align();
      const len = end - pos;
      out.bytes.push(len & 0xff, (len >> 8) & 0xff, (~len) & 0xff, ((~len) >> 8) & 0xff);
      for (let i = pos; i < end; i++) out.bytes.push(data[i]);
    }
    pos = end;
  }
  out.align();
  const body = out.toUint8();
  const zlib = new Uint8Array(body.length + 6);
  zlib[0] = 0x78; zlib[1] = 0x9c;
  zlib.set(body, 2);
  const ad = adler32(data);
  zlib[zlib.length - 4] = (ad >>> 24) & 0xff;
  zlib[zlib.length - 3] = (ad >>> 16) & 0xff;
  zlib[zlib.length - 2] = (ad >>> 8) & 0xff;
  zlib[zlib.length - 1] = ad & 0xff;
  return Buffer.from(zlib);
}

// ---------------------------------------------------------------- PNG writer
// Writes IHDR / PLTE? / tRNS? / IDAT / IEND only — the chunks the checker reads.
function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const view = new DataView(out.buffer);
  view.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  view.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}
function encodePng(packed, colourType, width, height, plte, trns, zlibData) {
  const ihdr = new Uint8Array(13);
  const iv = new DataView(ihdr.buffer);
  iv.setUint32(0, width); iv.setUint32(4, height);
  ihdr[8] = 8; ihdr[9] = colourType; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  const parts = [new Uint8Array([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]),
    chunk('IHDR', ihdr)];
  if (plte) parts.push(chunk('PLTE', plte));
  if (trns) parts.push(chunk('tRNS', trns));
  parts.push(chunk('IDAT', zlibData));
  parts.push(chunk('IEND', new Uint8Array(0)));
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return Buffer.from(out);
}

// ---------------------------------------------------------------- Per-instance encode
function encodeInstance(rgba) {
  const info = analyze(rgba);
  // Candidate representations (each with its colour type). Every applicable
  // one is tried and the smallest deflated stream wins — no guessing which
  // representation a theme wants: palette can beat grey on a grey image and
  // vice versa, and RGBA is the fallback when nothing else applies.
  const cands = [];
  if (info.unique <= 256) cands.push({ kind: 'pal', colourType: 3 });
  if (info.allGrey && info.allOpaque) cands.push({ kind: 'grey', colourType: 0 });
  else if (info.allGrey) cands.push({ kind: 'greya', colourType: 4 });
  if (info.allOpaque && !info.allGrey) cands.push({ kind: 'rgb', colourType: 2 });
  cands.push({ kind: 'rgba', colourType: 6 });
  // Try the filter strategies on every candidate, deflate each with zlib
  // level 9, keep the global best.
  const strategies = ['none', 'paeth', 'abs', 'ent'];
  let best = null;
  for (const cand of cands) {
    const packed = packScanlines(rgba, cand.kind, info.order);
    for (const s of strategies) {
      const stream = applyStrategy(packed.data, packed.stride, packed.bpp, s);
      const z = deflateSync(stream, { level: 9 });
      // Score by the full file size: the palette / tRNS overhead counts too.
      const overhead = (packed.plte ? packed.plte.length + 12 : 0)
        + (packed.trns ? packed.trns.length + 12 : 0);
      const total = z.length + overhead;
      if (!best || total < best.total) {
        best = { stream, zlib: z, strategy: s, packed, colourType: cand.colourType, kind: cand.kind, total };
      }
    }
  }
  // Refinement on the winning candidate only (keeps the runtime bounded):
  // the remaining fixed filters, and zlib's other strategies / memLevel on
  // the winning stream. Z_FILTERED is tuned for filtered data.
  for (const s of ['sub', 'up', 'avg']) {
    const stream = applyStrategy(best.packed.data, best.packed.stride, best.packed.bpp, s);
    const z = deflateSync(stream, { level: 9 });
    if (z.length < best.zlib.length) {
      best = { ...best, stream, zlib: z, strategy: s, total: z.length };
    }
  }
  for (const opts of [
    { level: 9, strategy: zlibConstants.Z_FILTERED },
    { level: 9, memLevel: 9 },
  ]) {
    const z = deflateSync(best.stream, opts);
    if (z.length < best.zlib.length) best.zlib = z;
  }
  // Re-deflate the winning stream with the hand-written compressor (1 MiB
  // blocks) and keep the smaller of it and zlib level 9. (Both are
  // deterministic functions of the pixels.)
  const custom = customDeflate(best.stream, 1048576);
  const zlibData = custom.length < best.zlib.length ? custom : best.zlib;
  return encodePng(best.packed, best.colourType, W, H, best.packed.plte, best.packed.trns, zlibData);
}

// ---------------------------------------------------------------- Main
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(IN_DIR).sort()) {
  const png = decodePng(readFileSync(join(IN_DIR, id, 'image.png')));
  const encoded = encodeInstance(png);
  const dir = join(OUT_DIR, id);
  mkdirSync(dir, { recursive: true });
  const outPath = join(dir, 'image.png');
  writeFileSync(outPath, encoded);
  chmodSync(outPath, 0o644);
}
