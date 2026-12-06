// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261206.
// Written from scratch for this run: a two-phase solver in one file, no
// dependencies, Node 22 type-stripping only (plain JS + erasable annotations).
//
// Idea in one paragraph: a scrambled cube is first driven into the subgroup
// G1 (every corner and edge oriented, the four middle-slice edges back in
// the slice) and then solved inside G1, where only U/D quarter turns and
// half turns of the other faces are allowed. Both phases are IDA* over
// coordinates (twist / flip / slice for phase 1; corner and edge
// permutations plus slice permutation for phase 2), pruned by joint BFS
// distance tables built at startup. The search is driven by node budgets
// only, never the wall clock, so two runs answer byte for byte alike.
//
// What this version does differently from the earlier practice solver:
//   - phase 1 is pruned by three joint tables (flip x slice-combination,
//     twist x slice-combination, and twist x flip), not two;
//   - the search first secures a solution at a comfortable length with
//     small per-attempt caps, then spends the remaining budget shortening
//     it, sharing the budget fairly across the (total, phase-1 depth)
//     pairs that are still untried;
//   - phase-1 depth may run up to total - 6 (phase 2 gets at least six
//     moves), so splits with a short phase 2 are not missed.
//
// Input:  $MAKEFUN_INPUT_DIR/<id>/cube.txt  (Kociemba facelet strings)
// Output: $MAKEFUN_OUTPUT_DIR/<id>/solution.txt (space-separated moves)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const DEBUG = process.env.MAKEFUN_DEBUG === '1';
const dbg = (...a: unknown[]): void => { if (DEBUG) console.error('[solver]', ...a); };

// ---------------------------------------------------------------------------
// Cube state
// ---------------------------------------------------------------------------
// Faces U R F D L B. A state is four arrays: corner pieces (cp) and their
// twists (co), edge pieces (ep) and their flips (eo). Slot i holds the piece
// cp[i]; a twist of 0 means the piece sits in its home orientation.
const FACE_LETTERS = 'URFDLB';

// The six clockwise quarter turns, as cubie tables: for slot `to`, the piece
// now there came from slot cp[to] (edge ep[to]), and its orientation gains
// co[to] (eo[to]). Standard cubie data, written out as literals.
const QUARTER = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

type CubeState = { cp: number[]; co: number[]; ep: number[]; eo: number[] };

function solvedState(): CubeState {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

function cloneState(c: CubeState): CubeState {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

// Apply move m (face * 3 + power: 0 quarter, 1 half, 2 counter-quarter) in
// place. Scratch arrays are module-level so the hot search allocates nothing.
const _scp = new Array(8);
const _sco = new Array(8);
const _sep = new Array(12);
const _seo = new Array(12);
function turnState(c: CubeState, m: number): void {
  const q = QUARTER[(m / 3) | 0];
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) {
    for (let to = 0; to < 8; to++) { _scp[to] = c.cp[q.cp[to]]; _sco[to] = (c.co[q.cp[to]] + q.co[to]) % 3; }
    for (let i = 0; i < 8; i++) { c.cp[i] = _scp[i]; c.co[i] = _sco[i]; }
    for (let to = 0; to < 12; to++) { _sep[to] = c.ep[q.ep[to]]; _seo[to] = (c.eo[q.ep[to]] + q.eo[to]) % 2; }
    for (let i = 0; i < 12; i++) { c.ep[i] = _sep[i]; c.eo[i] = _seo[i]; }
  }
}

function isSolvedState(c: CubeState): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

export const moveName = (m: number): string => FACE_LETTERS[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------------------
// Facelets
// ---------------------------------------------------------------------------
// Kociemba's facelet string: faces U, R, F, D, L, B, nine facelets each, read
// row by row as the face is seen from outside (F at the bottom of U's
// picture, at the top of D's). Each letter names the face whose centre
// colour the facelet has; the solved cube is 9 U's, 9 R's, and so on.
// Corner and edge facelet triples, by piece slot.
const CORNER_SPOTS = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_SPOTS = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_NAMES = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_NAMES = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function faceletsOf(c: CubeState): string {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACE_LETTERS[i];
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++)
      out[CORNER_SPOTS[i][(n + c.co[i]) % 3]] = CORNER_NAMES[c.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++)
      out[EDGE_SPOTS[i][(n + c.eo[i]) % 2]] = EDGE_NAMES[c.ep[i]][n];
  return out.join('');
}

function stateFromFacelets(s: string): CubeState | null {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACE_LETTERS[i]) return null;
  const c = solvedState();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_SPOTS[i][ori]] !== 'U' && s[CORNER_SPOTS[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_SPOTS[i][(ori + 1) % 3]];
    const col2 = s[CORNER_SPOTS[i][(ori + 2) % 3]];
    const j = CORNER_NAMES.findIndex((cc) => cc[0] === s[CORNER_SPOTS[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_SPOTS[i][0]];
    const b = s[EDGE_SPOTS[i][1]];
    let j = EDGE_NAMES.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_NAMES.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (faceletsOf(c) !== s) return null;
  return c;
}

// ---------------------------------------------------------------------------
// Coordinates
// ---------------------------------------------------------------------------
// twist: the first seven corner twists as a base-3 number (0..2186); the
// eighth follows from the twist sum. flip: the first eleven edge flips as a
// base-2 number (0..2047). slice: where the four middle-slice edges
// (FR FL BL BR, pieces 8..11) sit and in what order, as perm * 495 + comb,
// comb the binomial rank of their four slots, perm the Lehmer code of their
// order. corner / edge: Lehmer codes of the eight corner / U-D edge pieces.
const POW3 = [1, 3, 9, 27, 81, 243, 729];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

const BINOM: number[][] = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push([]);
  for (let k = 0; k <= 12; k++)
    BINOM[n][k] = k === 0 || k === n ? 1 : k > n ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k];
}

function twistIndex(co: number[]): number {
  let v = 0;
  for (let i = 0; i < 7; i++) v += co[i] * POW3[i];
  return v;
}
function untwist(v: number, co: number[]): void {
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = v % 3; sum += co[i]; v = (v / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
}
function flipIndex(eo: number[]): number {
  let v = 0;
  for (let i = 0; i < 11; i++) v += eo[i] * (1 << i);
  return v;
}
function unflip(v: number, eo: number[]): void {
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = v % 2; sum += eo[i]; v = (v / 2) | 0; }
  eo[11] = sum % 2;
}
function permIndex(p: number[], n: number): number {
  let v = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++;
    v += smaller * FACT[n - 1 - i];
  }
  return v;
}
function unperm(v: number, n: number, p: number[]): void {
  const vals: number[] = [];
  for (let i = 0; i < n; i++) vals.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (v / f) | 0;
    v %= f;
    p[i] = vals.splice(idx, 1)[0];
  }
}
function combIndex(slots: number[]): number {
  let v = 0;
  for (let k = 0; k < 4; k++) v += BINOM[slots[k]][k + 1];
  return v;
}
function uncomb(c: number, slots: number[]): void {
  let k = 4;
  let at = 0;
  for (let n = 11; n >= 0 && k > 0; n--) {
    if (BINOM[n][k] <= c) { c -= BINOM[n][k]; slots[at++] = n; k--; }
  }
  slots.reverse();
}
function sliceIndex(ep: number[]): number {
  const slots: number[] = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) slots.push(i);
  const order = slots.map((s) => ep[s] - 8);
  return permIndex(order, 4) * 495 + combIndex(slots);
}
function unslice(v: number, ep: number[]): void {
  const comb = v % 495;
  const perm = (v / 495) | 0;
  const slots = new Array(4);
  uncomb(comb, slots);
  const order = new Array(4);
  unperm(perm, 4, order);
  for (let i = 0; i < 12; i++) ep[i] = -1;
  for (let i = 0; i < 4; i++) ep[slots[i]] = order[i] + 8;
}

// ---------------------------------------------------------------------------
// Move tables (built once at startup by applying the quarter turns to
// decoded coordinate states) and joint BFS pruning tables.
// ---------------------------------------------------------------------------
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2
const P2FACE = [0, 0, 0, 3, 3, 3, 1, 2, 4, 5];
const OPPOSITE = [3, 4, 5, 0, 1, 2];

type Tables = {
  twistMove: Uint16Array; flipMove: Uint16Array; sliceMove: Uint16Array;
  combMove: Uint16Array; cornerMove: Uint16Array; edgeMove: Uint16Array;
  slicePermMove: Uint16Array;
  flipSlice: Int8Array; twistSlice: Int8Array; twistFlip: Int8Array;
  cornerSlice: Int8Array; edgeSlice: Int8Array;
};

function buildTables(): Tables {
  const t0 = Date.now();
  const twistMove = new Uint16Array(2187 * 18);
  const flipMove = new Uint16Array(2048 * 18);
  const sliceMove = new Uint16Array(11880 * 18);
  const combMove = new Uint16Array(495 * 18);
  const cornerMove = new Uint16Array(40320 * 10);
  const edgeMove = new Uint16Array(40320 * 10);
  const slicePermMove = new Uint16Array(24 * 10);

  const co = new Array(8);
  const eo = new Array(12);
  const ep = new Array(12);
  const cp = new Array(8);

  // Turn one coordinate array by a quarter-turn face, `times` times.
  const turnCo = (arr: number[], face: number, times: number): void => {
    const q = QUARTER[face];
    for (let k = 0; k < times; k++) {
      const next = new Array(8);
      for (let to = 0; to < 8; to++) next[to] = (arr[q.cp[to]] + q.co[to]) % 3;
      for (let i = 0; i < 8; i++) arr[i] = next[i];
    }
  };
  const turnEo = (arr: number[], face: number, times: number): void => {
    const q = QUARTER[face];
    for (let k = 0; k < times; k++) {
      const next = new Array(12);
      for (let to = 0; to < 12; to++) next[to] = (arr[q.ep[to]] + q.eo[to]) % 2;
      for (let i = 0; i < 12; i++) arr[i] = next[i];
    }
  };
  const turnEp = (arr: number[], face: number, times: number): void => {
    const q = QUARTER[face];
    for (let k = 0; k < times; k++) {
      const next = new Array(12);
      for (let to = 0; to < 12; to++) next[to] = arr[q.ep[to]];
      for (let i = 0; i < 12; i++) arr[i] = next[i];
    }
  };
  const turnCp = (arr: number[], face: number, times: number): void => {
    const q = QUARTER[face];
    for (let k = 0; k < times; k++) {
      const next = new Array(8);
      for (let to = 0; to < 8; to++) next[to] = arr[q.cp[to]];
      for (let i = 0; i < 8; i++) arr[i] = next[i];
    }
  };

  for (let v = 0; v < 2187; v++) {
    untwist(v, co);
    for (let m = 0; m < 18; m++) {
      const work = co.slice();
      turnCo(work, (m / 3) | 0, (m % 3) + 1);
      twistMove[v * 18 + m] = twistIndex(work);
    }
  }
  for (let v = 0; v < 2048; v++) {
    unflip(v, eo);
    for (let m = 0; m < 18; m++) {
      const work = eo.slice();
      turnEo(work, (m / 3) | 0, (m % 3) + 1);
      flipMove[v * 18 + m] = flipIndex(work);
    }
  }
  for (let v = 0; v < 11880; v++) {
    unslice(v, ep);
    const used = new Set<number>();
    for (let i = 0; i < 12; i++) if (ep[i] >= 0) used.add(ep[i]);
    let nextFree = 0;
    for (let i = 0; i < 12; i++) {
      if (ep[i] < 0) { while (used.has(nextFree)) nextFree++; ep[i] = nextFree; used.add(nextFree); nextFree++; }
    }
    for (let m = 0; m < 18; m++) {
      const work = ep.slice();
      turnEp(work, (m / 3) | 0, (m % 3) + 1);
      sliceMove[v * 18 + m] = sliceIndex(work);
    }
  }
  // Slice-combination table: only which slots hold a slice edge matters.
  const slots = new Array(4);
  const occ = new Array(12);
  const cur = new Array(12);
  const nxt = new Array(12);
  for (let c = 0; c < 495; c++) {
    uncomb(c, slots);
    for (let i = 0; i < 12; i++) occ[i] = false;
    for (const s of slots) occ[s] = true;
    for (let m = 0; m < 18; m++) {
      const q = QUARTER[(m / 3) | 0];
      const times = (m % 3) + 1;
      for (let i = 0; i < 12; i++) cur[i] = occ[i];
      for (let k = 0; k < times; k++) {
        for (let to = 0; to < 12; to++) nxt[to] = cur[q.ep[to]];
        for (let i = 0; i < 12; i++) cur[i] = nxt[i];
      }
      const ns: number[] = [];
      for (let i = 0; i < 12; i++) if (cur[i]) ns.push(i);
      combMove[c * 18 + m] = combIndex(ns);
    }
  }
  // Phase-2 tables over the ten G1 moves.
  const ep12 = new Array(12);
  for (let v = 0; v < 40320; v++) {
    unperm(v, 8, cp);
    for (let j = 0; j < 10; j++) {
      const work = cp.slice();
      turnCp(work, (P2MOVES[j] / 3) | 0, (P2MOVES[j] % 3) + 1);
      cornerMove[v * 10 + j] = permIndex(work, 8);
    }
  }
  for (let v = 0; v < 40320; v++) {
    unperm(v, 8, ep);
    for (let i = 0; i < 8; i++) ep12[i] = ep[i];
    for (let i = 8; i < 12; i++) ep12[i] = i;
    for (let j = 0; j < 10; j++) {
      const work = ep12.slice();
      turnEp(work, (P2MOVES[j] / 3) | 0, (P2MOVES[j] % 3) + 1);
      edgeMove[v * 10 + j] = permIndex(work.slice(0, 8), 8);
    }
  }
  for (let v = 0; v < 24; v++) {
    unperm(v, 4, ep);
    for (let i = 0; i < 8; i++) ep12[i] = i;
    for (let i = 0; i < 4; i++) ep12[i + 8] = ep[i] + 8;
    for (let j = 0; j < 10; j++) {
      const work = ep12.slice();
      turnEp(work, (P2MOVES[j] / 3) | 0, (P2MOVES[j] % 3) + 1);
      slicePermMove[v * 10 + j] = permIndex(work.slice(8).map((x) => x - 8), 4);
    }
  }
  dbg('move tables built in', Date.now() - t0, 'ms');

  // Joint BFS: distance from the solved pair over two coordinates at once.
  // The joint distance dominates each single coordinate's distance.
  const jointBfs = (sizeA: number, sizeB: number, tableA: Uint16Array, tableB: Uint16Array,
    moves: number, originA: number, originB: number): Int8Array => {
    const size = sizeA * sizeB;
    const dist = new Int8Array(size).fill(-1);
    const queue = new Int32Array(size);
    const origin = originA * sizeB + originB;
    dist[origin] = 0;
    let head = 0;
    let tail = 0;
    queue[tail++] = origin;
    while (head < tail) {
      const v = queue[head++];
      const a = (v / sizeB) | 0;
      const b = v - a * sizeB;
      const d = dist[v] + 1;
      const baseA = a * moves;
      const baseB = b * moves;
      for (let m = 0; m < moves; m++) {
        const w = tableA[baseA + m] * sizeB + tableB[baseB + m];
        if (dist[w] < 0) { dist[w] = d; queue[tail++] = w; }
      }
    }
    return dist;
  };

  const t1 = Date.now();
  const flipSlice = jointBfs(2048, 495, flipMove, combMove, 18, 0, 494);
  const twistSlice = jointBfs(2187, 495, twistMove, combMove, 18, 0, 494);
  const twistFlip = jointBfs(2187, 2048, twistMove, flipMove, 18, 0, 0);
  const cornerSlice = jointBfs(40320, 24, cornerMove, slicePermMove, 10, 0, 0);
  const edgeSlice = jointBfs(40320, 24, edgeMove, slicePermMove, 10, 0, 0);
  dbg('pruning tables built in', Date.now() - t1, 'ms');
  return {
    twistMove, flipMove, sliceMove, combMove, cornerMove, edgeMove, slicePermMove,
    flipSlice, twistSlice, twistFlip, cornerSlice, edgeSlice,
  };
}

let TABLES: Tables | null = null;
function tables(): Tables {
  if (TABLES === null) TABLES = buildTables();
  return TABLES;
}

// Lower bounds: the most any of the joint tables can promise.
function phase1Bound(t: number, f: number, s: number): number {
  const tb = tables();
  const comb = s % 495;
  return Math.max(
    tb.flipSlice[f * 495 + comb],
    tb.twistSlice[t * 495 + comb],
    tb.twistFlip[t * 2048 + f],
  );
}
function phase2Bound(cp: number, ep: number, sp: number): number {
  const tb = tables();
  return Math.max(tb.cornerSlice[cp * 24 + sp], tb.edgeSlice[ep * 24 + sp]);
}

// ---------------------------------------------------------------------------
// Search: one attempt = phase 1 to a fixed depth, then phase 2.
// ---------------------------------------------------------------------------
class Searcher {
  nodes = 0;
  cap: number;
  path: number[] = [];
  start: CubeState;
  constructor(start: CubeState, cap: number) { this.start = start; this.cap = cap; }

  inPhase2(cp: number, ep: number, sp: number, depth: number, maxDepth: number, prevFace: number): boolean {
    if (++this.nodes > this.cap) return false;
    const tb = tables();
    const bound = phase2Bound(cp, ep, sp);
    if (depth + bound > maxDepth) return false;
    if (bound === 0) return true;
    for (let j = 0; j < 10; j++) {
      const face = P2FACE[j];
      if (face === prevFace) continue;
      if (OPPOSITE[face] === prevFace && face < prevFace) continue;
      const cp2 = tb.cornerMove[cp * 10 + j];
      const ep2 = tb.edgeMove[ep * 10 + j];
      const sp2 = tb.slicePermMove[sp * 10 + j];
      this.path.push(P2MOVES[j]);
      if (this.inPhase2(cp2, ep2, sp2, depth + 1, maxDepth, face)) return true;
      this.path.pop();
      if (this.nodes > this.cap) return false;
    }
    return false;
  }

  inPhase1(t: number, f: number, s: number, depth: number, maxDepth: number, total: number, prevFace: number): boolean {
    if (++this.nodes > this.cap) return false;
    const tb = tables();
    const bound = phase1Bound(t, f, s);
    if (depth + bound > maxDepth) return false;
    if (depth === maxDepth) {
      if (bound !== 0) return false;
      const c = cloneState(this.start);
      for (const m of this.path) turnState(c, m);
      const cp = permIndex(c.cp, 8);
      const ep = permIndex(c.ep.slice(0, 8), 8);
      const sp = permIndex(c.ep.slice(8).map((x) => x - 8), 4);
      return this.inPhase2(cp, ep, sp, 0, total - depth, -1);
    }
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (OPPOSITE[face] === prevFace && face < prevFace) continue;
      const t2 = tb.twistMove[t * 18 + m];
      const f2 = tb.flipMove[f * 18 + m];
      const s2 = tb.sliceMove[s * 18 + m];
      this.path.push(m);
      if (this.inPhase1(t2, f2, s2, depth + 1, maxDepth, total, face)) return true;
      this.path.pop();
      if (this.nodes > this.cap) return false;
    }
    return false;
  }

  // Search for a solution of exactly `total` moves with phase 1 `d1` deep.
  run(t0: number, f0: number, s0: number, d1: number, total: number): boolean {
    return this.inPhase1(t0, f0, s0, 0, d1, total, -1);
  }
}

// Phase-1 depths for a total. `mode` picks the order: 'near8' tries depths
// nearest 8 first (a typical split for a first, comfortable solution);
// 'deep' tries the deepest first, because a short total needs a good G1
// state, and the set of G1 states reachable grows steeply with depth, so
// the short solutions live at deep splits (12/8, 11/9, ...). Depth runs to
// 12 outright, not total - 6: a short solution can hide in a deep split
// with a tiny phase 2 (12/5 for a 17-move solution), and the deep trees
// cost the same to search whatever the total is, so capping depth by the
// total only throws those solutions away.
function depthOrder(total: number, lower: number, mode: 'near8' | 'deep'): number[] {
  const out: number[] = [];
  for (let d = lower; d <= Math.min(12, total); d++) out.push(d);
  if (mode === 'deep') out.sort((a, b) => b - a);
  else out.sort((a, b) => Math.abs(a - 8) - Math.abs(b - 8) || b - a);
  return out;
}

// Node budgets: the only currency the search spends, so runs are repeatable.
const PER_CUBE_NODES = 30_000_000;
const SECURE_CAP = 400_000;
const SHORTEN_MIN_CAP = 3_000_000;

function solveCube(start: CubeState): number[] | null {
  tables();
  const t0 = twistIndex(start.co);
  const f0 = flipIndex(start.eo);
  const s0 = sliceIndex(start.ep);
  const lower = phase1Bound(t0, f0, s0);
  if (isSolvedState(start)) return [];
  let spent = 0;
  let best: number[] | null = null;

  const attempt = (total: number, d1: number, cap: number): { moves: number[] | null; exhausted: boolean } => {
    const s = new Searcher(start, Math.min(cap, PER_CUBE_NODES - spent));
    const ok = s.run(t0, f0, s0, d1, total);
    spent += s.nodes;
    dbg('  attempt total', total, 'd1', d1, 'cap', s.cap, 'nodes', s.nodes, 'exhausted', s.nodes < s.cap, 'found', ok);
    return { moves: ok ? s.path.slice() : null, exhausted: s.nodes < s.cap };
  };

  // Stage A: secure any solution. Cheap caps at comfortable totals first,
  // roomier caps higher up; a 24-move solution is easy to find.
  for (let total = 20; total <= 26 && best === null; total++) {
    const cap = total <= 24 ? SECURE_CAP : 4_000_000;
    for (const d1 of depthOrder(total, lower, 'near8')) {
      if (spent >= PER_CUBE_NODES) break;
      const r = attempt(total, d1, cap);
      if (r.moves !== null) { best = r.moves; break; }
    }
  }
  if (best === null) return null;

  // Stage B: shorten, one total at a time, deepest split first. Each
  // attempt may spend up to half of what is left (never less than the
  // floor): the deep attempts are the expensive ones, a failed deep tree
  // costs ~7M nodes to search to exhaustion, a successful one 1-4M, so
  // starving them is what loses the short solutions. When every depth
  // for a total is searched to exhaustion without a hit, no solution of
  // that length or shorter exists, so stop.
  for (let total = best.length - 1; total >= 15 && spent < PER_CUBE_NODES; total--) {
    const depths = depthOrder(total, lower, 'deep');
    let allExhausted = true;
    let improved = false;
    for (let di = 0; di < depths.length; di++) {
      if (spent >= PER_CUBE_NODES) break;
      const remain = PER_CUBE_NODES - spent;
      const cap = Math.min(remain, Math.max(SHORTEN_MIN_CAP, Math.floor(remain / 2)));
      const r = attempt(total, depths[di], cap);
      if (!r.exhausted) allExhausted = false;
      if (r.moves !== null) { best = r.moves; improved = true; break; }
    }
    if (allExhausted && !improved) break;
  }
  dbg('solved in', best.length, 'moves, nodes spent', spent);
  return best;
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

if (process.env.MAKEFUN_SELFTEST === '1') {
  // Table sanity: four quarter turns of any face are the identity, and a
  // move followed by its inverse is too. Exits non-zero on any failure.
  const c = solvedState();
  for (let face = 0; face < 6; face++) {
    const w = solvedState();
    for (let k = 0; k < 4; k++) turnState(w, face * 3);
    if (!isSolvedState(w)) { console.error('selftest fail: face', face, 'x4'); process.exit(1); }
    const v = solvedState();
    turnState(v, face * 3);
    turnState(v, face * 3 + 2);
    if (!isSolvedState(v)) { console.error('selftest fail: face', face, 'inverse'); process.exit(1); }
  }
  void c;
  const rt = stateFromFacelets('UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB');
  if (rt === null || !isSolvedState(rt) || faceletsOf(rt) !== 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB') {
    console.error('selftest fail: facelet round-trip');
    process.exit(1);
  }
  console.error('selftest ok');
  process.exit(0);
}

const wall0 = Date.now();
for (const id of readdirSync(INPUT_DIR).sort()) {
  const cube = stateFromFacelets(readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const t1 = Date.now();
  const moves = solveCube(cube);
  dbg(id, 'moves', moves === null ? 'none' : moves.length, 'ms', Date.now() - t1);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
dbg('total ms', Date.now() - wall0);
