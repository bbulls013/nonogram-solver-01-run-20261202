// Nonogram solver: complete line solving (forward/backward DP over block
// placements), probing with branch intersection, depth-first search that
// branches over the placements of the tightest line, and a min-conflicts
// local search for puzzles where propagation leaves most cells unknown.
// Work is budgeted by operation counts, never by the clock, and the local
// search's PRNG is seeded from the puzzle text, so two runs on the same
// input write identical bytes.
//
// Input : <MAKEFUN_INPUT_DIR>/<id>/puzzle.txt   (default /input)
// Output: <MAKEFUN_OUTPUT_DIR>/<id>/solution.txt (default /output)
// Cells: -1 unknown, 0 empty, 1 filled.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// ---------------------------------------------------------------------------
// Line solver.
//
// For one line (cells[0..n), block lengths clue[0..k)) compute which cells
// can be filled and which can be empty over every placement that respects
// the known cells. reach[i][j]: the first j blocks fit in cells[0..i) with
// block j free to start at i. can[i][j]: blocks j..k-1 fit in cells[i..n).
// Returns null on contradiction, else an Int8Array of forced values
// (UNKNOWN where both values remain possible).
// ---------------------------------------------------------------------------
function solveLine(cells, n, clue) {
  const k = clue.length;
  const emptyOK = new Uint8Array(n);
  for (let i = 0; i < n; i++) emptyOK[i] = cells[i] !== FILLED ? 1 : 0;
  // Prefix count of known-empty cells, for O(1) "block fits" tests.
  const emptyPrefix = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) emptyPrefix[i + 1] = emptyPrefix[i] + (cells[i] === EMPTY ? 1 : 0);
  const fits = (s, len) => s + len <= n && emptyPrefix[s + len] - emptyPrefix[s] === 0;

  const W1 = k + 1;
  const reach = new Uint8Array((n + 1) * W1);
  const can = new Uint8Array((n + 1) * W1);
  reach[0] = 1;
  for (let i = 0; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      if (!reach[i * W1 + j]) continue;
      if (i < n && emptyOK[i]) reach[(i + 1) * W1 + j] = 1;
      if (j < k) {
        const len = clue[j];
        if (fits(i, len)) {
          if (i + len === n) reach[n * W1 + j + 1] = 1;
          else if (emptyOK[i + len]) reach[(i + len + 1) * W1 + j + 1] = 1;
        }
      }
    }
  }
  can[n * W1 + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      let ok = 0;
      if (emptyOK[i] && can[(i + 1) * W1 + j]) ok = 1;
      if (!ok && j < k) {
        const len = clue[j];
        if (fits(i, len)) {
          if (i + len === n) ok = j + 1 === k ? 1 : 0;
          else if (emptyOK[i + len] && can[(i + len + 1) * W1 + j + 1]) ok = 1;
        }
      }
      can[i * W1 + j] = ok;
    }
  }
  if (!can[0]) return null;

  // blockOK[s][j]: block j may start at s in some full placement.
  const canFill = new Uint8Array(n);
  const canEmpty = new Uint8Array(n);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const diff = new Int32Array(n + 1);
    for (let s = 0; s + len <= n; s++) {
      if (!reach[s * W1 + j] || !fits(s, len)) continue;
      const after = s + len === n ? j + 1 === k : emptyOK[s + len] && can[(s + len + 1) * W1 + j + 1];
      if (!after) continue;
      diff[s]++;
      diff[s + len]--;
      // The separator cell right after this block can be empty.
      if (s + len < n) canEmpty[s + len] = 1;
    }
    let acc = 0;
    for (let i = 0; i < n; i++) {
      acc += diff[i];
      if (acc > 0) canFill[i] = 1;
    }
  }
  for (let i = 0; i < n; i++) {
    if (!emptyOK[i]) continue;
    for (let j = 0; j <= k; j++) {
      if (reach[i * W1 + j] && can[(i + 1) * W1 + j]) {
        canEmpty[i] = 1;
        break;
      }
    }
  }
  const out = new Int8Array(n);
  for (let i = 0; i < n; i++) {
    if (canFill[i] && !canEmpty[i]) out[i] = FILLED;
    else if (canEmpty[i] && !canFill[i]) out[i] = EMPTY;
    else if (!canFill[i] && !canEmpty[i]) return null;
    else out[i] = UNKNOWN;
  }
  return out;
}

// Enumerate completions of a line consistent with its known cells, up to
// cap of them. Returns null when there are more than cap.
function enumPlacements(cells, n, clue, cap) {
  const k = clue.length;
  const suffixMin = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) suffixMin[j] = suffixMin[j + 1] + clue[j] + (j < k - 1 ? 1 : 0);
  const out = [];
  const cur = new Int8Array(n);
  let overflow = false;
  const rec = (i, j) => {
    if (overflow) return;
    if (j === k) {
      for (let p = i; p < n; p++) {
        if (cells[p] === FILLED) return;
        cur[p] = EMPTY;
      }
      out.push(cur.slice());
      if (out.length > cap) overflow = true;
      return;
    }
    if (i + suffixMin[j] > n) return;
    const len = clue[j];
    // Place block j at i.
    let fits = i + len <= n;
    for (let p = i; fits && p < i + len; p++) if (cells[p] === EMPTY) fits = false;
    if (fits && i + len < n && cells[i + len] === FILLED) fits = false;
    if (fits) {
      for (let p = i; p < i + len; p++) cur[p] = FILLED;
      if (i + len < n) cur[i + len] = EMPTY;
      rec(Math.min(n, i + len + 1), j + 1);
      if (overflow) return;
    }
    // Leave cell i empty.
    if (cells[i] !== FILLED) {
      cur[i] = EMPTY;
      rec(i + 1, j);
    }
  };
  rec(0, 0);
  return overflow ? null : out;
}

// Sample one completion of a line uniformly-ish among those consistent with
// its known cells, using suffix placement counts (capped). rand() returns
// [0,1). Returns null when no completion exists.
function samplePlacement(cells, n, clue, rand) {
  const k = clue.length;
  const emptyOK = new Uint8Array(n);
  for (let i = 0; i < n; i++) emptyOK[i] = cells[i] !== FILLED ? 1 : 0;
  const emptyPrefix = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) emptyPrefix[i + 1] = emptyPrefix[i] + (cells[i] === EMPTY ? 1 : 0);
  const fits = (s, len) => s + len <= n && emptyPrefix[s + len] - emptyPrefix[s] === 0;
  const W1 = k + 1;
  const CAP = 1e15;
  const count = new Float64Array((n + 1) * W1);
  count[n * W1 + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      let total = 0;
      if (emptyOK[i]) total += count[(i + 1) * W1 + j];
      if (j < k) {
        const len = clue[j];
        if (fits(i, len)) {
          if (i + len === n) total += j + 1 === k ? 1 : 0;
          else if (emptyOK[i + len]) total += count[(i + len + 1) * W1 + j + 1];
        }
      }
      count[i * W1 + j] = Math.min(CAP, total);
    }
  }
  if (count[0] === 0) return null;
  const out = new Int8Array(n).fill(EMPTY);
  let i = 0;
  let j = 0;
  while (i < n) {
    const emptyWeight = emptyOK[i] ? count[(i + 1) * W1 + j] : 0;
    let blockWeight = 0;
    let len = 0;
    if (j < k) {
      len = clue[j];
      if (fits(i, len)) {
        if (i + len === n) blockWeight = j + 1 === k ? 1 : 0;
        else if (emptyOK[i + len]) blockWeight = count[(i + len + 1) * W1 + j + 1];
      }
    }
    const total = emptyWeight + blockWeight;
    if (total === 0) return null;
    if (blockWeight > 0 && rand() * total < blockWeight) {
      for (let p = i; p < i + len; p++) out[p] = FILLED;
      i += len + 1;
      j++;
    } else {
      out[i] = EMPTY;
      i++;
    }
  }
  return out;
}

// Deterministic PRNG (mulberry32) seeded from the puzzle's own bytes, so two
// runs on the same input make the same choices.
function makeRand(seedText, salt) {
  let h = 2166136261 ^ salt;
  for (let i = 0; i < seedText.length; i++) {
    h ^= seedText.charCodeAt(i);
    h = Math.imul(h, 16777619);
  }
  let state = h >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = state;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// Minimum cell flips to make a complete 0/1 line's filled runs equal clue.
function lineDistance(cells, n, clue) {
  const k = clue.length;
  const filledPrefix = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) filledPrefix[i + 1] = filledPrefix[i] + cells[i];
  const INF = 1e9;
  const W1 = k + 1;
  const f = new Float64Array((n + 1) * W1).fill(INF);
  f[0] = 0;
  for (let i = 0; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      const cur = f[i * W1 + j];
      if (cur >= INF) continue;
      if (i < n) {
        const c = cur + cells[i]; // cell i empty: flip if filled
        if (c < f[(i + 1) * W1 + j]) f[(i + 1) * W1 + j] = c;
      }
      if (j < k) {
        const len = clue[j];
        if (i + len <= n) {
          let c = cur + (len - (filledPrefix[i + len] - filledPrefix[i]));
          if (i + len === n) {
            if (c < f[n * W1 + j + 1]) f[n * W1 + j + 1] = c;
          } else {
            c += cells[i + len]; // separator empty: flip if filled
            if (c < f[(i + len + 1) * W1 + j + 1]) f[(i + len + 1) * W1 + j + 1] = c;
          }
        }
      }
    }
  }
  return f[n * W1 + k];
}

// One minimum-flip completion of a complete 0/1 line (see lineDistance),
// reconstructed by walking the DP table backwards.
function lineTarget(cells, n, clue) {
  const k = clue.length;
  const filledPrefix = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) filledPrefix[i + 1] = filledPrefix[i] + cells[i];
  const INF = 1e9;
  const W1 = k + 1;
  const f = new Float64Array((n + 1) * W1).fill(INF);
  f[0] = 0;
  for (let i = 0; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      const cur = f[i * W1 + j];
      if (cur >= INF) continue;
      if (i < n) {
        const c = cur + cells[i];
        if (c < f[(i + 1) * W1 + j]) f[(i + 1) * W1 + j] = c;
      }
      if (j < k) {
        const len = clue[j];
        if (i + len <= n) {
          let c = cur + (len - (filledPrefix[i + len] - filledPrefix[i]));
          if (i + len === n) {
            if (c < f[n * W1 + j + 1]) f[n * W1 + j + 1] = c;
          } else {
            c += cells[i + len];
            if (c < f[(i + len + 1) * W1 + j + 1]) f[(i + len + 1) * W1 + j + 1] = c;
          }
        }
      }
    }
  }
  const target = new Int8Array(n);
  let i = n;
  let j = k;
  while (i > 0) {
    const v = f[i * W1 + j];
    let moved = false;
    if (j > 0) {
      const len = clue[j - 1];
      // Predecessor: block j-1 placed ending at n (no separator after it).
      if (i === n && n - len >= 0) {
        const s = n - len;
        const c = f[s * W1 + j - 1] + (len - (filledPrefix[n] - filledPrefix[s]));
        if (c === v) {
          for (let p = s; p < n; p++) target[p] = 1;
          i = s;
          j--;
          moved = true;
        }
      }
      // Predecessor: block j-1 placed with its separator cell at i-1.
      if (!moved) {
        const s = i - len - 1;
        if (s >= 0) {
          const c = f[s * W1 + j - 1] + (len - (filledPrefix[s + len] - filledPrefix[s])) + cells[s + len];
          if (c === v) {
            for (let p = s; p < s + len; p++) target[p] = 1;
            target[s + len] = 0;
            i = s;
            j--;
            moved = true;
          }
        }
      }
    }
    if (!moved) {
      // Predecessor: cell i-1 empty.
      target[i - 1] = 0;
      i--;
    }
  }
  return target;
}

// True when a fully known line's filled runs equal the clue.
function lineMatches(cells, n, clue) {
  let j = 0;
  let run = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] === FILLED) {
      run++;
    } else if (run > 0) {
      if (clue[j++] !== run) return false;
      run = 0;
    }
  }
  if (run > 0 && clue[j++] !== run) return false;
  return j === clue.length;
}

// ---------------------------------------------------------------------------
// Puzzle solver.
// ---------------------------------------------------------------------------
class Solver {
  constructor(width, height, rowClues, colClues, seedText) {
    this.w = width;
    this.h = height;
    this.rowClues = rowClues;
    this.colClues = colClues;
    this.seedText = seedText;
    this.lineSolves = 0;
    this.budget = Infinity;
    this.lineBuf = new Int8Array(Math.max(width, height));
  }

  // Propagate line solving to a fixed point. dirtyRows/dirtyCols seed the
  // worklist (null = all lines). Returns 'solved' | 'stuck' | 'contradiction'
  // | 'budget'. Mutates grid.
  propagate(grid, dirtyRows, dirtyCols) {
    const { w, h } = this;
    const rowStack = dirtyRows ? [...dirtyRows] : Array.from({ length: h }, (_, i) => i);
    const colStack = dirtyCols ? [...dirtyCols] : Array.from({ length: w }, (_, i) => i);
    const inRow = new Uint8Array(h);
    const inCol = new Uint8Array(w);
    for (const y of rowStack) inRow[y] = 1;
    for (const x of colStack) inCol[x] = 1;
    const pushRow = (y) => { if (!inRow[y]) { inRow[y] = 1; rowStack.push(y); } };
    const pushCol = (x) => { if (!inCol[x]) { inCol[x] = 1; colStack.push(x); } };
    while (rowStack.length > 0 || colStack.length > 0) {
      if (rowStack.length > 0) {
        const y = rowStack.pop();
        inRow[y] = 0;
        if (this.lineSolves >= this.budget) return 'budget';
        this.lineSolves++;
        const base = y * w;
        let hasUnknown = false;
        for (let x = 0; x < w; x++) if (grid[base + x] === UNKNOWN) { hasUnknown = true; break; }
        if (!hasUnknown) {
          if (!lineMatches(grid.subarray(base, base + w), w, this.rowClues[y])) return 'contradiction';
          continue;
        }
        const solved = solveLine(grid.subarray(base, base + w), w, this.rowClues[y]);
        if (solved === null) return 'contradiction';
        for (let x = 0; x < w; x++) {
          const v = solved[x];
          if (v !== UNKNOWN && grid[base + x] === UNKNOWN) {
            grid[base + x] = v;
            pushCol(x);
          } else if (v !== UNKNOWN && grid[base + x] !== v) {
            return 'contradiction';
          }
        }
      } else {
        const x = colStack.pop();
        inCol[x] = 0;
        if (this.lineSolves >= this.budget) return 'budget';
        this.lineSolves++;
        const buf = this.lineBuf;
        let hasUnknown = false;
        for (let y = 0; y < h; y++) {
          buf[y] = grid[y * w + x];
          if (buf[y] === UNKNOWN) hasUnknown = true;
        }
        if (!hasUnknown) {
          if (!lineMatches(buf.subarray(0, h), h, this.colClues[x])) return 'contradiction';
          continue;
        }
        const solved = solveLine(buf.subarray(0, h), h, this.colClues[x]);
        if (solved === null) return 'contradiction';
        for (let y = 0; y < h; y++) {
          const v = solved[y];
          const idx = y * w + x;
          if (v !== UNKNOWN && grid[idx] === UNKNOWN) {
            grid[idx] = v;
            pushRow(y);
          } else if (v !== UNKNOWN && grid[idx] !== v) {
            return 'contradiction';
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }

  // Unknown cells ordered by fewest unknowns in their row plus column.
  orderedUnknowns(grid) {
    const { w, h } = this;
    const rowUnknown = new Int32Array(h);
    const colUnknown = new Int32Array(w);
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        if (grid[y * w + x] === UNKNOWN) {
          rowUnknown[y]++;
          colUnknown[x]++;
        }
      }
    }
    const cells = [];
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const idx = y * w + x;
        if (grid[idx] === UNKNOWN) cells.push([rowUnknown[y] + colUnknown[x], idx]);
      }
    }
    cells.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    return cells.map((c) => c[1]);
  }

  // Try unknown cells (most constrained first) both ways on copies; apply
  // values forced by a contradiction on one side, and cells that agree in
  // both branches. Stops when lineSolves reaches probeLimit.
  // Returns 'solved' | 'stuck' | 'contradiction' | 'budget'. Mutates grid.
  probe(grid, probeLimit) {
    const { w } = this;
    let sinceChange = 0;
    for (;;) {
      let changed = false;
      for (const idx of this.orderedUnknowns(grid)) {
        if (grid[idx] !== UNKNOWN) continue;
        if (this.lineSolves >= probeLimit) return 'budget';
        if (sinceChange > 800) return 'stuck';
        sinceChange++;
        const y = (idx / w) | 0;
        const x = idx % w;
        const gFill = grid.slice();
        gFill[idx] = FILLED;
        const rFill = this.propagate(gFill, [y], [x]);
        if (rFill === 'budget') return 'budget';
        if (rFill === 'contradiction') {
          grid[idx] = EMPTY;
          const r = this.propagate(grid, [y], [x]);
          if (r === 'contradiction' || r === 'budget') return r;
          if (r === 'solved') return 'solved';
          changed = true; sinceChange = 0;
          continue;
        }
        if (rFill === 'solved') {
          grid.set(gFill);
          return 'solved';
        }
        const gEmpty = grid.slice();
        gEmpty[idx] = EMPTY;
        const rEmpty = this.propagate(gEmpty, [y], [x]);
        if (rEmpty === 'budget') return 'budget';
        if (rEmpty === 'contradiction') {
          grid[idx] = FILLED;
          const r = this.propagate(grid, [y], [x]);
          if (r === 'contradiction' || r === 'budget') return r;
          if (r === 'solved') return 'solved';
          changed = true; sinceChange = 0;
          continue;
        }
        if (rEmpty === 'solved') {
          grid.set(gEmpty);
          return 'solved';
        }
        // Intersection: cells decided the same way in both branches hold.
        let applied = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && gFill[i] !== UNKNOWN && gFill[i] === gEmpty[i]) {
            grid[i] = gFill[i];
            applied = true;
          }
        }
        if (applied) {
          const r = this.propagate(grid, null, null);
          if (r === 'contradiction' || r === 'budget') return r;
          if (r === 'solved') return 'solved';
          changed = true; sinceChange = 0;
        }
      }
      if (!changed) return 'stuck';
    }
  }

  // Branching cell: unknown cell whose row+column hold the fewest unknowns.
  pickCell(grid) {
    const { w, h } = this;
    const rowUnknown = new Int32Array(h);
    const colUnknown = new Int32Array(w);
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        if (grid[y * w + x] === UNKNOWN) {
          rowUnknown[y]++;
          colUnknown[x]++;
        }
      }
    }
    let best = -1;
    let bestScore = Infinity;
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const idx = y * w + x;
        if (grid[idx] !== UNKNOWN) continue;
        const score = rowUnknown[y] + colUnknown[x];
        if (score < bestScore) {
          bestScore = score;
          best = idx;
        }
      }
    }
    return best;
  }

  // The line (row or column) holding the fewest unknown cells.
  tightestLine(grid) {
    const { w, h } = this;
    let best = null;
    for (let y = 0; y < h; y++) {
      let u = 0;
      for (let x = 0; x < w; x++) if (grid[y * w + x] === UNKNOWN) u++;
      if (u > 0 && (!best || u < best.unknowns)) best = { isRow: true, index: y, unknowns: u };
    }
    for (let x = 0; x < w; x++) {
      let u = 0;
      for (let y = 0; y < h; y++) if (grid[y * w + x] === UNKNOWN) u++;
      if (u > 0 && (!best || u < best.unknowns)) best = { isRow: false, index: x, unknowns: u };
    }
    return best;
  }

  lineCells(grid, isRow, index) {
    const { w, h } = this;
    if (isRow) return grid.subarray(index * w, index * w + w);
    const buf = new Int8Array(h);
    for (let y = 0; y < h; y++) buf[y] = grid[y * w + index];
    return buf;
  }

  // Depth-first search. grid must already be propagated and probed.
  // Branches over the placements of the tightest line when it has few
  // unknowns, else over one cell. Returns a solved grid or null.
  search(grid, depth) {
    if (this.lineSolves >= this.budget) return null;
    const line = this.tightestLine(grid);
    if (!line) return grid;
    const { w, h } = this;
    if (line.unknowns <= 9) {
      const n = line.isRow ? w : h;
      const clue = line.isRow ? this.rowClues[line.index] : this.colClues[line.index];
      const placements = enumPlacements(this.lineCells(grid, line.isRow, line.index), n, clue, 48);
      if (placements && placements.length >= 2) {
        for (const placement of placements) {
          if (this.lineSolves >= this.budget) return null;
          const next = grid.slice();
          const dirtyRows = [];
          const dirtyCols = [];
          for (let p = 0; p < n; p++) {
            const idx = line.isRow ? line.index * w + p : p * w + line.index;
            if (next[idx] === UNKNOWN && placement[p] !== UNKNOWN) {
              next[idx] = placement[p];
              if (line.isRow) dirtyCols.push(p);
              else dirtyRows.push(p);
            }
          }
          if (line.isRow) dirtyRows.push(line.index);
          else dirtyCols.push(line.index);
          const r = this.propagate(next, dirtyRows, dirtyCols);
          if (r === 'solved') return next;
          if (r !== 'stuck') continue;
          const found = this.search(next, depth + 1);
          if (found) return found;
        }
        return null;
      }
    }
    const cell = this.pickCell(grid);
    if (cell < 0) return grid;
    const y = (cell / w) | 0;
    const x = cell % w;
    // Try the likelier value first: the filled share of the cell's row clue.
    const rowSum = this.rowClues[y].reduce((a, b) => a + b, 0);
    const values = rowSum * 2 >= w ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const value of values) {
      if (this.lineSolves >= this.budget) return null;
      const next = grid.slice();
      next[cell] = value;
      const r = this.propagate(next, [y], [x]);
      if (r === 'solved') return next;
      if (r !== 'stuck') continue;
      const found = this.search(next, depth + 1);
      if (found) return found;
    }
    return null;
  }

  unknownCount(grid) {
    let u = 0;
    for (const v of grid) if (v === UNKNOWN) u++;
    return u;
  }

  // Min-conflicts local search over complete grids: the cost is the sum
  // over all rows and columns of the flip distance to their clues. A move
  // picks a violated line (weighted by its distance), computes a nearest
  // valid pattern for it, and flips one mismatched cell (never a cell the
  // root grid knows). Deterministic: seeded PRNG, budget counted in moves.
  // Returns a solved grid or null.
  anneal(rootGrid, maxMoves) {
    const { w, h } = this;
    const rowBuf = new Uint8Array(w);
    const colBuf = new Uint8Array(h);
    const rowDist = (grid, y) => {
      for (let x = 0; x < w; x++) rowBuf[x] = grid[y * w + x];
      return lineDistance(rowBuf, w, this.rowClues[y]);
    };
    const colDist = (grid, x) => {
      for (let y = 0; y < h; y++) colBuf[y] = grid[y * w + x];
      return lineDistance(colBuf, h, this.colClues[x]);
    };
    let moves = 0;
    for (let restart = 0; moves < maxMoves; restart++) {
      const rand = makeRand(this.seedText, 0x9e3779b9 + restart * 2654435761);
      // Initial grid: sample a placement for every row (rows start valid).
      const grid = new Uint8Array(w * h);
      let ok = true;
      for (let y = 0; y < h; y++) {
        const placement = samplePlacement(rootGrid.subarray(y * w, y * w + w), w, this.rowClues[y], rand);
        if (!placement) { ok = false; break; }
        for (let x = 0; x < w; x++) grid[y * w + x] = placement[x] === FILLED ? 1 : 0;
      }
      if (!ok) return null;
      const rCosts = new Float64Array(h);
      const cCosts = new Float64Array(w);
      let total = 0;
      for (let y = 0; y < h; y++) { rCosts[y] = rowDist(grid, y); total += rCosts[y]; }
      for (let x = 0; x < w; x++) { cCosts[x] = colDist(grid, x); total += cCosts[x]; }
      if (total === 0) return this.toGrid(grid);
      let best = total;
      let sinceBest = 0;
      const restartMoves = Math.min(maxMoves - moves, 40000);
      for (let m = 0; m < restartMoves && total > 0; m++, moves++) {
        const temp = 0.9 * (1 - m / restartMoves) + 0.04;
        // Pick a violated line weighted by its distance.
        let pick = rand() * total;
        let lineIsRow = true;
        let lineIndex = 0;
        let found = false;
        for (let y = 0; y < h && !found; y++) {
          pick -= rCosts[y];
          if (pick < 0) { lineIsRow = true; lineIndex = y; found = true; }
        }
        for (let x = 0; x < w && !found; x++) {
          pick -= cCosts[x];
          if (pick < 0) { lineIsRow = false; lineIndex = x; found = true; }
        }
        if (!found) continue;
        // Mismatched, flippable cells on that line vs a nearest valid pattern.
        const mismatches = [];
        if (lineIsRow) {
          for (let x = 0; x < w; x++) rowBuf[x] = grid[lineIndex * w + x];
          const target = lineTarget(rowBuf, w, this.rowClues[lineIndex]);
          for (let x = 0; x < w; x++) {
            const idx = lineIndex * w + x;
            if (grid[idx] !== target[x] && rootGrid[idx] === UNKNOWN) mismatches.push(idx);
          }
        } else {
          for (let y = 0; y < h; y++) colBuf[y] = grid[y * w + lineIndex];
          const target = lineTarget(colBuf, h, this.colClues[lineIndex]);
          for (let y = 0; y < h; y++) {
            const idx = y * w + lineIndex;
            if (grid[idx] !== target[y] && rootGrid[idx] === UNKNOWN) mismatches.push(idx);
          }
        }
        if (mismatches.length === 0) continue;
        const idx = mismatches[Math.floor(rand() * mismatches.length)];
        const y = (idx / w) | 0;
        const x = idx % w;
        grid[idx] = 1 - grid[idx];
        const nr = rowDist(grid, y);
        const nc = colDist(grid, x);
        const delta = nr - rCosts[y] + nc - cCosts[x];
        if (delta <= 0 || rand() < 0.02 || rand() < Math.exp(-delta / temp)) {
          rCosts[y] = nr;
          cCosts[x] = nc;
          total += delta;
          if (total < best) { best = total; sinceBest = 0; } else sinceBest++;
        } else {
          grid[idx] = 1 - grid[idx];
          sinceBest++;
        }
        if (sinceBest > 10000) break;
      }
      if (total === 0) return this.toGrid(grid);
    }
    return null;
  }

  toGrid(grid01) {
    const out = new Int8Array(grid01.length);
    for (let i = 0; i < grid01.length; i++) out[i] = grid01[i] === 1 ? FILLED : EMPTY;
    return out;
  }

  solve(budget) {
    this.budget = budget;
    const grid = new Int8Array(this.w * this.h).fill(UNKNOWN);
    const r = this.propagate(grid, null, null);
    if (r === 'solved') return grid;
    if (r !== 'stuck') return grid;
    // Root probing gets most of the work budget (it stops early when it
    // stops producing forced cells); the rest is reserved for search.
    const probeLimit = this.lineSolves + Math.floor((budget - this.lineSolves) * 0.7);
    const p = this.probe(grid, probeLimit);
    if (p === 'solved') return grid;
    if (p === 'contradiction') return grid;
    // When most cells are still unknown, systematic search drowns; try the
    // min-conflicts local search before falling back to it.
    if (this.unknownCount(grid) > grid.length * 0.4) {
      const annealed = this.anneal(grid, ANNEAL_MOVES);
      if (annealed) return annealed;
      if (this.unknownCount(grid) > grid.length * 0.6) return grid;
    }
    const found = this.search(grid, 0);
    return found ?? grid;
  }
}

// ---------------------------------------------------------------------------
// Driver: answer every instance in the input directory.
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridToText(grid, width, height) {
  const lines = [];
  for (let y = 0; y < height; y++) {
    let line = '';
    for (let x = 0; x < width; x++) line += grid[y * width + x] === FILLED ? '#' : '.';
    lines.push(line);
  }
  return lines.join('\n') + '\n';
}

// Work budget per instance, in line solves, scaled by puzzle perimeter and
// capped. Calibrated on the practice set so the whole set finishes far
// inside the 60 s wall even on a slower sandbox.
const BUDGET_PER_SIDE = 1300;
const BUDGET_MIN = 40000;
const BUDGET_MAX = 100000;
// Annealing moves for puzzles where propagation leaves most cells unknown.
const ANNEAL_MOVES = 50000;

const ids = readdirSync(IN_DIR).sort();
for (const id of ids) {
  let text;
  let puzzle;
  try {
    text = readFileSync(join(IN_DIR, id, 'puzzle.txt'), 'utf8');
    puzzle = parsePuzzle(text);
  } catch {
    continue;
  }
  const solver = new Solver(puzzle.width, puzzle.height, puzzle.rows, puzzle.cols, text);
  const budget = Math.min(BUDGET_MAX, Math.max(BUDGET_MIN, BUDGET_PER_SIDE * (puzzle.width + puzzle.height)));
  const grid = solver.solve(budget);
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), gridToText(grid, puzzle.width, puzzle.height));
}
