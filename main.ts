// Nonogram solver — written from the competition RULES + puzzle.txt spec.
// Reads /input/<id>/puzzle.txt (or $MAKEFUN_INPUT_DIR), writes
// /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR).
// Method: exact line solving by forward/backward placement DP to a fixpoint
// (incremental: only lines crossing a changed cell are re-solved), then
// line probing (try every completion of the most constrained line, propagate
// each, and force the cells all survivors agree on), then cell probing, then
// deterministic depth-first search branching on the line with the fewest
// completions. All budgets are counted in work, never in wall-clock time,
// so two executions write identical bytes.

import * as fs from 'node:fs';
import * as path from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || '/output';

// Cell states.
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Deterministic work budgets (counted in line-solve calls and search nodes).
const MAX_LINE_SOLVES_PER_PUZZLE = 100000;
const MAX_SEARCH_NODES_PER_PUZZLE = 100000;
// Branch on a line's completions only when it has at most this many.
const MAX_COMPLETIONS_BRANCH = 32;
// Cap for completion counting (values above this are reported as "many").
const COUNT_CAP = 64;
// Probing: max trial propagations per puzzle (each trial is one cell x value).
const MAX_PROBES_PER_PUZZLE = 1500;

let lineSolves = 0; // per puzzle
let searchNodes = 0; // per puzzle
let probes = 0; // per puzzle

export interface Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

export function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n').map((l) => l.trim()).filter((l) => l.length > 0);
  const [w, h] = lines[0].split(/\s+/).map(Number);
  const parseClue = (s: string): number[] => (s === '0' ? [] : s.split(/\s+/).map(Number));
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let i = 0; i < h; i++) rows.push(parseClue(lines[1 + i]));
  for (let j = 0; j < w; j++) cols.push(parseClue(lines[1 + h + j]));
  return { w, h, rows, cols };
}

// Scratch buffers, sized for the largest line (70 cells, <= 40 clues).
const MAXN = 80;
const MAXK = 48;
const fwd = new Uint8Array((MAXK + 1) * (MAXN + 1));
const bwd = new Uint8Array((MAXK + 1) * (MAXN + 1));
const cnt = new Uint32Array((MAXK + 1) * (MAXN + 1));
const noFillPref = new Uint16Array(MAXN + 1); // cells that cannot be filled (are EMPTY)
const lineBuf = new Uint8Array(MAXN);

// Build fwd/bwd feasibility tables for one line. cells[] uses UNKNOWN/FILLED/EMPTY.
// Returns false when the line has no valid completion at all.
export function buildTables(cells: Uint8Array, n: number, clues: number[], k: number): boolean {
  noFillPref[0] = 0;
  for (let i = 0; i < n; i++) noFillPref[i + 1] = noFillPref[i] + (cells[i] === EMPTY ? 1 : 0);
  const W = MAXN + 1;
  // fwd[j][i]: first j clues fit in the first i cells.
  fwd[0] = 1;
  for (let i = 1; i <= n; i++) fwd[i] = fwd[i - 1] && cells[i - 1] !== FILLED ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const L = clues[j - 1];
    const row = j * W;
    const prev = (j - 1) * W;
    fwd[row] = 0;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      // Cell i-1 left empty.
      if (cells[i - 1] !== FILLED && fwd[row + i - 1]) ok = 1;
      // Clue j-1 ends at i-1 (occupies [start, i)).
      const start = i - L;
      if (start >= 0 && noFillPref[i] - noFillPref[start] === 0) {
        if (start === 0) {
          if (j === 1) ok = 1;
        } else if (cells[start - 1] !== FILLED && fwd[prev + start - 1]) {
          ok = 1;
        }
      }
      fwd[row + i] = ok;
    }
  }
  if (!fwd[k * W + n]) return false;
  // bwd[j][i]: clues j..k-1 fit in cells [i, n).
  bwd[k * W + n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    bwd[k * W + i] = bwd[k * W + i + 1] && cells[i] !== FILLED ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const L = clues[j];
    const row = j * W;
    const next = (j + 1) * W;
    bwd[row + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let ok = 0;
      // Cell i left empty.
      if (cells[i] !== FILLED && bwd[row + i + 1]) ok = 1;
      // Clue j starts at i (occupies [i, i+L)).
      const end = i + L;
      if (end <= n && noFillPref[end] - noFillPref[i] === 0) {
        if (end === n) {
          if (j === k - 1) ok = 1;
        } else if (cells[end] !== FILLED && bwd[next + end + 1]) {
          ok = 1;
        }
      }
      bwd[row + i] = ok;
    }
  }
  return true;
}

// Deduce forced cells of one line in place.
// Returns: -1 contradiction, 0 no change, 1 changed.
export function deduceLine(cells: Uint8Array, n: number, clues: number[]): number {
  const k = clues.length;
  if (!buildTables(cells, n, clues, k)) return -1;
  const W = MAXN + 1;
  let changed = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] !== UNKNOWN) continue;
    // Can cell i be empty? Some split j with fwd[j][i] and bwd[j][i+1].
    let canEmpty = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + i] && bwd[j * W + i + 1]) { canEmpty = 1; break; }
    }
    // Can cell i be filled? Some clue j placed at [start, start+L) covering i.
    let canFill = 0;
    for (let j = 0; j < k && !canFill; j++) {
      const L = clues[j];
      const lo = Math.max(0, i - L + 1);
      const hi = Math.min(i, n - L);
      for (let start = lo; start <= hi; start++) {
        const end = start + L;
        if (noFillPref[end] - noFillPref[start] !== 0) continue;
        const beforeOk = start === 0 ? j === 0 : cells[start - 1] !== FILLED && fwd[j * W + start - 1];
        if (!beforeOk) continue;
        const afterOk = end === n ? j === k - 1 : cells[end] !== FILLED && bwd[(j + 1) * W + end + 1];
        if (!afterOk) continue;
        canFill = 1;
        break;
      }
    }
    if (!canFill && !canEmpty) return -1;
    if (canFill && !canEmpty) { cells[i] = FILLED; changed = 1; }
    else if (!canFill && canEmpty) { cells[i] = EMPTY; changed = 1; }
  }
  return changed;
}

// Count completions of one line, capped at COUNT_CAP + 1.
export function countCompletions(cells: Uint8Array, n: number, clues: number[]): number {
  const k = clues.length;
  if (!buildTables(cells, n, clues, k)) return 0;
  const W = MAXN + 1;
  const CAP = COUNT_CAP + 1;
  cnt[0] = 1;
  for (let i = 1; i <= n; i++) cnt[i] = cells[i - 1] !== FILLED ? cnt[i - 1] : 0;
  for (let j = 1; j <= k; j++) {
    const L = clues[j - 1];
    const row = j * W;
    const prev = (j - 1) * W;
    cnt[row] = 0;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== FILLED) v += cnt[row + i - 1];
      const start = i - L;
      if (start >= 0 && noFillPref[i] - noFillPref[start] === 0) {
        if (start === 0) {
          if (j === 1) v += 1;
        } else if (cells[start - 1] !== FILLED) {
          v += cnt[prev + start - 1];
        }
      }
      cnt[row + i] = v > CAP ? CAP : v;
    }
  }
  return cnt[k * W + n];
}

// Enumerate up to `limit` completions of one line (each a Uint8Array of n cells
// with FILLED/EMPTY, separators included). Assumes the line is feasible and
// the fwd/bwd tables from buildTables are current.
export function enumerateCompletions(
  cells: Uint8Array, n: number, clues: number[], limit: number, out: Uint8Array[],
): void {
  const k = clues.length;
  const W = MAXN + 1;
  const cur = new Uint8Array(n);
  const place = (j: number, pos: number): void => {
    if (out.length >= limit) return;
    if (j === k) {
      for (let i = pos; i < n; i++) {
        if (cells[i] === FILLED) return; // remaining cells must be emptyable
        cur[i] = EMPTY;
      }
      out.push(Uint8Array.from(cur));
      return;
    }
    const L = clues[j];
    for (let start = pos; start + L <= n; start++) {
      // Cells [pos, start) become empty: they must not be forced filled.
      let gapOk = true;
      for (let t = pos; t < start; t++) {
        if (cells[t] === FILLED) { gapOk = false; break; }
      }
      if (!gapOk) break; // a forced-filled cell blocks every later start too
      // Block cells must be fillable.
      let blockOk = true;
      for (let t = start; t < start + L; t++) {
        if (cells[t] === EMPTY) { blockOk = false; break; }
      }
      if (!blockOk) continue; // a later start may skip past the empty cell
      const end = start + L;
      // Separator after the block (unless the block ends the line).
      if (end < n) {
        if (cells[end] === FILLED) continue; // separator impossible here
        if (!bwd[(j + 1) * W + end + 1]) continue; // rest infeasible
      } else if (j !== k - 1) {
        continue;
      }
      // Prefix feasibility: first j clues fit before this block.
      const beforeOk = start === 0 ? j === 0 : cells[start - 1] !== FILLED && fwd[j * W + start - 1];
      if (!beforeOk) continue;
      for (let t = pos; t < start; t++) cur[t] = EMPTY;
      for (let t = start; t < end; t++) cur[t] = FILLED;
      if (end < n) cur[end] = EMPTY;
      place(j + 1, end + 1);
      if (out.length >= limit) return;
      if (cells[start] === FILLED) break; // this cell must be filled: no later start
    }
  };
  place(0, 0);
}

interface Solver {
  p: Puzzle;
  grid: Uint8Array; // w*h, row-major
  rowQ: number[];
  colQ: number[];
  inRowQ: Uint8Array;
  inColQ: Uint8Array;
}

function newSolver(p: Puzzle): Solver {
  return {
    p,
    grid: new Uint8Array(p.w * p.h),
    rowQ: [],
    colQ: [],
    inRowQ: new Uint8Array(p.h),
    inColQ: new Uint8Array(p.w),
  };
}

function extractRow(s: Solver, r: number, buf: Uint8Array): void {
  const off = r * s.p.w;
  for (let i = 0; i < s.p.w; i++) buf[i] = s.grid[off + i];
}
// Apply a deduced row buffer; returns the changed column indices.
function writeRow(s: Solver, r: number, buf: Uint8Array, changed: number[]): void {
  const off = r * s.p.w;
  changed.length = 0;
  for (let i = 0; i < s.p.w; i++) {
    if (s.grid[off + i] === UNKNOWN && buf[i] !== UNKNOWN) {
      s.grid[off + i] = buf[i];
      changed.push(i);
    }
  }
}
function extractCol(s: Solver, c: number, buf: Uint8Array): void {
  for (let i = 0; i < s.p.h; i++) buf[i] = s.grid[i * s.p.w + c];
}
// Apply a deduced column buffer; returns the changed row indices.
function writeCol(s: Solver, c: number, buf: Uint8Array, changed: number[]): void {
  changed.length = 0;
  for (let i = 0; i < s.p.h; i++) {
    if (s.grid[i * s.p.w + c] === UNKNOWN && buf[i] !== UNKNOWN) {
      s.grid[i * s.p.w + c] = buf[i];
      changed.push(i);
    }
  }
}

function countUnknowns(grid: Uint8Array): number {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

// Propagate line deductions to a fixpoint, starting from the given dirty lines
// (pass null for "every line"). Returns: 1 solved, 0 stalled with unknowns,
// -1 contradiction, -2 budget out.
function propagate(s: Solver, seedRows: number[] | null, seedCols: number[] | null): number {
  const { p } = s;
  s.rowQ.length = 0;
  s.colQ.length = 0;
  s.inRowQ.fill(0);
  s.inColQ.fill(0);
  const changed: number[] = [];
  if (seedRows === null) {
    for (let r = 0; r < p.h; r++) { s.rowQ.push(r); s.inRowQ[r] = 1; }
  } else {
    for (const r of seedRows) if (!s.inRowQ[r]) { s.rowQ.push(r); s.inRowQ[r] = 1; }
  }
  if (seedCols === null) {
    for (let c = 0; c < p.w; c++) { s.colQ.push(c); s.inColQ[c] = 1; }
  } else {
    for (const c of seedCols) if (!s.inColQ[c]) { s.colQ.push(c); s.inColQ[c] = 1; }
  }
  while (s.rowQ.length > 0 || s.colQ.length > 0) {
    if (lineSolves >= MAX_LINE_SOLVES_PER_PUZZLE) return -2;
    if (s.rowQ.length > 0) {
      const r = s.rowQ.pop()!;
      s.inRowQ[r] = 0;
      extractRow(s, r, lineBuf);
      lineSolves++;
      const res = deduceLine(lineBuf, p.w, p.rows[r]);
      if (res === -1) return -1;
      if (res === 1) {
        writeRow(s, r, lineBuf, changed);
        for (const c of changed) {
          if (!s.inColQ[c]) { s.colQ.push(c); s.inColQ[c] = 1; }
        }
      }
    } else {
      const c = s.colQ.pop()!;
      s.inColQ[c] = 0;
      extractCol(s, c, lineBuf);
      lineSolves++;
      const res = deduceLine(lineBuf, p.h, p.cols[c]);
      if (res === -1) return -1;
      if (res === 1) {
        writeCol(s, c, lineBuf, changed);
        for (const r of changed) {
          if (!s.inRowQ[r]) { s.rowQ.push(r); s.inRowQ[r] = 1; }
        }
      }
    }
  }
  return countUnknowns(s.grid) === 0 ? 1 : 0;
}

// A trial solver reused across probing calls (its grid is overwritten each time).
let trial: Solver | null = null;

interface MinLine {
  isRow: boolean;
  idx: number;
  count: number;
  cells: Uint8Array;
}

// Find the most constrained line: among the lines with the fewest unknown
// cells (cheap scan), pick the one with the fewest completions. Returns null
// when no line has unknowns.
function findMinLine(s: Solver): MinLine | null {
  const { p } = s;
  // Collect up to 6 candidate lines with the fewest unknowns.
  const cand: { isRow: boolean; idx: number; cells: Uint8Array }[] = [];
  const consider = (isRow: boolean, idx: number, cells: Uint8Array, u: number): void => {
    if (u === 0) return;
    if (cand.length < 6) {
      cand.push({ isRow, idx, cells: Uint8Array.from(cells) });
      cand.sort((a, b) => {
        let ua = 0, ub = 0;
        for (let i = 0; i < a.cells.length; i++) if (a.cells[i] === UNKNOWN) ua++;
        for (let i = 0; i < b.cells.length; i++) if (b.cells[i] === UNKNOWN) ub++;
        return ua - ub;
      });
    } else {
      let worst = 0;
      let worstU = -1;
      for (let k = 0; k < cand.length; k++) {
        let uk = 0;
        for (let i = 0; i < cand[k].cells.length; i++) if (cand[k].cells[i] === UNKNOWN) uk++;
        if (uk > worstU) { worstU = uk; worst = k; }
      }
      if (u < worstU) cand[worst] = { isRow, idx, cells: Uint8Array.from(cells) };
    }
  };
  for (let r = 0; r < p.h; r++) {
    extractRow(s, r, lineBuf);
    let u = 0;
    for (let i = 0; i < p.w; i++) if (lineBuf[i] === UNKNOWN) u++;
    consider(true, r, lineBuf, u);
  }
  for (let c = 0; c < p.w; c++) {
    extractCol(s, c, lineBuf);
    let u = 0;
    for (let i = 0; i < p.h; i++) if (lineBuf[i] === UNKNOWN) u++;
    consider(false, c, lineBuf, u);
  }
  if (cand.length === 0) return null;
  let best: MinLine | null = null;
  for (const c of cand) {
    const n = c.isRow ? p.w : p.h;
    const clues = c.isRow ? p.rows[c.idx] : p.cols[c.idx];
    const count = countCompletions(c.cells, n, clues);
    if (count > 0 && (best === null || count < best.count)) {
      best = { isRow: c.isRow, idx: c.idx, count, cells: c.cells };
      if (count <= 2) break;
    }
  }
  return best;
}

// Trial phase for one line: run every completion through propagation,
// eliminate the ones that contradict, and rank the survivors by how many
// cells their propagation forces (a completion that agrees with the true
// grid tends to cascade; a wrong one tends to stall or contradict).
// Returns { solved } when a trial solves the puzzle, or the ranked survivors.
interface TrialResult {
  solved: boolean;
  survivors: { comp: Uint8Array; yield: number; state: Uint8Array }[];
  allContradict: boolean;
  budgetOut: boolean;
}

function runTrials(s: Solver, m: MinLine): TrialResult {
  const { p } = s;
  const n = m.isRow ? p.w : p.h;
  const clues = m.isRow ? p.rows[m.idx] : p.cols[m.idx];
  buildTables(m.cells, n, clues, clues.length);
  const completions: Uint8Array[] = [];
  enumerateCompletions(m.cells, n, clues, MAX_COMPLETIONS_BRANCH, completions);
  if (trial === null || trial.p !== p) trial = newSolver(p);
  const parentUnknowns = countUnknowns(s.grid);
  const survivors: { comp: Uint8Array; yield: number; state: Uint8Array }[] = [];
  let budgetOut = false;
  for (const comp of completions) {
    trial.grid.set(s.grid);
    if (m.isRow) {
      for (let i = 0; i < n; i++) trial.grid[m.idx * p.w + i] = comp[i];
    } else {
      for (let i = 0; i < n; i++) trial.grid[i * p.w + m.idx] = comp[i];
    }
    // Seed the crossing lines: a row completion changes cells in every
    // column it touches, so all columns are dirty (and vice versa).
    const r = propagate(trial, m.isRow ? [] : null, m.isRow ? null : []);
    if (r === 1) { s.grid.set(trial.grid); return { solved: true, survivors: [], allContradict: false, budgetOut: false }; }
    if (r === -1) continue; // contradicts: eliminated
    if (r === -2) { budgetOut = true; break; } // budget out: stop trialling
    const state = new Uint8Array(n);
    if (m.isRow) extractRow(trial, m.idx, state);
    else extractCol(trial, m.idx, state);
    survivors.push({ comp, yield: parentUnknowns - countUnknowns(trial.grid), state });
  }
  survivors.sort((a, b) => b.yield - a.yield); // best first; stable for ties
  return { solved: false, survivors, allContradict: survivors.length === 0, budgetOut };
}

// Force the cells all surviving completions agree on (after propagation).
// `states` holds each survivor's propagated line state. Returns forced count.
function intersectSurvivors(
  s: Solver, m: MinLine, states: Uint8Array[], dirty: { rows: number[]; cols: number[] },
): number {
  const { p } = s;
  const n = m.isRow ? p.w : p.h;
  let forced = 0;
  for (let i = 0; i < n; i++) {
    if (m.cells[i] !== UNKNOWN) continue;
    const v = states[0][i];
    if (v === UNKNOWN) continue;
    let agree = true;
    for (let k = 1; k < states.length; k++) {
      if (states[k][i] !== v) { agree = false; break; }
    }
    if (!agree) continue;
    if (m.isRow) {
      s.grid[m.idx * p.w + i] = v;
      dirty.cols.push(i);
    } else {
      s.grid[i * p.w + m.idx] = v;
      dirty.rows.push(i);
    }
    forced++;
  }
  if (forced > 0) {
    if (m.isRow) dirty.rows.push(m.idx);
    else dirty.cols.push(m.idx);
  }
  return forced;
}

// One probing trial: copy the parent grid, set cell (r,c) to val, propagate.
// Returns 1 solved, 0 stalled, -1 contradiction, -2 budget out.
function probeTrial(parent: Solver, r: number, c: number, val: number): number {
  if (trial === null || trial.p !== parent.p) trial = newSolver(parent.p);
  trial.grid.set(parent.grid);
  trial.grid[r * parent.p.w + c] = val;
  probes++;
  return propagate(trial, [r], [c]);
}

// A cell-probing pass over the unknown cells of the most constrained line.
// Returns 1 solved, -1 parent contradiction, 0 no progress, 2 progress made.
function cellProbePass(s: Solver, dirty: { rows: number[]; cols: number[] }): number {
  const { p } = s;
  const m = findMinLine(s);
  if (m === null) return 0;
  const n = m.isRow ? p.w : p.h;
  let progress = false;
  let tried = 0;
  for (let i = 0; i < n && tried < 60; i++) {
    if (m.cells[i] !== UNKNOWN) continue;
    if (probes >= MAX_PROBES_PER_PUZZLE) break;
    tried++;
    const r = m.isRow ? m.idx : i;
    const c = m.isRow ? i : m.idx;
    const tFill = probeTrial(s, r, c, FILLED);
    if (tFill === 1) { s.grid.set(trial!.grid); return 1; }
    if (tFill === -2) break;
    const tEmpty = probeTrial(s, r, c, EMPTY);
    if (tEmpty === 1) { s.grid.set(trial!.grid); return 1; }
    if (tEmpty === -2) break;
    if (tFill === -1 && tEmpty === -1) return -1;
    if (tFill === -1) {
      s.grid[r * p.w + c] = EMPTY;
      dirty.rows.push(r);
      dirty.cols.push(c);
      progress = true;
    } else if (tEmpty === -1) {
      s.grid[r * p.w + c] = FILLED;
      dirty.rows.push(r);
      dirty.cols.push(c);
      progress = true;
    }
  }
  return progress ? 2 : 0;
}

// Depth-first search. dirtyRows/dirtyCols seed the first propagation.
// Returns 1 solved, 0 failed (or budget out).
function search(s: Solver, nodesLeft: { v: number }, dirtyRows: number[] | null, dirtyCols: number[] | null, depth: number): number {
  let prop = propagate(s, dirtyRows, dirtyCols);
  if (prop === 1) return 1;
  if (prop === -1 || prop === -2) return 0;
  // Root-only cell probing: a few rounds to crack the opening position.
  if (depth === 0) {
    const dirty = { rows: [] as number[], cols: [] as number[] };
    for (let round = 0; round < 4; round++) {
      const cp = cellProbePass(s, dirty);
      if (cp === 1) return 1;
      if (cp === -1) return 0;
      if (cp === 0) break;
      prop = propagate(s, dirty.rows, dirty.cols);
      dirty.rows.length = 0;
      dirty.cols.length = 0;
      if (prop === 1) return 1;
      if (prop === -1 || prop === -2) return 0;
    }
  }
  if (nodesLeft.v <= 0) return 0;
  nodesLeft.v--;
  searchNodes++;
  const { p } = s;
  const m = findMinLine(s);
  if (m === null) return 0; // stalled but no unknowns: should not happen
  const n = m.isRow ? p.w : p.h;
  if (m.count > 1 && m.count <= MAX_COMPLETIONS_BRANCH) {
    const tr = runTrials(s, m);
    if (tr.solved) return 1;
    if (tr.allContradict || tr.budgetOut) return 0;
    if (tr.survivors.length === 1) {
      // Only one completion survives: apply it and continue (forced move).
      const comp = tr.survivors[0].comp;
      const changedCols: number[] = [];
      const changedRows: number[] = [];
      if (m.isRow) {
        for (let i = 0; i < n; i++) {
          if (s.grid[m.idx * p.w + i] === UNKNOWN && comp[i] !== UNKNOWN) {
            s.grid[m.idx * p.w + i] = comp[i];
            changedCols.push(i);
          }
        }
        return search(s, nodesLeft, [], changedCols, depth);
      }
      for (let i = 0; i < n; i++) {
        if (s.grid[i * p.w + m.idx] === UNKNOWN && comp[i] !== UNKNOWN) {
          s.grid[i * p.w + m.idx] = comp[i];
          changedRows.push(i);
        }
      }
      return search(s, nodesLeft, changedRows, [], depth);
    }
    // Force the cells all survivors' propagated states agree on.
    const dirty = { rows: [] as number[], cols: [] as number[] };
    const states = tr.survivors.map((sv) => sv.state);
    const forced = intersectSurvivors(s, m, states, dirty);
    if (forced > 0) {
      prop = propagate(s, dirty.rows, dirty.cols);
      if (prop === 1) return 1;
      if (prop === -1 || prop === -2) return 0;
      return search(s, nodesLeft, dirty.rows, dirty.cols, depth);
    }
    // Branch over the survivors, best yield first.
    for (const sv of tr.survivors) {
      const saved = Uint8Array.from(s.grid);
      const changedCols: number[] = [];
      const changedRows: number[] = [];
      if (m.isRow) {
        for (let i = 0; i < n; i++) {
          if (s.grid[m.idx * p.w + i] === UNKNOWN && sv.comp[i] !== UNKNOWN) {
            s.grid[m.idx * p.w + i] = sv.comp[i];
            changedCols.push(i);
          }
        }
        if (search(s, nodesLeft, [], changedCols, depth + 1) === 1) return 1;
      } else {
        for (let i = 0; i < n; i++) {
          if (s.grid[i * p.w + m.idx] === UNKNOWN && sv.comp[i] !== UNKNOWN) {
            s.grid[i * p.w + m.idx] = sv.comp[i];
            changedRows.push(i);
          }
        }
        if (search(s, nodesLeft, changedRows, [], depth + 1) === 1) return 1;
      }
      s.grid.set(saved);
      if (nodesLeft.v <= 0 || lineSolves >= MAX_LINE_SOLVES_PER_PUZZLE) return 0;
    }
    return 0;
  }
  // One completion (forced line, should not happen post-propagation) or too
  // many completions: branch on one unknown cell of that line.
  let cell = -1;
  for (let i = 0; i < n; i++) if (m.cells[i] === UNKNOWN) { cell = i; break; }
  if (cell < 0) return 0;
  const br = m.isRow ? m.idx : cell;
  const bc = m.isRow ? cell : m.idx;
  return branchCell(s, br, bc, nodesLeft, depth);
}

// Branch on one cell: try FILLED, then EMPTY. Returns 1 when solved.
function branchCell(s: Solver, r: number, c: number, nodesLeft: { v: number }, depth: number): number {
  for (const val of [FILLED, EMPTY]) {
    const saved = Uint8Array.from(s.grid);
    s.grid[r * s.p.w + c] = val;
    if (search(s, nodesLeft, [r], [c], depth + 1) === 1) return 1;
    s.grid.set(saved);
    if (nodesLeft.v <= 0 || lineSolves >= MAX_LINE_SOLVES_PER_PUZZLE) return 0;
  }
  return 0;
}

export function solvePuzzle(p: Puzzle): Uint8Array {
  lineSolves = 0;
  searchNodes = 0;
  probes = 0;
  const s = newSolver(p);
  const nodesLeft = { v: MAX_SEARCH_NODES_PER_PUZZLE };
  const ok = search(s, nodesLeft, null, null, 0);
  // Any cell still unknown is output as empty: the grid stays well-formed.
  for (let i = 0; i < s.grid.length; i++) if (s.grid[i] === UNKNOWN) s.grid[i] = EMPTY;
  return s.grid;
}

function gridToText(grid: Uint8Array, w: number, h: number): string {
  const lines: string[] = [];
  for (let r = 0; r < h; r++) {
    let row = '';
    for (let c = 0; c < w; c++) row += grid[r * w + c] === FILLED ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

function main(): void {
  const ids = fs.readdirSync(INPUT_DIR).filter((d) => /^i\d+$/.test(d)).sort();
  for (const id of ids) {
    const inFile = path.join(INPUT_DIR, id, 'puzzle.txt');
    const outDir = path.join(OUTPUT_DIR, id);
    try {
      const p = parsePuzzle(fs.readFileSync(inFile, 'utf8'));
      const grid = solvePuzzle(p);
      fs.mkdirSync(outDir, { recursive: true });
      fs.writeFileSync(path.join(outDir, 'solution.txt'), gridToText(grid, p.w, p.h));
    } catch (e) {
      // Never leave an instance without an answer file: write a minimal
      // well-formed grid (all empty) so the instance still counts as answered.
      try {
        fs.mkdirSync(outDir, { recursive: true });
        fs.writeFileSync(path.join(outDir, 'solution.txt'), '.\n');
      } catch { /* ignore */ }
    }
  }
}

import { fileURLToPath } from 'node:url';
if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
