// Nonogram solver for make.fun "Build the best nonogram solver" — v2.
// Design:
//  - Line deduction by automaton DP (boolean forward/backward reachability).
//  - Worklist propagation: only lines touched by a changed cell are re-run;
//    child search nodes start from just the branched cell's row and column.
//  - Search branches on the most constrained line (fewest completions by a
//    capped counting DP), on its most balanced cell (placement enumeration),
//    trying the majority value first.
//  - The 60s wall is shared across the set; puzzles run smallest first and
//    each gets an area-weighted share of the remaining time.
import { readFileSync, writeFileSync, mkdirSync, readdirSync, existsSync } from "node:fs";
import { join } from "node:path";

const INPUT_DIR = process.env.MAKEFUN_INPUT || "/input";
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT || "/output";
const WALL_MS = Number(process.env.MAKEFUN_WALL_MS || 58000);
const START = Date.now();

// ---------- parsing ----------
function parsePuzzle(text: string): Puzzle {
  const lines = text.split(/\r?\n/);
  const first = lines[0].trim().split(/\s+/).map(Number);
  const w = first[0], h = first[1];
  const clue = (s: string): number[] => {
    const t = (s ?? "").trim();
    if (t === "" || t === "0") return [];
    return t.split(/\s+/).map(Number).filter((x) => x > 0);
  };
  const rows: number[][] = [], cols: number[][] = [];
  for (let r = 0; r < h; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < w; c++) cols.push(clue(lines[1 + h + c]));
  return { w, h, rows, cols };
}

type Puzzle = { w: number; h: number; rows: number[][]; cols: number[][] };
let deadlineMs = Infinity;
const timeUp = () => Date.now() > deadlineMs;

// ---------- line DP (boolean deduction) ----------
// State (b, r): b = current block index, r = open run length of block b
// (0 = between blocks). Layers are flat Uint8 arrays indexed b*W + r.
function makeLineSolver(clues: number[]) {
  const m = clues.length;
  const maxC = Math.max(0, ...clues);
  const W = maxC + 1;
  const size = (m + 1) * W;
  const terminal = (b: number, r: number) =>
    (b === m && r === 0) || (m > 0 && b === m - 1 && r === clues[b]);

  // Deduce forced cells of one line. Returns false on contradiction.
  function deduce(cells: Int8Array, canFill: Uint8Array, canEmpty: Uint8Array): boolean {
    const n = cells.length;
    // forward reachability, keeping every layer
    const fwd = new Uint8Array((n + 1) * size);
    fwd[0] = 1; // layer 0, state (0,0)
    for (let i = 0; i < n; i++) {
      const F = i * size, G = (i + 1) * size, known = cells[i];
      for (let b = 0; b <= m; b++) {
        const rMax = b < m ? clues[b] : 0;
        for (let r = 0; r <= rMax; r++) {
          if (!fwd[F + b * W + r]) continue;
          if (known !== 1) {
            if (r === 0) fwd[G + b * W] = 1;
            else if (r === clues[b]) fwd[G + (b + 1) * W] = 1;
          }
          if (known !== 0 && b < m && r < clues[b]) fwd[G + b * W + r + 1] = 1;
        }
      }
    }
    // any terminal reachable?
    let any = false;
    const Fn = n * size;
    for (let b = 0; b <= m && !any; b++) {
      const rMax = b < m ? clues[b] : 0;
      for (let r = 0; r <= rMax; r++) if (terminal(b, r) && fwd[Fn + b * W + r]) { any = true; break; }
    }
    if (!any) return false;
    // backward reachability from the last layer back to layer 0
    const bwd = new Uint8Array(size);
    for (let b = 0; b <= m; b++) {
      const rMax = b < m ? clues[b] : 0;
      for (let r = 0; r <= rMax; r++) if (terminal(b, r)) bwd[b * W + r] = 1;
    }
    canFill.fill(0); canEmpty.fill(0);
    // walk positions from n-1 down to 0, maintaining bwd for layer i+1 and
    // computing bwd for layer i; per-cell options come from fwd[i] x bwd[i+1].
    for (let i = n - 1; i >= 0; i--) {
      const Fi = i * size, known = cells[i];
      const cur = new Uint8Array(size);
      for (let b = 0; b <= m; b++) {
        const rMax = b < m ? clues[b] : 0;
        for (let r = 0; r <= rMax; r++) {
          const f = fwd[Fi + b * W + r];
          let viaEmpty = false, viaFill = false;
          if (known !== 1) {
            if (r === 0 && bwd[b * W]) viaEmpty = true;
            else if (b < m && r === clues[b] && bwd[(b + 1) * W]) viaEmpty = true;
          }
          if (known !== 0 && b < m && r < clues[b] && bwd[b * W + r + 1]) viaFill = true;
          if (viaEmpty || viaFill) cur[b * W + r] = 1;
          if (f) {
            if (viaEmpty) canEmpty[i] = 1;
            if (viaFill) canFill[i] = 1;
          }
        }
      }
      bwd.set(cur);
    }
    return true;
  }

  // Number of completions consistent with known cells, capped.
  function count(cells: Int8Array, cap: number): number {
    const n = cells.length;
    let F = new Float64Array(size);
    F[0] = 1;
    for (let i = 0; i < n; i++) {
      const G = new Float64Array(size), known = cells[i];
      for (let b = 0; b <= m; b++) {
        const rMax = b < m ? clues[b] : 0;
        for (let r = 0; r <= rMax; r++) {
          const v = F[b * W + r];
          if (v === 0) continue;
          if (known !== 1) {
            if (r === 0) G[b * W] = Math.min(cap, G[b * W] + v);
            else if (r === clues[b]) G[(b + 1) * W] = Math.min(cap, G[(b + 1) * W] + v);
          }
          if (known !== 0 && b < m && r < clues[b]) G[b * W + r + 1] = Math.min(cap, G[b * W + r + 1] + v);
        }
      }
      F = G;
    }
    let total = 0;
    for (let b = 0; b <= m; b++) {
      const rMax = b < m ? clues[b] : 0;
      for (let r = 0; r <= rMax; r++) if (terminal(b, r)) total += F[b * W + r];
    }
    return Math.min(cap, total);
  }

  // Enumerate placements (as filled-bit arrays), capped; returns per-cell
  // fill frequencies and the number enumerated.
  function placements(cells: Int8Array, cap: number): { freq: Float64Array; found: number } {
    const n = cells.length;
    const freq = new Float64Array(n);
    const cur = new Int8Array(n);
    let found = 0;
    // suffix sums of clue lengths + mandatory gaps, for pruning
    const suf = new Float64Array(m + 1);
    for (let b = m - 1; b >= 0; b--) suf[b] = suf[b + 1] + clues[b] + (b + 1 < m ? 1 : 0);
    const rec = (b: number, pos: number) => {
      if (found >= cap) return;
      if (b === m) {
        // remaining cells must be allowed empty
        for (let i = pos; i < n; i++) if (cells[i] === 1) return;
        found++;
        for (let i = 0; i < n; i++) if (cur[i] === 1) freq[i]++;
        return;
      }
      const len = clues[b];
      const minTail = suf[b] - len; // cells needed after this block incl. its gap
      for (let s = pos; s + len + minTail <= n; s++) {
        // cell s-1 (gap before) is empty by construction; check start cell run:
        let ok = true;
        if (s > 0 && cells[s - 1] === 1 && cur[s - 1] !== 1) { /* previous placement cell */ }
        for (let i = s; i < s + len && ok; i++) if (cells[i] === 0) ok = false;
        if (ok && s + len < n && cells[s + len] === 1) ok = false; // mandatory gap cell must not be forced filled unless it belongs to next block — it cannot, gap is empty
        if (ok) {
          // cells between pos and s must be allowed empty
          for (let i = pos; i < s && ok; i++) if (cells[i] === 1) ok = false;
        }
        if (!ok) {
          if (cells[s] === 1) break; // a filled cell here can never be covered by starting later
          continue;
        }
        for (let i = s; i < s + len; i++) cur[i] = 1;
        rec(b + 1, s + len + 1);
        for (let i = s; i < s + len; i++) cur[i] = 0;
        if (cells[s] === 1) break; // filled cell at s must be covered by this block start
        if (found >= cap) return;
      }
    };
    rec(0, 0);
    return { freq, found };
  }

  return { deduce, count, placements, m };
}

// ---------- solver ----------
class Solver {
  p: Puzzle;
  rowSolvers: ReturnType<typeof makeLineSolver>[];
  colSolvers: ReturnType<typeof makeLineSolver>[];
  rowCells: Int8Array; colCells: Int8Array;
  canF: Uint8Array; canE: Uint8Array;
  constructor(p: Puzzle) {
    this.p = p;
    this.rowSolvers = p.rows.map(makeLineSolver);
    this.colSolvers = p.cols.map(makeLineSolver);
    this.rowCells = new Int8Array(p.w);
    this.colCells = new Int8Array(p.h);
    this.canF = new Uint8Array(Math.max(p.w, p.h));
    this.canE = new Uint8Array(Math.max(p.w, p.h));
  }

  // Worklist propagation. seedRows/seedCols say which lines to check first;
  // when a cell changes, its crossing line joins the queue.
  propagate(grid: Int8Array, seedRows: boolean, seedCols: boolean, changedCell = -1): boolean {
    const { w, h } = this.p;
    const rowQ: number[] = [], colQ: number[] = [];
    const inRow = new Uint8Array(h), inCol = new Uint8Array(w);
    const pushRow = (r: number) => { if (!inRow[r]) { inRow[r] = 1; rowQ.push(r); } };
    const pushCol = (c: number) => { if (!inCol[c]) { inCol[c] = 1; colQ.push(c); } };
    if (seedRows) for (let r = 0; r < h; r++) pushRow(r);
    if (seedCols) for (let c = 0; c < w; c++) pushCol(c);
    if (changedCell >= 0) { pushRow((changedCell / w) | 0); pushCol(changedCell % w); }
    let qi = 0, qj = 0;
    while (qi < rowQ.length || qj < colQ.length) {
      if ((qi + qj & 63) === 0 && timeUp()) throw new Error("timeout");
      while (qi < rowQ.length) {
        const r = rowQ[qi++]; inRow[r] = 0;
        for (let c = 0; c < w; c++) this.rowCells[c] = grid[r * w + c];
        if (!this.rowSolvers[r].deduce(this.rowCells, this.canF, this.canE)) return false;
        for (let c = 0; c < w; c++) {
          if (this.rowCells[c] === -1) {
            if (this.canF[c] && !this.canE[c]) { grid[r * w + c] = 1; pushCol(c); }
            else if (this.canE[c] && !this.canF[c]) { grid[r * w + c] = 0; pushCol(c); }
          }
        }
      }
      while (qj < colQ.length) {
        const c = colQ[qj++]; inCol[c] = 0;
        for (let r = 0; r < h; r++) this.colCells[r] = grid[r * w + c];
        if (!this.colSolvers[c].deduce(this.colCells, this.canF, this.canE)) return false;
        for (let r = 0; r < h; r++) {
          if (this.colCells[r] === -1) {
            if (this.canF[r] && !this.canE[r]) { grid[r * w + c] = 1; pushRow(r); }
            else if (this.canE[r] && !this.canF[r]) { grid[r * w + c] = 0; pushRow(r); }
          }
        }
      }
    }
    return true;
  }

  lineCount(grid: Int8Array, isRow: boolean, i: number, cap: number): number {
    const { w, h } = this.p;
    if (isRow) {
      for (let c = 0; c < w; c++) this.rowCells[c] = grid[i * w + c];
      return this.rowSolvers[i].count(this.rowCells, cap);
    }
    for (let r = 0; r < h; r++) this.colCells[r] = grid[r * w + i];
    return this.colSolvers[i].count(this.colCells, cap);
  }

  solve(): Int8Array | null {
    const { w, h } = this.p;
    const root = new Int8Array(w * h).fill(-1);
    // stack entries carry the cell whose assignment created them (-1 = root)
    const stack: { g: Int8Array; cell: number }[] = [{ g: root, cell: -1 }];
    while (stack.length) {
      if (timeUp()) throw new Error("timeout");
      const { g, cell } = stack.pop()!;
      if (!this.propagate(g, cell === -1, cell === -1, cell)) continue;
      let unknown = -1;
      for (let i = 0; i < g.length; i++) if (g[i] === -1) { unknown = i; break; }
      if (unknown === -1) return g;
      // Branch on the unknown cell minimising (row completions x column
      // completions) — the v1 heuristic, which measured faster than
      // line-based branching on the practice set. Filled is tried first.
      const CAPC = 10000;
      const rowCounts = new Float64Array(h), colCounts = new Float64Array(w);
      for (let r = 0; r < h; r++) rowCounts[r] = this.lineCount(g, true, r, CAPC);
      for (let c = 0; c < w; c++) colCounts[c] = this.lineCount(g, false, c, CAPC);
      let branchCell = unknown, bestScore = Infinity;
      for (let i = 0; i < g.length; i++) {
        if (g[i] !== -1) continue;
        const r = (i / w) | 0, c = i % w;
        const s = rowCounts[r] * colCounts[c];
        if (s < bestScore) { bestScore = s; branchCell = i; if (s <= 4) break; }
      }
      const gFirst = new Int8Array(g); gFirst[branchCell] = 1;
      const gSecond = new Int8Array(g); gSecond[branchCell] = 0;
      stack.push({ g: gSecond, cell: branchCell }, { g: gFirst, cell: branchCell });
    }
    return null;
  }
}

function verify(p: Puzzle, g: Int8Array): boolean {
  const { w, h } = p;
  const checkLine = (get: (i: number) => number, n: number, clues: number[]) => {
    const runs: number[] = [];
    let run = 0;
    for (let i = 0; i < n; i++) { const v = get(i); if (v === 1) run++; else if (run) { runs.push(run); run = 0; } }
    if (run) runs.push(run);
    return runs.length === clues.length && runs.every((x, i) => x === clues[i]);
  };
  for (let r = 0; r < h; r++) if (!checkLine((c) => g[r * w + c], w, p.rows[r])) return false;
  for (let c = 0; c < w; c++) if (!checkLine((r) => g[r * w + c], h, p.cols[c])) return false;
  return true;
}

function render(p: Puzzle, g: Int8Array): string {
  const lines: string[] = [];
  for (let r = 0; r < p.h; r++) {
    let s = "";
    for (let c = 0; c < p.w; c++) s += g[r * p.w + c] === 1 ? "#" : ".";
    lines.push(s);
  }
  return lines.join("\n") + "\n";
}

function fallback(p: Puzzle): string {
  const solver = new Solver(p);
  const g = new Int8Array(p.w * p.h).fill(-1);
  const save = deadlineMs;
  deadlineMs = Math.min(deadlineMs, Date.now() + 800);
  try { solver.propagate(g, true, true); } catch { /* keep partial */ }
  deadlineMs = save;
  for (let i = 0; i < g.length; i++) if (g[i] === -1) g[i] = 0;
  return render(p, g);
}

function main(): void {
  const ids = readdirSync(INPUT_DIR).filter((x) => /^i\d+$/.test(x)).sort();
  const items = ids.map((id) => {
    const p = parsePuzzle(readFileSync(join(INPUT_DIR, id, "puzzle.txt"), "utf8"));
    return { id, p, area: p.w * p.h };
  });
  const order = [...items].sort((a, b) => a.area - b.area);
  const results = new Map<string, string>();
  let areaLeft = items.reduce((s, x) => s + x.area, 0) || 1;
  for (const { id, p, area } of order) {
    const now = Date.now();
    const globalLeft = START + WALL_MS - now;
    if (globalLeft <= 250) { results.set(id, fallback(p)); areaLeft -= area; continue; }
    const puzzlesLeft = order.filter((x) => !results.has(x.id)).length;
    const share = (area / areaLeft) * globalLeft;
    const budget = Math.min(globalLeft - 200 * (puzzlesLeft - 1), Math.max(2500, share * 3));
    deadlineMs = now + Math.max(300, budget);
    let out: string;
    try {
      const solver = new Solver(p);
      const g = solver.solve();
      out = g && verify(p, g) ? render(p, g) : fallback(p);
    } catch {
      out = fallback(p);
    }
    results.set(id, out);
    areaLeft -= area;
  }
  for (const { id } of items) {
    const dir = join(OUTPUT_DIR, id);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, "solution.txt"), results.get(id)!);
  }
}

if (existsSync(INPUT_DIR)) main();
