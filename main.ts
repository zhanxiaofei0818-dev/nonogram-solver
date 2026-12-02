// Deterministic nonogram solver: exact line solving + belief-propagation-guided CDCL search
// with nogood learning and probing. Budgets are counted in work units, never the clock.
import { chmodSync, mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { EntrySolver, gridText, parsePuzzle, verifyGrid } from './solver.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const TOTAL_WORK_CAP = 8200000;
const CHUNK = 500000;

function tierBudget(side) {
  if (side <= 30) return 150000;
  if (side <= 50) return 450000;
  return 800000;
}

const ids = readdirSync(I).sort().filter((id) => {
  try { return statSync(join(I, id, 'puzzle.txt')).isFile(); } catch { return false; }
});

const entries = [];
for (const id of ids) {
  let puzzle = null;
  try {
    puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  } catch { puzzle = null; }
  entries.push({ id, puzzle, solver: null, solved: false, side: puzzle ? Math.max(puzzle.width, puzzle.height) : 0 });
}

function writeAnswer(e, grid) {
  const dir = join(O, e.id);
  mkdirSync(dir, { recursive: true });
  try { chmodSync(dir, 0o755); } catch {}
  const file = join(dir, 'solution.txt');
  writeFileSync(file, gridText(e.puzzle, grid));
  try { chmodSync(file, 0o644); } catch {}
}

function fallbackFor(e) {
  try {
    if (e.solver) return e.solver.fallback();
  } catch {}
  const g = new Int8Array(e.puzzle.width * e.puzzle.height);
  return g;
}

let totalUsed = 0;
// Pass 1: tier budgets, small first, then mid, then big; global cap enforced.
const pass1Rank = (side) => (side <= 30 ? 0 : side <= 50 ? 1 : 2);
const pass1Order = [...entries].sort((a, b) => pass1Rank(a.side) - pass1Rank(b.side) || (a.id < b.id ? -1 : 1));
for (const e of pass1Order) {
  if (!e.puzzle) continue;
  const remaining = TOTAL_WORK_CAP - totalUsed;
  if (remaining <= 0) continue;
  try {
    e.solver = new EntrySolver(e.puzzle);
    const budget = Math.min(tierBudget(e.side), remaining);
    const ok = e.solver.run(budget, 1);
    totalUsed += e.solver.work;
    if (ok && e.solver.solution && verifyGrid(e.puzzle, e.solver.solution)) {
      e.solved = true;
      writeAnswer(e, e.solver.solution);
    }
  } catch {
    // fall through to fallback below
  }
}
// Pass 2: redistribute leftover work to unsolved puzzles, big first, resumable.
const unsolved = entries.filter((e) => e.puzzle && !e.solved);
const progressOf = (e) => {
  try { const s = e.solver && e.solver.solver; return s ? s.fixedCount / s.N : 0; } catch { return 0; }
};
let progress = true;
while (progress && totalUsed < TOTAL_WORK_CAP) {
  progress = false;
  unsolved.sort((a, b) => progressOf(b) - progressOf(a) || b.side - a.side || (a.id < b.id ? -1 : 1));
  for (const e of unsolved) {
    if (e.solved) continue;
    if (totalUsed >= TOTAL_WORK_CAP) break;
    try {
      if (!e.solver) e.solver = new EntrySolver(e.puzzle);
      const before = e.solver.work;
      const limit = before + Math.min(CHUNK, TOTAL_WORK_CAP - totalUsed + before);
      const ok = e.solver.run(limit, 0);
      totalUsed += e.solver.work - before;
      progress = true;
      if (ok && e.solver.solution && verifyGrid(e.puzzle, e.solver.solution)) {
        e.solved = true;
        writeAnswer(e, e.solver.solution);
      }
    } catch {}
  }
}
// Fallbacks: every instance gets a format-valid grid.
for (const e of entries) {
  if (!e.puzzle || e.solved) continue;
  try {
    writeAnswer(e, fallbackFor(e));
  } catch {
    try {
      const dir = join(O, e.id);
      mkdirSync(dir, { recursive: true });
      const rows = Array.from({ length: e.puzzle.height }, () => '.'.repeat(e.puzzle.width));
      writeFileSync(join(dir, 'solution.txt'), rows.join('\n') + '\n');
    } catch {}
  }
}
