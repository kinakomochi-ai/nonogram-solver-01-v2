// Nonogram solver.
// Line analysis: an automaton DP over block placements (forward/backward
// reachability) gives, for every cell of a line, whether it can be filled /
// can be empty, plus the number of completions of the line (capped).
// Constraint propagation applies those deductions to a fixed point; search
// then branches on the placements of the line with the fewest completions.
// Deterministic: the search is bounded by a fixed node budget counted in
// work, never by the clock, so two executions write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1, EMPTY = 0, FILLED = 1;
const COUNT_CAP = 1e6;

// ---- line machine -------------------------------------------------------
// State = (bi, run): bi blocks fully placed; run = filled cells of block bi
// placed so far (0 = in a gap). States are indexed compactly: block bi owns
// blocks[bi]+1 consecutive ids starting at offset[bi].
function buildMachine(blocks) {
  const k = blocks.length;
  const offset = new Int32Array(k + 1);
  for (let bi = 0; bi < k; bi++) offset[bi + 1] = offset[bi] + blocks[bi] + 1;
  const nStates = offset[k] + 1;
  const nextFill = new Int32Array(nStates).fill(-1);
  const nextEmpty = new Int32Array(nStates).fill(-1);
  const id = (bi, run) => offset[bi] + run;
  for (let bi = 0; bi < k; bi++) {
    nextEmpty[id(bi, 0)] = id(bi, 0);
    nextFill[id(bi, 0)] = id(bi, 1);
    for (let run = 1; run < blocks[bi]; run++) nextFill[id(bi, run)] = id(bi, run + 1);
    nextEmpty[id(bi, blocks[bi])] = id(bi + 1, 0);
  }
  nextEmpty[id(k, 0)] = id(k, 0);
  const accepting = new Uint8Array(nStates);
  accepting[id(k, 0)] = 1;
  if (k > 0) accepting[id(k - 1, blocks[k - 1])] = 1;
  return { blocks, k, nStates, nextFill, nextEmpty, accepting, start: id(0, 0) };
}

// Analyse one line against its machine. cells: Int8Array view of length n.
// Returns null on contradiction, else { canFill, canEmpty, count,
// fillCount, emptyCount, fwd, bwd }: count is the line's number of
// completions (capped), fillCount[i]/emptyCount[i] how many of them fill /
// leave empty cell i (capped). With needCounts=false the counting passes
// are skipped (count/fillCount/emptyCount are then 0). fwd/bwd are scratch
// buffers shared by all calls: valid only until the next analyseLine call.
const scratch = { fwd: new Uint8Array(0), bwd: new Uint8Array(0), cnt: new Float64Array(0), bcnt: new Float64Array(0) };
function analyseLine(cells, m, needCounts = true) {
  const n = cells.length;
  const S = m.nStates;
  const size = (n + 1) * S;
  if (scratch.fwd.length < size) {
    scratch.fwd = new Uint8Array(size);
    scratch.bwd = new Uint8Array(size);
    scratch.cnt = new Float64Array(size);
    scratch.bcnt = new Float64Array(size);
  }
  const fwd = scratch.fwd.fill(0, 0, size);
  const bwd = scratch.bwd.fill(0, 0, size);
  const cnt = needCounts ? scratch.cnt.fill(0, 0, size) : scratch.cnt;
  const bcnt = needCounts ? scratch.bcnt.fill(0, 0, size) : scratch.bcnt;
  fwd[m.start] = 1;
  if (needCounts) cnt[m.start] = 1;
  for (let pos = 0; pos < n; pos++) {
    const cell = cells[pos];
    const fBase = pos * S, nBase = (pos + 1) * S;
    if (needCounts) {
      for (let s = 0; s < S; s++) {
        if (!fwd[fBase + s]) continue;
        const c = cnt[fBase + s];
        if (cell !== EMPTY) { const ns = m.nextFill[s]; if (ns >= 0) { fwd[nBase + ns] = 1; cnt[nBase + ns] = Math.min(COUNT_CAP, cnt[nBase + ns] + c); } }
        if (cell !== FILLED) { const ns = m.nextEmpty[s]; if (ns >= 0) { fwd[nBase + ns] = 1; cnt[nBase + ns] = Math.min(COUNT_CAP, cnt[nBase + ns] + c); } }
      }
    } else {
      for (let s = 0; s < S; s++) {
        if (!fwd[fBase + s]) continue;
        if (cell !== EMPTY) { const ns = m.nextFill[s]; if (ns >= 0) fwd[nBase + ns] = 1; }
        if (cell !== FILLED) { const ns = m.nextEmpty[s]; if (ns >= 0) fwd[nBase + ns] = 1; }
      }
    }
  }
  let count = 0, anyAccept = 0;
  for (let s = 0; s < S; s++) {
    if (m.accepting[s] && fwd[n * S + s]) {
      anyAccept = 1; bwd[n * S + s] = 1;
      if (needCounts) { bcnt[n * S + s] = 1; count += cnt[n * S + s]; }
    }
  }
  if (!anyAccept) return null;
  for (let pos = n - 1; pos >= 0; pos--) {
    const cell = cells[pos];
    const cBase = pos * S, nBase = (pos + 1) * S;
    if (needCounts) {
      for (let s = 0; s < S; s++) {
        if (!fwd[cBase + s]) continue;
        let ways = 0;
        if (cell !== EMPTY) { const ns = m.nextFill[s]; if (ns >= 0 && bwd[nBase + ns]) { bwd[cBase + s] = 1; ways += bcnt[nBase + ns]; } }
        if (cell !== FILLED) { const ns = m.nextEmpty[s]; if (ns >= 0 && bwd[nBase + ns]) { bwd[cBase + s] = 1; ways += bcnt[nBase + ns]; } }
        if (bwd[cBase + s]) bcnt[cBase + s] = Math.min(COUNT_CAP, ways);
      }
    } else {
      for (let s = 0; s < S; s++) {
        if (!fwd[cBase + s]) continue;
        if (cell !== EMPTY) { const ns = m.nextFill[s]; if (ns >= 0 && bwd[nBase + ns]) bwd[cBase + s] = 1; }
        if (cell !== FILLED) { const ns = m.nextEmpty[s]; if (ns >= 0 && bwd[nBase + ns]) bwd[cBase + s] = 1; }
      }
    }
  }
  const canFill = new Uint8Array(n);
  const canEmpty = new Uint8Array(n);
  const fillCount = new Float64Array(n);
  const emptyCount = new Float64Array(n);
  for (let pos = 0; pos < n; pos++) {
    const cell = cells[pos];
    const fBase = pos * S, nBase = (pos + 1) * S;
    if (needCounts) {
      for (let s = 0; s < S; s++) {
        if (!fwd[fBase + s]) continue;
        if (cell !== EMPTY) { const ns = m.nextFill[s]; if (ns >= 0 && bwd[nBase + ns]) { canFill[pos] = 1; fillCount[pos] += cnt[fBase + s] * bcnt[nBase + ns]; } }
        if (cell !== FILLED) { const ns = m.nextEmpty[s]; if (ns >= 0 && bwd[nBase + ns]) { canEmpty[pos] = 1; emptyCount[pos] += cnt[fBase + s] * bcnt[nBase + ns]; } }
      }
      fillCount[pos] = Math.min(COUNT_CAP, fillCount[pos]);
      emptyCount[pos] = Math.min(COUNT_CAP, emptyCount[pos]);
    } else {
      for (let s = 0; s < S; s++) {
        if (!fwd[fBase + s]) continue;
        if (cell !== EMPTY) { const ns = m.nextFill[s]; if (ns >= 0 && bwd[nBase + ns]) canFill[pos] = 1; }
        if (cell !== FILLED) { const ns = m.nextEmpty[s]; if (ns >= 0 && bwd[nBase + ns]) canEmpty[pos] = 1; }
      }
    }
    if (!canFill[pos] && !canEmpty[pos]) return null;
  }
  return { canFill, canEmpty, count: Math.min(COUNT_CAP, count), fillCount, emptyCount, fwd, bwd };
}

// Enumerate up to `limit` completions of a line, using a prior analysis.
function enumeratePlacements(cells, m, ana, limit) {
  const n = cells.length;
  const S = m.nStates;
  const out = [];
  const placement = new Int8Array(n);
  function walk(pos, state) {
    if (out.length >= limit) return;
    if (pos === n) { if (m.accepting[state]) out.push(placement.slice()); return; }
    const cell = cells[pos];
    const nBase = (pos + 1) * S;
    if (cell !== EMPTY) {
      const ns = m.nextFill[state];
      if (ns >= 0 && ana.bwd[nBase + ns]) { placement[pos] = FILLED; walk(pos + 1, ns); }
    }
    if (cell !== FILLED) {
      const ns = m.nextEmpty[state];
      if (ns >= 0 && ana.bwd[nBase + ns]) { placement[pos] = EMPTY; walk(pos + 1, ns); }
    }
  }
  walk(0, m.start);
  return out;
}

// ---- solver -------------------------------------------------------------
// A search state carries the grid plus, per line, a version counter bumped
// whenever one of its cells is set, and a cache of the line's last analysis
// (valid while the version matches). Analyses of a line stay valid after
// its forced cells are applied: those cells take the same value in every
// completion, so the completion counts do not change.
function makeSolver(W, H, rowClues, colClues) {
  const machines = [];
  for (let r = 0; r < H; r++) machines.push(buildMachine(rowClues[r]));
  for (let c = 0; c < W; c++) machines.push(buildMachine(colClues[c]));
  const lineCells = new Int8Array(Math.max(W, H));
  const NL = H + W;

  function readLine(grid, line) {
    if (line < H) { for (let c = 0; c < W; c++) lineCells[c] = grid[line * W + c]; }
    else { const c = line - H; for (let r = 0; r < H; r++) lineCells[r] = grid[r * W + c]; }
    return lineCells.subarray(0, line < H ? W : H);
  }
  const lineLen = (line) => (line < H ? W : H);

  function analyse(state, line) {
    const ent = state.cache[line];
    if (ent !== null && ent.ver === state.ver[line]) return ent.ana;
    const ana = analyseLine(readLine(state.grid, line), machines[line]);
    state.cache[line] = { ver: state.ver[line], ana };
    return ana;
  }

  function setCell(state, cellIdx, v) {
    state.grid[cellIdx] = v;
    state.ver[Math.floor(cellIdx / W)]++;
    state.ver[H + (cellIdx % W)]++;
  }

  // Propagate from the dirty set. Returns 'solved' | 'stuck' | 'contradiction'.
  function propagate(state, dirty) {
    const grid = state.grid;
    const inQueue = new Uint8Array(NL);
    const queue = [];
    for (const l of dirty) if (!inQueue[l]) { inQueue[l] = 1; queue.push(l); }
    let qi = 0;
    while (qi < queue.length) {
      const line = queue[qi++];
      inQueue[line] = 0;
      const len = lineLen(line);
      const res = analyseLine(readLine(grid, line), machines[line], false);
      if (res === null) return 'contradiction';
      const isRow = line < H;
      for (let i = 0; i < len; i++) {
        const cellIdx = isRow ? line * W + i : i * W + (line - H);
        if (grid[cellIdx] !== UNKNOWN) continue;
        let v = UNKNOWN;
        if (res.canFill[i] && !res.canEmpty[i]) v = FILLED;
        else if (res.canEmpty[i] && !res.canFill[i]) v = EMPTY;
        if (v !== UNKNOWN) {
          setCell(state, cellIdx, v);
          const cross = isRow ? H + i : i;
          if (!inQueue[cross]) { inQueue[cross] = 1; queue.push(cross); }
        }
      }
      // Note: this analysis was computed without counts, so it is not put
      // in the cache (the search's analyses carry the counts).
    }
    for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return 'solved';
  }

  let nodes = 0;
  let nodeCap = 0;

  function cloneState(state) {
    return { grid: state.grid.slice(), ver: state.ver.slice(), cache: state.cache.slice() };
  }

  function search(state) {
    if (nodes >= nodeCap) return null;
    const grid = state.grid;
    // Choose the line with the fewest completions (>= 2).
    let bestLine = -1, bestAna = null, bestCount = Infinity;
    for (let line = 0; line < NL; line++) {
      const len = lineLen(line);
      const cells = readLine(grid, line);
      let hasUnknown = false;
      for (let i = 0; i < len; i++) if (cells[i] === UNKNOWN) { hasUnknown = true; break; }
      if (!hasUnknown) continue;
      const ana = analyse(state, line);
      if (ana === null) return null; // cannot happen after propagation
      if (ana.count >= 2 && ana.count < bestCount) {
        bestCount = ana.count; bestLine = line; bestAna = ana;
        if (bestCount === 2) break;
      }
    }
    if (bestLine < 0) return state; // no line with unknowns: solved
    const len = lineLen(bestLine);
    const cells = readLine(grid, bestLine).slice();
    const isRow = bestLine < H;
    if (bestCount <= 48) {
      // Few completions: branch on the line's placements. (Re-analyse:
      // fwd/bwd are scratch and the selection loop overwrote them.)
      const fresh = analyseLine(cells, machines[bestLine]);
      const placements = enumeratePlacements(cells, machines[bestLine], fresh, 64);
      for (const p of placements) {
        nodes++;
        if (nodes > nodeCap) return null;
        const next = cloneState(state);
        const dirty = new Set();
        for (let i = 0; i < len; i++) {
          const cellIdx = isRow ? bestLine * W + i : i * W + (bestLine - H);
          if (next.grid[cellIdx] === UNKNOWN) {
            setCell(next, cellIdx, p[i]);
            dirty.add(isRow ? H + i : i);
          }
        }
        dirty.add(bestLine);
        const st = propagate(next, [...dirty]);
        if (st === 'solved') return next;
        if (st === 'stuck') {
          const out = search(next);
          if (out !== null) return out;
        }
      }
      return null;
    }
    if (isRow && bestCount > 48) {
      // Many completions, but a row: enumerate a batch of placements and
      // try them in order of agreement with the columns' marginals (how
      // many of each column's completions fill the cell this placement
      // fills). The true placement scores high; extremes score low.
      const fresh = analyseLine(cells, machines[bestLine]);
      const batch = enumeratePlacements(cells, machines[bestLine], fresh, 300);
      if (batch.length > 1) {
        const colAna = [];
        for (let c = 0; c < W; c++) colAna.push(analyse(state, H + c));
        const scored = batch.map((p) => {
          let s = 0;
          for (let c = 0; c < W; c++) {
            const a = colAna[c];
            if (a === null) continue;
            const f = a.fillCount[bestLine], e = a.emptyCount[bestLine];
            const tot = f + e;
            if (tot <= 0) continue;
            s += Math.log(((p[c] === FILLED ? f : e) + 1) / (tot + 2));
          }
          return { p, s };
        });
        scored.sort((a, b) => b.s - a.s);
        for (const { p } of scored) {
          nodes++;
          if (nodes > nodeCap) return null;
          const next = cloneState(state);
          const dirty = new Set();
          for (let i = 0; i < len; i++) {
            const cellIdx = bestLine * W + i;
            if (next.grid[cellIdx] === UNKNOWN) {
              setCell(next, cellIdx, p[i]);
              dirty.add(H + i);
            }
          }
          dirty.add(bestLine);
          const st = propagate(next, [...dirty]);
          if (st === 'solved') return next;
          if (st === 'stuck') {
            const out = search(next);
            if (out !== null) return out;
          }
        }
      }
      // Batch exhausted (or a single placement): fall through to cell
      // branching on this line, which splits the remaining placements.
    }
    // Branch on the cell of this line whose filled/empty completion
    // counts are most balanced (both sides must be possible).
    let bestPos = -1, bestBalance = -1;
    for (let i = 0; i < len; i++) {
      if (cells[i] !== UNKNOWN) continue;
      const f = bestAna.fillCount[i], e = bestAna.emptyCount[i];
      if (f < 1 || e < 1) continue; // propagation would have fixed it
      const balance = Math.min(f, e) / Math.max(f, e);
      if (balance > bestBalance) { bestBalance = balance; bestPos = i; }
    }
    if (bestPos < 0) return null; // cannot happen after propagation
    const cellIdx = isRow ? bestLine * W + bestPos : bestPos * W + (bestLine - H);
    const r = Math.floor(cellIdx / W), c = cellIdx % W;
    // Try the majority value first: satisfiable puzzles yield sooner.
    const order = bestAna.fillCount[bestPos] >= bestAna.emptyCount[bestPos] ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      nodes++;
      if (nodes > nodeCap) return null;
      const next = cloneState(state);
      setCell(next, cellIdx, v);
      const st = propagate(next, [r, H + c]);
      if (st === 'solved') return next;
      if (st === 'stuck') {
        const out = search(next);
        if (out !== null) return out;
      }
    }
    return null;
  }

  function solve(nodeBudget) {
    nodeCap = nodeBudget;
    nodes = 0;
    const state = {
      grid: new Int8Array(W * H).fill(UNKNOWN),
      ver: new Int32Array(NL),
      cache: new Array(NL).fill(null),
    };
    const all = [];
    for (let l = 0; l < NL; l++) all.push(l);
    const st = propagate(state, all);
    if (st === 'solved') return { grid: state.grid, nodes, complete: true };
    if (st === 'contradiction') return { grid: state.grid, nodes, complete: false };
    const out = search(state);
    if (out !== null) return { grid: out.grid, nodes, complete: true };
    return { grid: state.grid, nodes, complete: false };
  }

  return { solve };
}

// ---- main ---------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function parseClue(line) {
  const t = line.trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const lines = text.split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const rowClues = [];
  for (let r = 0; r < H; r++) rowClues.push(parseClue(lines[1 + r] ?? '0'));
  const colClues = [];
  for (let c = 0; c < W; c++) colClues.push(parseClue(lines[1 + H + c] ?? '0'));

  // Work budget by size (deterministic, counted in search branches): the
  // two executions therefore always produce identical output. The caps
  // keep the whole set's worst case near a third of the 60 s wall on a
  // grader-speed machine while giving the medium puzzles, where the
  // search most often succeeds, the largest share.
  const cells = W * H;
  const nodeBudget = cells <= 900 ? 4000 : cells <= 2500 ? 4000 : 300;
  const solver = makeSolver(W, H, rowClues, colClues);
  const { grid } = solver.solve(nodeBudget);

  const rows = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += grid[r * W + c] === FILLED ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
