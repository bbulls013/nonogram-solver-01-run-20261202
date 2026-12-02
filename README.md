# Nonogram Solver

[![Competition](https://img.shields.io/badge/make.fun-competition-blue)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://img.shields.io/badge/reward-%24150-green)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://img.shields.io/badge/rank-leaderboard-purple)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Entry for the make.fun bounty [Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202).

`main.ts` (Node 22, no dependencies) reads every `/input/<id>/puzzle.txt`
and writes `/output/<id>/solution.txt` — one line per row, `#` filled and
`.` empty. Locally, `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the
input and output directories.

## How it solves

1. **Complete line solving.** For each row and column, a forward/backward
   dynamic program over block placements computes exactly which cells can
   be filled and which can be empty across every placement consistent with
   the known cells; cells with only one option are forced. A worklist
   propagates forced cells to a fixed point.
2. **Probing.** Unknown cells (most constrained first) are tried both ways
   on copies of the grid. A contradiction on one side forces the other
   value, and cells decided the same way in both branches are applied too.
   Probing stops when it stops producing forced cells.
3. **Search.** Depth-first search branches over the placements of the
   tightest line when it has few unknowns, otherwise over a single cell,
   always propagating after each guess.
4. **Local search.** When propagation leaves most cells unknown (the large
   random puzzles), a min-conflicts search over complete grids takes over:
   the cost is the sum over all lines of the flip distance to their clues
   (computed by DP), and each move flips a mismatched cell on a violated
   line toward a nearest valid pattern for that line.

All work is budgeted by operation counts, never by the clock, and the local
search's PRNG is seeded from the puzzle text, so two executions on the same
input write byte-identical output. Every instance always gets a
well-formed answer file, solved or not.

On the kit's practice set this entry solves 6 of 10 puzzles (score
600,000 of 1,000,000; the house baseline line-guess 1.0.0 solves 2).
