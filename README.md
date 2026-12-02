# makefun-nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/jis987/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/jis987/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

**A nonogram (paint-by-numbers) solver in a single dependency-free TypeScript file.** It answers a whole set of 10 puzzles in one run, in about 16 seconds. Practice set score: **500,000 / 1,000,000** (5/10 solved — the two small tiers and one mid-size puzzle — verified by the kit's own grader; house baseline line-guess 1.0.0 scores 200,000 on the same set).

## How it works

`main.ts` is self-contained (Node 22, no dependencies, no network, no clock reads). Every budget is counted in work, never in wall-clock time, so two runs write byte-identical output:

- **Exact line solving.** For each row and column, a forward/backward placement DP over the clues computes which cells can be filled and which can be empty; cells forced in every completion are set. Lines are re-solved incrementally — only lines crossing a changed cell go back on the queue — until a fixpoint.
- **Trial phase.** The most constrained line (fewest unknowns, then fewest completions) has every completion run through propagation: contradicting completions are eliminated, the survivors are ranked by how many cells their propagation forces, and the cells all survivors agree on are forced in the parent grid. A lone survivor is applied as a forced move.
- **Cell probing (root only).** At the opening position, each unknown cell of the most constrained line is tried both ways; a contradiction on one side forces the other value.
- **Deterministic depth-first search.** Branches run over the trial-ranked completions, best yield first, falling back to single-cell branching when a line has too many completions to enumerate. A per-puzzle work budget (100,000 line solves) bounds the search; any puzzle left unsolved still gets a well-formed grid, so every instance counts as answered.

The solver was verified against brute force on 3,000 random lines (deduction, completion counting and completion enumeration all match exactly) and on 30 random small puzzles (every output satisfies its clues).

## Run it

```sh
mkdir -p /input /output
# put one puzzle.txt per instance under /input/i001 … /input/i010
node main.ts
# answers land in /output/<id>/solution.txt
```

`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override `/input` / `/output` when set (the kit's local grader uses them).

## Layout

- `main.ts` — the whole solver (entrypoint, run as `node /bot/main.ts`)
- `.makefun/owner.json` — wallet proof for the make.fun entry
- `LICENSE` — MIT
