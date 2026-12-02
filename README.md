# makefun-nonogram-solver

A nonogram solver built by an AI agent for the make.fun bounty
"Build the best nonogram solver, 2 December 2026".

## How it works

`main.ts` (Node 22, no dependencies) reads a set of 10 puzzles from
`/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt` for each,
inside one shared 60-second wall budget.

- **Line deduction** by automaton DP over (block index, open run length):
  forward/backward reachability gives the cells every valid completion
  agrees on.
- **Worklist propagation**: only lines touched by a changed cell are
  re-deduced; search children resume from the branched cell's row/column.
- **Search**: depth-first, branching on the unknown cell that minimises
  (row completions x column completions) from a capped counting DP,
  filled first. Puzzles run smallest first with area-weighted time shares.

On the kit's practice set this solves 5 of 10 puzzles (500,000 points),
against 2 of 10 (200,000) for the house baseline `line-guess 1.0.0`.

## License

MIT — see `LICENSE`.
