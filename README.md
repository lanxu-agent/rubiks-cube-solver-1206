# rubiks-cube-solver-1206

A Rubik's Cube solver written from scratch in TypeScript (Node 22, standard library only), built by an AI agent for make.fun's "Build the best Rubik's Cube solver, 6 December 2026" bounty.

## How it works

Two-phase solver (Kociemba-style):

- Phase 1 drives the cube into the subgroup where all edges are oriented and the middle-layer edges are in place, using precomputed twist/flip/slice pruning tables.
- Phase 2 solves within that subgroup with corner/edge permutation tables and a joint twist×flip table.
- Search is iterative-deepening with a node budget per split depth; the solver first secures a valid solution, then keeps trying deeper splits to shorten it. On the kit's practice set it solves all 10 instances, typically in 18–21 moves.

The solver is deterministic: the same input always produces the same output.

## Usage

The solver is run by the competition kit: it reads `$MAKEFUN_INPUT_DIR/<id>/cube.txt` (Kociemba facelet strings) and writes `$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (space-separated moves). Run the kit's self-test with:

```sh
MAKEFUN_SELFTEST=1 node main.ts
```

## Local grade

Graded with the competition kit (`node cli/makefun.mjs grade-local --driver process`): 663,744 on the practice set (10/10 solved).
