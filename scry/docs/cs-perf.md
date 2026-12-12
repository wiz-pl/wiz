# cs-perf2: `scry cs` on a big tree
`scry cs` (the C# tree driver) is superlinear in the size of the tree it is given, and had
no `--timeout` and no `--max-nodes`, so a big tree ran without bound and printed nothing.
This note is the evidence: what was measured, how, what the hot path is, what was changed
and what the numbers say after.

## The report, on one machine, same files (the lane's brief)

| .cs files | wall |
|---|---|
| 5 (fixture dir) | seconds |
| 16 (a contract-reference project) | seconds, 127 functions |
| 40 | **165 s, killed** |
| 80 | **> 600 s, timeout** |
| 283 | **> 900 s, timeout** |

(Numbers only: the tree these came from is private. The controlled corpus below is
generated, so the same curve is reproducible from this repo.)

## How it was measured

`scry/scripts/cs-perf-corpus.py` writes N files of constant shape (a class with properties,
method chains, a helper class, a loop, a branch and one `Process.Start` sink that a parameter
reaches), so doubling N doubles the program and leaves every file's size alone.
`scry/scripts/cs-perf-bench.py` times `scry cs --bundle` (the heaviest mode: it keeps each
file's CST and writes the reader's `ast` rows) on each size, with a hard timeout so a hang
is a data point.

Attribution is by instrumentation, in scratch copies, never in the worktree:

* `cs-perf-phase-patch.py` — `PHASE <name> <ms>` per phase (`read`, `parse`, `lower`,
  `taint`, `facts`, `bundle`, `report`), each at its own call site;
* `cs-perf2-phase2.py` — `PHASE2 <name> <ms>` for each step of the merged-program pass
  (`resolve`, `pt-solve`, `pt-table`, `graph`, `plans`, one line per summary round,
  `results`, `analyses`) and for `origins` and the finding rows.

One heavy job runs both (`scry/scripts/cs-perf2-run.sh`): the table of the before build, its
phase lines, the table of the after build and its phase lines — same node, same corpora,
same toolchain.

## The hot path

| size | before | after | where the before time went | where the after time goes |
|---|---|---|---|---|
| … | … | … | … | … |

## What changed

1. `Scry.Cs.factsOf` (`scry/src/Scry/CsCmd.wiz`) tabulates each file's `ast` columns once
   instead of per node: one pass over the text (`Scry.Cs.UnitTable`), one pass over the
   nodes in id order (depth, span), the sibling slot from `nextSib`, and a cap that keeps
   the shallow levels whole and takes the threshold level in id order. The old path asked
   `unitOfByte` (a `String.chars` walk of the file, twice), `nodeDepth` (one `parentOf` per
   ancestor), `nodeSlot` (the parent's whole child list) and `nodeTitle`
   (`EditorModel.index text` on the whole text) for every node, then sorted every node's
   key into a list — O(nodes²) on a big file.
2. `storeFits` computes the text's UTF-8 size once instead of once per node.
3. `scry cs` gains the C path's budget contract: `--timeout` (default 900 s),
   `--max-nodes` (default 2 000 000 per file), `--max-rounds`, `--progress`. A file over
   the cap is a `scry/budget/max-nodes` row and is not lowered (the rest of the tree is);
   an expired timeout is a `scry/budget/timeout` row and exit 2; a capped fixpoint adds
   `scry/budget/points-to-incomplete` / `scry/budget/summaries-incomplete`.

## What is not explained

To be filled from the tables: whether the merged-program pass still grows faster than the
program (and where), and anything the phase lines contradict.

## Not verified

The tree change is the fact-table rewrite and its two O(1)-per-node follow-ups
(`cs-perf2-factpatch.py`, `cs-perf2-optpatch.py`); the budget contract
(`cs-perf2-budgetpatch.py`, `cs-perf2-stages.py`) goes in as a tree change too once the
oracle test and the budget test have run. `tests/cs-ast-facts.wiz` (the old per-node walk
as an oracle on hand-built stores, including an unplaceable node and a tree deeper than
the old depth bound) and `tests/cs-budget.wiz` (the flags' statuses and rows) are the
acceptance for both.
