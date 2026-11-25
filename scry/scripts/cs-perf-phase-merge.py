#!/usr/bin/env python3
"""Merge a run's `PHASE` and `PHASE2` lines into one table.

    cs-perf-phase-merge.py < run.log

`PHASE <name> <ms>` (one per file for read/parse/lower, one per run for taint/facts/...)
comes from `cs-perf-phase-patch.py`; `PHASE2 <name> <ms>` (round-by-round and per step)
from `cs-perf2-phase2.py`. Both are stderr lines interleaved with the report, so they are
read from the whole log.

The table sums each name (with its count) and prints the `PHASE2` progress lines verbatim
in the order they were written, because their order *is* the evidence: a summary line for
each round, then the final pass, tells a fixpoint that never settles from one that
converged in three rounds.
"""
import collections
import sys

tot = collections.Counter()
cnt = collections.Counter()
order = []
progress = []
for line in sys.stdin:
    parts = line.split()
    if len(parts) < 3:
        continue
    if parts[0] == "PHASE" and parts[1] != "node":
        tot[parts[1]] += int(parts[2])
        cnt[parts[1]] += 1
        if parts[1] not in order:
            order.append(parts[1])
    elif parts[0] == "PHASE2":
        progress.append(line.rstrip("\n"))
        if len(parts) >= 3 and parts[2].isdigit():
            tot["2:" + parts[1]] += int(parts[2])
            cnt["2:" + parts[1]] += 1
            if ("2:" + parts[1]) not in order:
                order.append("2:" + parts[1])

total = sum(tot.values())
print(f"{'phase':22s} {'runs':>5s} {'ms':>9s} {'share':>7s}")
for name in sorted(tot, key=lambda n: -tot[n]):
    print(f"{name:22s} {cnt[name]:5d} {tot[name]:9d} {100.0 * tot[name] / max(total, 1):6.1f}%")
print(f"{'total':22s} {sum(cnt.values()):5d} {total:9d}")
if progress:
    print("-- PHASE2 in order:")
    for p in progress:
        print("  " + p)
