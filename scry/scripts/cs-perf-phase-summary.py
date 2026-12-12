#!/usr/bin/env python3
"""Sum a run's `PHASE <name> <ms>` lines (from `cs-perf-phase-patch.py`'s build).

    cs-perf-phase-summary.py < log-with-PHASE-lines
"""
import collections
import sys

tot = collections.Counter()
cnt = collections.Counter()
nodes = []
for line in sys.stdin:
    parts = line.split()
    if len(parts) < 4 or parts[0] != "PHASE":
        continue
    name = parts[1]
    if name == "node":
        nodes.append((parts[2], int(parts[3])))
        continue
    tot[name] += int(parts[3])
    cnt[name] += 1
tsum = sum(tot.values())
print(f"{'phase':10s} {'runs':>5s} {'ms':>9s} {'% of instrumented':>10s}")
for name, ms in tot.most_common():
    print(f"{name:10s} {cnt[name]:5d} {ms:9d} {100.0 * ms / max(tsum, 1):9.1f}%")
print(f"total instrumented: {tsum} ms over {sum(cnt.values())} phase events")
if nodes:
    ns = [n for _, n in nodes]
    ns.sort()
    print(f"nodes per file: files {len(ns)} min {ns[0]} median {ns[len(ns) // 2]} "
          f"max {ns[-1]} total {sum(ns)}")
