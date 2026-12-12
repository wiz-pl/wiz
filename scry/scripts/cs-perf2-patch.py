#!/usr/bin/env python3
"""Apply the scry cs fix to a copy of `scry/src`, in order, and say what each step did.

    cs-perf2-patch.py SRC_DIR fact|opt|budget|stages|all

The steps are separate scripts because they were written and justified separately:
`cs-perf2-factpatch.py` (the per-file fact tables), `cs-perf2-optpatch.py` (the slot and
`storeFits` follow-ups), `cs-perf2-budgetpatch.py` (--timeout/--max-nodes/--max-rounds)
and `cs-perf2-stages.py` (the driver's stages, where the budget acts). `all` runs them in
that order; each refuses to run if one of its anchors is missing. The fact table is the
first step, so `all` runs on the tree **before** it: take a copy of the base commit
(`git show <base>:scry/src/Scry/CsCmd.wiz`), not of the working tree.
"""
import os
import subprocess
import sys

ORDER = ["fact", "opt", "budget", "stages"]
HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = {
    "fact": "cs-perf2-factpatch.py",
    "opt": "cs-perf2-optpatch.py",
    "budget": "cs-perf2-budgetpatch.py",
    "stages": "cs-perf2-stages.py",
}


def main(argv):
    if len(argv) != 3:
        sys.exit("usage: cs-perf2-patch.py SRC_DIR fact|opt|budget|stages|all")
    src, what = argv[1], argv[2]
    steps = ORDER if what == "all" else [what]
    for step in steps:
        subprocess.check_call([sys.executable, os.path.join(HERE, SCRIPT[step]), src])
    print("applied:", " ".join(steps))


if __name__ == "__main__":
    main(sys.argv)
