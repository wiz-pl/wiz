#!/usr/bin/env python3
"""Delta-debug a Wiz source against the selfhost checker.

Repeatedly remove top-level chunks (declarations, comments, commands) and keep a removal
when the checker still prints the chosen marker. The result is a smaller file with the
same failure, which makes every later diagnostic cheaper.

Usage:
  delta-wiz.py --checker PATH --lib DIR --input FILE --marker TEXT [--out FILE]

The checker reads `input.wiz` from its working directory (`-I DIR` locates the library),
so each trial runs in a fresh temporary directory.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

DECL = re.compile(
    r"^(def |theorem |lemma |axiom |inductive |structure |class |instance |coinductive |"
    r"mutual\b|namespace\b|section\b|end\b|open |attribute |syntax|macro_rules|notation|"
    r"infix|prefix|postfix|declare_syntax_cat|import |#|@\[|set_option |local )"
)


def chunks(lines):
    """Split a file into top-level chunks: a declaration start and everything up to the
    next one. Leading doc comments attach to the following declaration."""
    starts = []
    pending_doc = None
    for i, line in enumerate(lines):
        if line.startswith("/--") or line.startswith("--"):
            if pending_doc is None:
                pending_doc = i
            continue
        if DECL.match(line):
            starts.append(pending_doc if pending_doc is not None else i)
            pending_doc = None
        elif line.strip() == "":
            # blank lines do not end a chunk; a doc comment block may be followed by one
            continue
        else:
            # a continuation line: it belongs to the current chunk
            if starts and pending_doc is None:
                continue
    starts.append(len(lines))
    # deduplicate/normalise
    out = []
    for i, s in enumerate(starts[:-1]):
        e = starts[i + 1]
        if e > s:
            out.append((s, e))
    return out


def run(checker, lib, text):
    d = tempfile.mkdtemp(prefix="delta-wiz.")
    try:
        with open(os.path.join(d, "input.wiz"), "w") as f:
            f.write(text)
        try:
            r = subprocess.run(
                [checker, "-I", lib],
                cwd=d,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=60,
            )
        except subprocess.TimeoutExpired:
            return ""
        return r.stdout.decode("utf-8", "replace")
    finally:
        shutil.rmtree(d, ignore_errors=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", required=True)
    ap.add_argument("--lib", required=True)
    ap.add_argument("--input", required=True)
    ap.add_argument("--marker", required=True)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()

    text = open(args.input).read()
    lines = text.split("\n")
    if args.marker not in run(args.checker, args.lib, text):
        sys.exit(f"the marker is not present in the original input: {args.marker!r}")

    changed = True
    rounds = 0
    while changed:
        changed = False
        rounds += 1
        cs = chunks(lines)
        for i, (s, e) in enumerate(cs):
            trial = lines[:s] + lines[e:]
            cand = "\n".join(trial)
            out = run(args.checker, args.lib, cand)
            if args.marker in out:
                lines = trial
                changed = True
                print(f"round {rounds}: removed lines {s + 1}..{e}", file=sys.stderr)
                break
        if not changed:
            print(f"no more removals after {rounds} rounds", file=sys.stderr)
    result = "\n".join(lines)
    if args.out:
        open(args.out, "w").write(result)
        print(f"wrote {args.out} ({len(result.splitlines())} lines)", file=sys.stderr)
    else:
        sys.stdout.write(result)


if __name__ == "__main__":
    main()
