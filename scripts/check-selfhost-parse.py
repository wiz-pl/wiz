#!/usr/bin/env python3
"""Check self-hosted sources against the *self-hosted* parser, without a group run.

The Lean host accepts constructs that the self-hosted frontend does not parse. `.lake`
therefore says nothing about them: a build of `selfhost/` can be green while the
self-hosted frontend cannot read its own sources. Four such divergences cost a lane six
heavy jobs to rediscover one at a time (2026-11-25, `sh-dispatch`):

  1. `structure K where\\n  (f : …)`      brace-parenthesised fields — the selfhost reads
                                          only `f : T`
  2. `.mk f k` / named fields            a structure's `mk` wants its field count, so a
                                          two-field record cannot be built with the shorthand
  3. matching a pair with `.mk k f`      pairs are matched `(k, f)`
  4. `(.cons …\\n    .nil)`               a `.nil` line that closes a leading `)` is read as
                                          a new command — write the list `[ … ]` instead

This script runs the cheap half of that loop: compose the self-hosted checker's program
(`tests --selfhost-source checker`) and build it with `wiz build`. ~4 minutes, versus a
90-minute `=selfhost` group run, and it fails on the parse error rather than far downstream.

It needs a built `tests` and `wiz`, so run it through `heavy`, not on the controller: the
binaries `--sshfs` copies back were linked against the node's glibc and may not execute
here at all.

  /workspace/wiz-tools/heavy --sshfs --exclude=win3 --hurr-durr-i-am-smart \\
      --mem 6G --cpus 3 --timeout 3600 -- python3 scripts/check-selfhost-parse.py

Exit status: 0 when the self-hosted frontend parses its own sources, 1 when it rejects
them, and 2 when it could not be checked at all (so "not checked" is never a pass).
"""
import os
import subprocess
import sys
import tempfile


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def main() -> int:
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    tests = os.path.join(root, ".lake", "build", "bin", "tests")
    wiz = os.path.join(root, ".lake", "build", "bin", "wiz")

    for p in (tests, wiz):
        if not os.path.exists(p):
            print(f"check-selfhost-parse: {p} is missing; build it first "
                  f"(`lake build wiz tests`)", file=sys.stderr)
            return 2
        # A binary copied back from a node by `heavy --sshfs` can exist and still be
        # unrunnable here, because its ELF interpreter is a glibc the controller's store
        # does not have. Report that plainly: "cannot run" must not look like "checked and
        # passed", and it must not look like a failure of the sources.
        try:
            subprocess.run([p, "--version"], capture_output=True, timeout=120)
        except OSError as e:
            print(f"check-selfhost-parse: cannot execute {p} ({e}). Run this through "
                  f"`heavy` rather than on the controller.", file=sys.stderr)
            return 2

    print("composing the self-hosted checker's program ...")
    src = run([tests, "--selfhost-source", "checker"])
    if src.returncode != 0:
        print("check-selfhost-parse: --selfhost-source failed", file=sys.stderr)
        print(src.stderr[-4000:], file=sys.stderr)
        return 2

    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "checker.wiz")
        with open(f, "w") as h:
            h.write(src.stdout)
        lines = src.stdout.count("\n")
        print(f"composed {lines} lines; building it with the self-hosted frontend ...")
        built = run([wiz, "build", f], cwd=d)
        if built.returncode == 0:
            print(f"check-selfhost-parse: OK ({lines} lines parse as the self-hosted "
                  f"frontend would read them)")
            return 0
        # the FIRST error is the actionable one: the rest are usually its desync
        errs = [l for l in (built.stdout + built.stderr).splitlines() if "error" in l]
        print("check-selfhost-parse: the self-hosted parser rejected its own sources",
              file=sys.stderr)
        for l in errs[:8]:
            print("  " + l.strip(), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
