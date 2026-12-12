#!/usr/bin/env python3
"""Catch, before a heavy build, two of the mistakes that have each cost one:

1. **undefined names** — a name the build's copy writes but no `selfhost/*.wiz` declares
   (`unknown identifier: did you mean …`);
2. **declaration order** — in one file, a `def` body that names a definition declared
   *later* (`Frontend.wiz` and `Cli.wiz` have no forward references outside `mutual`).

**Its limits matter as much as what it checks.** It is lookup and order only. It does
not check argument counts or order: a declaration's arity is not reliably recoverable
from the source without a parser (a returning function type such as
`List String → String → Bool` is indistinguishable from parameters, and a declaration
can run over several lines), so an attempt at an arity check here reported ~1 000 false
positives on this tree and was dropped. A *value* applied to arguments
(`function expected`), and a call with the right arguments in the wrong order (a type
mismatch, which Wiz prints *without* "expected X, got Y"), are also invisible here.
It complements a build; it does not replace one. Three of the six builds this lane lost
were of those kinds.
The list of names to check is `selfhost/DryCheck.input` (one identifier per line); the
call-graph edges that cross files or must be ordered are not modelable from the sources
alone, so (2) is reported only for a name used in a file *before its own declaration in
that file*, and a use that is only declared in a later file is reported by (1) instead.

`grail build selfhost-compiler` reports these too, but only after a full Lean compile and
the generated `checker.wiz`: this runs in a second.

usage
  scripts/check-selfhost-dry.py [ROOT]            check ROOT (default `.`)
  scripts/check-selfhost-dry.py --write-input ROOT  rebuild DryCheck.input from a build
                                                     log on stdin (`unknown identifier 'X'`)
exit status: 0 clean, 1 a problem, 2 usage.
"""
from __future__ import annotations

import glob
import os
import re
import sys

def files(root: str) -> list[str]:
    """The selfhost sources a build sees: every `.wiz` under `selfhost/`. (This was the
    monolith's eight names; a module added or renamed — the split's `Inductive.wiz`,
    `Elab.wiz`, `Ir.wiz`, … and `Backend.wiz`'s retirement — silently fell out of the
    check, so the list is derived now.)"""
    return sorted(os.path.basename(p) for p in glob.glob(f"{root}/selfhost/*.wiz"))

# `def`-like declaration heads at the start of a line
DECL = re.compile(r"^(?:partial )?(?:def|inductive|structure|class|axiom|opaque|external)\s+([A-Za-z_][\w'.]*)")
# words that look like identifiers but are not names
WORDS = {
    "let", "if", "then", "else", "match", "with", "fun", "do", "by", "namespace", "end",
    "open", "private", "partial", "def", "inductive", "structure", "class", "instance",
    "axiom", "extern", "syntax", "macro", "infixl", "infixr", "infix", "notation",
    "attribute", "section", "variable", "mutual", "import", "export", "in", "at", "from",
    "where", "have", "show", "unfold", "simp", "rw", "apply", "exact", "intro", "rfl",
    "calc", "obtain", "suffices",
}


def strip(s: str) -> str:
    """Drop block comments, line comments and string literals, keeping line structure."""
    out = []
    i, n = 0, len(s)
    while i < n:
        if s.startswith("/-", i):
            j = s.find("-/", i + 2)
            if j < 0:
                i = n
            else:
                out.append("\n" * s.count("\n", i, j))
                i = j + 2
        elif s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
        elif s[i] == '"':
            i += 1
            while i < n and s[i] != '"':
                i += 2 if s[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def declared(root: str, fs: list[str]):
    """name -> (file, line), the first declaration of each name."""
    d = {}
    for f in fs:
        try:
            text = strip(open(f"{root}/selfhost/{f}").read())
        except FileNotFoundError:
            continue
        for i, line in enumerate(text.split("\n")):
            m = DECL.match(line)
            if m:
                d.setdefault(m.group(1), (f, i))
    return d


def mutual_blocks(root: str, fs: list[str]):
    """{(file, line) -> in a social `mutual` block} — a name may be used there in any order."""
    inside = {}
    for f in fs:
        try:
            text = strip(open(f"{root}/selfhost/{f}").read())
        except FileNotFoundError:
            continue
        stack = []
        for i, line in enumerate(text.split("\n")):
            s = line.strip()
            if s == "mutual":
                stack.append(i)
            elif s == "end" and stack:
                a = stack.pop()
                for k in range(a, i + 1):
                    inside[(f, k)] = True
    return inside


def check_order(root: str, fs: list[str], d) -> list[str]:
    """In one file, a body naming a definition of the same file declared later."""
    fs_used = fs
    inside = mutual_blocks(root, fs)
    problems = []
    for f in fs:
        try:
            text = strip(open(f"{root}/selfhost/{f}").read())
        except FileNotFoundError:
            continue
        lines = text.split("\n")
        cur = None
        data = False
        for i, line in enumerate(lines):
            m = DECL.match(line)
            if m:
                cur = m.group(1)
                data = line.lstrip().startswith(("inductive", "structure"))
                continue
            if line.startswith("  |") or line.startswith("\t|"):
                # a constructor line of `cur`'s data declaration: not a use
                continue
            if cur is None or inside.get((f, i)) or data:
                continue
            for w in re.finditer(r"(?<![\w'.])([a-z_][\w'.]*)", line):
                n = w.group(1)
                if n in WORDS or n not in d:
                    continue
                nf, nl = d[n]
                if nf == f and nl > i:
                    # a name declared later in the same file, used outside `mutual`
                    problems.append(f"{f}:{i + 1}: `{cur}` uses `{n}` before its declaration at {f}:{nl + 1}")
                    break
        problems = problems[-200:]
    return problems


def main() -> int:
    args = [a for a in sys.argv[1:]]
    if "--write-input" in args:
        names = sorted(set(re.findall(r"unknown identifier '([^']+)'", sys.stdin.read())))
        root = args[-1] if args[-1] != "--write-input" else "."
        open(f"{root}/selfhost/DryCheck.input", "w").write("\n".join(names) + "\n")
        print(f"wrote {root}/selfhost/DryCheck.input: {len(names)} name(s)")
        return 0
    root = args[0] if args and not args[0].startswith("--") else "."
    try:
        wanted = [l.strip() for l in open(f"{root}/selfhost/DryCheck.input") if l.strip() and not l.startswith("#")]
    except FileNotFoundError:
        print(f"{root}/selfhost/DryCheck.input is missing; run --write-input on a build log", file=sys.stderr)
        return 2
    fs = files(root)
    d = declared(root, fs)
    missing = [w for w in wanted if w not in d]
    order = check_order(root, fs, d)
    for w in wanted:
        loc = "NOT DECLARED" if w in missing else f"{d[w][0]}:{d[w][1] + 1}"
        print(f"{w:28} {loc}")
    for p in order:
        print(f"ORDER  {p}")
    print(f"{len(wanted)} name(s), {len(missing)} not declared, {len(order)} order problem(s)")
    return 1 if (missing or order) else 0


if __name__ == "__main__":
    sys.exit(main())
