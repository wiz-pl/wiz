#!/usr/bin/env python3
"""The self-hosted toolchain's module lists, derived from `Wiz/Selfhost.lean`.

`Wiz/Selfhost.lean` is the one source of truth: `frontendFiles`, `backendFiles`,
`tableFiles`, `checkEntryFiles`, `driverFiles`, `mainFiles`, `checkerFiles` and
`compilerFiles`.  The bench harnesses used to keep hand copies of the checker's list
(one even said "must match `Selfhost.checkerFiles`" and had already drifted in order),
which is the manual-table defect: a new module had to be added in three places.

This module parses the definitions — literal `List String`s and `++` chains of the
names — so the callers read the same list the generator does.  If a definition stops
being a literal/`++` expression this raises instead of guessing, which is what the
`--print` self-check is for.

    scripts/selfhost_files.py                 # every list, with its length
    scripts/selfhost_files.py --print NAME    # one list, one path per line
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "Wiz" / "Selfhost.lean"

# `def name : List String := <expr>`; the expression is a literal list or a `++` chain
# of names/lists.  A definition ends at the next `def`, and the expression itself at the
# first blank line (the doc comments that follow are not part of it).
_DEF = re.compile(r"^def (\w+) : List String :=\s*", re.M)
_TOK = re.compile(r'"(?:[^"\\]|\\.)*"|\[|\]|\+\+|[A-Za-z_][A-Za-z0-9_]*')


def _definitions(text: str):
    # Full-line comments carry no definition; drop them so a commented `def` cannot
    # start one.
    kept = [l for l in text.splitlines() if not l.lstrip().startswith("--")]
    text = "\n".join(kept)
    matches = list(_DEF.finditer(text))
    for i, m in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(text)
        expr = text[m.end():end]
        # the definition's own lines: up to the blank line before the next doc comment
        expr = expr.split("\n\n", 1)[0]
        yield m.group(1), expr


def _eval(expr: str, env: dict):
    toks = _TOK.findall(expr)
    pos = 0

    def atom():
        nonlocal pos
        if pos >= len(toks):
            raise ValueError(f"unexpected end of expression: {expr!r}")
        t = toks[pos]
        pos += 1
        if t == "[":
            out = []
            while True:
                if pos >= len(toks):
                    raise ValueError(f"unterminated list: {expr!r}")
                s = toks[pos]
                pos += 1
                if s == "]":
                    return out
                out.append(json.loads(s))
        if t in env:
            return env[t]
        raise ValueError(f"unknown name {t!r} in {expr!r}")

    out = atom()
    while pos < len(toks) and toks[pos] == "++":
        pos += 1
        out = out + atom()
    if pos != len(toks):
        raise ValueError(f"trailing tokens {toks[pos:]!r} in {expr!r}")
    return out


def lists(lean: Path = LEAN) -> dict:
    """Every `List String` definition in `Wiz/Selfhost.lean`, resolved by name."""
    env: dict = {}
    pending = list(_definitions(lean.read_text()))
    # Resolve in file order; a name not yet defined is retried after the pass (the
    # definitions are ordered, but a reorder must not silently stop this working).
    while pending:
        rest = []
        progressed = False
        for name, expr in pending:
            try:
                env[name] = _eval(expr, env)
                progressed = True
            except ValueError:
                rest.append((name, expr))
        if not progressed:
            raise ValueError("cannot resolve: " + ", ".join(n for n, _ in rest))
        pending = rest
    return env


def files(name: str, lean: Path = LEAN) -> list:
    """The list `name` (`checkerFiles`, `frontendFiles`, …), in order."""
    env = lists(lean)
    if name not in env:
        raise KeyError(f"{name!r} is not a List String in {lean} (have: {', '.join(env)})")
    return env[name]


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--print":
        for p in files(sys.argv[2]):
            print(p)
    elif len(sys.argv) == 1:
        env = lists()
        for name, value in env.items():
            print(f"{name}: {len(value)} file(s)")
    else:
        print("usage: selfhost_files.py [--print NAME]", file=sys.stderr)
        sys.exit(2)
