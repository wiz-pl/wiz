#!/usr/bin/env python3
"""The self-hosted toolchain's module lists, derived from `Wiz/Selfhost.lean`.

`Wiz/Selfhost.lean` is the one source of truth: `frontendFiles`, `backendFiles`,
`tableFiles`, `driverFiles`, `mainFiles`, `checkerFiles` (now the compiler's list) and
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


def source(name: str, lib_root: str = "", wiz_version: str = "bench",
           toolchain_id: str = "bench", lean: Path = LEAN) -> str:
    """The program `Selfhost.compilerSource` writes: the preamble it injects, then `name`.

    The benches build the self-hosted program themselves (with the `wiz` under test), and
    used to concatenate the modules with a hand copy of the preamble — which went stale
    when `defaultLibRoot`/`wizVersion`/`toolchainId` were added, so the program did not
    build. The values are the bench's own (`bench` as the version and toolchain id); only
    the *names* are load-bearing, and they are checked against `compilerSource` here.
    """
    env = lists(lean)
    if name not in env:
        raise KeyError(f"{name!r} is not a List String in {lean}")
    text = (lean.read_text(encoding="utf-8"))
    body = text[text.index("def compilerSource"):]
    for injected in ("defaultLibRoot", "wizVersion", "toolchainId"):
        if f'"def {injected} :' not in body:
            raise ValueError(
                f"`compilerSource` does not inject `{injected}` any more; "
                "update selfhost_files.source() with it")
    parts = []
    for path in env[name]:
        with open(lean.parent.parent / path, encoding="utf-8") as f:
            parts.append("\n".join(l for l in f.read().split("\n")
                                   if not l.startswith("import")))
    return ("import IO\nimport Std\nimport Sys\n"
            f'def defaultLibRoot : String := "{lib_root}"\n'
            f'def wizVersion : String := "{wiz_version}"\n'
            f'def toolchainId : String := "{toolchain_id}"\n'
            + "\n".join(parts))


# (`def` alone missed the `inductive TClass` collision of 2026-12-01: the old pattern
# required `def` after an optional `inductive `/`structure ` prefix, so an `inductive`
# *declaration* never matched. Every top-level defining form is listed, with the
# modifiers a declaration may carry.)
_DECL = re.compile(
    r"(?m)^(?:partial |private |sealed |local )*"
    r"(?:inductive|structure|def|abbrev|axiom|opaque) "
    r"([A-Za-z_][A-Za-z0-9_'.]*)")


def duplicates(name: str = "compilerFiles", lean: Path = LEAN) -> list:
    """Top-level names the generated program declares twice (the same name in two files).

    Wiz has one namespace: a definition that a move put into two files fails to
    elaborate with `... has already been declared`, and a *stale* copy in an earlier file
    fails with `unknown identifier` at every use that needs a later definition. Both
    happened while moving the tactic runner; this is the check that names the pair.
    """
    text = source(name, lean=lean)
    seen: dict = {}
    for m in _DECL.finditer(text):
        seen.setdefault(m.group(1), []).append(text.count("\n", 0, m.start()) + 1)
    return [(n, ls) for n, ls in seen.items() if len(ls) > 1]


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
    elif len(sys.argv) == 2 and sys.argv[1] == "--dups":
        dups = duplicates()
        for n, ls in dups:
            print(f"{n}: generated lines {', '.join(map(str, ls))}")
        sys.exit(1 if dups else 0)
    elif len(sys.argv) == 1:
        env = lists()
        for name, value in env.items():
            print(f"{name}: {len(value)} file(s)")
    else:
        print("usage: selfhost_files.py [--print NAME]", file=sys.stderr)
        sys.exit(2)
