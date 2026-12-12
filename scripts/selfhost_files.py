#!/usr/bin/env python3
"""The self-hosted toolchain's module sets.

`compilerFiles` is **derived from the module graph**, not listed: `selfhost/Main.wiz`
and its `selfhost.*` import closure, sorted by module name, excluding the generated
`selfhost/BuildInfo.wiz` (the identity excludes it too: it embeds the identity). This
mirrors `Wiz.Selfhost.compilerPaths`/`compilerSources`, the Lean source of truth.

`frontendFiles`/`backendFiles` are also **derived**: the frontend is the closure of
`selfhost.Modules` (minus the build-injected `BuildInfo`), the backend the closure of
`selfhost.BackendC` minus the frontend, both in dependency order. The bench harnesses
used to keep hand copies (one even said "must match the compiler's list" and had already
drifted in order).

    scripts/selfhost_files.py                 # the lists, with their lengths
    scripts/selfhost_files.py --print NAME    # one set, one path per line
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


# (`def` alone missed the `inductive TClass` collision of 2026-12-01: the old pattern
# required `def` after an optional `inductive `/`structure ` prefix, so an `inductive`
# *declaration* never matched. Every top-level defining form is listed, with the
# modifiers a declaration may carry.)
_DECL = re.compile(
    r"(?m)^(?:partial |private |sealed |local )*"
    r"(?:inductive|structure|def|abbrev|axiom|opaque) "
    r"([A-Za-z_][A-Za-z0-9_'.]*)")


def _selfhost_imports(text: str) -> list:
    """The `selfhost.*` modules a source imports (the same line scan as `Wiz.Module`)."""
    out = []
    for line in text.splitlines():
        s = line.strip()
        for pfx in ("import ", "open import "):
            if s.startswith(pfx):
                name = s[len(pfx):].strip().split()[0] if s[len(pfx):].strip() else ""
                if name.startswith("selfhost.") and name not in out:
                    out.append(name)
                break
    return out


def _closure_order(entry: str, root: Path = ROOT) -> list:
    """The import closure of `entry` (a `selfhost.*` module), dependencies first."""
    seen = []
    def go(name):
        rel = name.replace(".", "/") + ".wiz"
        if rel in seen:
            return
        path = root / rel
        if not path.exists():
            return
        for m in _selfhost_imports(path.read_text()):
            go(m)
        seen.append(rel)
    go(entry)
    return seen


def frontend_files(root: Path = ROOT) -> list:
    """The frontend: the closure of `selfhost.Modules`, `BuildInfo` excluded."""
    return [f for f in _closure_order("selfhost.Modules", root) if f != "selfhost/BuildInfo.wiz"]


def backend_files(root: Path = ROOT) -> list:
    """The C backend's own modules: the closure of `selfhost.BackendC` minus the frontend."""
    fe = set(frontend_files(root))
    return [f for f in _closure_order("selfhost.BackendC", root)
            if f != "selfhost/BuildInfo.wiz" and f not in fe]


def compiler_files(root: Path = ROOT) -> list:
    """The compiler's own modules: the closure of `selfhost/Main.wiz`, sorted."""
    entry = root / "selfhost" / "Main.wiz"
    seen = {"selfhost/Main.wiz"}
    todo = _selfhost_imports(entry.read_text())
    while todo:
        name = todo.pop()
        rel = name.replace(".", "/") + ".wiz"
        if rel in seen:
            continue
        path = root / rel
        if not path.exists():
            continue
        seen.add(rel)
        todo.extend(_selfhost_imports(path.read_text()))
    seen.discard("selfhost/BuildInfo.wiz")
    return sorted(seen)


def duplicates(name: str = "compilerFiles", lean: Path = LEAN) -> list:
    """Top-level names the generated program declares twice (the same name in two files).

    Wiz has one namespace: a definition that a move put into two files fails to
    elaborate with `... has already been declared`, and a *stale* copy in an earlier file
    fails with `unknown identifier` at every use that needs a later definition. Both
    happened while moving the tactic runner; this is the check that names the pair.
    """
    text = "\n".join((ROOT / f).read_text() for f in files(name, lean=lean))
    seen: dict = {}
    for m in _DECL.finditer(text):
        seen.setdefault(m.group(1), []).append(text.count("\n", 0, m.start()) + 1)
    return [(n, ls) for n, ls in seen.items() if len(ls) > 1]


def files(name: str, lean: Path = LEAN) -> list:
    """The set `name`: `compilerFiles` is derived from the module graph; the
    concatenation orders are read from `Wiz/Selfhost.lean`."""
    if name == "compilerFiles":
        return compiler_files()
    if name == "frontendFiles":
        return frontend_files()
    if name == "backendFiles":
        return backend_files()
    env = lists(lean)
    if name not in env:
        raise KeyError(f"{name!r} is not a derived set or a List String in {lean} (have: compilerFiles, frontendFiles, backendFiles, {', '.join(env)})")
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
