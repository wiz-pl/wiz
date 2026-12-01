#!/usr/bin/env python3
"""Rewrite one file's pre-migration declaration names to their migrated form.

The namespace migration's target for a declaration is ``module.written``, where the
written name has its redundant leading segment stripped first when it duplicates the
module's own path:

  * ``bare``            ``Flow`` in ``Hdl.Pipe``         -> ``Hdl.Pipe.Flow``
  * ``leaf-prefixed``   ``Signal.at`` in ``Hdl.Signal``  -> ``Hdl.Signal.at``
  * ``first-prefixed``  ``Hdl.x`` in ``Hdl.Core``        -> ``Hdl.Core.x``
  * ``other-dotted``    ``BitPack.f`` in ``Hdl.Core``    -> ``Hdl.Core.BitPack.f``
  * ``principal``       (no rows: the name is the rule)  -> unchanged

The rows come from ``legacy-names.tsv`` (generated), so the classes are not re-derived
here. Rewrites are whole-word matches of the *full old name*, which is what keeps a batch
scoped: a short name that another module also owns (``Settings`` in ``lib/Grail.wiz``) is
never touched — the bug that broke the tower batch.

    scripts/name-batch.py hdl/src/Hdl/Pipe.wiz            # report (default)
    scripts/name-batch.py hdl/src/Hdl/Pipe.wiz --apply    # rewrite
    scripts/name-batch.py FILE --roots hdl,Tests          # where to look for uses

After ``--apply``: regenerate the allowlist (``gen-legacy-names.py --lean --selfhost
--update-digest``), ``check-names.py --quiet``, check the touched modules and run their
group. A batch renames *declarations and uses*; it does not decide API questions.
"""
import argparse
import pathlib
import re
import sys

import wizdecls

ROOT = pathlib.Path(__file__).resolve().parent.parent


def module_of(path: str) -> str:
    """The module name the scanner assigns: the path under its root, no suffix."""
    p = pathlib.PurePosixPath(path)
    parts = list(p.parts)
    # roots: lib, scry/src, scry/gen, hdl/src, tower, web, selfhost
    for root in ("scry/src", "scry/gen", "hdl/src"):
        if parts[: len(root.split("/"))] == root.split("/"):
            parts = parts[len(root.split("/")):]
            break
    else:
        parts = parts[1:]
    return ".".join(parts[:-1] + [p.stem])


def target(module: str, name: str) -> str:
    leaf = module.rsplit(".", 1)[-1]
    first = module.split(".", 1)[0]
    if name == leaf or name == module:
        return name  # principal
    if name.startswith(leaf + "."):
        return module + "." + name[len(leaf) + 1:]
    if name.startswith(first + "."):
        return module + "." + name[len(first) + 1:]
    if name.startswith(module + "."):
        return name
    return module + "." + name


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("file")
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--roots", default="lib,scry,hdl,tower,web,selfhost,Tests,docs")
    args = ap.parse_args()

    rows = []
    for line in (ROOT / "legacy-names.tsv").read_text(encoding="utf-8").splitlines():
        if line.startswith("#") or not line.strip():
            continue
        f = line.split("\t")
        if len(f) >= 5 and f[3] == args.file:
            rows.append((f[0], f[1], f[2]))
    if not rows:
        print(f"{args.file}: no allowlist rows (already migrated, a target, or not scanned)")
        return 0
    module = rows[0][0]
    pairs = []
    for m, name, reason in rows:
        assert m == module, f"{args.file}: rows name two modules ({m} and {module})"
        t = target(module, name)
        if t != name:
            pairs.append((name, t))
    print(f"{args.file}: module {module}, {len(rows)} row(s), {len(pairs)} rename(s)")
    for name, t in pairs[:6]:
        print(f"  {name} -> {t}")
    if len(pairs) > 6:
        print(f"  … {len(pairs) - 6} more")

    # A name is only rewritten in files that reach the defining module: the same full name
    # can belong to two modules before the migration qualifies it (`BitVec.isTrue` is a
    # lemma in `Hdl/Core.wiz` and a different one in `lib/`), so a whole-tree replacement
    # would corrupt the other module (111 files for `Hdl/Core.wiz`).
    # A name is visible to a file only if that file imports the defining module
    # (`import` is not re-exported), so the scope is the **direct** importers — and the
    # scan must cover the packages, not only the seven source roots: `hdl/examples/` sits
    # outside `hdl/src`, and skipping it left `hdl-pipe.wiz`'s 92 uses untouched.
    scoped: set[str] = {args.file}
    for p in (q for q in ROOT.rglob("*.wiz")
              if ".lake" not in q.parts and ".git" not in q.parts):
        try:
            text = p.read_text(encoding="utf-8", errors="ignore")
        except OSError:
            continue
        if re.search(r"^import\s+" + re.escape(module) + r"\s*$", text, re.M):
            scoped.add(p.relative_to(ROOT).as_posix())

    roots = [ROOT / r for r in args.roots.split(",") if (ROOT / r).exists()]
    generated = {"selfhost/LegacyNames.wiz", "Wiz/LegacyNamesData.lean", "legacy-names.tsv"}
    files = [p for p in (p for root in roots for p in root.rglob("*")
                         if p.suffix in (".wiz", ".lean", ".md")
                         and ".lake" not in p.parts and ".git" not in p.parts)
             if p.relative_to(ROOT).as_posix() not in generated]
    changed = []
    for p in files:
        try:
            s = p.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        b = s
        for name, t in sorted(pairs, key=lambda nt: len(nt[0]), reverse=True):
            s = re.sub(r"(?<![A-Za-z0-9_.])" + re.escape(name) + r"(?![A-Za-z0-9_])", t, s)
        rel = p.relative_to(ROOT).as_posix()
        hits = sum(len(re.findall(r"(?<![A-Za-z0-9_.])" + re.escape(name) + r"(?![A-Za-z0-9_])", b))
                   for name, _ in pairs)
        if rel not in scoped:
            # prose and Lean lists can name a *different* module's identically named
            # declaration (`Flow` is Feral's too); only a file that imports the module is
            # rewritten, everything else is listed for review
            if hits:
                print(f"  {'REVIEW' if p.suffix != '.wiz' else 'SKIP'} {rel} ({hits} hit(s)): does not import {module}")
            continue
        if s != b:
            n = sum(len(re.findall(r"(?<![A-Za-z0-9_.])" + re.escape(name) + r"(?![A-Za-z0-9_])", b))
                    for name, _ in pairs)
            changed.append((p.relative_to(ROOT).as_posix(), n))
            if args.apply:
                p.write_text(s, encoding="utf-8")
    for p, n in changed[:12]:
        print(f"  {'rewrote' if args.apply else 'would rewrite'} {p} ({n} occurrence(s))")
    if len(changed) > 12:
        print(f"  … {len(changed) - 12} more file(s)")
    print(f"{'applied' if args.apply else 'dry run'}: {len(changed)} file(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
