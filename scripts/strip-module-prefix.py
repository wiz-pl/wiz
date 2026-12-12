#!/usr/bin/env python3
"""Strip the module prefix from declarations and turn their allowlist rows neutral.

The stage-3 default namespace is the module path, so `def M.f` in module `M` and
`def f` resolve to the same absolute name. Batch 2 retires the `module-prefixed` class:
this rewrites each such declaration head to its bare name and changes its allowlist row
to `module-stripped` (the old name is a *witness*, not an exemption; the prefix produces
it). References (`M.f`) are left as written; the prefix resolves them.

The generator must be run afterwards (it preserves the neutral rows); the source and the
tsv rows for the same declarations are edited together, so a half-applied strip is not
representable.

Usage:
  scripts/strip-module-prefix.py            rewrite the tree's sources and legacy-names.tsv
  scripts/strip-module-prefix.py --check    fail if any `module-prefixed` declaration/row remains
  scripts/strip-module-prefix.py --root DIR --tsv FILE   another tree (the self-test)
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from wizdecls import collect  # noqa: E402

ROOTS = ("lib", "scry/src", "scry/gen", "hdl/src", "tower", "web", "selfhost")
DEFAULT_TSV = "legacy-names.tsv"
HEADER = "# module\tname\treason\tfile\tline"


def strip_tree(roots: list[Path], tsv: Path, repo: Path) -> tuple[int, int]:
    """Rewrite the sources and the tsv; returns (declarations, rows)."""
    scan = collect([r for r in roots if r.is_dir()], repo)
    by_file: dict[str, list[tuple[int, str, str]]] = {}
    for d in scan.decls:
        if d.explicit_root or not d.full.startswith(d.module + "."):
            continue
        old = d.source  # as written; the tree has no explicit namespace blocks
        if not old.startswith(d.module + "."):
            continue
        leaf = old[len(d.module) + 1 :]
        by_file.setdefault(d.path, []).append((d.line, old, leaf))
    decls = sum(len(v) for v in by_file.values())
    for rel, edits in by_file.items():
        path = repo / rel
        lines = path.read_text(encoding="utf-8").split("\n")
        for line_no, old, leaf in edits:
            i = line_no - 1
            line = lines[i]
            if old not in line:
                raise SystemExit(f"{path}:{line_no}: {old!r} is not on its declaration line")
            lines[i] = line.replace(old, leaf, 1)
        path.write_text("\n".join(lines), encoding="utf-8")

    # Every stripped declaration needs a neutral row, whether the baseline still has its
    # old `module-prefixed` row (stage 0) or the rule already deleted it (the prefix
    # rule): the row is the old-name witness, not an exemption.
    neutral: dict[tuple[str, str], tuple[str, str, str, int]] = {}
    for rel, edits in by_file.items():
        for line_no, old, leaf in edits:
            module = next(d.module for d in scan.decls
                          if d.path == rel and d.line == line_no and d.source == old)
            neutral[(module, old)] = ("module-stripped", rel, line_no, 0)
    rows: dict[tuple[str, str], tuple[str, str, str, int]] = {}
    for line in tsv.read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) == 5:
            rows[(fields[0], fields[1])] = (fields[2], fields[3], int(fields[4]), 0)
    rows.update(neutral)
    out = [HEADER]
    for (module, name), (reason, path, line_no, _) in sorted(rows.items()):
        out.append(f"{module}\t{name}\t{reason}\t{path}\t{line_no}")
    tsv.write_text("\n".join(out) + "\n", encoding="utf-8")
    return decls, len(neutral)


def self_test() -> int:
    import tempfile

    failures: list[str] = []
    with tempfile.TemporaryDirectory() as td:
        repo = Path(td)
        (repo / "lib").mkdir()
        (repo / "lib" / "M.wiz").write_text(
            "def M.f : Nat := 0\ndef M.g : Nat := M.f\n", encoding="utf-8"
        )
        tsv = repo / "legacy-names.tsv"
        tsv.write_text(
            HEADER
            + "\nM\tM.f\tmodule-prefixed\tlib/M.wiz\t1"
            + "\nM\tM.g\tmodule-prefixed\tlib/M.wiz\t2\n",
            encoding="utf-8",
        )
        decls, converted = strip_tree([repo / "lib"], tsv, repo)
        if (decls, converted) != (2, 2):
            failures.append(f"self-test: stripped {decls} declaration(s), {converted} row(s)")
        source = (repo / "lib" / "M.wiz").read_text(encoding="utf-8")
        if source != "def f : Nat := 0\ndef g : Nat := M.f\n":
            failures.append(f"self-test: source is {source!r}")
        rows = [l.split("\t") for l in tsv.read_text(encoding="utf-8").splitlines()[1:]]
        if [r[2] for r in rows] != ["module-stripped", "module-stripped"]:
            failures.append(f"self-test: rows are {rows}")
    if failures:
        for f in failures:
            print(f"strip-module-prefix: {f}", file=sys.stderr)
        return 1
    print("strip-module-prefix self-test: ok")
    return 0


def main(argv: list[str] | None = None) -> int:
    repo = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, action="append", metavar="DIR")
    parser.add_argument("--tsv", type=Path, default=None, metavar="FILE")
    parser.add_argument("--check", action="store_true", help="report, do not write")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    roots = [r.resolve() for r in (args.root or [repo / r for r in ROOTS])]
    tsv = (args.tsv or (repo / DEFAULT_TSV)).resolve()
    if not tsv.is_file():
        print(f"strip-module-prefix: {tsv} is not a file", file=sys.stderr)
        return 2
    scan = collect([r for r in roots if r.is_dir()], repo)
    pending = [d for d in scan.decls
               if not d.explicit_root and d.full.startswith(d.module + ".")
               and d.source.startswith(d.module + ".")]
    rows = [l for l in tsv.read_text(encoding="utf-8").splitlines()
            if len(l.split("\t")) == 5 and l.split("\t")[2] == "module-prefixed"]
    if args.check:
        print(f"strip-module-prefix: {len(pending)} declaration(s), {len(rows)} row(s) "
              f"still module-prefixed")
        return 1 if pending or rows else 0
    decls, converted = strip_tree(roots, tsv, repo)
    print(f"strip-module-prefix: {decls} declaration(s), {converted} row(s) stripped")
    return 0


if __name__ == "__main__":
    sys.exit(main())
