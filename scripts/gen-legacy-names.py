#!/usr/bin/env python3
"""Generate the namespace compatibility allowlist, `legacy-names.tsv`.

Wiz's default namespace will be the module path (`lib/Scry/CstStore.wiz` is
module `Scry.CstStore`, so `def lineIndexGo` becomes `Scry.CstStore.lineIndexGo`).
Stage 0 makes that change safe without a flag day: every declaration that exists
today gets one row in `legacy-names.tsv`, and the row says "this declaration
keeps its current absolute name until its migration batch deletes the row".
The file is the input to `scripts/check-names.py` and, from stage 3 on, to the
elaborator; its digest is mixed into the cache key (`Wiz/LegacyNames.lean`,
`Wiz/Cache.lean`, `Wiz/Frontend/Frontend.lean`).

The row format is one tab-separated line per declaration:

    module  the module name (path under its root, `/` -> `.`, no suffix)
    name    the absolute name the declaration has today, `__root__.` removed
    reason  the plan's class: module-prefixed, first-prefixed, leaf-prefixed,
            other-dotted, principal, or bare
    file    the repository-relative source path
    line    1-based line of the declaration

Rows are sorted by `(module, name)`, and the file is regenerated from the source,
so it is deterministic: two runs on the same tree produce the same bytes.

A `__root__.` declaration is not emitted: it already has the true-global name it
will keep, so it needs no compatibility row (and the plan's count predates
`__root__`).  A duplicate `(module, name)` inside one file is an error: the tree
cannot elaborate two declarations of one name in one module.  The one duplicate
module name in the tree (`Main` in `tower/Main.wiz` and `selfhost/Main.wiz`) is
two packages that never load together; both rows are emitted (same key, same
reason, different file), exactly as the plan records.

The scanner itself is `scripts/wizdecls.py`, shared with
`scripts/check-names.py` and `scripts/check-name-collisions.py`; a change to the
scan must leave this file's rows and its digest unchanged.  What stays here is
this tool's policy: which roots it covers and how it classifies a name.

Roots: by default the seven library/tool trees the plan's stage-0 gate names:
`lib/`, `scry/src/`, `scry/gen/`, `hdl/src/`, `tower/`, `web/` and `selfhost/`.
`examples/` and `drafts/` are out of scope (the plan: `examples/` is stage 9,
`drafts/` is not migrated); add one with `--root DIR`. The module root for
`scry/src` is `scry/src`, so `scry/src/Scry/CstStore.wiz` is `Scry.CstStore`;
likewise `hdl/src/Hdl/Core.wiz` is `Hdl.Core`.

Usage
  scripts/gen-legacy-names.py                     write legacy-names.tsv
  scripts/gen-legacy-names.py --quiet             write it, print the summary only
  scripts/gen-legacy-names.py --check             fail if the file is stale
  scripts/gen-legacy-names.py --root DIR          scan another module root (repeatable)
  scripts/gen-legacy-names.py --out FILE          write somewhere else
  scripts/gen-legacy-names.py --print-digest      print the SHA-256 only
  scripts/gen-legacy-names.py --update-digest     update Wiz/LegacyNames.lean's digest

Exit status: 0 ok, 1 a duplicate declaration or a stale `--check`, 2 usage or
I/O error.

CI (add to the `docs_style` job's run step in `.github/workflows/ci.yml`):
  python3 scripts/check-names.py --self-test
  python3 scripts/check-names.py --quiet
The `--quiet` run fails on an unbaselined declaration and on a stale row (and on
a cache-digest mismatch), so a new declaration or a removed one cannot slip past
the baseline.  `--strict-names` is the migration-completeness gate; it is
expected to fail until stage 6.  `gen-legacy-names.py --check` is a local check
that the file is byte-identical to a fresh generation (line numbers included); it
need not run in CI.
"""

from __future__ import annotations

import argparse
import hashlib
import re
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from wizdecls import Decl, collect  # noqa: E402  (one shared scanner; see scripts/wizdecls.py)

# The reason classes of the namespace plan, §3.3.  `bare` covers a declaration
# with no dot; the other five are the plan's names for the dotted classes.
REASON_CLASSES = (
    "module-prefixed",
    "first-prefixed",
    "leaf-prefixed",
    "other-dotted",
    "principal",
    "bare",
)


def reason_class(decl: Decl) -> str:
    """The plan's reason class for keeping `decl` at its current name."""
    full = decl.full
    module = decl.module
    parts = module.split(".")
    leaf = parts[-1]

    if full == module or full == leaf:
        return "principal"
    if full.startswith(module + "."):
        return "module-prefixed"
    if len(parts) > 1 and full.startswith(parts[0] + "."):
        return "first-prefixed"
    if len(parts) > 1 and full.startswith(leaf + "."):
        return "leaf-prefixed"
    if "." in full:
        return "other-dotted"
    return "bare"


def under_module_prefix(decl: Decl) -> bool:
    """Does today's full name already sit under the module's own prefix?

    A name equal to the module path does not: the default prefix would make it
    `M.M` (the plan's principal-type case).  A `__root__` declaration is exempt
    from the whole rule and is handled by the caller.
    """
    return decl.full.startswith(decl.module + ".")


# This tool's roots: the library/tool trees the plan's stage-0 gate names.  The
# scanner is shared; the roots are policy and stay here (and in check-names).
DEFAULT_ROOTS = ("lib", "scry/src", "scry/gen", "hdl/src", "tower", "web", "selfhost")


def default_roots(repo: Path) -> list[Path]:
    """The library/tool roots the plan's baseline covers, present in `repo`."""
    present = [repo / name for name in DEFAULT_ROOTS if (repo / name).is_dir()]
    return present or [repo]


REPO = Path(__file__).resolve().parent.parent
DEFAULT_OUT = REPO / "legacy-names.tsv"
LEGACY_MODULE = REPO / "Wiz" / "LegacyNames.lean"
HEADER = "# module\tname\treason\tfile\tline"
DIGEST_RE = re.compile(r'(def digest : String :=\s*")[0-9a-f]*(")')


def rows_for(roots: list[Path], repo: Path) -> tuple[list[tuple[str, str, str, str, int]], dict[str, int], list[str]]:
    """All baseline rows, per-root counts, and duplicate errors."""
    rows: list[tuple[str, str, str, str, int]] = []
    per_root: dict[str, int] = {}
    errors: list[str] = []
    seen: dict[tuple[str, str], tuple[str, str, int, str]] = {}

    for root in roots:
        scan = collect([root], repo)
        count = 0
        for decl in scan.decls:
            if decl.explicit_root:
                continue
            key = (decl.module, decl.full)
            reason = reason_class(decl)
            if key in seen:
                first_path, first_reason, first_line, _ = seen[key]
                if decl.path == first_path or reason != first_reason:
                    errors.append(
                        f"duplicate declaration {decl.module}.{decl.full}: "
                        f"{first_path}:{first_line} and {decl.path}:{decl.line}"
                    )
                    continue
                # Two packages with the same module name: both keep the same
                # absolute name, so both rows are legitimate (see the docstring).
            else:
                seen[key] = (decl.path, reason, decl.line, decl.path)
            rows.append(
                (decl.module, decl.full, reason_class(decl), decl.path, decl.line)
            )
            count += 1
        per_root[str(root.relative_to(repo)) if root.is_relative_to(repo) else str(root)] = count

    rows.sort(key=lambda row: (row[0], row[1]))
    return rows, per_root, errors


def render(rows: list[tuple[str, str, str, str, int]]) -> bytes:
    lines = [HEADER]
    for module, name, reason, path, line in rows:
        lines.append(f"{module}\t{name}\t{reason}\t{path}\t{line}")
    return ("\n".join(lines) + "\n").encode("utf-8")


def digest_of(rows: list[tuple[str, str, str, str, int]]) -> str:
    """SHA-256 of the allowlist's *meaning*: the sorted `(module, name, reason)` set.

    The file also carries the source path and line for review, but a line shift
    must not invalidate every cache entry: the digest covers names and reason
    classes only.  (The same function is in `scripts/check-names.py`.)
    """
    lines = sorted(f"{module}\t{name}\t{reason}" for module, name, reason, _, _ in rows)
    return hashlib.sha256(("\n".join(lines) + "\n").encode("utf-8")).hexdigest()


def summary(rows: list[tuple[str, str, str, str, int]], per_root: dict[str, int]) -> str:
    reasons = Counter(row[2] for row in rows)
    files = Counter(row[3] for row in rows)
    out = []
    for root, count in per_root.items():
        out.append(f"  {root}: {count} declaration(s)")
    out.append(f"  {len(rows)} row(s) in {len(files)} file(s)")
    for reason in REASON_CLASSES:
        if reasons[reason]:
            out.append(f"  {reason}: {reasons[reason]}")
    return "\n".join(out)


def update_digest(path: Path, digest: str) -> bool:
    """Rewrite the digest constant in `Wiz/LegacyNames.lean`; True if it changed."""
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        print(f"gen-legacy-names: cannot read {path}: {exc}", file=sys.stderr)
        raise SystemExit(2)
    new, count = DIGEST_RE.subn(lambda m: m.group(1) + digest + m.group(2), text, count=1)
    if count != 1:
        print(
            f"gen-legacy-names: {path} has no `def digest : String := \"...\"` line",
            file=sys.stderr,
        )
        raise SystemExit(2)
    if new != text:
        path.write_text(new, encoding="utf-8")
        return True
    return False


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate the namespace compatibility allowlist (legacy-names.tsv)."
    )
    parser.add_argument(
        "--root", type=Path, action="append", metavar="DIR",
        help="module root to scan (repeatable; default: lib, scry/src, scry/gen, hdl/src, tower, web, selfhost)",
    )
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, metavar="FILE",
                        help="output file (default: legacy-names.tsv)")
    parser.add_argument("--quiet", action="store_true", help="print the summary only")
    parser.add_argument("--check", action="store_true",
                        help="do not write; fail if the file differs from the tree")
    parser.add_argument("--print-digest", action="store_true",
                        help="print the SHA-256 of the generated bytes and exit")
    parser.add_argument("--update-digest", action="store_true",
                        help="also update the digest in Wiz/LegacyNames.lean")
    args = parser.parse_args(argv)

    if args.root:
        roots = [root.resolve() for root in args.root]
    else:
        roots = default_roots(REPO)

    for root in roots:
        if not root.is_dir():
            print(f"gen-legacy-names: --root {root} is not a directory", file=sys.stderr)
            return 2

    rows, per_root, errors = rows_for(roots, REPO)
    if errors:
        for error in errors:
            print(f"gen-legacy-names: {error}", file=sys.stderr)
        return 1

    data = render(rows)
    digest = digest_of(rows)

    if args.print_digest:
        print(digest)
        return 0

    out = args.out.resolve()
    if args.check:
        try:
            current = out.read_bytes()
        except OSError as exc:
            print(f"gen-legacy-names: cannot read {out}: {exc}", file=sys.stderr)
            return 1
        if current != data:
            print(
                f"gen-legacy-names: {out} is stale; run scripts/gen-legacy-names.py",
                file=sys.stderr,
            )
            return 1
        if not args.quiet:
            print(f"gen-legacy-names: {out} is up to date ({len(rows)} rows, sha256 {digest})")
        return 0

    try:
        out.write_bytes(data)
    except OSError as exc:
        print(f"gen-legacy-names: cannot write {out}: {exc}", file=sys.stderr)
        return 2

    if not args.quiet:
        print(f"gen-legacy-names: {out.relative_to(REPO) if out.is_relative_to(REPO) else out}")
    print(summary(rows, per_root))
    print(f"  sha256 {digest}")

    if args.update_digest:
        changed = update_digest(LEGACY_MODULE, digest)
        if not args.quiet:
            print(
                f"  Wiz/LegacyNames.lean: digest {'updated' if changed else 'already current'}"
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
