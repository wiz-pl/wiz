#!/usr/bin/env python3
"""Generate the namespace compatibility allowlist, `legacy-names.tsv`.

Wiz's default namespace will be the module path (`lib/Scry/CstStore.wiz` is
module `Scry.CstStore`, so `def lineIndexGo` becomes `Scry.CstStore.lineIndexGo`).
Stage 0 makes that change safe without a flag day: every declaration whose absolute
name the prefix would *move* gets one row in `legacy-names.tsv`, and the row says
"this declaration keeps its current absolute name until its migration batch deletes
the row".  A name already under the module's own prefix (`def Args.Flag` in module
`Args`) is not moved: `prefixDeclName` keeps it, so it needs no row (the retired
`module-prefixed` class).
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
  scripts/gen-legacy-names.py --check             fail if the file is stale (the gate)
  scripts/gen-legacy-names.py --root DIR          scan another module root (repeatable)
  scripts/gen-legacy-names.py --out FILE          write somewhere else
  scripts/gen-legacy-names.py --print-digest      print the SHA-256 only
  scripts/gen-legacy-names.py --update-digest     update Wiz/LegacyNames.lean's digest
  scripts/gen-legacy-names.py --self-test         run the fixtures; scan no tree

Exit status: 0 ok, 1 a duplicate declaration or a stale `--check`, 2 usage or
I/O error.

Self-test.  The generator's own path (`rows_for` -> `render` -> `digest_of` ->
`main`) is run on `scripts/fixtures/legacy-names*`: every reason class, the
`__root__` exemptions (a row per `namespace __root__` declaration is never
emitted), the module name from the path, a duplicate declaration (exit 1), and
the dev shell's `grail.local.wiz` not being a module.  The self-test never writes
`legacy-names.tsv`; its last case scans the real tree (read-only) and fails when
the committed file's digest or `Wiz/LegacyNames.lean`'s does not match the scan,
which is the semantic half of `--check` (that one is the byte-level gate).

CI (the `docs_style` job's run step in `.github/workflows/ci.yml`):
  python3 scripts/gen-legacy-names.py --self-test
  python3 scripts/check-names.py --self-test
  python3 scripts/check-names.py --quiet

The generated companions (`Wiz/LegacyNamesData.lean`, `selfhost/LegacyNames.wiz`) are
compared byte-for-byte with a fresh rendering by `scripts/check-companion-lists.py`,
which CI already runs; the self-test does not duplicate that.
The `--quiet` run fails on an unbaselined declaration and on a stale row (and on
a cache-digest mismatch), so a new declaration or a removed one cannot slip past
the baseline.  `--strict-names` is the migration-completeness gate; it is
expected to fail until stage 6.  `gen-legacy-names.py --check` is a local check
that the file is byte-identical to a fresh generation (line numbers included); it
need not run in CI, and `--self-test` is what CI runs for this script.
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
import wizdecls  # the shared scanner, plus its selfhost-fragment rule
from wizdecls import Decl, collect  # noqa: E402  (one shared scanner; see scripts/wizdecls.py)

# The reason classes of the namespace plan, §3.3.  `bare` covers a declaration
# with no dot; the other five are the plan's names for the dotted classes.
REASON_CLASSES = (
    "module-stripped",   # a neutral-strip row: the old name, not a legacy exemption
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

# (selfhost fragments are not modules; the scanner derives them from the module graph)
FRAGMENTS = frozenset(wizdecls.selfhost_fragments())


def default_roots(repo: Path) -> list[Path]:
    """The library/tool roots the plan's baseline covers, present in `repo`."""
    present = [repo / name for name in DEFAULT_ROOTS if (repo / name).is_dir()]
    return present or [repo]


REPO = Path(__file__).resolve().parent.parent
DEFAULT_OUT = REPO / "legacy-names.tsv"
LEGACY_MODULE = REPO / "Wiz" / "LegacyNames.lean"
HEADER = "# module\tname\treason\tfile\tline"
DIGEST_RE = re.compile(r'(def digest : String :=\s*")[0-9a-f]*(")')  # rewrite
RECORDED_DIGEST_RE = re.compile(r'def digest : String :=\s*"([0-9a-f]*)"')  # read


def read_neutral(path: Path) -> set[tuple[str, str, str]]:
    """The `module-stripped` rows of an existing baseline: `(module, old name, file)`.

    A neutral row is not an exemption: it records that a declaration written `f` in
    module `M` used to be `M.f` and that the current prefix produces the same name. The
    generator preserves these rows across regenerations; the elaborator's allowlist
    (`write_lean`) excludes them.
    """
    if not path.is_file():
        return set()
    neutral: set[tuple[str, str, str]] = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) >= 5 and fields[2] == "module-stripped":
            neutral.add((fields[0], fields[1], fields[3]))
    return neutral


def rows_for(roots: list[Path], repo: Path,
             neutral: set[tuple[str, str, str]] | None = None
             ) -> tuple[list[tuple[str, str, str, str, int]], dict[str, int], list[str]]:
    """All baseline rows, per-root counts, and duplicate errors."""
    rows: list[tuple[str, str, str, str, int]] = []
    per_root: dict[str, int] = {}
    errors: list[str] = []
    seen: dict[tuple[str, str], tuple[str, str, int, str]] = {}

    for root in roots:
        scan = collect([root], repo, skip_paths=FRAGMENTS)
        # A file that declares a driver entry (`main`, `package`) is a *target*, not a
        # module: `wiz` compiles it with module `""`, so none of its declarations ever
        # gets the path prefix — not just the entry itself. 138 rows came from the
        # `web/*_gen.wiz` programs alone.
        targets = ({d.path for d in scan.decls if d.full in wizdecls.ENTRY_NAMES}
                   | wizdecls.script_targets(repo) | wizdecls.manifest_targets(repo))
        count = 0
        for decl in scan.decls:
            if decl.explicit_root or decl.path in targets:
                continue  # (`__root__`, or a target file: no prefix, no row)
            if wizdecls.is_principal(decl.module, decl.full):
                continue  # a principal name keeps its bare form (the plan's class)
            if neutral and \
                    (decl.module, decl.module + "." + decl.full, decl.path) in neutral:
                # a source strip: the declaration was `M.f`, is written `f`, and the
                # prefix gives `M.f` again. Keep the old name as a neutral row so the
                # checker and the collision model know it was not originally bare.
                rows.append((decl.module, decl.module + "." + decl.full,
                             "module-stripped", decl.path, decl.line))
                count += 1
                continue
            if not decl.namespace and under_module_prefix(decl):
                # The prefix is a no-op for this name (`prefixDeclName` keeps a written
                # name already under the module path), so it needs no exemption. A name
                # inside an explicit `namespace` has a longer prefix (`module.ns`); the
                # written-name rule there would be a different test, and the tree has no
                # such declarations, so leave the row path alone rather than guess.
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
    classes only.  The rows are used in the order given (`rows_for` has already
    sorted them by `(module, name)`), so the digest also pins that order — it is
    the file's content, and re-sorting here would hide a sort regression.
    (The same function is in `scripts/check-names.py`.)
    """
    lines = [f"{module}\t{name}\t{reason}" for module, name, reason, _, _ in rows]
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


def write_lean(path: Path, rows: list[tuple[str, str, str, str, int]], digest: str) -> None:
    """Write the allowlist as a Lean module (stage 3): a sorted key array
    `module ++ "\t" ++ written name` and a binary search."""
    keys = sorted({f"{m}\t{n}" for m, n, r, _f, _l in rows if r != "module-stripped"})

    # Lean elaborates one array literal recursively; a 12.8k-element literal exceeds the
    # recursion depth, so emit chunks and append them.
    def chunk_lit(chunk: list[str]) -> str:
        quoted = [
            '"' + k.replace("\\", "\\\\").replace('"', '\\"') + '"' for k in chunk
        ]
        return "#[" + ",\n    ".join(quoted) + "]"

    chunks = [keys[i:i + 400] for i in range(0, len(keys), 400)]
    body = " ++\n  ".join(chunk_lit(chunk) for chunk in chunks)
    text = (
        "/-! Generated by `scripts/gen-legacy-names.py --lean`; do not edit. -/\n"
        "-- the 12.8k-element literal is one command: the default `maxRecDepth` (1000) is\n"
        "-- exceeded by the array/append elaboration, so raise it for this file\n"
        "set_option maxRecDepth 1000000\n"
        "namespace Wiz\nnamespace LegacyNames\n\n"
        f"/-- SHA-256 of the source `legacy-names.tsv` this data was generated from. -/\n"
        f"def sourceDigest : String := \"{digest}\"\n\n"
        f"def keys : Array String :=\n  {body}\n\n"
        "/-- Is `(module, written name)` in the stage-0 allowlist? -/\n"
        "def legacy (module name : String) : Bool :=\n"
        "  let k := module ++ \"\\t\" ++ name\n"
        "  -- structural on the fuel, so the binary search needs no termination proof\n"
        "  let rec go (fuel lo hi : Nat) : Bool :=\n"
        "    match fuel with\n"
        "    | 0 => false\n"
        "    | fuel + 1 =>\n"
        "      if lo ≥ hi then false else\n"
        "      let mid := (lo + hi) / 2\n"
        "      let x := keys[mid]!\n"
        "      if x == k then true else if x < k then go fuel (mid + 1) hi else go fuel lo mid\n"
        "  go keys.size 0 keys.size\n\n"
        "end LegacyNames\nend Wiz\n"
    )
    path.write_text(text, encoding="utf-8")


def write_selfhost(path: Path, rows: list[tuple[str, str, str, str, int]], digest: str) -> None:
    """Write the allowlist as the self-hosted resolver's table (stage 4).

    The self-hosted program has no `List.foldl`/`String.lt` (those are `lib/Text.wiz`,
    which the checker does not import), so the table is a generated `List String` and a
    hand-written structural insert into the runtime's `StrMap` at start-up.  The
    separator is `#`: it cannot occur in a Wiz identifier, unlike `.` or `/`.  The
    keys are the same `(module, written)` pairs as the Lean module's `keys`.
    """
    keys = sorted({f"{m}#{n}" for m, n, r, _f, _l in rows if r != "module-stripped"})
    for k in keys:
        if k.count("#") != 1:
            raise SystemExit(f"gen-legacy-names: key {k!r} is not `module#name`")
    quoted = [
        '"' + k.replace("\\", "\\\\").replace('"', '\\"') + '"' for k in keys
    ]
    body = ",\n  ".join(quoted)
    text = (
        "namespace __root__\n\n"
        "-- Generated by `scripts/gen-legacy-names.py --selfhost`; do not edit.\n"
        "-- The stage-0 allowlist (`legacy-names.tsv`) as the self-hosted resolver's\n"
        "-- table: `legacyName module written` is true when the declaration keeps its\n"
        "-- written name.  Built once at start-up; `StrMap` is `lib/Std.wiz`, which the\n"
        "-- checker imports, and the insert is structural because the program has no\n"
        "-- `List.foldl` (`lib/List.wiz` is not part of it).\n"
        f'/-- SHA-256 of `legacy-names.tsv` this data was generated from. -/\n'
        f'def legacySourceDigest : String := "{digest}"\n\n'
        "def legacyNameKeys : List String := [\n  "
        + body
        + "\n]\n\n"
        "def legacyInsert (m : StrMap Bool) : List String → StrMap Bool\n"
        "  | .nil => m\n"
        "  | .cons k rest => legacyInsert (StrMap.insert m (Str.ofString k) .true) rest\n\n"
        "def legacyNameTable : StrMap Bool := legacyInsert StrMap.empty legacyNameKeys\n\n"
        "def legacyName (module written : String) : Bool :=\n"
        '  StrMap.findD legacyNameTable\n'
        '    (Str.ofString (String.append module (String.append "#" written))) .false\n\n'
        "end\n"
    )
    path.write_text(text, encoding="utf-8")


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


# --- self-test ---------------------------------------------------------------

FIXTURES = Path(__file__).resolve().parent / "fixtures"


def run_cli_io(argv: list[str]) -> tuple[int, str, str]:
    """Run `main` with stdout/stderr captured; for the self-test's exit codes."""
    import contextlib
    import io

    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            code = main(argv)
        except SystemExit as exc:  # argparse errors
            code = int(exc.code or 0)
    return code, out.getvalue(), err.getvalue()


def self_test() -> int:
    """The generator's contract, driven through its own rows -> render -> digest.

    Every case runs the function `main` runs; none of them scans the real tree or
    writes `legacy-names.tsv` (`--out` names a temporary file), so the self-test is
    safe in CI beside `check-names.py --self-test`.
    """
    failures: list[str] = []

    def expect(ok: bool, message: str) -> None:
        if not ok:
            failures.append(message)

    # 1. The reason classes, the module name from the path, and the exemptions, on
    #    `Kit.wiz` (the full row set is pinned below, line numbers included).
    case = FIXTURES / "legacy-names"
    rows, per_root, errors = rows_for([case], REPO)
    expect(not errors, f"kit: unexpected duplicate errors: {errors}")
    # The scan order is the walk's; the file's order is the sort by (module, name).
    # The fixture declares `zeta` first and `Earlier.prefixed` second, so the two
    # orders differ and a lost sort shows up in the rendered rows below.
    scanned = [f"{decl.module}.{decl.full}" for decl in collect([case], REPO).decls]
    expect(
        scanned != sorted(scanned),
        "kit: the fixture no longer distinguishes scan order from the (module, name) sort",
    )
    kit = "scripts/fixtures/legacy-names/Kit.wiz"
    expected = [
        ("Kit", "Earlier.prefixed", "other-dotted", kit, 13),
        ("Kit", "Inner.inNamespace", "other-dotted", kit, 20),
        ("Kit", "Leaf.prefixed", "other-dotted", kit, 15),
        ("Kit", "other.dotted", "other-dotted", kit, 17),
        ("Kit", "secret", "bare", kit, 28),
        ("Kit", "zeta", "bare", kit, 9),
        ("Zed", "alpha", "bare", "scripts/fixtures/legacy-names/Zed.wiz", 7),
    ]
    expect(rows == expected, f"kit: rows are {rows}, expected {expected}")
    # 1c. A neutral-strip row: `Kit.zeta` written bare, with the old name `Kit.zeta`;
    #     the row keeps the old name and is not emitted as a `bare` exemption.
    neutral_rows, _, _ = rows_for([case], REPO, {("Kit", "Kit.zeta", kit)})
    neutral_zeta = [r for r in neutral_rows if r[1] == "Kit.zeta"]
    expect(
        neutral_zeta == [("Kit", "Kit.zeta", "module-stripped", kit, 9)],
        f"kit: the neutral-strip row is {neutral_zeta}",
    )
    expect(
        not any(r[1] == "zeta" for r in neutral_rows),
        "kit: a neutral-stripped declaration got a `bare` row",
    )
    # 1d. The same for a dotted declaration (`other.dotted` -> `Kit.other.dotted`).
    dotted_rows, _, _ = rows_for([case], REPO, {("Kit", "Kit.other.dotted", kit)})
    dotted = [r for r in dotted_rows if r[1] == "Kit.other.dotted"]
    expect(
        dotted == [("Kit", "Kit.other.dotted", "module-stripped", kit, 17)],
        f"kit: the dotted neutral-strip row is {dotted}",
    )
    expect(
        per_root == {"scripts/fixtures/legacy-names": 7},
        f"kit: per-root counts are {per_root}, expected one root with 7",
    )

    # 1b. The `namespace __root__` declaration is exempt (no row).  `rooted` is the
    #     row the exemption would produce: it must be absent, and `leaked` from the
    #     dev shell's generated sibling must be absent too.
    names = {name for _, name, _, _, _ in rows}
    expect("rooted" not in names, "kit: a `namespace __root__` declaration got a row")
    expect("leaked" not in names, "kit: the dev shell's `grail.local.wiz` was scanned")
    expect(
        not any(path.endswith("grail.local.wiz") for _, _, _, path, _ in rows),
        "kit: a row names a `grail.local.wiz` file",
    )

    # 2. The rendered file: the header, one tab-separated row per declaration, and
    #    the sort key `(module, name)`.
    data = render(rows)
    lines = data.decode("utf-8").splitlines()
    expect(lines[0] == HEADER, f"render: header is {lines[0]!r}, expected {HEADER!r}")
    expect(len(lines) == len(rows) + 1, f"render: {len(lines)} lines for {len(rows)} rows")
    fields = [line.split("\t") for line in lines[1:]]
    expect(
        all(len(part) == 5 for part in fields),
        f"render: a row does not have 5 tab-separated fields: {fields}",
    )

    # 2b. The self-hosted table: the same keys with `#`, the neutral rows excluded,
    #     and no library fold (`List.foldl` is not in the checker's program).
    import tempfile

    with tempfile.TemporaryDirectory() as td:
        out = Path(td) / "LegacyNames.wiz"
        write_selfhost(out, rows, "digest")
        text = out.read_text(encoding="utf-8")
        expect('"Kit#zeta"' in text, "selfhost: the bare key is missing")
        expect('"Kit#other.dotted"' in text, "selfhost: the dotted key is missing")
        expect("legacyInsert StrMap.empty legacyNameKeys" in text,
               "selfhost: the table is not built from the literal")
        expect(text.startswith("namespace __root__\n"), "selfhost: no namespace wrapper")
        expect(text.rstrip().endswith("end"), "selfhost: the namespace block is not closed")
        write_selfhost(out, neutral_rows, "digest")
        neutral_text = out.read_text(encoding="utf-8")
        expect('"Kit#Kit.zeta"' not in neutral_text,
               "selfhost: a module-stripped row was emitted as an exemption")
        expect('"Kit#zeta"' not in neutral_text,
               "selfhost: a neutral-stripped declaration got a bare key")
    expect(
        [tuple(part[:2]) for part in fields] == sorted(tuple(part[:2]) for part in fields),
        "render: rows are not sorted by (module, name)",
    )
    # `Zed`'s rows sort after every `Kit` row but its names before them: the module
    # must be the primary sort key, not the name.
    expect(
        [part[0] for part in fields] == ["Kit"] * 6 + ["Zed"],
        f"render: the module is not the primary sort key: {[part[0] for part in fields]}",
    )
    expect(data.endswith(b"\n"), "render: the file does not end with a newline")
    expect(render(rows) == data, "render: two renders of one tree differ (not deterministic)")

    # 3. The digest is over `(module, name, reason)` only: a line shift does not move
    #    it, a reason or name change does, and it equals the committed file's digest.
    moved = [(module, name, reason, path, line + 100) for module, name, reason, path, line in rows]
    # The `bare`-class row is `zeta` (index 6); rename it, then re-class it.
    renamed = rows[:6] + [("Kit", "zeta2", "bare", rows[6][3], rows[6][4])]
    reversed_reason = rows[:6] + [("Kit", "zeta", "other-dotted", rows[6][3], rows[6][4])]
    expect(digest_of(moved) == digest_of(rows), "digest: a line-number change moved the digest")
    expect(digest_of(renamed) != digest_of(rows), "digest: a name change did not move the digest")
    expect(
        digest_of(reversed_reason) != digest_of(rows),
        "digest: a reason-class change did not move the digest",
    )
    expect(digest_of([]) == hashlib.sha256(b"\n").hexdigest(), "digest: the empty set is not sha256(newline)")
    digest = digest_of(rows)
    expect(re.fullmatch(r"[0-9a-f]{64}", digest) is not None, f"digest: {digest!r} is not a SHA-256")

    # 4. `main` end to end on the fixture: write, then `--check` is clean, then a
    #    single-byte change to the file makes `--check` fail (exit 1) and says so.
    import tempfile

    with tempfile.TemporaryDirectory() as td:
        out = Path(td) / "legacy-names.tsv"
        code, stdout, stderr = run_cli_io(["--root", str(case), "--out", str(out), "--quiet"])
        expect(code == 0, f"main: writing the fixture exited {code}: {stderr}")
        expect(digest in stdout, f"main: the summary did not print the digest {digest}: {stdout!r}")
        expect(out.read_bytes() == data, "main: the written file is not `render(rows)`")
        code, stdout, _ = run_cli_io(["--root", str(case), "--out", str(out), "--check"])
        expect(code == 0, f"main: --check exited {code} on a file it just wrote")
        expect("up to date" in stdout, f"main: --check did not say it is up to date: {stdout!r}")
        out.write_bytes(out.read_bytes().replace(b"Kit\tzeta\t", b"Kit\tzeta \t", 1))
        code, _, stderr = run_cli_io(["--root", str(case), "--out", str(out), "--check"])
        expect(code == 1, f"main: --check exited {code} on a stale file, expected 1")
        expect("stale" in stderr, f"main: --check did not report staleness: {stderr!r}")
        missing = Path(td) / "absent.tsv"
        code, _, _ = run_cli_io(["--root", str(case), "--out", str(missing), "--check"])
        expect(code == 1, f"main: --check exited {code} on a missing file, expected 1")
        code, stdout, _ = run_cli_io(["--root", str(case), "--out", str(out), "--print-digest"])
        expect(
            code == 0 and stdout.strip() == digest,
            f"main: --print-digest printed {stdout.strip()!r}, expected {digest}",
        )

    # 5. A `--root` that is not a directory is exit 2, never an empty baseline.
    code, _, stderr = run_cli_io(
        ["--root", str(case / "no-such-root"), "--out", "/dev/null", "--quiet"]
    )
    expect(
        "no-such-root" in stderr,
        f"main: a missing --root did not name the path: {stderr[-300:]!r}",
    )
    expect(code == 2, f"main: a missing --root exited {code}, expected 2")

    # 6. A duplicate `(module, name)` is an error (exit 1), and the duplicate fixture
    #    is caught even beside the dev shell's generated `grail.local.wiz` (which
    #    declares `same` a third time and must not be seen).
    dup = FIXTURES / "legacy-names-duplicate"
    dup_rows, _, dup_errors = rows_for([dup], REPO)
    expect(len(dup_errors) == 1, f"duplicate: expected one error, got {dup_errors}")
    expect(
        "Two.wiz:4 and" in (dup_errors[0] if dup_errors else "")
        and "Two.wiz:6" in (dup_errors[0] if dup_errors else ""),
        f"duplicate: the error does not name both locations: {dup_errors}",
    )
    expect(
        not any(path.endswith("grail.local.wiz") for _, _, _, path, _ in dup_rows),
        "duplicate: the dev shell's `grail.local.wiz` was scanned",
    )
    code, _, stderr = run_cli_io(["--root", str(dup), "--out", "/dev/null", "--quiet"])
    expect(code == 1, f"duplicate: main exited {code}, expected 1")
    expect("duplicate declaration" in stderr, f"duplicate: main did not report it: {stderr!r}")

    # 6b. The same-name pair the tree really has: one module name at two different
    #     files with the same reason is emitted twice (not an error).
    with tempfile.TemporaryDirectory() as td:
        repo = Path(td)
        for package in ("tower", "other"):  # (not `selfhost`: those paths are real fragments)
            (repo / package).mkdir()
            # (`f`, not `main`: entry names are exempt from rows, see 6c)
            (repo / package / "Main.wiz").write_text("def f : Nat := 0\n", encoding="utf-8")
        towers, _, pair_errors = rows_for([repo / "tower", repo / "other"], repo)
        expect(not pair_errors, f"pair: two packages' `Main` reported as duplicates: {pair_errors}")
        expect(
            len(towers) == 2 and {row[0] for row in towers} == {"Main"},
            f"pair: expected two `Main` rows, got {towers}",
        )

    # 6c. The driver's entry names (`main`, `package`) never get a row: they are looked up
    #     unqualified in a target file whose module is `""`, so no prefix applies.
    with tempfile.TemporaryDirectory() as td:
        repo = Path(td)
        (repo / "pkg").mkdir()
        (repo / "pkg" / "Main.wiz").write_text(
            "def main : Nat := 0\ndef f : Nat := 2\n", encoding="utf-8")
        (repo / "pkg" / "Lib.wiz").write_text("def g : Nat := 3\n", encoding="utf-8")
        entry_rows, _, _ = rows_for([repo / "pkg"], repo)
        expect([row[1] for row in entry_rows] == ["g"],
               f"entry: expected only the module's `g`, got {entry_rows}")

    # 6d. A module's principal name (its leaf, or the whole module path) keeps its bare
    #     form: the prefix would make it `M.M`, and `Int` -> `Int.Int` is not a migration.
    with tempfile.TemporaryDirectory() as td:
        repo = Path(td)
        (repo / "A").mkdir()
        (repo / "A" / "Foo.wiz").write_text("structure Foo where\n  x : Nat\n", encoding="utf-8")
        prow, _, _ = rows_for([repo / "A"], repo)
        expect(prow == [], f"principal: expected no rows, got {prow}")

    # 6e. A file a build script compiles as a target (`build FILE … --no-main`) or splices
    #     into a generated program (`cat "$ROOT/FILE"`) is not a module: no rows.
    with tempfile.TemporaryDirectory() as td:
        repo = Path(td)
        (repo / "web").mkdir()
        (repo / "web" / "page.wiz").write_text("def helper : Nat := 0\n", encoding="utf-8")
        (repo / "web" / "Spliced.wiz").write_text("def part : Nat := 1\n", encoding="utf-8")
        (repo / "web" / "Lib.wiz").write_text("def kept : Nat := 2\n", encoding="utf-8")
        (repo / "web" / "build-x.sh").write_text(
            'build web/page.wiz -o "$OUT/x.mjs" --no-main\n'
            'cat "$ROOT/web/Spliced.wiz" > "$OUT/gen.wiz"\n', encoding="utf-8")
        srows, _, _ = rows_for([repo / "web"], repo)
        expect([row[1] for row in srows] == ["kept"], f"script: expected only `kept`, got {srows}")

    # 6f. A page manifest's snippets are targets (`web/landing_check.py` compiles each
    #     standalone with `wiz check -I lib`): no rows.
    with tempfile.TemporaryDirectory() as td:
        repo = Path(td)
        (repo / "web" / "landing" / "snippets").mkdir(parents=True)
        (repo / "web" / "landing" / "snippets" / "a.wiz").write_text("def ex : Nat := 0\n", encoding="utf-8")
        (repo / "web" / "landing" / "snippets.json").write_text(
            '{"snippets": [{"file": "a.wiz"}]}\n', encoding="utf-8")
        (repo / "web" / "Lib.wiz").write_text("def kept : Nat := 1\n", encoding="utf-8")
        mrows, _, _ = rows_for([repo / "web"], repo)
        expect([row[1] for row in mrows] == ["kept"], f"manifest: expected only `kept`, got {mrows}")

    # 7. The policy knobs stay policy: the default roots are the plan's seven, and a
    #    repository without them falls back to the repository itself.
    expect(
        DEFAULT_ROOTS == ("lib", "scry/src", "scry/gen", "hdl/src", "tower", "web", "selfhost"),
        f"roots: DEFAULT_ROOTS is {DEFAULT_ROOTS}",
    )
    with tempfile.TemporaryDirectory() as td:
        expect(
            default_roots(Path(td)) == [Path(td)],
            "roots: a repository with none of the seven roots did not fall back to itself",
        )

    # 8. The scanner this generator shares with check-names has not drifted on the
    #    real tree: regenerating from the default roots reproduces the committed
    #    file's digest (`--check` is the byte-level gate; this is the semantic one,
    #    so a shared-scanner change that reorders or drops a declaration shows up
    #    even if the file was regenerated).  It runs the generator's own path and
    #    writes nothing; on this repository it is ~1 s.
    try:
        tree_rows, _, tree_errors = rows_for(default_roots(REPO), REPO, read_neutral(DEFAULT_OUT))
        current = load_rows(DEFAULT_OUT)
        recorded = recorded_digest(LEGACY_MODULE)
    except OSError as exc:
        failures.append(f"committed: cannot read the tree or the baseline: {exc}")
    else:
        expect(not tree_errors, f"committed: the tree has duplicate declarations: {tree_errors}")
        expect(bool(current), f"committed: {DEFAULT_OUT} has no rows")
        expect(
            digest_of(current) == digest_of(tree_rows),
            f"committed: {DEFAULT_OUT} digests {digest_of(current)}, but the tree scans to "
            f"{digest_of(tree_rows)}; run scripts/gen-legacy-names.py",
        )
        expect(
            recorded in (None, digest_of(tree_rows)),
            f"committed: {LEGACY_MODULE.relative_to(REPO)} records {recorded}, "
            f"but the tree scans to {digest_of(tree_rows)}",
        )

    if failures:
        for failure in failures:
            print(f"self-test FAIL: {failure}", file=sys.stderr)
        return 1
    print(
        "gen-legacy-names self-test: ok (8 cases: the seven rows and their reason classes "
        "and module name, the `__root__` exemptions and the dev-shell file skipped, "
        "render's header and sort, the semantic digest, write/--check/--print-digest "
        "through main, a missing root, a duplicate declaration, the two-package module "
        "pair, the roots policy, the committed baseline against the tree)"
    )
    return 0


def load_rows(path: Path) -> list[tuple[str, str, str, str, int]]:
    """The rows of an existing `legacy-names.tsv` (its own generator's output)."""
    text = path.read_text(encoding="utf-8")
    rows: list[tuple[str, str, str, str, int]] = []
    for line in text.splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        module, name, reason, file, line_text = line.split("\t")
        rows.append((module, name, reason, file, int(line_text)))
    return rows


def recorded_digest(path: Path) -> str | None:
    """The digest constant in `Wiz/LegacyNames.lean`, or None when it is absent."""
    if not path.is_file():
        return None
    m = RECORDED_DIGEST_RE.search(path.read_text(encoding="utf-8"))
    return m.group(1) if m else None


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate the namespace compatibility allowlist (legacy-names.tsv)."
    )
    parser.add_argument("--self-test", action="store_true",
                        help="run the fixtures instead of scanning the tree")
    parser.add_argument(
        "--root", type=Path, action="append", metavar="DIR",
        help="module root to scan (repeatable; default: lib, scry/src, scry/gen, hdl/src, tower, web, selfhost)",
    )
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, metavar="FILE",
                        help="output file (default: legacy-names.tsv)")
    parser.add_argument("--previous", type=Path, metavar="FILE",
                        help="the baseline whose `module-stripped` rows are preserved "
                             "(default: the output file)")
    parser.add_argument("--quiet", action="store_true", help="print the summary only")
    parser.add_argument("--check", action="store_true",
                        help="do not write; fail if the file differs from the tree")
    parser.add_argument("--print-digest", action="store_true",
                        help="print the SHA-256 of the generated bytes and exit")
    parser.add_argument("--lean", type=Path, metavar="FILE",
                        help="also write the allowlist as a Lean module (stage 3)")
    parser.add_argument("--selfhost", type=Path, metavar="FILE",
                        help="also write the allowlist as the self-hosted resolver's "
                             "module (stage 4)")
    parser.add_argument("--update-digest", action="store_true",
                        help="also update the digest in Wiz/LegacyNames.lean")
    args = parser.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.root:
        roots = [root.resolve() for root in args.root]
    else:
        roots = default_roots(REPO)

    for root in roots:
        if not root.is_dir():
            print(f"gen-legacy-names: --root {root} is not a directory", file=sys.stderr)
            return 2

    neutral = read_neutral(args.previous or args.out)
    rows, per_root, errors = rows_for(roots, REPO, neutral)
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

    if args.lean:
        write_lean(args.lean.resolve(), rows, digest)
        if not args.quiet:
            print(f"  {args.lean}: {len({(m, n) for m, n, *_ in rows})} keys")
    if args.selfhost:
        write_selfhost(args.selfhost.resolve(), rows, digest)
        if not args.quiet:
            print(
                f"  {args.selfhost}: "
                f"{len({(m, n) for m, n, r, *_ in rows if r != 'module-stripped'})} keys"
            )
    if args.update_digest:
        changed = update_digest(LEGACY_MODULE, digest)
        if not args.quiet:
            print(
                f"  Wiz/LegacyNames.lean: digest {'updated' if changed else 'already current'}"
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
