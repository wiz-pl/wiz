#!/usr/bin/env python3
"""Check Wiz declarations against the module-prefix rule.

The namespace model gives a module's declarations the module path as a prefix:
`lib/Scry/CstStore.wiz` is module `Scry.CstStore`, so `def lineIndexGo` becomes
`Scry.CstStore.lineIndexGo` and `def Scry.lineIndexGo` becomes
`Scry.CstStore.Scry.lineIndexGo`.  A declaration whose current absolute name does
not sit under its module's prefix is a violation.  There are no exemptions: the
migration allowlist is deleted.

Two kinds of declaration are outside the rule:
  * `__root__.` names and `namespace __root__` bodies are already true-global;
  * a module's principal type keeps its bare name (`wizdecls.is_principal`).
Entry files declaring `main`/`package` and script fragments are not modules and
are skipped by `wizdecls`.

Modes
  normal          Print every violation and a summary; fail on any violation.
  --quiet         Summary only; fail on any violation.  This is the CI gate.
  --self-test     Run the fixture cases.

Usage
  scripts/check-names.py                  check the seven roots
  scripts/check-names.py --quiet          summary; the CI gate
  scripts/check-names.py --root DIR       scan one module root (repeatable)
  scripts/check-names.py --self-test      run the fixture cases

Exit status: 0 clean, 1 violations or a failing self-test; 2 usage or I/O error.

The scanner is `scripts/wizdecls.py`, shared with
`scripts/check-name-collisions.py`.
"""

from __future__ import annotations

import argparse
import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import wizdecls  # the shared scanner, plus its selfhost-fragment rule
from wizdecls import Decl, collect  # noqa: E402  (one shared scanner; see scripts/wizdecls.py)


def under_module_prefix(decl: Decl) -> bool:
    """Does today's full name already sit under the module's own prefix?

    A name equal to the module path does not: the default prefix would make it
    `M.M` (the plan's principal-type case).  A `__root__` declaration is exempt
    from the whole rule and is handled by the caller.
    """
    return decl.full.startswith(decl.module + ".")


# This tool's roots: the library/tool trees the module-prefix check scans.  The
# scanner is shared; the roots are policy and stay here.
DEFAULT_ROOTS = ("lib", "scry/src", "scry/gen", "hdl/src", "tower", "web", "selfhost")


def default_roots(repo: Path) -> list[Path]:
    """The library/tool roots the module-prefix check scans, present in `repo`."""
    present = [repo / name for name in DEFAULT_ROOTS if (repo / name).is_dir()]
    return present or [repo]


REPO = Path(__file__).resolve().parent.parent
FIXTURES = Path(__file__).resolve().parent / "fixtures" / "names"


@dataclass
class Result:
    violations: list[Decl]  # not under the module prefix, not `__root__`
    declarations: int
    files: int


def evaluate(decls: list[Decl], skip_paths: frozenset[str] = frozenset()) -> Result:
    """Find declarations outside their module prefix.

    `skip_paths` are files that are not modules (build targets and script fragments; see
    `wizdecls.script_targets`): their declarations are not violations."""
    violations: list[Decl] = []

    targets = {d.path for d in decls if d.full in wizdecls.ENTRY_NAMES}
    for decl in decls:
        if decl.explicit_root:
            continue  # a `__root__.` or `namespace __root__` declaration is exempt
        if decl.path in targets or decl.path in skip_paths:
            continue  # a target file (it declares `main`/`package`, or a build script)
        if wizdecls.is_principal(decl.module, decl.full):
            continue  # a principal name keeps its bare form (the plan's class)
        if not under_module_prefix(decl):
            violations.append(decl)

    return Result(
        violations=violations,
        declarations=len(decls),
        files=len({decl.path for decl in decls}),
    )


def describe(decl: Decl) -> str:
    modifier = "private " if decl.private else ("local " if decl.local else "")
    return (
        f"{decl.path}:{decl.line}: {modifier}{decl.keyword} {decl.source} "
        f"(module {decl.module}, today `{decl.full}`, under the prefix `{decl.future_name}`)"
    )


def report(result: Result, roots: list[Path], quiet: bool) -> int:
    if not quiet:
        print("check-names: roots " + ", ".join(str(root) for root in roots))
        print(f"  {result.files} .wiz file(s), {result.declarations} declaration(s)")
        print(f"  outside the module prefix: {len(result.violations)}")
        for decl in result.violations:
            print(f"  {describe(decl)}")
    else:
        print(
            f"check-names: {result.files} file(s), {result.declarations} declaration(s), "
            f"{len(result.violations)} outside the prefix"
        )

    if result.violations:
        print(
            f"check-names: FAIL ({len(result.violations)} declaration(s) outside "
            "the module prefix)",
            file=sys.stderr,
        )
        return 1

    print(
        "check-names: clean "
        f"({result.declarations} declaration(s), 0 outside the prefix)"
    )
    return 0


# --- self-test ---------------------------------------------------------------

def analyse_case(name: str) -> tuple[Result, Path]:
    """Scan one fixture tree."""
    case = FIXTURES / name
    scan = collect([case], FIXTURES)
    return evaluate(scan.decls), case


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


def run_cli(argv: list[str]) -> int:
    return run_cli_io(argv)[0]


def self_test() -> int:
    failures: list[str] = []

    # 1. A name under its prefix: module Thing, `def Thing.f`.
    result, case = analyse_case("under")
    if result.violations:
        failures.append(
            f"under: expected no violation, got {len(result.violations)}"
        )
    if run_cli(["--root", str(case), "--quiet"]) != 0:
        failures.append("under: --quiet did not exit 0 on a clean fixture")

    # 2. A dotted name outside the prefix: module Thing, `def Other.f`.
    result, case = analyse_case("dotted")
    if len(result.violations) != 1:
        failures.append(
            f"dotted: expected one violation, got {len(result.violations)}"
        )
    code, out, _ = run_cli_io(["--root", str(case)])
    if code != 1 or "Other.f" not in out:
        failures.append(
            f"dotted: normal mode exited {code}, printed Other.f={('Other.f' in out)}"
        )
    code, out, _ = run_cli_io(["--root", str(case), "--quiet"])
    if code != 1 or "1 outside the prefix" not in out:
        failures.append(
            f"dotted: --quiet exited {code}, summary={out.strip()!r}"
        )

    # 3. `__root__` is exempt.
    result, case = analyse_case("escape")
    if result.violations:
        failures.append(
            f"escape: expected `__root__` to be exempt, got {len(result.violations)} "
            "violation(s)"
        )

    # 3b. A `namespace __root__` body is explicitly global: exempt.
    result, case = analyse_case("rootns")
    if result.violations:
        failures.append(
            f"rootns: expected a `namespace __root__` body to be exempt, got "
            f"{len(result.violations)} violation(s)"
        )

    # 3c. The dev shell's generated `grail.local.wiz` is not a module.  This
    #     fixture has one violation and a sibling generated file that would add
    #     two declarations if it were scanned.
    result, case = analyse_case("devshell")
    if len(result.violations) != 1:
        failures.append(
            f"devshell: expected exactly one violation (scanning `grail.local.wiz` "
            f"would add more), got {len(result.violations)}"
        )
    if any(decl.path.endswith("grail.local.wiz") for decl in result.violations):
        failures.append("devshell: a `grail.local.wiz` declaration was scanned")

    # 4. A missing `--root` is a usage error, not a silent clean scan.
    code = run_cli(["--root", str(FIXTURES / "no-such-root"), "--quiet"])
    if code != 2:
        failures.append(f"root: a missing --root exited {code}, expected 2")

    # 5. The shared scan refuses a skipped file that git does not have in HEAD
    #    (the `.gitignore` trap turned into a failure): a fixture missing from a
    #    clean clone must not read as a passing skip.
    try:
        collect([FIXTURES / "devshell"], FIXTURES)
    except OSError as exc:
        failures.append(f"devshell: the fixture scan raised: {exc}")
    # The skipped fixture is a tracked file of the repository (the `.gitignore`
    # trap: an ignored fixture passed locally and was absent from CI), so asking
    # `collect` for its own repository is clean; the opt-out must not change the
    # scan either.
    if not (FIXTURES / "devshell" / "grail.local.wiz").is_file():
        failures.append("devshell: the skipped fixture is missing from the checkout")
    probe = collect([FIXTURES / "devshell"], FIXTURES, expect_skipped=False)
    if [Path(p).name for p in probe.files] != ["Thing.wiz"]:
        failures.append(
            f"devshell: expect_skipped=False changed the scan: {probe.files}"
        )

    if failures:
        for failure in failures:
            print(f"self-test FAIL: {failure}", file=sys.stderr)
        return 1
    print(
        "check-names self-test: ok (7 cases: name under its prefix, dotted violation "
        "and CLI exit codes, __root__ escape, a `namespace __root__` body, a dev-shell "
        "`grail.local.wiz` skipped, missing --root, and the tracked skipped fixture)"
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    repo = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(
        description="Check declarations against the module-prefix rule."
    )
    parser.add_argument(
        "--root", type=Path, action="append", metavar="DIR",
        help="module root to scan (repeatable; default: lib, scry/src, scry/gen, hdl/src, tower, web, selfhost)",
    )
    parser.add_argument("--quiet", action="store_true",
                        help="summary only; the CI gate")
    parser.add_argument("--self-test", action="store_true",
                        help="run the fixture cases instead of reading the tree")
    args = parser.parse_args(argv)

    if args.self_test:
        return self_test()

    roots = [root.resolve() for root in (args.root or default_roots(repo))]
    for root in roots:
        if not root.is_dir():
            print(f"check-names: --root {root} is not a directory", file=sys.stderr)
            return 2

    try:
        scan = collect(roots, repo, skip_paths=wizdecls.selfhost_fragments())
    except OSError as exc:
        print(f"check-names: {exc}", file=sys.stderr)
        return 2
    if not scan.files:
        print(
            "check-names: no .wiz files found under " + ", ".join(str(root) for root in roots),
            file=sys.stderr,
        )
        return 2

    result = evaluate(
        scan.decls,
        frozenset(wizdecls.script_targets(repo) | wizdecls.manifest_targets(repo)),
    )
    return report(result, roots, args.quiet)


if __name__ == "__main__":
    sys.exit(main())
