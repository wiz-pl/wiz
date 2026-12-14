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

The rows come from the ``--allowlist`` file (one generated table per migration
batch, the same shape as the old ``legacy-names.tsv`` rows), so the classes are not
re-derived here. Rewrites are whole-word matches of the *full old name*, which is what
keeps a batch scoped: a short name that another module also owns (``Settings`` in
``lib/Grail.wiz``) is never touched — the bug that broke the tower batch.

    scripts/name-batch.py hdl/src/Hdl/Pipe.wiz --allowlist rows.tsv            # report
    scripts/name-batch.py hdl/src/Hdl/Pipe.wiz --allowlist rows.tsv --apply    # rewrite
    scripts/name-batch.py FILE --roots hdl,Tests --allowlist rows.tsv          # where to use

After ``--apply``: run ``check-names.py --quiet``, check the touched modules and run
their group. A batch renames *declarations and uses*; it does not decide API questions.

Two classes need more than ``--apply``:
* **Lean drivers.** ``.lean`` test drivers embed Wiz programs but are not ``.wiz``
  importers, so the default scan never reaches them: pass ``--lean-strings``. When a
  driver's ``import`` sits in a different literal from the uses (``ScryProver``), the
  per-literal check still skips them; pass ``--force-file`` for that driver.
* **Bare ``def`` rows.** The file that declares a bare name keeps it (a local use may be
  the name), while the same tool rewrites that bare name's uses in *other* files — a name
  that will not exist. Filter those rows out of the allowlist you feed ``--allowlist``
  (keep the entries for the module's dotted rows), so the batch never pairs them.
* **The type-subtree case.** A module with a bare type/class *and* dotted members
  (``UIntN``/``UIntN.toNat``) must move them together, or dot notation breaks (the
  member's namespace no longer matches the type's name). ``--migrate-bare`` lifts the
  own-file guard so the declaration and all uses rename in one pass; the dry report's
  per-file counts are the review. A module with bare rows and no members may still be
  left alone (there is nothing to keep it consistent with), but the mode is harmless.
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


def rename_lean_strings(s: str, pairs, module: str, force: bool = False,
                        module_imports: dict[str, set[str]] | None = None) -> str:
    """Rename inside Lean string literals, except a case's `name := "..."`.

    Test drivers embed Wiz programs and their expected output as Lean strings, so a
    declaration rename must reach those literals too. Comments and the `name :=` field
    (a case's title) are left alone: the Pipe batch corrupted `pipeline arrows (Pipe/Flow)`
    that way, and prose in `--` comments is not code.
    """
    # One alternation, longest name first: the per-pair `re.sub` loop was O(pairs) per
    # *literal* and a 663-name batch over Tests/ took twenty minutes.
    names = sorted((name for name, _ in pairs), key=len, reverse=True)
    # A preceding `/` means a path segment, not a declaration: `lib/Web/Wire.wiz` names
    # the Web package's Wire, not Hdl.Core's (the same class of lookalike as `Flow`).
    pat = re.compile(r"(?<![A-Za-z0-9_./-])(?:" + "|".join(re.escape(n) for n in names) + r")(?![A-Za-z0-9_])")
    mapping = dict(pairs)
    # A program is often concatenated from several literals; the `import <module>` is in
    # one of them and the uses in the next (`okLibs ("import Hdl.Core\n…" ++ "… HwTy …")`).
    # A literal is renamed when its **scope** imports the module: the enclosing case block
    # (`{ name := … }`), or, for a top-level helper def outside the cases, that def. A
    # Prelude-only helper (shareLetHook) has no import in its def and keeps its own
    # `ShareLet`; `hdlArbNSynthesis`'s body does import Core and its `Verilog.emit`
    # literals are renamed with it.
    case_starts = [m.start() for m in re.finditer(r'\n[ \t]*\{ name := "', s)]
    def_starts = [m.start() for m in re.finditer(r'(?:^|\n)(?:private\s+)?(?:def|example|theorem)\s', s, re.M)]
    scope_import: dict[tuple[int, int], bool] = {}

    def visible(text: str) -> bool:
        """Is `module` visible through `text`'s imports (transitively)?"""
        if module_imports is None:
            return bool(re.search(r"import\s+" + re.escape(module) + r"(?![\w.])", text))
        seen = set(re.findall(r"import\s+([\w.]+)", text))
        frontier = list(seen)
        while frontier:
            for n in module_imports.get(frontier.pop(), ()):
                if n not in seen:
                    seen.add(n)
                    frontier.append(n)
        return module in seen

    def in_importing_scope(i: int) -> bool:
        import bisect
        kc = bisect.bisect_right(case_starts, i) - 1
        kd = bisect.bisect_right(def_starts, i) - 1
        # compare the *positions*, not the indices into two different lists
        kc_start = case_starts[kc] if kc >= 0 else -1
        kd_start = def_starts[kd] if kd >= 0 else -1
        if kc_start > kd_start:
            start = case_starts[kc]
            end = case_starts[kc + 1] if kc + 1 < len(case_starts) else len(s)
            key = (0, kc)
        elif kd >= 0:
            start = def_starts[kd]
            ends = [x for x in ((def_starts[kd + 1] if kd + 1 < len(def_starts) else len(s)),
                                (case_starts[kc + 1] if kc + 1 < len(case_starts) else len(s))) if x > start]
            end = min(ends) if ends else len(s)
            key = (1, kd)
        else:
            return False
        if key not in scope_import:
            scope_import[key] = visible(s[start:end])
        return scope_import[key]
    out = []
    i, n = 0, len(s)
    while i < n:
        if s.startswith('--', i):
            j = s.find('\n', i)
            j = n if j < 0 else j
            out.append(s[i:j]); i = j; continue
        if s.startswith('/-', i):
            j = s.find('-/', i + 2)
            j = n if j < 0 else j + 2
            out.append(s[i:j]); i = j; continue
        # Lean raw strings (`r"…"`, `r#"…"#`): the same rewrite rule as a quoted
        # literal, but the closing delimiter is `"#` (hashes) or `"`. A driver that
        # embeds a program in a raw string holds the old names exactly like the
        # quoted form (Infoview's `#term match Json.parse …` case did).
        if s.startswith('r#"', i) or s.startswith('r##"', i):
            hashes = s.count('#', i, s.find('"', i))
            j = s.find('"' + '#' * hashes, i + 2 + hashes)
            j = n - 1 if j < 0 else min(j + hashes, n - 1)
            lit = s[i:j + 1]
            line_start = s.rfind('\n', 0, i) + 1
            prefix = s[line_start:i]
            if re.search(r'name\s*:=\s*$', prefix):
                out.append(lit)
            elif force or visible(lit) or in_importing_scope(i):
                out.append(pat.sub(lambda m: mapping[m.group(0)], lit))
            else:
                out.append(lit)
            i = j + 1; continue
        if s.startswith('r"', i):
            j = s.find('"', i + 2)
            j = n - 1 if j < 0 else j
            lit = s[i:j + 1]
            line_start = s.rfind('\n', 0, i) + 1
            prefix = s[line_start:i]
            if re.search(r'name\s*:=\s*$', prefix):
                out.append(lit)
            elif force or visible(lit) or in_importing_scope(i):
                out.append(pat.sub(lambda m: mapping[m.group(0)], lit))
            else:
                out.append(lit)
            i = j + 1; continue
        if s[i] == '"':
            j = i + 1
            while j < n:
                if s[j] == '\\':
                    j += 2
                elif s[j] == '"':
                    break
                else:
                    j += 1
            j = min(j, n - 1)
            lit = s[i:j + 1]
            line_start = s.rfind('\n', 0, i) + 1
            prefix = s[line_start:i]
            if re.search(r'name\s*:=\s*$', prefix):
                out.append(lit)  # the case title, not a program
            elif force or visible(lit) or in_importing_scope(i):
                # A *program* literal is renamed only when it imports the module. A file
                # can hold several programs: Hdl.lean's `shareLetHook` imports Prelude
                # only, and its own `class ShareLet` is not Core's, but a file-level
                # `import Hdl.Core` (in other literals) once renamed it into
                # `Hdl.Core.ShareLet` and broke the case. Expected outputs are left stale
                # on purpose: the group's got-list blesser regenerates them.
                lit = pat.sub(lambda m: mapping[m.group(0)], lit)
                out.append(lit)
            else:
                out.append(lit)
            i = j + 1; continue
        out.append(s[i]); i += 1
    return ''.join(out)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("file")
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--lean-strings", action="store_true",
                    help="also rename inside Lean string literals (not case names/prose)")
    ap.add_argument("--migrate-bare", action="store_true",
                    help="rename a bare name the module itself declares (the type-subtree "
                         "case: the declaration and every use move together, so dot "
                         "notation keeps resolving). Review the dry report's counts and "
                         "validate with the module's groups")
    ap.add_argument("--roots",
                    default="lib,scry,hdl,tower,web,selfhost,Tests,docs,examples,bench,infoview,scripts,tools")
    ap.add_argument("--allowlist", default=None,
                    help="the migration row table (module, old name, class, file, line); required")
    ap.add_argument("--force-file", action="append", default=[],
                    help="rewrite this file even when it does not import the module (a .wiz "
                         "example naming the module's declarations through a re-export, or a "
                         ".lean driver's literals); repeatable")
    ap.add_argument("--lean-only", action="store_true",
                    help="run only the embedded-program pass; leave the .wiz sources alone "
                         "(for a driver fix after the declarations are already migrated)")
    ap.add_argument("--skip-name", action="append", default=[],
                    help="inside a forced file, leave this old name alone (a lookalike from "
                         "another module, e.g. lib's BitVec.isTrue); repeatable")
    args = ap.parse_args()

    rows = []
    if not args.allowlist:
        print("name-batch: --allowlist FILE is required (the legacy-names.tsv baseline was "
              "removed by the migration)", file=sys.stderr)
        return 2
    allowlist = pathlib.Path(args.allowlist)
    for line in allowlist.read_text(encoding="utf-8").splitlines():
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
    # A module's declarations are visible to every file that imports it, directly or
    # through a chain: importing merges the imported module's whole state, so a use in a
    # transitive importer resolves exactly as in a direct one. The old direct-only scope
    # left those uses stale (`lib/Ring.wiz` reaches `Eq.symm` through `Nat → Logic`; it was
    # the first normal-Prelude failure after the Logic batch).
    imports_of: dict[str, set[str]] = {}
    for p in (q for q in ROOT.rglob("*.wiz")
              if ".lake" not in q.parts and ".git" not in q.parts):
        try:
            text = p.read_text(encoding="utf-8", errors="ignore")
        except OSError:
            continue
        imports_of[p.relative_to(ROOT).as_posix()] = set(
            re.findall(r"^(?:open\s+)?import\s+([\w.]+)\s*$", text, re.M))
    impl = {rel: module_of(rel) for rel in imports_of}
    module_imports: dict[str, set[str]] = {}
    for rel, ims in imports_of.items():
        module_imports.setdefault(impl[rel], set()).update(ims)
    seen: set[str] = {module}
    changed_seen = True
    while changed_seen:
        changed_seen = False
        for rel, ims in imports_of.items():
            if ims & seen and impl[rel] not in seen:
                seen.add(impl[rel])
                changed_seen = True
    scoped: set[str] = {args.file} | {rel for rel in imports_of if impl[rel] in seen}

    roots = [ROOT / r for r in args.roots.split(",") if (ROOT / r).exists()]
    generated = {"selfhost/LegacyNames.wiz", "Wiz/LegacyNamesData.lean", "legacy-names.tsv"}
    files = [p for p in (p for root in roots for p in root.rglob("*")
                         if p.suffix in (".wiz", ".lean", ".md")
                         and ".lake" not in p.parts and ".git" not in p.parts)
             if p.relative_to(ROOT).as_posix() not in generated]
    changed = []
    forced = set(args.force_file)
    skip = set(args.skip_name)
    for p in ([] if args.lean_only else files):
        try:
            s = p.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        rel = p.relative_to(ROOT).as_posix()
        # `.lean` files are handled below, where only program string literals are
        # rewritten (comments and case titles are not code). The generic rewrite here
        # would rename prose in a forced driver.
        if p.suffix in ('.lean', '.md'):
            continue
        # A forced file may use both the module's declarations and another module's
        # identically named one (`BitVec.isTrue` is Hdl.Core's lemma and lib's); the
        # caller names the lookalikes to leave alone.
        fpairs = [(n, t) for n, t in pairs if n not in skip] if rel in forced else pairs
        # A bare old name can be the file's *own* declaration (`HTree`'s constructor
        # `emp`, `Patch`'s `set`); renaming it corrupts a local name, and the compiler
        # then rejects the constructor. The batch is about uses of the renamed module's
        # names, so leave a name the file itself declares alone and report it.
        own: set[str] = set()
        if p.suffix == '.wiz':
            try:
                decls, _ = wizdecls.scan_file(p, module_of(rel), rel)
                own = {d.source for d in decls}
            except Exception:
                own = set()
            for line in s.splitlines():
                m = re.match(r"\s*\| ([A-Za-z_][A-Za-z0-9_]*)\s*(?:\(|$)", line)
                if m:
                    own.add(m.group(1))
        kept: list[tuple[str, str]] = []
        for name, t in fpairs:
            if '.' not in name and name in own and not args.migrate_bare:
                print(f"  SKIP-LOCAL {rel}: '{name}' is declared in this file")
            else:
                kept.append((name, t))
        fpairs = kept
        b = s
        for name, t in sorted(fpairs, key=lambda nt: len(nt[0]), reverse=True):
            s = re.sub(r"(?<![A-Za-z0-9_.])" + re.escape(name) + r"(?![A-Za-z0-9_])", t, s)
        hits = sum(len(re.findall(r"(?<![A-Za-z0-9_.])" + re.escape(name) + r"(?![A-Za-z0-9_])", b))
                   for name, _ in fpairs)
        if rel not in scoped and rel not in forced:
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
    if args.lean_strings:
        forced = set(args.force_file)
        for p in (q for q in files if q.suffix == '.lean'):
            try:
                s = p.read_text(encoding='utf-8')
            except (OSError, UnicodeDecodeError):
                continue
            rel = p.relative_to(ROOT).as_posix()
            force = rel in forced
            # Only a driver whose embedded programs import the module can mean *its*
            # declarations: `Tests/Groups/Wire.lean` exercises the Web package's `Wire`
            # (testing `lib/Web/Wire.wiz`), and `HdlSignal.lean` uses lib's `BitVec`.
            # A forced driver names the module's declarations through a re-export
            # (`Hdl.Signal`'s programs use `ClockDomain` from Hdl.Core without an
            # `import Hdl.Core` literal).
            if (not force and module_imports is None
                    and not re.search(r"import\s+" + re.escape(module) + r"(?![\w.])", s)):
                continue
            t = rename_lean_strings(s, pairs, module, force=force,
                                    module_imports=module_imports)
            if t != s:
                cnt = sum(len(re.findall(r"(?<![A-Za-z0-9_.])" + re.escape(name) + r"(?![A-Za-z0-9_])", s))
                          for name, _ in pairs)
                changed.append((p.relative_to(ROOT).as_posix(), cnt))
                if args.apply:
                    p.write_text(t, encoding='utf-8')
    # The trust ledgers are reviewed data (reason/owner/date), but their declaration and
    # item columns are derived from the declarations: follow the renames, or the trust
    # walk reports every renamed trust source as new+stale. (The walk is the check; this
    # keeps a batch from tripping it.)
    for base in (ROOT / ".github" / "trust-baseline.tsv", ROOT / "scry" / "trust-baseline.tsv"):
        if not base.exists():
            continue
        b = base.read_text(encoding="utf-8")
        u = b
        for name, tgt in sorted(pairs, key=lambda nt: len(nt[0]), reverse=True):
            u = re.sub(r"(?<![A-Za-z0-9_.])" + re.escape(name) + r"(?![A-Za-z0-9_])", tgt, u)
        if u != b:
            changed.append((base.relative_to(ROOT).as_posix(),
                            sum(len(re.findall(r"(?<![A-Za-z0-9_.])" + re.escape(name) + r"(?![A-Za-z0-9_])", b)) for name, _ in pairs)))
            if args.apply:
                base.write_text(u, encoding="utf-8")
    for p, n in changed[:12]:
        print(f"  {'rewrote' if args.apply else 'would rewrite'} {p} ({n} occurrence(s))")
    if len(changed) > 12:
        print(f"  … {len(changed) - 12} more file(s)")
    print(f"{'applied' if args.apply else 'dry run'}: {len(changed)} file(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
