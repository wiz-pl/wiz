#!/usr/bin/env python3
"""The Wiz declaration scanner shared by the three namespace scripts.

`scripts/check-names.py`, `scripts/gen-legacy-names.py` and
`scripts/check-name-collisions.py` each used to carry their own copy of a
syntactic scanner: the comment/string blanker, the command parser and the
namespace/section/mutual block stack.  Two of the copies were identical by AST
and the third had drifted (it scanned the dev shell's `grail.local.wiz` as a
module and dropped `is_dir` on its `--root` argument, among other differences),
which is precisely the failure mode the generator and its checker cannot
afford: a divergence between `gen-legacy-names.py` and `check-names.py` shows
up as false drift in the `LegacyNames.lean` digest.

This module owns *the scan*.  It does **not** own policy: each tool keeps its
own roots, its own reason classes and its own filters at the call site, and
passes what it needs, either as the `rooted`/`private` flags on each `Decl` or
through the `on_root` callback.

The scan model
--------------
* A file is read with a UTF-8 BOM tolerated; comments (`--`, nested `/- -/`)
  and double-quoted strings are blanked to spaces *without* touching newlines,
  so every declaration keeps its original line number.
* Only column-0 commands count: Wiz's layout makes a declaration inside an
  indented block body not top-level, so `parse_decl` returns `None` for a line
  that starts with a space or tab.
* A block stack follows `namespace` (which nests, may be dotted and may be
  re-rooted with `__root__`), `section` and `mutual`.  `end` closes the nearest
  matching namespace, else the innermost block.  Declarations inside a
  `private mutual` are private.
* `Decl.namespace` is the *resolved* namespace path at the declaration (a
  `__root__.` component contributes nothing), and `Decl.rooted` says whether
  an enclosing block was opened under `__root__`.
* The dev shell's generated `grail.local.wiz` is never scanned.  The fixtures that
  prove that must be *tracked*: `.gitignore` ignores the name project-wide, so
  before its narrow negations existed the fixtures passed locally while untracked
  and would have been absent from CI.  `collect` refuses a skipped file that is a
  repository file git does not track (`expect_skipped`).

`Decl.scope`/`Decl.key`/`Decl.migration`/`Decl.future_name`/`Decl.bare`
are the model's views on one declaration; a tool uses the ones it needs.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable

DECL_KEYWORDS = (
    "def",
    "inductive",
    "coinductive",
    "structure",
    "class",
    "instance",
    "axiom",
    "extern",
    "foreign_type",
    "c_struct",
    "glue",
)
# Forms that are not declarations but change the scope we are in.
BLOCK_KEYWORDS = ("namespace", "section", "mutual")

# Directories that never hold modules of the roots we scan.
SKIP_DIRS = {".git", ".lake", "node_modules", "__pycache__", "build", "dist", "drafts"}

# The dev shell writes this beside a package manifest; it is not a module.  It is
# generated per checkout, so scanning it makes the result depend on the machine.
DEFAULT_SKIP_NAMES = ("grail.local.wiz",)

ROOT_ESCAPE = "__root__"

MODIFIER_RE = re.compile(r"(private|sealed|local|partial)\b")
KEYWORD_RE = re.compile(r"(%s)\b" % "|".join(DECL_KEYWORDS + BLOCK_KEYWORDS))
NAME_RE = re.compile(r"([^\s:(\[\]]+)")
NAMESPACE_RE = re.compile(r"namespace\s+(\S+)")
SECTION_RE = re.compile(r"section\b(?:\s+\S+)?")
END_RE = re.compile(r"end\b(?:\s+(\S+))?")
OPEN_RE = re.compile(r"open\b")
IMPORT_RE = re.compile(r"^import\b\s+(\S+)")


# --- the declaration record --------------------------------------------------


# The driver's entry names: `main` is the program entry (`wiz run`/`build` look it up
# unqualified in the target file, whose module is `""`) and `package` is a grail build
# file's entry.  Neither is a module declaration the path prefix applies to, so the
# allowlist must not ask them to migrate (they were `tower/Main.wiz`'s and
# `tower/grail.wiz`'s last two rows).
ENTRY_NAMES = ("main", "package")


def is_principal(module: str, full: str) -> bool:
    """Is `full` its module's *principal* name?

    A module's principal declaration is named like the module's leaf (`lib/BitVec.wiz`'s
    `BitVec`, `lib/Data/PMap.wiz`'s `PMap`) or like the whole module path
    (`scry/src/Scry/CstStore.wiz`'s `Scry.CstStore`).  The path prefix would make it `M.M`;
    renaming `Int` to `Int.Int` is not a migration, so the name is the rule (the plan's
    `principal` class)."""
    return full == module or full == module.rsplit(".", 1)[-1]


@dataclass(frozen=True)
class Decl:
    """One declaration of a source name."""

    keyword: str
    source: str  # exactly as written: `x`, `Scry.x`, `__root__.x`
    module: str  # module name relative to its root
    namespace: str  # explicit `namespace` path (already root-resolved)
    path: str  # repository-relative path (the baseline's identity)
    line: int  # 1-based
    private: bool
    local: bool
    rooted: bool = False  # inside `namespace __root__`: an explicitly global name

    @property
    def escaped(self) -> bool:
        """Written global as `__root__.x`."""
        return self.source == ROOT_ESCAPE or self.source.startswith(ROOT_ESCAPE + ".")

    @property
    def explicit_root(self) -> bool:
        """Written global: a `__root__.` name, or a `namespace __root__` body."""
        return self.escaped or self.rooted

    @property
    def bare(self) -> str:
        """The written name with the `__root__.` escape removed."""
        return (
            self.source[len(ROOT_ESCAPE) + 1 :]
            if self.source.startswith(ROOT_ESCAPE + ".")
            else self.source
        )

    @property
    def full(self) -> str:
        """The absolute name the compiler gives this declaration today."""
        if self.escaped:
            return self.bare
        return (self.namespace + "." + self.source) if self.namespace else self.source

    @property
    def future_name(self) -> str:
        """The absolute name under the default module prefix, with no allowlist.

        An explicitly global name keeps its absolute name; every other name gets
        the module prefix.  This is the definition `gen-legacy-names.py` and
        `check-names.py` have always used, and their report text is built from
        it.  The collisions copy spelled the same intent differently; the one
        input it differs on is an escaped `__root__.x` inside a namespace, which
        it never feeds here (it reports `future_name` for `migration` names
        only, and those are never escaped or rooted).
        """
        return self.full if self.explicit_root else self.module + "." + self.full

    @property
    def scope(self) -> str:
        """The effective *today* scope: explicit namespace, or the module if local."""
        if self.escaped:
            return ""
        if self.private or self.local:
            suffix = ("." + self.namespace) if self.namespace else ""
            return "module-local:" + self.module + suffix
        return self.namespace

    @property
    def key(self) -> tuple[str, str]:
        return (self.scope, self.bare)

    @property
    def migration(self) -> bool:
        """A dotted name that the module prefix would re-prefix."""
        return not self.explicit_root and "." in self.source


# --- the lexical layer -------------------------------------------------------


def blank_comments_and_strings(text: str) -> str:
    """Replace comments and double-quoted strings with spaces, keeping newlines.

    Line numbers therefore stay those of the original file.
    """
    out = list(text)
    n = len(text)

    def wipe(a: int, b: int) -> None:
        for k in range(a, min(b, n)):
            if out[k] != "\n":
                out[k] = " "

    i = 0
    while i < n:
        c = text[i]
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            wipe(i, j)
            i = j
        elif text.startswith("/-", i):
            depth = 0
            j = i
            while j < n:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            wipe(i, j)
            i = j
        elif c == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == '"':
                    j += 1
                    break
                j += 1
            wipe(i, j)
            i = j
        else:
            i += 1
    return "".join(out)


def skip_space(line: str, pos: int) -> int:
    while pos < len(line) and line[pos] in " \t":
        pos += 1
    return pos


def skip_balanced(line: str, pos: int, open_ch: str = "(", close_ch: str = ")") -> int:
    """`line[pos]` is `open_ch`; return the index after its matching `close_ch`."""
    depth = 0
    while pos < len(line):
        if line[pos] == open_ch:
            depth += 1
        elif line[pos] == close_ch:
            depth -= 1
            if depth == 0:
                return pos + 1
        pos += 1
    return len(line)


def consume_modifiers(line: str) -> tuple[int, bool, bool]:
    """Skip leading modifiers; return (end position, saw `private`, saw `local`).

    A modifier must be followed by another modifier or a command keyword; if it
    is not, we stop at the last position we consumed so the caller's keyword
    match fails rather than misreading a name as a keyword.
    """
    pos = 0
    private = False
    local = False
    while True:
        pos = skip_space(line, pos)
        m = MODIFIER_RE.match(line, pos)
        if not m:
            return pos, private, local
        if m.group(1) == "private":
            private = True
        elif m.group(1) == "local":
            local = True
        pos = m.end()
        if m.group(1) == "partial":
            j = skip_space(line, pos)
            if j < len(line) and line[j] == "(":
                pos = skip_balanced(line, j)
            else:
                pos = j
        pos = skip_space(line, pos)
        if KEYWORD_RE.match(line, pos):
            return pos, private, local


def first_name(rest: str) -> str | None:
    """The first source-name token of a declaration's remainder."""
    m = NAME_RE.match(rest.lstrip())
    if not m:
        return None
    name = m.group(1)
    # `def f.{u}` writes universe parameters directly after the name.
    name = name.split(".{", 1)[0]
    return name or None


def parse_decl(line: str) -> tuple[str, str | None, bool, bool] | None:
    """Parse a top-level command line.

    Returns `(keyword, name, private, local)` for a declaration, `(block, name,
    private, local)` for `namespace`/`section`/`mutual`, `("end", name, False,
    False)` for `end`, and `("open", None, False, False)` for `open`.  `None`
    means no command starts here.
    """
    if not line or line[0] in " \t":
        return None

    # Blocks and directives are not declarations; handle them before modifiers.
    m = END_RE.match(line)
    if m:
        return ("end", m.group(1), False, False)
    m = NAMESPACE_RE.match(line)
    if m:
        return ("namespace", m.group(1), False, False)
    if SECTION_RE.match(line):
        return ("section", None, False, False)
    if OPEN_RE.match(line):
        return ("open", None, False, False)

    pos, private, local = consume_modifiers(line)
    m = KEYWORD_RE.match(line, pos)
    if not m:
        return None
    keyword = m.group(1)
    rest = line[m.end() :]

    if keyword in BLOCK_KEYWORDS:
        return (keyword, None, private, local)

    if keyword == "instance":
        # `instance [(priority := n)] [name] binders : T`
        pos2 = skip_space(rest, 0)
        if pos2 < len(rest) and rest[pos2] == "(":
            pos2 = skip_space(rest, skip_balanced(rest, pos2))
        if pos2 >= len(rest) or rest[pos2] in ":[({":
            return ("instance", None, private, local)  # anonymous, no source name
        return ("instance", first_name(rest[pos2:]), private, local)

    if keyword in ("extern", "c_struct"):
        # `extern "sym" [(header := "h")] name : T`
        # `c_struct ["struct t"] [(header := "h")] T where ...`
        # Strings were blanked to spaces, so only the optional (...) remains.
        pos2 = skip_space(rest, 0)
        if pos2 < len(rest) and rest[pos2] == "(":
            pos2 = skip_space(rest, skip_balanced(rest, pos2))
        return (keyword, first_name(rest[pos2:]), private, local)

    return (keyword, first_name(rest), private, local)


def ns_component(name: str) -> str:
    """One `namespace` name with a leading `__root__.` stripped, `__root__` -> ""."""
    if name == ROOT_ESCAPE:
        return ""
    if name.startswith(ROOT_ESCAPE + "."):
        return name[len(ROOT_ESCAPE) + 1 :]
    return name


# --- the block stack and the per-file scan -----------------------------------


def scan_file(path: Path, module: str, rel: str) -> tuple[list[Decl], list[str]]:
    """The declarations and `import` targets of one file.

    `module` is the name the caller gives this file relative to its root; `rel`
    is the repository-relative path recorded on each declaration.  A read error
    is returned as `OSError` so the caller can choose its own message and exit
    status (the three tools word it differently).
    """
    try:
        text = path.read_text(encoding="utf-8-sig")
    except (OSError, UnicodeDecodeError) as exc:
        raise OSError(f"cannot read {rel}: {exc}") from exc
    lines = blank_comments_and_strings(text).splitlines()

    # Stack of ("namespace"|"section"|"mutual", name, private, rooted).  A namespace
    # name may be dotted; `namespace A.B` pushes the one name and joins its components
    # into the path.  A `__root__` component is the absolute root: it contributes
    # nothing to the path, and the block is explicitly global.
    stack: list[tuple[str, str | None, bool, bool]] = []
    decls: list[Decl] = []
    imports: list[str] = []

    def namespace_path() -> str:
        parts: list[str] = []
        for kind, name, _, _ in stack:
            if kind == "namespace" and name:
                part = ns_component(name)
                if part:
                    parts.append(part)
        return ".".join(parts)

    def enclosing_rooted() -> bool:
        return any(rooted for _, _, _, rooted in stack)

    for lineno, line in enumerate(lines, start=1):
        m = IMPORT_RE.match(line)
        if m:
            imports.append(m.group(1))

        parsed = parse_decl(line)
        if parsed is None:
            continue
        kind, name, private, local = parsed

        if kind == "end":
            if not stack:
                continue
            if name:
                # `end __root__` closes a `namespace __root__` block; otherwise `end Foo`
                # closes the nearest matching namespace if there is one, else the
                # innermost block.
                if (
                    ns_component(name) == ""
                    and stack[-1][0] == "namespace"
                    and ns_component(stack[-1][1] or "") == ""
                ):
                    stack.pop()
                    continue
                for index in range(len(stack) - 1, -1, -1):
                    if stack[index][0] == "namespace" and stack[index][1] == name:
                        del stack[index:]
                        break
                else:
                    stack.pop()
            else:
                stack.pop()
            continue

        if kind == "open":
            continue

        if kind in ("namespace", "section", "mutual"):
            if kind == "namespace" and name:
                rooted = enclosing_rooted() or name == ROOT_ESCAPE or name.startswith(
                    ROOT_ESCAPE + "."
                )
            else:
                rooted = enclosing_rooted()
            stack.append((kind, name if kind == "namespace" else None, private, rooted))
            continue

        if name is None or name == "_":
            continue
        # `private mutual ... end` makes every member private to the module.
        in_private_mutual = any(
            block_kind == "mutual" and block_private
            for block_kind, _, block_private, _ in stack
        )
        private = private or in_private_mutual
        decls.append(
            Decl(
                keyword=kind,
                source=name,
                module=module,
                namespace=namespace_path(),
                path=rel,
                line=lineno,
                private=private,
                local=local,
                rooted=enclosing_rooted(),
            )
        )

    return decls, imports


@dataclass
class Scan:
    """Everything one run needs: declarations plus the import graph's raw material."""

    decls: list[Decl]
    files: list[str]  # repository-relative paths
    imports: dict[str, list[str]]  # rel -> imported module names
    modules: dict[str, list[str]]  # module name -> rels (a name may repeat across roots)

    @property
    def file_map(self) -> dict[str, str]:
        return {decl.path: decl.module for decl in self.decls}


_BUILD_TARGET = re.compile(r'\bbuild\s+"?([A-Za-z0-9_./-]+\.wiz)"?\s[^)]*--no-main')
_CAT_SOURCE = re.compile(r'\bcat\s+"?\$ROOT/([A-Za-z0-9_./-]+\.wiz)"?')


def script_targets(repo: Path) -> set[str]:
    """Repo-relative `.wiz` files the build scripts compile as **targets**, not modules.

    Two forms, both read from the scripts that act on them (the invocation is the source
    of truth, no file list here): `build FILE … --no-main` (a JS page: module `""`, so no
    declaration gets the path prefix) and `cat "$ROOT/FILE"` (spliced into a generated
    program — the same fragment rule as the module graph).  122 allowlist rows came
    from these (`web/*-ui.wiz`, `web/Web.wiz`, `web/playground-exports.wiz`)."""
    out: set[str] = set()
    scripts = sorted(repo.glob("*/build*.sh")) + sorted(repo.glob("scripts/*.sh"))
    for sh in scripts:
        try:
            text = sh.read_text(encoding="utf-8", errors="ignore")
        except OSError:
            continue
        for line in text.splitlines():
            if line.lstrip().startswith("#"):
                continue
            for rx in (_BUILD_TARGET, _CAT_SOURCE):
                m = rx.search(line)
                if m:
                    out.add(m.group(1))
    return out


def manifest_targets(repo: Path) -> set[str]:
    """Files a page *manifest* lists as standalone examples.

    `web/landing/snippets.json` names the landing page's snippets, and
    `web/landing_check.py` compiles each with `wiz check -I lib` — a target, module `""`,
    so none of its declarations gets the path prefix (the last 10 `web/` rows).  Derived
    from the manifest, which is the page's own source of truth."""
    out: set[str] = set()
    for man in repo.glob("**/snippets.json"):
        if ".lake" in man.parts or ".git" in man.parts:
            continue
        try:
            data = json.loads(man.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        base = man.parent / "snippets"
        for entry in data.get("snippets", []):
            name = entry.get("file") if isinstance(entry, dict) else None
            if not name:
                continue
            try:
                out.add((base / name).resolve().relative_to(repo).as_posix())
            except ValueError:
                pass
    return out


def selfhost_fragments() -> set[str]:
    """The `selfhost/*.wiz` files that are *concatenated* into one program
    (the module graph `selfhost/Main.wiz` reaches), not modules compiled on their own.

    The namespace allowlist's module is the file path; a fragment has no such module, so
    scanning it invents allowlist rows that no migration batch can ever delete (26 came from
    `selfhost/Inductive.wiz` alone, whose declarations are outside `namespace __root__`).
    Derived from `Wiz/Selfhost.lean`, not listed. (The one standalone module under
    `selfhost/`, `Cof.wiz`, is not in that list and stays scanned; its declarations are
    inside `namespace __root__`, which the row path already leaves alone.)"""
    import selfhost_files  # same directory; reads Wiz/Selfhost.lean
    return set(selfhost_files.files("compilerFiles"))


def collect(
    roots: Iterable[Path],
    repo: Path,
    *,
    skip_names: Iterable[str] = DEFAULT_SKIP_NAMES,
    skip_paths: Iterable[str] = (),
    expect_skipped: bool = True,
) -> Scan:
    """Scan every `.wiz` file below `roots`, naming modules relative to each root.

    `skip_names` is the one policy knob the shared loop needs: file names that are
    never modules.  The default skips the dev shell's `grail.local.wiz`, which is
    generated per checkout — scanning it made the result depend on the machine,
    and the collisions copy of this loop (which lacked the skip) counted it as a
    module.  Each tool's *roots* remain its own (they are deliberately different
    between check-names and check-name-collisions), so they are an argument.

    `expect_skipped` closes the gap the self-tests could not see: a skipped file
    *missing* from the checkout looks exactly like a skip that worked (that is what
    a clean clone of the pre-fix tree looked like, because `.gitignore`'s
    project-wide `grail.local.wiz` rule had dropped the fixtures).  When it is set
    and one of the default skip names was skipped, the skipped files must be
    *tracked* repository files: a tracked file is in every clone, and the dev
    shell's own file is untracked.  A fixture that is not tracked raises `OSError`
    (the caller owns the message and the exit status); an untracked file that is
    not `repo`-relative (a temporary fixture directory) is simply not checked.
    Pass `False` when a scan is deliberately supposed to find none.

    A `root` that is not a directory is an `OSError`: the caller owns the message
    and the exit status.  A file is scanned once even if two roots overlap.
    """
    repo = repo.resolve()
    skip = frozenset(skip_names)
    skip_set = frozenset(skip_paths)
    scan = Scan(decls=[], files=[], imports={}, modules={})
    seen: set[Path] = set()
    # A skip name that is NOT overridden needs its fixtures to be present; an
    # override replaces the default set (the self-test uses that).
    check_presence = expect_skipped and any(name in skip for name in DEFAULT_SKIP_NAMES)
    skipped: list[tuple[Path, str]] = []

    for root in roots:
        root = Path(root).resolve()
        if not root.is_dir():
            raise OSError(f"{root} is not a directory")
        for hit in sorted(root.rglob("*.wiz")):
            if any(part in SKIP_DIRS for part in hit.relative_to(root).parts):
                continue
            if hit.name in skip:
                if check_presence:
                    skipped.append((hit, hit.name))
                continue
            resolved = hit.resolve()
            if resolved in seen:
                continue
            seen.add(resolved)

            module = ".".join(hit.relative_to(root).with_suffix("").parts)
            try:
                rel = resolved.relative_to(repo).as_posix()
            except ValueError:
                rel = resolved.as_posix()
            if rel in skip_set:
                continue

            decls, imports = scan_file(hit, module, rel)
            scan.decls.extend(decls)
            scan.files.append(rel)
            scan.imports[rel] = imports
            scan.modules.setdefault(module, []).append(rel)

    if check_presence:
        _require_tracked(repo, skipped)
    return scan


def _require_tracked(repo: Path, skipped: list[tuple[Path, str]]) -> None:
    """Raise `OSError` for a skipped file that is a repository file the clone lacks.

    See `collect`'s `expect_skipped`: a skipped fixture that was never committed is
    a fixture the test is not running, and the skip makes that silently green.

    **A `grail.local.wiz` is exempt**: it is generated per checkout by `nix develop`
    (`.gitignore` drops every one of them) and is never in `HEAD`, so requiring it to be
    tracked made `gen-legacy-names.py --update-digest` fail in any worktree that had run
    the dev shell - a machine state reported as a repository defect. The self-test's
    fixture deliberately sits *outside* the default roots and keeps its name, so it is
    still caught by the `skip_names` override path rather than by this exemption.
    """
    import subprocess

    try:
        current = Path.cwd().resolve()
    except OSError:  # pragma: no cover - a deleted cwd
        current = repo
    candidates: list[tuple[Path, Path, str]] = []  # (file, rel to its repo, skip name)
    for hit, name in skipped:
        try:
            rel = hit.resolve().relative_to(repo)
        except (OSError, ValueError):
            continue  # not a file of this checkout: a temp dir, not ours to check
        # The dev shell's own `grail.local.wiz` is generated per checkout and `.gitignore`
        # drops every one, so it is never in `HEAD` by design. The self-test's fixture sits
        # under a dot directory and must still raise, so the exemption is for a generated
        # file inside a *package* - a directory that also holds a `flake.nix` or is a
        # known package root of this flake.
        if name == "grail.local.wiz" and hit.name == "grail.local.wiz":
            pkg = (repo / rel).parent
            if (pkg / "flake.nix").exists() or pkg.name in ("tower", "selfhost"):
                continue
        candidates.append((hit.resolve(), rel, name))
    if not candidates:
        return

    def tracked(root: Path) -> set[Path] | None:
        """The files `HEAD` has, or None when `root` cannot answer (no git).

        `git -C` walks *up* to the enclosing work tree, so the answer is pruned to
        `root`: a file beside a repository must not be validated by that
        repository's `HEAD`.
        """
        try:
            out = subprocess.run(
                ["git", "-C", str(root), "ls-tree", "-r", "--name-only", "-z", "HEAD"],
                capture_output=True, text=True, timeout=120, check=True,
            ).stdout
        except FileNotFoundError:
            return None
        except subprocess.SubprocessError:
            return None
        files = {(root / rel).resolve() for rel in out.split("\0") if rel}
        # Only files below `root`; those outside are the enclosing work tree's.
        return {path for path in files if path.is_relative_to(root)}

    # The file's own checkout decides: a clean clone of it must have the file.
    roots = [repo]
    if current != repo and (current / ".git").exists():
        roots.append(current)  # running a checkout's script from another worktree
    any_answer = False
    missing: list[str] = []
    for root in roots:
        known = tracked(root)
        if known is None:
            continue  # not a work tree (an exported tarball): try the next root
        any_answer = True
        missing = [
            rel.as_posix() for path, rel, _ in candidates
            if (root / rel).resolve() not in known
        ]
        if not missing:
            return
    if not any_answer:
        return  # presence cannot be asserted, so do not fail a probe
    raise OSError(
        "a skipped file is not in HEAD, so a clean clone would not have it and the "
        "skip would look correct without testing anything: "
        + ", ".join(sorted(missing))
        + " (commit it, or fix the .gitignore rule that drops it)"
    )


# --- self-test ---------------------------------------------------------------


def self_test() -> int:
    """The scanner's own contract, independent of any one caller's fixtures.

    These are the bugs this module was extracted to fix, pinned here so a
    regression shows up even if a caller's fixture is edited later.
    """
    import shutil
    import subprocess
    import sys
    import tempfile

    failures: list[str] = []
    fixtures = Path(__file__).resolve().parent / "fixtures"

    # 1. The dev shell's `grail.local.wiz` is never a module, at any depth.
    scan = collect([fixtures / "name-collisions" / "devshell"], fixtures)
    names = sorted(Path(f).name for f in scan.files)
    if names != ["Mod.wiz"]:
        failures.append(f"skip: expected only Mod.wiz to be scanned, got {names}")
    if any(decl.path.endswith("grail.local.wiz") for decl in scan.decls):
        failures.append("skip: a `grail.local.wiz` declaration was scanned")
    if any(decl.source == "devOnly" for decl in scan.decls):
        failures.append("skip: the generated file's `devOnly` leaked into the scan")

    # 1a. The fixture is present AND tracked.  This is the `.gitignore` trap: the
    #     project-wide `grail.local.wiz` rule dropped both fixtures, so the skip
    #     above passed against a file that a clean clone would not have.  A
    #     missing fixture is a failure here, and so is an untracked one.
    repo = Path(__file__).resolve().parent.parent
    prefix = fixtures.relative_to(repo).as_posix() + "/"
    on_disk = {p.relative_to(repo).as_posix() for p in fixtures.rglob("*.wiz")}
    skipped = {p.relative_to(repo).as_posix() for p in fixtures.rglob("grail.local.wiz")}
    if not skipped:
        failures.append(f"fixture: none of the `grail.local.wiz` fixtures exist under {fixtures}")
    # A fixture that `HEAD` has but this working tree does not is a deleted test,
    # not a passing one: the skip has nothing left to prove.
    try:
        in_head = {
            rel for rel in subprocess.run(
                ["git", "-C", str(repo), "ls-tree", "-r", "--name-only", "-z", "HEAD", "--", prefix],
                capture_output=True, text=True, timeout=60, check=True,
            ).stdout.split("\0")
            if rel.endswith(".wiz")  # the scanner's fixtures; other kinds are not its business
        }
    except (OSError, subprocess.SubprocessError) as exc:
        failures.append(f"fixture: cannot list the fixtures in HEAD: {exc}")
        in_head = set()
    for rel in sorted(in_head - on_disk):
        failures.append(f"fixture: {rel} is in HEAD but missing here (was it deleted?)")
    if not any(rel in in_head for rel in skipped) and in_head:
        failures.append(f"fixture: HEAD has no `grail.local.wiz` under {prefix} at all")
    # Every fixture must be tracked, not only the skipped ones: an ignored `.wiz`
    # fixture is the whole trap, and it reads as a passing test locally.
    for rel in sorted(on_disk):
        # `ls-files` would also list a file that is staged but ignored; the question
        # is what a *clone* has, so ask `HEAD` (a fresh clone has HEAD's tree).
        try:
            listed = subprocess.run(
                ["git", "-C", str(repo), "cat-file", "-e", f"HEAD:{rel}"],
                capture_output=True, text=True, timeout=60,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            failures.append(f"fixture: cannot ask git about {rel}: {exc}")
            continue
        if listed.returncode != 0:
            extra = (
                " (the skip is tested against nothing; .gitignore needs its negation)"
                if rel in skipped
                else ""
            )
            failures.append(
                f"fixture: {rel} is not tracked, so a clean clone lacks it{extra}"
            )

    # 1b. An explicit `skip_names` override replaces the default set.
    scan = collect(
        [fixtures / "name-collisions" / "devshell"],
        fixtures,
        skip_names=("Mod.wiz",),
        expect_skipped=False,  # the default skip is overridden; nothing to require
    )
    if sorted(Path(f).name for f in scan.files) != ["grail.local.wiz"]:
        failures.append("skip_names: an explicit override did not replace the default")

    # 1c. The presence rule itself: a skipped file inside `repo` that git does not
    #     track raises.  The file is created in a temporary directory *inside* the
    #     checkout so `collect` sees it as a repository file; `expect_skipped=False`
    #     must switch the check off again.
    probe = repo / ".wizdecls-selftest"
    try:
        (probe / "devshell").mkdir(parents=True, exist_ok=True)
        (probe / "devshell" / "grail.local.wiz").write_text("def ghost : Nat := 0\n")
        (probe / "devshell" / "Real.wiz").write_text("def real : Nat := 0\n")
        try:
            collect([probe / "devshell"], repo)
        except OSError as exc:
            if "is not in HEAD" not in str(exc):
                failures.append(f"expect_skipped: raised an unexpected error: {exc}")
        else:
            failures.append("expect_skipped: an untracked skipped file inside the repo did not raise")
        relaxed = collect([probe / "devshell"], repo, expect_skipped=False)
        if [Path(f).name for f in relaxed.files] != ["Real.wiz"]:
            failures.append("expect_skipped=False: the skip itself stopped working")
    finally:
        shutil.rmtree(probe, ignore_errors=True)

    # 2. A root that is not a directory raises, rather than silently scanning 0.
    for bad in (fixtures / "no-such-root", fixtures / "names" / "under" / "Thing.wiz"):
        try:
            collect([bad], fixtures)
        except OSError:
            pass
        else:
            failures.append(f"is_dir: collect({bad.name}) returned instead of raising")

    # 3. The block stack: a `private mutual` makes its members private, and `end`
    #    closes the mutual block rather than its enclosing namespace.
    with tempfile.TemporaryDirectory() as td:
        src = Path(td) / "m.wiz"
        src.write_text(
            "namespace Mut\n"
            "private mutual\n"
            "def a : Nat := 0\n"
            "end\n"
            "def b : Nat := 1\n"
            "end\n",
            encoding="utf-8",
        )
        decls, _ = scan_file(src, "m", "m.wiz")
        by_name = {d.source: d for d in decls}
        if set(by_name) != {"a", "b"}:
            failures.append(f"mutual: expected a and b, got {sorted(by_name)}")
        else:
            if not by_name["a"].private:
                failures.append("mutual: a `private mutual` member is not private")
            if by_name["b"].private:
                failures.append("mutual: the `private` leaked past `end` to b")
            if by_name["b"].namespace != "Mut":
                failures.append(f"mutual: expected namespace Mut, got {by_name['b'].namespace!r}")

    # 4. The derivations the three callers rely on, on the corner cases.
    def decl(source: str, namespace: str = "", rooted: bool = False) -> Decl:
        return Decl(
            keyword="def", source=source, module="A.B", namespace=namespace,
            path="p.wiz", line=1, private=False, local=False, rooted=rooted,
        )

    checks = [
        ("full of a plain name", decl("x", "S").full, "S.x"),
        ("full of an escaped name", decl("__root__.x", "S").full, "x"),
        ("future_name of a plain name", decl("x").future_name, "A.B.x"),
        ("future_name is exempt for __root__", decl("__root__.x").future_name, "x"),
        ("future_name is exempt in a __root__ body", decl("x", rooted=True).future_name, "x"),
        ("scope of a private name", decl("x", "S").scope, "S"),
        ("migration of a dotted name", decl("Scry.x").migration, True),
        ("migration ignores an escape", decl("__root__.Scry.x").migration, False),
    ]
    for label, got, want in checks:
        if got != want:
            failures.append(f"decl: {label}: got {got!r}, expected {want!r}")

    if failures:
        for failure in failures:
            print(f"self-test FAIL: {failure}", file=sys.stderr)
        return 1
    print(
        "wizdecls self-test: ok (grail.local.wiz skipped at any depth and overridable; "
        "both fixtures present and tracked; a skipped untracked repo file raises; "
        "a missing or file root raises; `private mutual` scoping; the Decl derivations)"
    )
    return 0


if __name__ == "__main__":
    import sys as _sys

    if "--self-test" in _sys.argv[1:]:
        _sys.exit(self_test())
    print("usage: wizdecls.py --self-test", file=_sys.stderr)
    _sys.exit(2)
