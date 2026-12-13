# Contributing to Wiz

Wiz is a dependently typed language with a toolchain that is being moved into Wiz itself.
The tree has two halves:

* the **host** — `Wiz/`, `Main.lean`, `Grail/`, `Tests/` — is Lean: the elaborator, the
  kernel, the compiler and the test driver;
* the **library and toolchain** — `lib/` and `selfhost/` — is Wiz.

Keep the host for the metatheory and the parts that do not have a Wiz equivalent yet; new
library and tooling code should be Wiz where it can be. The direction of record is the
self-hosted compiler compiling the real library (`docs/stages/`, `docs/Status.md`).

## Getting started

```sh
nix develop            # the toolchain; also writes grail.local.wiz (this machine's C/GC paths)
lake build             # the library and the wiz executable
lake build tests       # the test driver
lake test              # every group, each case in its own process
```

Useful selections:

```sh
lake test -- '=language'             # one group; `=name` is exact, `name` is a prefix
lake test -- --list                  # the groups
lake test -- --list-cases '=selfhost' # GROUP<tab>INDEX<tab>NAME for a group
lake test -- '=selfhost#0,3'          # cases 0 and 3 of one group
```

`docs/building.md` has the build, test and CI details; `docs/index.md` maps the
documentation; `docs/stages/` is the staged tour of the implementation.

## Before you send a change

1. **A test.** Add or update a case in the `Tests/` group for the area. A bug is not fixed
   until a case fails before the change and passes after it.
2. **Run what you touched.** Run the group(s) you changed; run `=selfhost` when the
   frontend, elaborator, kernel or compiler changed. Never base work on a tree whose
   `selfhost` group is red — fix the first red case first.
3. **Generated companions.** After adding or removing files, run
   `python3 scripts/repo-subsets.py --write` and
   `python3 scripts/check-companion-lists.py` (corpus spills, name collisions, the
   subset table). A hand-maintained copy of derivable data is a defect:
   derive it (a generator, a computed value) instead. `Builtin.arrow`'s combinators are
   the stated exception.
4. **Trust.** A declaration that adds an `axiom`, a `partial` or a native implementation
   adds a trust source: `#print axioms` is part of the review, the ledger
   (`scripts/trust-ledger.sh`, `.github/trust-baseline.tsv`) records it with a reason, and
   `tests/trust-ledger` must stay green. Do not silence a source — explain it.
5. **Names.** The default namespace of a module is its path (`lib/Args.wiz` → `Args`),
   and the model is total (no allowlist): a declaration you rename or add must keep the
   checker (`scripts/check-names.py`) clean — a bare name outside its module prefix is a
   failure, not a row. The migration plan is `wiz-notes/namespace-plan.md`.

## Style

* Match the surrounding code; comments explain *why* (the invariant, the failure mode),
  not what the next line does.
* Keep a change one idea. A refactor that is not needed for the fix belongs in its own
  commit.
* Update the documentation with the feature: the module header for a library, the relevant
  `docs/stages/` page when a stage changes, and `docs/index.md` if a page is added.

## Review and CI

Branches land through pull requests; CI runs on pull requests and on `integration/*`
branches. Say in the PR what you ran, with counts (`lake test -- '=group'`: N passed, 0
failed), and name the first failing case if something is still red. The self-hosted
toolchain is the acceptance path: `wiz check` on the tree, `grail run`, the `=selfhost`
group, and `selfhost-libdiff` when the library changes.

## Reporting a bug

Use the issue template (`.github/ISSUE_TEMPLATE/bug.md`): a minimal `.wiz` source, the
exact command, the expected and actual output, and `wiz --version`/the commit. A failing
`wiz check` file is worth more than a paragraph.
