# Removing `preludeText`: what the probes measured (agent/sh-prelude, 2026-11-25)

State: `/workspace/wt/sh-prelude`, branch `agent/sh-prelude`, head `6bcc10866` at the
start of this lane (9 commits: a `--lib-prelude` loader behind a flag). Reuben's
instruction: delete `preludeText`, no flag, fix what breaks.

## The instruction that supersedes the flag

The previous five builds plumbed a flag whose library branch had never executed
(`moduleRootSourcesAs .true` was never called outside `--lib-prelude`). Nothing in this
lane's measurements changes that verdict: the flag goes.

## What the probes measured (old binary: `6bcc10866`'s selfhost-checker)

Every probe used the binary the flag-off job built. Scripts: `.scratch/probe-lib*.sh`,
`.scratch/front-lib.sh`, `.scratch/ctrl-front.sh`, logs under `.scratch/logs/`.

| probe | input | result |
|---|---|---|
| trivial (`import Prelude`, `def x : Nat := 1`) | one-shot folder | passes |
| `check input.wiz` with a root that imports a sibling module `B` | `B.wiz` beside it | **found** (P7 "wd, Wd" + P6): the module loader runs |
| `import B`, `B.wiz` missing | | `error: cannot find module B` |
| `-I DIR` with `Inc.wiz` in DIR, `import Inc` | | **found**: `modRoots` parses `-I` |
| `Prelude.wiz` as a DECOY in the `-I` dir (`inductive DecoyNat`) and `#check DecoyNat` | `-I DIR check input.wiz` | `unknown identifier DecoyNat` |
| the same with `--lib-prelude` and both argument orders | | `unknown identifier DecoyNat` |
| a real `lib/Prelude.wiz` in `-I`, `#check castRefl` / `Nat.subFrom` | | `unknown identifier` for both |
| `#check Nat.toString` (library `IO.wiz` only) | | known |
| `import IO` as the first import, `#check Nat.toString` | | known (as if `modCanonical` mapped `IO`→`Prelude`) |
| a root that is a SELFHOST file (`Frontend.wiz`, `Cli.wiz`, `Backend.wiz`, `Parse.wiz`, `CGlue.wiz`) | `check <file>` | `unknown identifier List`, `Nat`, `String`, `Opts`, … — **the same with the flag off** (control): those files have no `import Prelude` of their own, so nothing loads a prelude |
| every selfhost file WITH a preamble (`checkerSource`'s `import IO` / `import Std` / `import Sys`) | `check -I lib -I selfhost --lib-prelude <file>` | Lex 0 errors, Kernel 0 errors; Parse/CParse/CGlue/Frontend/Backend/Cli: `unknown identifier String/List/CTy/Opts` and a parse error, i.e. the prelude was not loaded at all (the root's own imports are what load) |

**The measured shape.** The module loader's root imports are what load: a root that
imports what it uses is checked against whatever `Prelude` the table or the roots give
it. With the old binary that Prelude is always the embedded one (no `Prelude.wiz` in
any `-I` root was read, with or without the flag). The **selfhost sources have no
import header of their own** — not in the files (`Lex.wiz` has `import IO`/`Std`;
`Frontend.wiz`, `Parse.wiz`, `Kernel.wiz`, `CParse.wiz`, `CGlue.wiz`, `Backend.wiz`,
`Cli.wiz` have none) and the preamble that `Selfhost.checkerSource` writes is for the
Lean loader only, because the selfhost driver reads `input.wiz` and its graph from
disk. That is the defect the loader work has to fix first: turning the flag on changed
nothing for the sources that matter, because they import nothing.

**The one unexplained datum.** Probe 12's decoy (`inductive DecoyNat`) in the `-I` dir
gave `#check Nat` → `U0` while `DecoyNat` was unknown, i.e. `Nat` came from somewhere
that is neither the decoy nor a library `Prelude` (the library's `Prelude.wiz` has
`Nat` as an inductive, `#check Nat` → `U0` too, so this is consistent with the library
Prelude answering); the same probe's real `lib/Prelude.wiz` in the same place answered
`castRefl` unknown. One of the two is the shipped binary changing under the lane (it was
rebuilt by a sibling lane at 14:45 and is written non-atomically: `wiz` and `grail` in
`/workspace/wt/train14/.lake/build/bin` were seen 0-byte and mode 644 mid-run). Not
concluded; `.scratch/probe-lib18.sh` repeats it on a toolchain built from this worktree.

**What the SELFHOST files ask of the library prelude** (`.scratch/logs/lib-front`,
same routes). `unknown identifier` there means "the prelude this root loaded does not
declare it" — not a library gap, since the library prelude was not loaded:
`List` `String` `CTyPair` `StrPair` `CTy` `GTy` `SyntaxF` `Syntax` `Nat` `ETm` `Opts`.

## What the next step needs (from the code, not from a guess)

`Wiz/Selfhost.checkerSource` already says what the library route is: `import IO`,
`import Std`, `import Sys` — all library modules — and the toolchain resolves modules
from `Module.toolchainLib` (`<checkout>/lib` from the binary, else `./lib`), with `-I`
after it. That is the model the selfhost driver should copy: compiled-in candidates from
the binary's own location, then `-I`, then the working directory; and the sources need a
header of their own for the selfhost driver too, because it reads files.

## Facts that cost this lane jobs

* `selfhost FLAGS check FILE` — options go BEFORE the subcommand (`selfhost FLAGS check
  FILE`); `check -I DIR FILE` prints a usage error and exits 1 with no output. A probe
  that got "" for every case was this, not a loader result.
* The module loader is the only route the checker takes (`inlineImports = false`); the
  one-shot `checkFile` route is `--oneshot` only.
* `Tests/Elab.buildSelfhostProgram` builds under `/tmp/wiz-selfhost-KEY/<name>` from a
  `flock`'d `<dir>/.lock`; the binary carries its own sources, so "a flag changed" is only
  observable after a rebuild of the checker, not after editing `selfhost/*.wiz`.
* `/workspace/wt/train14/.lake/build/bin/{grail,wiz}` are rewritten non-atomically by a
  sibling lane: a probe that finds them mode 644 is measuring a half-written binary
  (`Permission denied` / `Exec format error`). Build in your own worktree.
