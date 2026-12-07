import Tests.Rig
import Tests.Eval
import Tests.Format
import Tests.Check
import Tests.Parser
import Tests.Elab
import Tests.Groups
import Tests.ElabFix
import Tests.Grail
import Tests.LSP
import Tests.Meta
import Tests.Lint
import Tests.Allocs
import Tests.Scaling
import Tests.FalseFuzz
import Tests.Feral
import Tests.Tower
import Tests.Native
import Tests.Smt
import Tests.Doc

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

open Tests

/-- The groups of the older modules that list their own (`groups` at their end). New
groups are modules of their own under `Tests/Groups/` (`registerGroup`). -/
def moduleGroups : List Group :=
  Check.groups ++
  Doc.groups ++
  ElabFix.groups ++
  Feral.groups ++
  Format.groups ++
  Eval.groups ++
  Grail.groups ++
  Lint.groups ++
  LSP.groups ++
  Meta.groups ++
  Native.groups ++
  Smt.groups ++
  Parser.groups ++
  Rig.groups ++
  Scaling.groups ++
  Tower.groups ++
  []

/-- Every test group: the modules' and the registered ones (`Tests/Groups/`). -/
def allGroups : IO (List Group) := do
  return moduleGroups ++ (← groupRegistry.get).toList

/-- Whether a command-line selector picks a group: `=NAME` exactly, anything else as a
prefix of the group's name. `=NAME#I,J,…` picks only the cases with those indices
(counting from 0) of the group `NAME`; CI splits a long group this way
(`scripts/ci.py`). -/
def selects (g : Group) (arg : String) : Bool :=
  if arg.startsWith "=" then "=" ++ g.name == (arg.splitOn "#")[0]! else g.name.startsWith arg

/-- The cases of `g` that the selectors pick: `none` for all of them. -/
def selectedCases (g : Group) (args : List String) : Option (List Nat) := Id.run do
  let mut ixs : List Nat := []
  if !args.any (selects g) then return none
  for arg in args.filter (selects g) do
    match arg.splitOn "#" with
    | [_, list] => ixs := ixs ++ (list.splitOn ",").filterMap String.toNat?
    | _ => return none
  return some ixs

/-- How many of `g`'s cases the selectors pick: all of them when they name the group
without a `#` list (`selectedCases` returns `none`). This is the denominator of the
`[n/total]` numbering, over the whole invocation rather than one group. -/
def selectedCaseCount (g : Group) (args : List String) : Nat :=
  match selectedCases g args with
  | none => g.cases.length
  | some ixs => ((List.range g.cases.length).filter (ixs.contains ·)).length

/-- The group named `name`, among the suite's and the driver's fixtures (`--run` finds
these; no selector picks them). -/
def findGroup (name : String) : IO (Option Group) := do
  return ((← allGroups) ++ [driverFixtures]).find? (·.name == name)

/-- The arguments of a suite run, checked: an argument that is neither a toolchain flag
nor `--timings`/`--shard` (an unknown or misspelt flag), a selector that picks no group
and a case index that the group does not have are errors (exit code 2), not an empty run
that passes. -/
def checkSelectors (args : List String) : IO (Option UInt32) := do
  let groups ← allGroups
  for arg in args do
    if arg.startsWith "--" then
      IO.eprintln s!"unknown flag (or a flag without its value): {arg}"
      return some 2
    let picked := groups.filter (selects · arg)
    if picked.isEmpty then
      IO.eprintln s!"no test group matches {arg} (`tests --list` lists them; `=NAME` is exact, anything else a prefix)"
      return some 2
    if let [_, list] := arg.splitOn "#" then
      for g in picked do
        for ix in list.splitOn "," do
          unless ix.toNat?.any (· < g.cases.length) do
            IO.eprintln s!"no case {ix} in {g.name}: it has {g.cases.length} (0 to {g.cases.length - 1}; `tests --list-cases '={g.name}'`)"
            return some 2
  return none

/-- `tests --run GROUP INDEX` (also `GROUP#INDEX`, and `=GROUP`): the case with that
index (from 0) of the group named `GROUP`, run as `lake test -- '=GROUP#INDEX'` runs it,
in a child process with the suite's toolchain (`grail.local.wiz`, then any toolchain
flags). Prints the case's name and result (and a failure's output) and exits 0 if it
passed, 1 if it failed, 2 on a usage error and 3 if it was skipped: a skipped case is not
a pass. -/
def runOne (args : List String) : IO UInt32 := do
  let usage := "usage: tests --run GROUP INDEX [--jobs N] [--allow-missing-deps] [--stats] [toolchain flags] (INDEX from 0: `tests --list-cases '=GROUP'`)"
  let args := match args with
    | [one] => one.splitOn "#"
    | args => args
  let [group, ix] := args
    | IO.eprintln s!"unexpected arguments: {" ".intercalate args}\n{usage}"; return 2
  let group := if group.startsWith "=" then (group.drop 1).toString else group
  let some g ← findGroup group
    | IO.eprintln s!"no test group named {group} (`tests --list`)\n{usage}"; return 2
  let some i := ix.toNat?
    | IO.eprintln s!"not a case index: {ix}\n{usage}"; return 2
  unless i < g.cases.length do
    IO.eprintln s!"no case {i} in {group}: it has {g.cases.length} (0 to {g.cases.length - 1}; `tests --list-cases '={group}'`)"
    return 2
  let [r] ← g.run (some [i])
    | IO.eprintln s!"{group} #{i} did not run"; return 1
  if !r.ok then
    IO.println s!"\n{group} #{i}: FAILED"; return 1
  if let some why := r.skipped then
    IO.println s!"\n{group} #{i}: SKIPPED ({why}); a skipped case is not a pass"; return 3
  IO.println s!"\n{group} #{i}: passed"
  return 0

/-- A JSON string literal. -/
def jsonStr (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := match c with
      | '"' => out ++ "\\\""
      | '\\' => out ++ "\\\\"
      | '\n' => out ++ "\\n"
      | c => if c.toNat < 0x20 then
          let h := String.ofList (Nat.toDigits 16 c.toNat)
          out ++ "\\u00" ++ (if h.length < 2 then "0" ++ h else h)
        else out.push c
  return out.push '"'

/-- The `--timings` record of a case: one line of JSON.  `limit` is the wall limit the
case ran under (`--test-timeout`, or `null` for none), so `scripts/ci.py timings` can
say how much of it a case used without re-parsing the log. -/
def timingLine (shard group : String) (r : CaseResult) (limit : Option Nat) : String :=
  let notes := ", ".intercalate (r.notes.map jsonStr)
  s!"\{\"shard\": {jsonStr shard}, \"group\": {jsonStr group}, \"index\": {r.index}, \"case\": {jsonStr r.name}, " ++
  s!"\"seconds\": {showMs r.ms}, \"limit\": {match limit with | some n => toString n | none => "null"}, \"ok\": {r.ok}, \"notes\": [{notes}]}"

/-- Remove `--FLAG VALUE` from the arguments; the value, if it was there. -/
def takeFlag (flag : String) : List String → Option String × List String
  | f :: v :: rest => if f == flag then (some v, rest) else
    let (x, r) := takeFlag flag (v :: rest); (x, f :: r)
  | args => (none, args)

/-- Remove `--FLAG` from the arguments; whether it was there. -/
def takeSwitch (flag : String) : List String → Bool × List String
  | f :: rest => if f == flag then (true, rest) else
    let (b, r) := takeSwitch flag rest; (b, f :: r)
  | args => (false, args)

/-- This machine's toolchain settings, from the uncommitted `grail.local.wiz` that the nix
dev shell writes (`flake.nix`), as grail reads them. -/
def localToolchain : IO Wiz.Toolchain := do
  let file : System.FilePath := "grail.local.wiz"
  unless ← file.pathExists do
    IO.eprintln "note: no grail.local.wiz (`nix develop` writes it): tests that compile C use `cc` without GMP's paths"
    return {}
  let settings ← match ← Grail.evalBuildFile {} 0 ["lib", "."] file "Settings.render settings" with
    | .error e => throw (IO.userError e)
    | .ok x => match Grail.decodeSettings x with
      | .error e => throw (IO.userError s!"{file}: {e}")
      | .ok ss => pure ss
  settings.foldlM (init := {}) fun tc (k, v) => match tc.set k v with
    | some tc => pure tc
    | none => throw (IO.userError s!"{file}: unknown setting {k}")

/-- The suite's toolchain: `grail.local.wiz`, then the toolchain flags given to
`lake test -- …`, which win. The top-level run reads the file and passes the result to
each case's process as flags (`readLocal := false` there).

The C# grammar is served through a **link path**: `scry/src/Scry/NativeLink.wiz` names
`parser.c`/`scanner.c` and the dev shell exports `SCRY_TREE_SITTER_C_SHARP` (the Nix
derivation root, whose `src/` holds them). A test that imports `Scry.NativeLink` (the
project suite) needs that `-L`; without it the base's linkPath change leaves the group
red even though `grail build scry` passes. -/
def grammarLinkPath (tc : Wiz.Toolchain) : IO Wiz.Toolchain := do
  match ← IO.getEnv "SCRY_TREE_SITTER_C_SHARP" with
  | some d => pure { tc with linkPath := tc.linkPath ++ [System.FilePath.mk s!"{d}/src"] }
  | none => pure tc

def suiteToolchain (args : List String) (readLocal : Bool) : IO (Wiz.Toolchain × List String) := do
  let base ← if readLocal then localToolchain else pure {}
  let base ← grammarLinkPath base
  pure (base.parseFlags args)

/-- The composed self-hosted program as source, for the Nix derivations that build
`.#selfhost-compiler`/`.#selfhost-checker` (`Wiz/Selfhost.lean` holds the composition; a
derivation cannot call Lean, so the driver prints it).

`--lib-root DIR` bakes `DIR` in as `defaultLibRoot`. A derivation must pass it: the
program runs from the test cache and the cases' temp directories, where "beside the
executable" finds no `lib/`, and a store path has no checkout ancestors. Without a
root a program that imports the ordinary `Prelude` fails with `cannot find module
Prelude`. The bare form keeps the historical defaults (`""` for the compiler, `"lib"`
for the checker). -/
def selfhostSource (name : String) (root : Option String) : IO UInt32 := do
  let (files, render) ← match name with
    | "compiler" =>
      pure (Wiz.Selfhost.compilerFiles,
        fun srcs => Wiz.Selfhost.compilerSource srcs (root.getD ""))
    | "checker" =>
      pure (Wiz.Selfhost.checkerFiles,
        fun srcs => Wiz.Selfhost.checkerSource srcs (root.getD "lib"))
    | _ => do
      IO.eprintln s!"--selfhost-source: 'compiler' or 'checker', not '{name}'"
      return 2
  let srcs ← files.mapM (fun (f : String) => IO.FS.readFile f)
  IO.print (render srcs)
  pure 0

/-- `lake test` runs everything; `lake test -- conv rig` runs only groups whose name
starts with one of the arguments, `lake test -- =c` only the group named `c`, and
`lake test -- =selfhost#0,3` only cases 0 and 3 of the group `selfhost`.
`lake test -- --list` prints the group names, one per line (CI checks its shards
against them), and `lake test -- --list-cases SELECTOR…` the selected cases, as
`GROUP<tab>INDEX<tab>NAME` lines; `lake test -- --run GROUP INDEX` runs one case and
exits with its result (`runOne`). A selector that picks nothing, a case index the group
lacks and an unknown flag are errors. A skip the case declares (`Tests.skip`: a
documented gap, a `-- test: skip` marker) shows as `⊘` and is counted apart. A case that
cannot run because a dependency is missing (`Tests.skipMissing`) is a **failure** that
names the dependency, unless the explicit `--allow-missing-deps` flag is given, in which
case it is a reported skip and the summary counts it. The flag is the only way: a case that
reported an error is a failure even with the flag, and there is no environment variable. `--stats` prints the core evaluator's counters (`Wiz.Core.Stats`) on stderr at
exit, for the driver and for each case's process; it is diagnostics only, and no term,
cache key or output depends on it. `--timings FILE` appends one line of JSON per case to
FILE (its group, index, name, wall time in seconds, whether it passed, and its notes:
`Tests.note`), labelled with `--shard NAME`.

`--jobs N` (default 1) runs the cases of a group that opted in (`Group.parallel`, see
"Running cases in parallel" in docs/building.md) N at a time in child processes, printing
each case's output and `--timings` line in the group's case order; groups that did not opt
in still run one case at a time, but each of their cases is told N (`Tests.caseJobs`), so a
long sweep may use N workers inside its one process (`=selfhost-libdiff`, fewer when the
memory or CPUs are short). `--jobs-all` also parallelizes groups that did not opt in (for
auditing a group's isolation, not for CI).

`--test-timeout N` (default 3600 s, `0` for none) is the wall limit each case's process
is given (`Tests.caseCommand`: `timeout --kill-after=10 N`); every case line prints it
(`(12.3 s / limit 3600 s)`, `limit none` without one), and `--timings` records it as
`"limit"`, so `scripts/ci.py timings` can warn at 80 % of it. A case that runs past the
limit fails with that sentence rather than holding the shard to the job timeout.

`--libdiff [--limit N] [--only FILE]… [--json] [--baseline FILE] [--ratchet FILE] [--jobs N] [--part i/n]`
runs the self-hosted compiler and the Lean frontend over every `lib/` and `scry/` file
and reports where they disagree (the group `=selfhost-libdiff` is the same sweep;
`Tests/Groups/SelfhostLibDiff.lean` documents the format). `--jobs N` checks N files at a
time; with no `--jobs` it is auto (the CPUs minus one), capped by the free memory at
`--mem` MB per file. The driver's `--jobs` reaches the group's one case; `--jobs 1` is the
serial control. `--part i/n` (1-based) runs only the files whose index in the sorted list
is `k % n = i - 1`: the parts are a deterministic partition of the one case, so CI can run
its 3664 s on n jobs without changing what any file is compared against. `--ratchet FILE`
compares the run's verdicts with a checked-in `file<TAB>verdict` baseline and exits 1 on
a regression (a file that was `ok` and no longer is, or a new file with a gap); the
group's sweep cases use `Tests/libdiff-baseline.tsv`. -/
def mainImpl (args : List String) : IO UInt32 := do
  -- a `panic!` fails the case that hits it (each case runs in its own process), as it
  -- fails `wiz check`; `--panic-probe continue` turns it off again
  Wiz.exitOnPanic
  -- A missing dependency is a failure unless the **explicit flag** is given. There is no
  -- environment variable: an environment that could silently turn a failure into a skip is
  -- the same defect as a PATH that silently finds the wrong compiler. `--allow-missing-deps`
  -- is visible in the argv of the run that used it, and CI passes it only for the shards
  -- whose `allow-missing-deps` is declared in `.github/test-shards.json`.
  let (allowMissing, args) := takeSwitch "--allow-missing-deps" args
  setAllowMissingDeps allowMissing
  -- `--stats` enables the core counters in this process and in each case's process (the
  -- counter output is diagnostics on stderr; a case's result never depends on it)
  let (statsArg, args) := takeSwitch "--stats" args
  if statsArg then Wiz.Stats.enable
  -- (23k) a grail job's supervisor, and grail itself (the job-hygiene tests run it)
  -- (13b) `--trace-guess-fallback`: each case's process reports the declarations that reach
  -- the fallback recheck (`checkGuessedDecl`), and the driver forwards them (`forwardGuessLines`)
  let traceGuesses := args.contains "--trace-guess-fallback"
  let args := args.filter (· != "--trace-guess-fallback")
  if traceGuesses then Wiz.traceGuessesRef.set true
  if let "--grail-exec" :: rest := args then return ← Grail.execMain rest
  if let "--grail" :: rest := args then return ← Grail.cliMain rest
  -- `--jobs N` (default 1): the cases of an opted-in group run N at a time, and a case
  -- of a group that runs one at a time may use N workers itself (`caseJobs`). It is
  -- taken off before the toolchain flags, which also reach `--run-case`'s child.
  let (jobsArg, args) := takeFlag "--jobs" args
  let jobs : Option Nat := match jobsArg with
    | none => some 1
    | some s => match s.toNat? with
      | some 0 => none
      | n => n
  let some jobs := jobs
    | IO.eprintln "--jobs needs a count of at least 1"; return 2
  caseJobsRef.set jobs
  caseJobsSetRef.set jobsArg.isSome
  -- `--selfhost-cache DIR`: the directory the self-hosted compiler and checker are built
  -- in and kept (default: the system temp directory). A flag, not an environment
  -- variable, so a run states where its cache lives and every case's process inherits it.
  let (cacheArg, args) := takeFlag "--selfhost-cache" args
  selfhostCacheRef.set (cacheArg.map System.FilePath.mk)
  -- `--selfhost-compiler PATH` / `--selfhost-checker PATH`: use these binaries instead of
  -- building them (they win over `WIZ_SELFHOST_COMPILER`/`_CHECKER`, which stay as the
  -- stub-compiler escape hatch for a child process).
  let (compilerArg, args) := takeFlag "--selfhost-compiler" args
  selfhostCompilerRef.set (compilerArg.map System.FilePath.mk)
  let (checkerArg, args) := takeFlag "--selfhost-checker" args
  selfhostCheckerRef.set (checkerArg.map System.FilePath.mk)
  -- `--part i/n`: the part of a split sweep to run (`=selfhost-libdiff`), passed on to
  -- each case's process; not given, a case runs the whole sweep (`1/1`)
  let (partArg, args) := takeFlag "--part" args
  casePartRef.set (partArg.getD "")
  -- `--test-timeout N`: the wall limit each case's process is given (`timeout`), printed
  -- in every case line and recorded in `--timings`; 0 means no limit.  It is taken off
  -- here, like `--jobs`, so it does not reach a case's `--run-case` child (the parent
  -- owns the wrapper).
  let (timeoutArg, args) := takeFlag "--test-timeout" args
  let some timeoutLimit := (match timeoutArg with
      | none => some (some defaultCaseTimeoutS)
      | some s => match s.toNat? with
        | some 0 => some none
        | some n => some (some n)
        | none => none)
    | IO.eprintln s!"--test-timeout needs a number of seconds (0 for no limit), not {timeoutArg}";
      return 2
  setTestTimeLimit timeoutLimit
  -- the processes the suite starts get the toolchain as flags
  let child := match args with
    | "--run-case" :: _ | "--prop-long" :: _ | "--prop-replay" :: _ | ["--prop-no-sizes"] | ["--prop-trace"] | "--check" :: _ | "--check-libs" :: _ | "--probe-reuse" :: _ | "--probe-reuse-ir" :: _ | "--panic-probe" :: _ | "--grail-job" :: _ | "--trust-ledger" :: _ | ["--list"] | ["--list-shards"] | ["--list-parallel"] | "--list-cases" :: _ | "--allocs" :: _ | "--libdiff-host" :: _ | "--part" :: _ | "--selfhost-identity" :: _ | "--selfhost-cache-probe" :: _ | "--selfhost-override-probe" :: _ => true
    | _ => false
  let (tc, args') ← suiteToolchain args (readLocal := !child)
  toolchainRef.set tc
  flagsRef.set (tc.toFlags ++ (if traceGuesses then ["--trace-guess-fallback"] else [])
    ++ (if statsArg then ["--stats"] else [])
    ++ (if allowMissing then ["--allow-missing-deps"] else [])
    ++ (match cacheArg with | some d => ["--selfhost-cache", d] | none => [])
    ++ (match compilerArg with | some p => ["--selfhost-compiler", p] | none => [])
    ++ (match checkerArg with | some p => ["--selfhost-checker", p] | none => []))
  match args' with
  -- one case in this process: what `Group.run` starts for each case
  | ["--run-case", group, ix] =>
    match (← findGroup group) >>= fun g => ix.toNat? >>= (g.cases[·]?) with
    | some c => c.runHere
    | none => do IO.eprintln s!"no such case: {group} #{ix}"; pure 2
  -- The composed self-hosted program as source, for the Nix derivations that build
  -- `.#selfhost-compiler`/`.#selfhost-checker` (`Wiz/Selfhost.lean` holds the
  -- composition; a derivation cannot call Lean, so the driver prints it).
  | ["--selfhost-source", name] => selfhostSource name none
  | ["--selfhost-source", name, "--lib-root", root] => selfhostSource name (some root)
  | "--run" :: rest => runOne rest
  -- (D1) check a file with the given regularity mode, in a child process that the test
  -- can time out: `Elab.checkDiverges`
  | ["--check", mode, file] => do
    let input ← IO.FS.readFile file
    -- `MODE+eager`: without `lazyProofs` (P2: the evaluator runs proofs, as before)
    let (mode, lazyProofs) := match mode.splitOn "+" with
      | [m, "eager"] => (m, false)
      | _ => (mode, true)
    let s := Wiz.runFrontend (R := Wiz.ZeroOneMany) input { globals := { regularity := Elab.regularityMode mode, lazyProofs } }
    let errs := s.messages.filter (·.severity == .error)
    for m in errs do IO.eprintln (m.render input)
    pure (if errs.isEmpty then 0 else 1)
  -- check a file with every library importable, in a child process that the test can
  -- time out: `Elab.failsLibsWithin`
  | ["--check-libs", file] => do
    let input ← IO.FS.readFile file
    let s := Wiz.runFrontend (R := Wiz.ZeroOneMany) input { trustedModule := libModule, loader := ← Elab.libLoader }
    let errs := s.messages.filter (·.severity == .error)
    for m in errs do IO.eprintln (m.render input)
    pure (if errs.isEmpty then 0 else 1)
  -- a job of a grail build that a test runs (`Grail/Graph.lean`)
  | ["--grail-job", job] => Grail.jobMain tc job
  -- (kernel hygiene, `Tests/Lint.lean`) hit a `panic!` of the evaluator, with or without
  -- `exitOnPanic`
  | ["--panic-probe", mode, site] => Lint.panicProbe mode site
  | "--probe-checker" :: opts => do Scaling.probeChecker opts; pure 0
  -- the soundness audit's tests on their large grids (`Tests/Groups/Audit.lean`)
  | ["--audit-long"] => Audit.longMain
  | ["--audit-hurkens"] => Audit.hurkensMain
  | "--audit-query" :: ixs => Audit.queryMain ixs
  -- the property harness's long run (`Tests/Groups/Prop.lean`)
  | "--prop-long" :: rest => Prop.longMain rest
  | "--prop-replay" :: rest => Prop.replayMain rest
  | "--false-fuzz" :: rest => FalseFuzz.main rest
  | "--false-fuzz-replay" :: rest => FalseFuzz.replayMain rest
  | "--false-fuzz-check" :: rest => FalseFuzz.checkMain rest
  | ["--prop-no-sizes"] => Prop.flagMain true false
  | ["--prop-trace"] => Prop.flagMain false true
  | ["--probe-reuse"] => Scaling.probeReuse
  | "--probe-reuse-ir" :: files => Scaling.probeReuseIR files
  -- allocation counts and IR of definitions of a file (`Tests/Allocs.lean`)
  | "--allocs" :: rest => Allocs.allocsMain rest
  -- the library against the self-hosted compiler (`=selfhost-libdiff`): the host side
  -- of one file (a bounded child of the sweep), and the sweep itself
  | "--libdiff-host" :: rest => Elab.libDiffHostMain rest
  -- the selfhost build cache's identity (what a `WIZ_SELFHOST_*` override must match)
  -- and its lock test hook (two concurrent probes with one tag build once)
  | "--selfhost-identity" :: rest => Elab.selfhostIdentityMain (rest.headD "")
  | "--selfhost-cache-probe" :: rest => Elab.selfhostCacheProbe (rest.headD "")
  -- The effective-value line on its own, for the unit case in `=testrunner`: the three
  -- sources print `source=flag|env|build`, so a line that loses its source is caught
  -- without building a self-hosted program.
  | ["--selfhost-override-probe", source] => do
    Elab.reportEffectiveValue "compiler" source "/tmp/selfhost-override-probe"
      (if source == "flag" then "abc" else "-")
    pure 0
  -- `--part` was taken off above (it is a driver flag, not a toolchain flag); give it
  -- back to the sweep's own command line, which validates it
  | "--libdiff" :: rest =>
    let rest := match partArg with
      | some p => "--part" :: p :: rest
      | none => rest
    Elab.libDiffMain rest
  -- the trust ledger (`Tests/Native.lean`, scripts/trust-ledger.sh)
  | "--trust-ledger" :: rest => Native.trustLedgerMain rest
  | ["--list"] => do
    for g in ← allGroups do IO.println g.name
    pure 0
  -- each group's shard hint (`Group.shard`; empty for the default), for `scripts/ci.py`
  | ["--list-shards"] => do
    for g in ← allGroups do IO.println s!"{g.name}\t{g.shard}"
    pure 0
  -- the groups that opt in to `--jobs N` (`Group.parallel`), for `scripts/ci.py`'s
  -- per-part wall simulation: only these cases go through the in-order pool
  | ["--list-parallel"] => do
    for g in ← allGroups do
      if g.parallel then IO.println g.name
    pure 0
  | "--list-cases" :: sels => do
    for g in ← allGroups do
      let only := selectedCases g sels
      if sels.isEmpty || sels.any (selects g) then
        for c in g.cases, i in [0:g.cases.length] do
          if only.all (·.contains i) then IO.println s!"{g.name}\t{i}\t{c.name}"
    pure 0
  | args => do
    let (timings, args) := takeFlag "--timings" args
    let (shard, args) := takeFlag "--shard" args
    let (jobsAll, args) := takeSwitch "--jobs-all" args
    let shard := shard.getD ""
    if let some code ← checkSelectors args then return code
    let groups ← allGroups
    let selected := if args.isEmpty then groups
      else groups.filter fun g => args.any (selects g)
    -- `[n/total]` counts the cases this invocation selected, across its groups (a shard
    -- runs several), not the whole suite and not each group from 1 again
    let total := (selected.map (fun g => selectedCaseCount g args)).foldl (· + ·) 0
    let mut caseNo := 0
    let record (g : Group) (r : CaseResult) : IO Unit := do
      if let some file := timings then
        let h ← IO.FS.Handle.mk file .append
        h.putStrLn (timingLine shard g.name r (← effectiveLimit))
    let mut passed := 0
    let mut failed := 0
    let mut skipped := 0
    let mut missingDeps := 0
    for g in selected do
      let start ← IO.monoMsNow
      let results ← if jobs > 1 && (g.parallel || jobsAll) then
          g.runJobs jobs (selectedCases g args) (record g) (start := caseNo + 1) (total := some total)
        else g.run (selectedCases g args) (record g) (start := caseNo + 1) (total := some total)
      caseNo := caseNo + results.length
      let cases := results.foldl (· + ·.ms) 0
      IO.println s!"  ({g.name}: {showMs ((← IO.monoMsNow) - start)} s; cases {showMs cases} s)"
      let p := (results.filter (·.ok)).length
      let k := (results.filter (·.skipped.isSome)).length
      passed := passed + (p - k)
      skipped := skipped + k
      missingDeps := missingDeps + (results.filter
        (fun r => r.notes.any (·.startsWith missingDepMarker))).length
      failed := failed + (results.length - p)
    IO.println s!"\n{passed} passed, {failed} failed{if skipped == 0 then "" else s!", {skipped} skipped"}"
    -- Visible in the shard log (and in the skip lint, which reads the `--timings` notes):
    -- the environment skips a job allowed with `--allow-missing-deps` are counted, never
    -- silent. Without the flag these cases are failures, so this line is empty.
    if missingDeps > 0 then
      IO.println s!"{missingDeps} case(s) skipped for a missing dependency (--allow-missing-deps)"
    pure (if failed == 0 then 0 else 1)

/-- The driver: `--stats` makes each case's process report the core counters (and the
driver itself prints its own, which are empty unless it is also `--run-case`). -/
def main (args : List String) : IO UInt32 := do
  let rc ← mainImpl args
  Wiz.Stats.report
  return rc
