#!/usr/bin/env python3
"""cs-perf2: `scry cs`'s budget contract — `--timeout`, `--max-nodes`, `--max-rounds`,
`--progress` — the flags `scry taint` has had and this driver did not.

    cs-perf2-budgetpatch.py SRC_DIR

Without them a big tree ran with no bound and printed nothing until it finished (or
never); that is how a superlinear pass went unnoticed. The contract is the C path's
(`Scry.Budget`), adapted to a *tree*:

* `--max-nodes N`: a file whose CST has more than N nodes is **not lowered**. It becomes a
  `scry/budget/max-nodes` coverage row (an error: at/above `--fail-on error` gates the
  run) naming the file, the size and the limit, and the run continues with the rest of the
  tree. `scry taint` refuses the whole run for one file, which is right for one unit of
  work and wrong for a directory: one vendored file would hide the other 282.
* `--timeout SECS`: checked between files and before the merged-program pass; an expired
  deadline is a **refusal**: a `scry/budget/timeout` row naming the stage, and exit 2 (a
  run that did not finish is not "clean"), with the report still printed for the files
  that were analysed. `Scry.Native.installTimeout` is not used: the tree's own files are
  the checkpoint, and an alarm that aborts mid-file would lose the report it has.
* `--max-rounds N`: caps the merged program's points-to and summary fixpoints. A fixpoint
  stopped before it converged adds `scry/budget/points-to-incomplete` /
  `scry/budget/summaries-incomplete` rows (the `scry taint` note text), so a partial
  result cannot look complete.
* `--progress`: one `scry: [stage] …` line per phase on stderr.

Defaults: 900 s and 2 000 000 nodes (`Scry.Cs.emptyOpts`), stated in the usage text.
"""
import sys

P = []

P.append(("imports", '''import Scry.WebCmd
''', '''import Scry.WebCmd
import Scry.Budget
'''))

P.append(("status", '''/-- 0 clean, 1 gated, 2 usage/IO, 3 nothing analysed. -/
def Scry.Cs.statusOf : Scry.Cs.Outcome → Nat
  | .usage => 2
  | .report r failOn => match r.found with
    | 0 => 3
    | _ => match r.lowered with
      | 0 => 3
      | _ => match failOn with
        | .none => 0
        | .some sev => match Scry.Cs.gated r sev with
          | .true => 1
          | .false => 0
''', '''/-- 0 clean, 1 gated, 2 usage/IO/refused, 3 nothing analysed. -/
def Scry.Cs.statusOf : Scry.Cs.Outcome → Nat
  | .usage => 2
  | .report r failOn => match r.found with
    | 0 => 3
    | _ => match r.lowered with
      | 0 => 3
      | _ => match r.refused with
        | .true => 2
        | .false => match failOn with
          | .none => 0
          | .some sev => match Scry.Cs.gated r sev with
            | .true => 1
            | .false => 0
'''))

P.append(("opts", '''  /-- `--ui FILE`: copy a built `wiz-source-ui.mjs` (the Loom runtime,
  `web/build-source-ui.sh`) into the bundle. Without it `app.js`'s import of that module
  404s and the page cannot mount - the export is data + SSR only, as `scry web` says. -/
  ui : Option String
''', '''  /-- `--ui FILE`: copy a built `wiz-source-ui.mjs` (the Loom runtime,
  `web/build-source-ui.sh`) into the bundle. Without it `app.js`'s import of that module
  404s and the page cannot mount - the export is data + SSR only, as `scry web` says. -/
  ui : Option String
  /-- `--timeout SECS`: refuse to continue after this many seconds of wall clock. -/
  timeoutSecs : Option Nat
  /-- `--max-nodes N`: a file whose CST has more nodes than this is refused, not lowered. -/
  maxNodes : Option Nat
  /-- `--max-rounds N`: cap the merged program's points-to and summary fixpoints. -/
  maxRounds : Option Nat
  /-- `--progress`: print one stage line per phase on stderr. -/
  progress : Bool

/-- The defaults are `scry taint`'s **contract**, adapted to a tree: a 900 s wall-clock
limit (a tree is many files; one translation unit gets 300 s) and a 2 000 000-node cap
**per file**. Before this, `scry cs` had neither flag: a large tree ran without bound and
printed nothing until it finished — or never — which is how a superlinear pass went
unnoticed for a day. `--timeout 0` and `--max-nodes 0` disable the respective limit. -/
def Scry.Cs.emptyOpts : Scry.Cs.Opts :=
  Scry.Cs.Opts.mk "" .false .none .none .true .none .none .none .none
    (.some 900) (.some 2000000) .none .false

-- ## The budget

/-- Where the run is, for the stage lines and the timeout's refusal message. -/
structure Scry.Cs.Clock where
  opts : Scry.Cs.Opts
  startMs : Nat

/-- The clock of a run that has not started a stage yet. -/
def Scry.Cs.clockOf (o : Scry.Cs.Opts) (startMs : Nat) : Scry.Cs.Clock :=
  Scry.Cs.Clock.mk o startMs

def Scry.Cs.Clock.budget (c : Scry.Cs.Clock) : Scry.RunBudget :=
  Scry.RunBudget.mk c.opts.timeoutSecs .none c.opts.maxRounds c.opts.progress

/-- One `scry: [stage] name elapsed=NNms detail` line on stderr (`--progress`). -/
def Scry.Cs.Clock.stage (c : Scry.Cs.Clock) (name detail : String) : EIO Unit := do
  now ← EIO.lift Scry.nowMs;
  EIO.lift (Scry.Budget.stage (Scry.Cs.Clock.budget c) name (Nat.sub now c.startMs) detail)

/-- Whether `--timeout` has expired. -/
def Scry.Cs.Clock.expired (c : Scry.Cs.Clock) : EIO Bool := do
  now ← EIO.lift Scry.nowMs;
  EIO.pure (Scry.Budget.expired (Scry.Cs.Clock.budget c) c.startMs now)

/-- The `--timeout` refusal row: a named stage, the elapsed time and the limit. -/
def Scry.Cs.Clock.refusal (c : Scry.Cs.Clock) (stage : String) : EIO Scry.Cs.Diag := do
  now ← EIO.lift Scry.nowMs;
  EIO.pure (Scry.Cs.Diag.mk .error "scry/budget/timeout" stage
    ("--timeout after " ++ Nat.repr (Nat.sub now c.startMs) ++ "ms during " ++ stage
      ++ " (--timeout " ++ Nat.repr (match c.opts.timeoutSecs with
        | .some s => s
        | .none => 0) ++ "s); the report covers the files analysed before it."
      ++ " Raise --timeout, or bound the work with --max-nodes/--max-rounds"))

/-- The `--max-nodes` refusal row for one file (`none` when the file is allowed). -/
def Scry.Cs.tooManyNodesRow (o : Scry.Cs.Opts) (rel : String) (nodes : Nat) :
    Option Scry.Cs.Diag :=
  match o.maxNodes with
  | .none => .none
  | .some .zero => .none
  | .some limit => match Nat.lt limit nodes with
    | .false => .none
    | .true => .some (Scry.Cs.Diag.mk .error "scry/budget/max-nodes" rel
        (rel ++ ": " ++ Nat.repr nodes ++ " CST nodes exceeds --max-nodes "
          ++ Nat.repr limit ++ "; not lowered (raise --max-nodes)"))

'''))

P.append(("report-refused", '''  findings : List Scry.Cs.FindingRow
  coverage : List Scry.Cs.CoverRow
''', '''  findings : List Scry.Cs.FindingRow
  coverage : List Scry.Cs.CoverRow
  /-- `--timeout` expired during this run: what is reported is partial, so the status is
  2 rather than 0 or 1 (a run that did not finish is not "clean"). -/
  refused : Bool
'''))

P.append(("parseNat", '''def Scry.Cs.parseFailOn (s : String) : Except String Scry.Severity :=''', '''/-- A non-negative decimal argument, or `none` when `s` is not one. -/
partial def Scry.Cs.parseNatGo (acc : Nat) : List Char → Option Nat
  | .nil => .some acc
  | .cons c rest =>
    if Bool.and (Nat.le 48 (Char.code c)) (Nat.le (Char.code c) 57) then
      Scry.Cs.parseNatGo (Nat.add (Nat.mul acc 10) (Nat.sub (Char.code c) 48)) rest
    else .none

def Scry.Cs.parseNat (s : String) : Option Nat :=
  match String.eq s "" with
  | .true => .none
  | .false => Scry.Cs.parseNatGo 0 (String.chars s)

def Scry.Cs.parseFailOn (s : String) : Except String Scry.Severity :='''))

P.append(("parse", '''    | "--rules" => match rest with
      | .cons v r => Scry.Cs.parseArgsGo target { o with rules := .some v } r
      | .nil => .error ("--rules needs a FILE\\n" ++ Scry.Cs.usage)
''', '''    | "--rules" => match rest with
      | .cons v r => Scry.Cs.parseArgsGo target { o with rules := .some v } r
      | .nil => .error ("--rules needs a FILE\\n" ++ Scry.Cs.usage)
    | "--timeout" => match rest with
      | .cons v r => match Scry.Cs.parseNat v with
        | .some n => Scry.Cs.parseArgsGo target { o with timeoutSecs := .some n } r
        | .none => .error ("--timeout needs a number of seconds, not \\"" ++ v ++ "\\"")
      | .nil => .error "--timeout needs a number of seconds"
    | "--max-nodes" => match rest with
      | .cons v r => match Scry.Cs.parseNat v with
        | .some n => Scry.Cs.parseArgsGo target { o with maxNodes := .some n } r
        | .none => .error ("--max-nodes needs a node count, not \\"" ++ v ++ "\\"")
      | .nil => .error "--max-nodes needs a node count"
    | "--max-rounds" => match rest with
      | .cons v r => match Scry.Cs.parseNat v with
        | .some n => Scry.Cs.parseArgsGo target { o with maxRounds := .some n } r
        | .none => .error ("--max-rounds needs a number of rounds, not \\"" ++ v ++ "\\"")
      | .nil => .error "--max-rounds needs a number of rounds"
    | "--progress" => Scry.Cs.parseArgsGo target { o with progress := .true } rest
    | _ => Scry.Cs.parseOther target o rest a
'''))

P.append(("usage", '''  ++ "  exit: 0 clean, 1 at/above --fail-on, 2 usage/IO, 3 nothing analysed.\\n"
''', '''  ++ "  limits: [--timeout SECS] [--max-nodes N] [--max-rounds N] [--progress]\\n"
  ++ "          default --timeout 900 --max-nodes 2000000; 0 disables a limit.\\n"
  ++ "          --max-nodes over a file: a scry/budget/max-nodes row, the file not\\n"
  ++ "          lowered, the rest of the tree analysed. An expired --timeout: a\\n"
  ++ "          scry/budget/timeout row and exit 2. A fixpoint stopped by --max-rounds:\\n"
  ++ "          a scry/budget/* row.\\n"
  ++ "  exit: 0 clean, 1 at/above --fail-on, 2 usage/IO/timeout, 3 nothing analysed.\\n"
'''))

P.append(("finish", '''def Scry.Cs.finish (opts : Scry.Cs.Opts) (t : Scry.Cs.Target)
    (results : List Scry.Cs.FileResult) (analysis : Scry.Cs.Analysis) : EIO Nat := do
  let extra := Scry.Cs.coverageOfDiags analysis.coverage;
  let r := Scry.Cs.reportOf opts.target t.kind t.walk results analysis.rulesPath
    analysis.ruleCount analysis.findings extra;
  let status := Scry.Cs.statusOf (.report r opts.failOn);
''', '''def Scry.Cs.finish (opts : Scry.Cs.Opts) (t : Scry.Cs.Target)
    (results : List Scry.Cs.FileResult) (analysis : Scry.Cs.Analysis) (rows : List Scry.Cs.Diag)
    (refused : Bool) : EIO Nat := do
  let extra := Scry.Cs.coverageOfDiags (List.append analysis.coverage rows);
  let r := Scry.Cs.reportOf opts.target t.kind t.walk results analysis.rulesPath
    analysis.ruleCount analysis.findings extra;
  let status := Scry.Cs.statusOf (.report { r with refused := refused } opts.failOn);
'''))

P.append(("parseOther", '''def Scry.Cs.parseArgs (args : List String) : Except String Scry.Cs.Opts :=''', '''/-- The classifier\'s last clause: an unknown flag, or the one PATH. -/
def Scry.Cs.parseOther (target : Option String) (o : Scry.Cs.Opts) (rest : List String)
    (a : String) : Except String Scry.Cs.Opts :=
  match String.startsWith a "-" with
  | .true => .error ("unknown option \"" ++ a ++ "\"\n" ++ Scry.Cs.usage)
  | .false => match target with
    | .some _ => .error ("scry cs takes one PATH\n" ++ Scry.Cs.usage)
    | .none => Scry.Cs.parseArgsGo (.some a) o rest

def Scry.Cs.parseArgs (args : List String) : Except String Scry.Cs.Opts :='''))

P.append(("parseArgs", '''def Scry.Cs.parseArgs (args : List String) : Except String Scry.Cs.Opts :=
  Scry.Cs.parseArgsGo .none
    (Scry.Cs.Opts.mk "" .false .none .none .true .none .none .none .none) args
''', '''def Scry.Cs.parseArgs (args : List String) : Except String Scry.Cs.Opts :=
  Scry.Cs.parseArgsGo .none Scry.Cs.emptyOpts args
'''))


def main(argv):
    if len(argv) != 2:
        sys.exit("usage: cs-perf2-budgetpatch.py SRC_DIR")
    path = argv[1] + "/Scry/CsCmd.wiz"
    with open(path) as f:
        s = f.read()
    for name, old, new in P:
        if s.count(old) != 1:
            sys.exit(f"{name}: anchor occurs {s.count(old)} times, not once")
        s = s.replace(old, new)
    with open(path, "w") as f:
        f.write(s)
    print("patched", path)


if __name__ == "__main__":
    main(sys.argv)
