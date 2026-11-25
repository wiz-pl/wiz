#!/usr/bin/env python3
"""cs-perf2: give `scry cs` the C path's budget contract (`--timeout`, `--max-nodes`), so a
big tree refuses with a named stage and a `scry/budget/*` row instead of running forever
with no output. Applied to the tree that already has the fact-table patch.

    cs-perf2-budgetpatch.py SRC_DIR
"""
import sys

P = []

P.append(("imports", '''import Scry.WebCmd
''', '''import Scry.WebCmd
import Scry.Budget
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
  /-- `--max-rounds N`: cap the merged program's points-to and summary fixpoints (a
  partial result, marked `scry/budget/*`). -/
  maxRounds : Option Nat
  /-- `--progress`: print one stage line per phase on stderr. -/
  progress : Bool

/-- The defaults are `scry taint`'s **contract**, not an accident: a run has a 900 s
wall-clock limit (a tree is many files, so longer than one translation unit's 300 s) and
a 2 000 000-node cap per file. Before this, `scry cs` had neither flag: a large tree ran
without bound and printed nothing until it finished — or never — which is how a
superlinear pass went unnoticed for a day. `--timeout 0` and `--max-nodes 0` disable the
respective limit. -/
def Scry.Cs.emptyOpts : Scry.Cs.Opts :=
  Scry.Cs.Opts.mk "" .false .none .none .true .none .none .none .none
    (.some 900) (.some 2000000) .none .false

/-- The budget view of the options (`Scry.Budget`'s contract). -/
def Scry.Cs.Opts.toBudget (o : Scry.Cs.Opts) : Scry.RunBudget :=
  Scry.RunBudget.mk o.timeoutSecs o.maxNodes o.maxRounds o.progress
'''))

P.append(("usage", '''  ++ "  exit: 0 clean, 1 at/above --fail-on, 2 usage/IO, 3 nothing analysed.\\n"
''', '''  ++ "  limits: [--timeout SECS] [--max-nodes N] [--max-rounds N] [--progress]\\n"
  ++ "          default --timeout 900 --max-nodes 2000000; 0 disables a limit.\\n"
  ++ "          An expired --timeout is a refusal naming the stage it was in (exit 2);\\n"
  ++ "          a file over --max-nodes is a coverage row and is not lowered; a fixpoint\\n"
  ++ "          stopped by --max-rounds adds a scry/budget/* coverage row.\\n"
  ++ "  exit: 0 clean, 1 at/above --fail-on, 2 usage/IO, 3 nothing analysed.\\n"
'''))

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
'''))

P.append(("parseNat", '''def Scry.Cs.parseFailOn (s : String) : Except String Scry.Severity :=''', '''/-- A non-negative decimal argument, or `none` when `s` is not one. -/
partial def Scry.Cs.parseNatGo (s : String) (acc : Nat) : List Char → Option Nat
  | .nil => .some acc
  | .cons c rest =>
    if Bool.and (Nat.le 48 (Char.code c)) (Nat.le (Char.code c) 57) then
      Scry.Cs.parseNatGo s (Nat.add (Nat.mul acc 10) (Nat.sub (Char.code c) 48)) rest
    else .none

def Scry.Cs.parseNat (s : String) : Option Nat :=
  match String.eq s "" with
  | .true => .none
  | .false => Scry.Cs.parseNatGo s 0 (String.chars s)

def Scry.Cs.parseFailOn (s : String) : Except String Scry.Severity :='''))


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
