#!/usr/bin/env python3
"""cs-perf2 phase attribution, part two: bucket the merged-program analysis *inside*.

    cs-perf2-phase2.py CSRCDIR

The first attribution (`cs-perf-phase-patch.py`) times the phases as `Scry.Cs` sees them:
it says "taint = N ms", not why. This one splits that one merged-program pass into its
steps, each timed at its own site:

    resolve   Scry.Cs.resolveCalls over the merged program
    pt        Scry.pointsToBounded (the points-to fixpoint, Scry.PointsTo)
    graph     Scry.callGraph
    plans     Scry.prepareAllWithEntriesModels
    round     one line per summary-fixpoint round
    results   the final per-function pass (only when the fixpoint did not converge)
    analyses  Scry.runAnalyses (the registry's rows)
    origins   Scry.Cs.originMapOf
    rows      Scry.Cs.findingRows

Each is one `PHASE2 <name> <ms>` line on **stderr** (the channel the stage lines use), so
the report on stdout is unchanged. The patch goes into a scratch copy of `scry/`, never the
worktree, and every site is an exact anchor: a missing anchor is an error, because a
silent no-op would attribute nothing and the table would lie.

`Scry.Cs.run` is pointed at `Scry.analyzeCModelsStaged`, a copy of
`analyzeCoreBoundedModels` with the same steps in the same order; `Scry.ptStaged` and
`Scry.summaryLoopStaged` are the same for the two fixpoints.
"""
import sys

P = []

P.append(("Scry/CsCmd.wiz", "clock-import", '''import Sys
import Text
''', '''import Sys
import Scry.Budget
import Text
'''))

P.append(("Scry/CsCmd.wiz", "clock", '''/-- One line of the report, on standard output. -/
def Scry.Cs.say (s : String) : EIO Unit := EIO.lift (IO.println s)
''', '''/-- One line of the report, on standard output. -/
def Scry.Cs.say (s : String) : EIO Unit := EIO.lift (IO.println s)

/-- cs-perf2: `<name> <ms>` on stderr, `ms` being the monotonic difference. -/
def Scry.Cs.phase2 (name : String) (t0 t1 : Nat) : EIO Unit :=
  EIO.lift (IO.ePrintln ("PHASE2 " ++ name ++ " " ++ Nat.repr (Nat.sub t1 t0)))

/-- cs-perf2: the clock. -/
def Scry.Cs.clock : EIO Nat := EIO.lift Scry.nowMs
'''))

P.append(("Scry/CsCmd.wiz", "resolve", '''          let pr := Scry.analyzeCModels Scry.csModels
            (Scry.Cs.resolveCalls (Wil.program funcs)) p;''', '''          let resolved := Scry.Cs.resolveCalls (Wil.program funcs);
          let pr := Scry.analyzeCModelsStaged Scry.csModels resolved p;'''))

P.append(("Scry/CsCmd.wiz", "call", '''          let pr := Scry.analyzeCModels Scry.csModels
            (Scry.Cs.resolveCalls (Wil.program funcs)) p;''',
          '''          let resolved := Scry.Cs.resolveCalls (Wil.program funcs);
          let pr := Scry.analyzeCModelsStaged Scry.csModels resolved p;'''))

# PointsTo: the same function with each step timed.
P.append(("Scry/PointsTo.wiz", "imports", '''import Scry.Wil
''', '''import Scry.Budget
import Scry.Wil
'''))

P.append(("Scry/PointsTo.wiz", "staged", '''/-- The default analysis: the historical (finite) round bound. -/
def Scry.pointsTo (p : Wil.Program) : Scry.PtResult :=
  Scry.pointsToBounded p .none
''', '''/-- The default analysis: the historical (finite) round bound. -/
def Scry.pointsTo (p : Wil.Program) : Scry.PtResult :=
  Scry.pointsToBounded p .none

/-- cs-perf2: `Scry.pointsToBounded` with the solve and the table build timed separately,
both as `PHASE2` lines on stderr. -/
def Scry.pointsToStaged (p : Wil.Program) (maxRounds : Option Nat) : IO Scry.PtResult := do
  t0 ← Scry.nowMs;
  let gs := List.map Scry.flatten p.funcs;
  let solved := Scry.ptSolveGB p gs maxRounds;
  t1 ← EIO.lift Scry.nowMs;
  IO.ePrintln ("PHASE2 pt-solve " ++ Nat.repr (Nat.sub t1 t0) ++ " rounds "
    ++ Nat.repr solved.2.1 ++ " complete " ++ (if solved.2.2 then "yes" else "no")
    ++ " points " ++ Nat.repr (Scry.totalPoints p)
    ++ " gs " ++ Nat.repr (List.length gs));
  let st := solved.1;
  let locs := Scry.locSort (Scry.locTable st);
  t2 ← EIO.lift Scry.nowMs;
  IO.ePrintln ("PHASE2 pt-table " ++ Nat.repr (Nat.sub t2 t1) ++ " locs "
    ++ Nat.repr (List.length locs));
  let indirect := Scry.concatLists (fun g =>
    Scry.concatLists (fun n =>
      match Scry.nodeStmt g n with
      | .none => .nil
      | .some s => match s with
        | .call _ callee _ _ => match callee with
          | .direct _ => .nil
          | .indirect v => .cons (Scry.CallKey.mk g.fn.name n,
              Scry.targetsOf (Scry.ptGet st (Scry.vk g.fn.name v.index))) .nil
        | _ => .nil) (Scry.range g.count)) gs;
  IO.pure (Scry.PtResult.mk st locs (Scry.locIdxOf locs 0) (Scry.fieldsIdxOf locs 0) indirect
    solved.2.1 solved.2.2)
'''))

# Interproc: the staged merged-program analysis.
P.append(("Scry/Interproc.wiz", "imports", '''import Scry.RuleTaint
import Scry.Analysis
''', '''import Scry.Budget
import Scry.RuleTaint
import Scry.Analysis
'''))

P.append(("Scry/Interproc.wiz", "drop-old-result", '''structure Scry.ProgramResult where
  results : List Scry.FuncResult
  summaries : List Scry.Summary
  graph : Scry.CallGraph
  /-- The points-to solution the memory rows came from. -/
  pointsTo : Scry.PtResult
  /-- Memory diagnostics (unknown target, use after free, unresolved indirect call). -/
  warnings : List Scry.MemWarning
  /-- Findings of `kind memory` pack rules (the CWE-416 lifetime rule). -/
  memoryFindings : List Scry.RuleFinding

''', ''''''))

P.append(("Scry/Interproc.wiz", "staged-loop", '''partial def Scry.summaryLoopWithEntriesModelsIn (models : Scry.ModelPack) (p : Wil.Program)
    (pack : Scry.RulePack) (ci : Scry.CallIndex) (pt : Scry.PtResult) (fuel : Nat)
    (sums : List Scry.Summary) (entries : List (String × Nat)) : List Scry.Summary :=
  let plans := Scry.prepareAllWithEntriesModels models p pack pt entries;
  Scry.summaryLoopWithPlansIn p pack ci plans fuel sums
''', '''partial def Scry.summaryLoopWithEntriesModelsIn (models : Scry.ModelPack) (p : Wil.Program)
    (pack : Scry.RulePack) (ci : Scry.CallIndex) (pt : Scry.PtResult) (fuel : Nat)
    (sums : List Scry.Summary) (entries : List (String × Nat)) : List Scry.Summary :=
  let plans := Scry.prepareAllWithEntriesModels models p pack pt entries;
  Scry.summaryLoopWithPlansIn p pack ci plans fuel sums

/-- cs-perf2: `summaryLoopWithPlansIn` with one `PHASE2 round-<k>` line per round (its
whole evaluation plus the growth), on stderr. -/
partial def Scry.summaryLoopStaged (p : Wil.Program) (pack : Scry.RulePack)
    (ci : Scry.CallIndex) (plans : List Scry.FuncPlan) (fuel round : Nat)
    (sums : List Scry.Summary) : IO (List Scry.Summary) := do
  match fuel with
  | .zero => IO.pure sums
  | .succ k => do
    t0 ← Scry.nowMs;
    let prev := Scry.summaryIndex sums;
    let allMems := Scry.allMemSeeds sums;
    let results := Scry.resultsWithPlansIn ci prev allMems plans p.funcs;
    let next := Scry.growSummariesIn p pack ci prev results;
    t1 ← EIO.lift Scry.nowMs;
    IO.ePrintln ("PHASE2 round-" ++ Nat.repr round ++ " " ++ Nat.repr (Nat.sub t1 t0)
      ++ " funcs " ++ Nat.repr (List.length p.funcs));
    match Scry.summariesEqIn (Scry.summaryIndex next) sums with
    | .true => IO.pure next
    | .false => Scry.summaryLoopStaged p pack ci plans k (Nat.succ round) next

/-- cs-perf2: one `PHASE2 <name> <ms>` line on stderr (a helper, so the timed steps stay
`EIO` and the clock reads stay `Nat`). -/
def Scry.stage2 (name : String) (t0 t1 : Nat) : IO Unit :=
  IO.ePrintln ("PHASE2 " ++ name ++ " " ++ Nat.repr (Nat.sub t1 t0))

/-- cs-perf2: `Scry.ProgramResult` moved up from the module's tail, so the timed analysis
can return the driver's own shape (same fields, same order). -/
structure Scry.ProgramResult where
  results : List Scry.FuncResult
  summaries : List Scry.Summary
  graph : Scry.CallGraph
  pointsTo : Scry.PtResult
  warnings : List Scry.MemWarning
  memoryFindings : List Scry.RuleFinding

/-- cs-perf2: `Scry.analyzeCoreBoundedModels` with each merged-program step timed, as
`PHASE2` lines on stderr. Same steps, same order, same result. -/
partial def Scry.analyzeCModelsStaged (models : Scry.ModelPack) (p : Wil.Program)
    (pack0 : Scry.RulePack) : EIO Scry.ProgramResult := do
  let pack := Scry.RulePack.withModels pack0;
  t0 ← EIO.lift Scry.nowMs;
  pt ← EIO.lift (Scry.pointsToStaged p .none);
  t1 ← EIO.lift Scry.nowMs;
  EIO.lift (Scry.stage2 "pt" t0 t1);
  let graph := Scry.callGraph p pt;
  t2 ← EIO.lift Scry.nowMs;
  EIO.lift (Scry.stage2 "graph" t1 t2);
  let entries := Scry.entrySources p graph;
  let sums0 := List.map (fun fn => Scry.Summary.mk fn.name .nil .false .nil) p.funcs;
  let fuel := Nat.add 8 (Nat.add (Nat.add (List.length p.funcs) (Scry.totalParams p.funcs))
    (Scry.ptLocCount pt));
  let plans := Scry.prepareAllWithEntriesModels models p pack pt entries;
  t3 ← EIO.lift Scry.nowMs;
  EIO.lift (Scry.stage2 "plans" t2 t3);
  let ci := Scry.callIndex graph;
  sums ← EIO.lift (Scry.summaryLoopStaged p pack ci plans fuel 0 sums0);
  t4 ← EIO.lift Scry.nowMs;
  EIO.lift (Scry.stage2 "summaries" t3 t4);
  results ← (Scry.resultsWithEntriesModelsIn models p pack pt ci (Scry.summaryIndex sums)
    (Scry.allMemSeeds sums) entries);
  t5 ← EIO.lift Scry.nowMs;
  EIO.lift (Scry.stage2 "results" t4 t5);
  let hasLifetime : Bool := match pack.memoryRuleFor "use-after-free" with
    | .some _ => .true
    | .none => .false;
  let analyses := Scry.runAnalyses Scry.analyses models pack p pt results;
  t6 ← EIO.lift Scry.nowMs;
  EIO.lift (Scry.stage2 "analyses" t5 t6);
  let pix := Wil.indexProgram p;
  let warnings := Scry.dedupWarnings (List.append
    (List.filter (Scry.keepMemWarning hasLifetime)
      (List.append
        (Scry.concatLists (fun r => r.plan.memWarnings) results)
        (Scry.concatLists (fun r => Scry.unmodelledWarningsOfModelsIn models pix r)
          results)))
    (List.append (List.append analyses.warnings (Scry.nullDerefWarnings p))
      (Scry.registryWarnings pack)));
  IO.pure (Scry.ProgramResult.mk results sums graph pt warnings analyses.findings)
'''))


def main(argv):
    if len(argv) != 2:
        sys.exit("usage: cs-perf2-phase2.py CSRCDIR")
    src = argv[1]
    for f, name, old, new in P:
        path = src + "/" + f
        with open(path) as fh:
            s = fh.read()
        if s.count(old) != 1:
            sys.exit(f"{name}: anchor occurs {s.count(old)} times, not once")
        with open(path, "w") as fh:
            fh.write(s.replace(old, new))
    print("patched phase2:", src)


if __name__ == "__main__":
    main(sys.argv)
