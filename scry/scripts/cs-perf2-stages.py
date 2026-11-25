#!/usr/bin/env python3
"""scry cs, staged, so `--timeout`/`--max-nodes` have somewhere to act.

    cs-perf2-stages.py CSRCDIR

Run after `cs-perf2-budgetpatch.py`. It splits `Scry.Cs.run` — one nested `match` with
the three finishes inline — into named stages, so a budget can be checked between files
and before the merged-program pass, and the `Analysis` can carry the `--max-rounds` rows.
No limit given ⇒ the same behaviour and statuses as before.

    tooBig            a file over --max-nodes, as its result (not lowered, one row)
    analyseFile       parse, check the cap, then lower
    analyseParsed     store, lower, the parse-failure path
    TreeRun           the results so far, any timeout row, files done / total
    analyseAll        per file: check --timeout, then analyse
    analyseTree       analyseAll + the `files` stage line
    emptyAnalysis     the Analysis a run with no taint pass reports
    taintNone/taintPack/taintOn
                      the three finishes `Scry.Cs.run` had inline
    runFrom           `run` after argument parsing
"""
import sys

P = []

P.append(("analyse", '''def Scry.Cs.analyseFile (rel full : String) (wantStore : Bool) : EIO Scry.Cs.FileResult := do
  text ← FS.readFile full;
  st ← Scry.Native.parse "c_sharp" text;
  let errs := Scry.Native.errorCount st;
  cst ← EIO.lift (Scry.Native.toCstStoreIn "c_sharp" rel st);
''', '''/-- A file over `--max-nodes`, as its result: the row names the file, its size and the
limit, and the file is **not** lowered. `scry taint` refuses the whole run for one file;
a tree must keep going, or one huge vendored file would hide every other file's findings.
A file whose parse already failed is reported as a parse failure instead: the cap is about
work not done, and a broken file's work was never going to be done. -/
def Scry.Cs.tooBig (o : Scry.Cs.Opts) (rel : String) (nodes : Nat) : Scry.Cs.FileResult :=
  Scry.Cs.FileResult.mk rel .true 0 .nil ""
    [Scry.Cs.Diag.mk .error "scry/budget/max-nodes" rel
      (rel ++ ": " ++ Nat.repr nodes ++ " CST nodes exceeds --max-nodes "
        ++ Nat.repr (match o.maxNodes with
          | .some n => n
          | .none => 0) ++ "; not lowered (raise --max-nodes)")]
    .none

/-- Whether a file is refused by `--max-nodes` (only a file that parsed: see `tooBig`). -/
def Scry.Cs.overCap (o : Scry.Cs.Opts) (rel : String) (errs nodes : Nat) : Bool :=
  match Scry.Cs.tooManyNodesRow o rel nodes, errs with
  | .some _, 0 => .true
  | _, _ => .false

def Scry.Cs.analyseFile (opts : Scry.Cs.Opts) (rel full : String) (wantStore : Bool) :
    EIO Scry.Cs.FileResult := do
  text ← FS.readFile full;
  st ← Scry.Native.parse "c_sharp" text;
  let errs := Scry.Native.errorCount st;
  -- The node cap is checked **before** the column copy, as `scry taint` does it: refusing
  -- a giant file should not pay for shrinking it into Wiz arrays first.
  let nodes := Scry.Native.nodeCount st;
  match Scry.Cs.overCap opts rel errs nodes with
  | .true => EIO.pure (Scry.Cs.tooBig opts rel nodes)
  | .false => Scry.Cs.analyseParsed rel text st errs wantStore

/-- The parse+lower path (`analyseFile` after the cap check). -/
def Scry.Cs.analyseParsed (rel text : String) (st : ScryStore) (errs : Nat)
    (wantStore : Bool) : EIO Scry.Cs.FileResult := do
  cst ← EIO.lift (Scry.Native.toCstStoreIn "c_sharp" rel st);
'''))

P.append(("analyseAll", '''partial def Scry.Cs.analyseAll (wantStore : Bool) :
    List (String × String) → EIO (List Scry.Cs.FileResult)
  | .nil => EIO.pure .nil
  | .cons (rel, full) rest => do
    r ← Scry.Cs.attempt (Scry.Cs.analyseFile rel full wantStore);
    let fr := match r with
      | .ok x => x
      | .error e => Scry.Cs.FileResult.mk rel .false 1 .nil "" 
          [Scry.Cs.Diag.mk .error "unreadable file" rel e] .none;
    rs ← Scry.Cs.analyseAll wantStore rest;
    EIO.pure (List.cons fr rs)
''', '''/-- The tree's results so far and the `--timeout` refusal rows (`[]` while the deadline
has not expired), and how many files the run got through of how many it set out to. -/
structure Scry.Cs.TreeRun where
  results : List Scry.Cs.FileResult
  refused : List Scry.Cs.Diag
  done : Nat
  total : Nat

partial def Scry.Cs.analyseAll (opts : Scry.Cs.Opts) (clock : Scry.Cs.Clock)
    (wantStore : Bool) (done total : Nat) (acc : List Scry.Cs.FileResult) :
    List (String × String) → EIO Scry.Cs.TreeRun
  | .nil => EIO.pure (Scry.Cs.TreeRun.mk (List.reverse acc) .nil done total)
  | .cons (rel, full) rest => do
    -- One check per file is the tree's checkpoint: cheap next to a parse+lower, and it is
    -- what turns "runs forever with no output" into "a named stage and the files so far".
    expired ← Scry.Cs.Clock.expired clock;
    match expired with
    | .true => do
      row ← Scry.Cs.Clock.refusal clock ("files (" ++ Nat.repr done ++ "/"
        ++ Nat.repr total ++ " analysed)");
      EIO.pure (Scry.Cs.TreeRun.mk (List.reverse acc) (List.cons row .nil) done total)
    | .false => do
      r ← Scry.Cs.attempt (Scry.Cs.analyseFile opts rel full wantStore);
      let fr := match r with
        | .ok x => x
        | .error e => Scry.Cs.FileResult.mk rel .false 1 .nil "" 
            [Scry.Cs.Diag.mk .error "unreadable file" rel e] .none;
      Scry.Cs.analyseAll opts clock wantStore (Nat.succ done) total (List.cons fr acc) rest

/-- Walk the tree: analyse every file, then announce the phase (`--progress`). -/
def Scry.Cs.analyseTree (opts : Scry.Cs.Opts) (clock : Scry.Cs.Clock) (wantStore : Bool)
    (files : List (String × String)) : EIO Scry.Cs.TreeRun := do
  run0 ← Scry.Cs.analyseAll opts clock wantStore 0 (List.length files) .nil files;
  Scry.Cs.Clock.stage clock "files" (Nat.repr run0.done ++ "/" ++ Nat.repr run0.total
    ++ " file(s) analysed" ++ (match run0.refused with
      | .nil => ""
      | _ => " (timeout)"));
  EIO.pure run0
'''))

P.append(("run", '''def Scry.Cs.run (args : List String) : EIO Nat := do
  match Scry.Cs.parseArgs args with
  | .error e => do
    Scry.Cs.sayErr e;
    EIO.pure (Scry.Cs.statusOf .usage)
  | .ok opts => do
    found ← Scry.Cs.attempt (Scry.Cs.discover opts.target);
    match found with
    | .error e => do
      Scry.Cs.sayErr ("scry cs: " ++ e);
      EIO.pure (Scry.Cs.statusOf .usage)
    | .ok t => do
      -- The CST is only kept for `--bundle` (the `ast` facts read it); plain analysis
      -- drops it, so a 75-file tree's memory does not carry a second copy of every parse.
      let wantStore : Bool := match opts.bundle with
        | .some _ => .true
        | .none => .false;
      results ← Scry.Cs.analyseAll wantStore t.walk.files;
      pack ← match opts.taint with
        | .false => EIO.pure ((.ok .none) : Except String (Option (String × Scry.RulePack)))
        | .true => Scry.Cs.attempt (Scry.Cs.loadPack opts.rules);
      match pack with
      | .error e => match opts.rules with
        | .some _ => do
          Scry.Cs.sayErr ("scry cs: " ++ e);
          EIO.pure (Scry.Cs.statusOf .usage)
        | .none => Scry.Cs.finish opts t results (Scry.Cs.Analysis.mk .nil .none 0
            [Scry.Cs.Diag.mk .note ("taint not run: " ++ e) "(none)" e]
            [] [] [] (Scry.RulePack.mk .nil))
      | .ok .none => Scry.Cs.finish opts t results (Scry.Cs.Analysis.mk .nil .none 0
          [Scry.Cs.Diag.mk .note (match opts.taint with
              | .true => "taint not run: no rule pack found"
              | .false => "taint not run: --no-taint")
            "(none)" (match opts.taint with
              | .true => "pass --rules FILE"
              | .false => "")]
          [] [] [] (Scry.RulePack.mk .nil))
      | .ok (.some (path, p)) => do
        let funcs := List.concat (List.map (fun r => r.funcs) results);
        match funcs with
        | .nil => Scry.Cs.finish opts t results (Scry.Cs.Analysis.mk .nil (.some path) 0
            [Scry.Cs.Diag.mk .note "taint not run: no functions lowered" "(none)" ""]
            [] [] [] p)
        | _ => do
          let pr := Scry.analyzeCModels Scry.csModels
            (Scry.Cs.resolveCalls (Wil.program funcs)) p;
          let raw := Scry.programFindings pr;
          let m := Scry.Cs.originMapOf results;
          Scry.Cs.finish opts t results (Scry.Cs.Analysis.mk
            (Scry.Cs.findingRows m raw)
            (.some path) (List.length p.rules)
            (List.map (Scry.Cs.diagOfMem m) pr.warnings)
            raw (List.map (fun _ => .false) raw) m p)
''', '''/-- The `Analysis` of a run that did not analyse (no pack, `--no-taint`, no functions):
the rows and the pack, no findings. -/
def Scry.Cs.emptyAnalysis (rows : List Scry.Cs.Diag) (path : Option String) (count : Nat)
    (pack : Scry.RulePack) : Scry.Cs.Analysis :=
  Scry.Cs.Analysis.mk [] path count rows [] [] [] pack

/-- A run with no taint pass: the tree's own rows and the note that says why. -/
def Scry.Cs.taintNone (opts : Scry.Cs.Opts) (t : Scry.Cs.Target) (run0 : Scry.Cs.TreeRun)
    (rows : List Scry.Cs.Diag) : EIO Nat :=
  Scry.Cs.finish opts t run0.results (Scry.Cs.emptyAnalysis rows .none 0 (Scry.RulePack.mk []))
    run0.refused (.not (List.isEmpty run0.refused))

/-- The pack failed to load: `--rules FILE` given is a usage error; the default pack's
absence is a note and the run continues without taint. -/
def Scry.Cs.taintPack (opts : Scry.Cs.Opts) (t : Scry.Cs.Target) (run0 : Scry.Cs.TreeRun)
    (e : String) : EIO Nat :=
  match opts.rules with
  | .some _ => do
    Scry.Cs.sayErr ("scry cs: " ++ e);
    EIO.pure (Scry.Cs.statusOf .usage)
  | .none =>
    Scry.Cs.taintNone opts t run0 [Scry.Cs.Diag.mk .note ("taint not run: " ++ e) "(none)" e]

/-- The merged program's taint pass: points-to, the summary fixpoint, the rules — under
`--max-rounds`, with the fixpoint notes as coverage rows. -/
def Scry.Cs.taintOn (opts : Scry.Cs.Opts) (clock : Scry.Cs.Clock) (t : Scry.Cs.Target)
    (run0 : Scry.Cs.TreeRun) (path : String) (p : Scry.RulePack) : EIO Nat := do
  let funcs := List.concat (List.map (fun r => r.funcs) run0.results);
  match funcs with
  | .nil =>
    Scry.Cs.finish opts t run0.results
      (Scry.Cs.emptyAnalysis
        [Scry.Cs.Diag.mk .note "taint not run: no functions lowered" "(none)" ""]
        (.some path) 0 p)
      run0.refused (.not (List.isEmpty run0.refused))
  | _ => do
    expired ← Scry.Cs.Clock.expired clock;
    match expired with
    | .true => do
      row ← Scry.Cs.Clock.refusal clock "taint (before the merged-program pass)";
      Scry.Cs.taintNone opts t run0 (List.cons row .nil)
    | .false => do
      -- The C# frontend's call resolution (it is pure: `resolveFunc` returns the function)
      let prog := Scry.Cs.resolveCalls (Wil.program funcs);
      Scry.Cs.Clock.stage clock "taint" (Nat.repr (List.length funcs) ++ " function(s)");
      let pr := Scry.analyzeCModelsBounded Scry.csModels prog p opts.maxRounds;
      let raw := Scry.programFindings pr;
      let m := Scry.Cs.originMapOf run0.results;
      -- The fixpoint notes: `scry taint` reads them off the `TaintReport`; here they are
      -- derived from the `PtResult` and the summary fixpoint the pass ran.
      let rows := List.append
        (List.map (Scry.Cs.diagOfMem m) pr.warnings)
        (List.map (fun n => Scry.Cs.Diag.mk .warning n.rule "(analysis)" n.message)
          (Scry.pointsToBudgetNotes opts.maxRounds pr.pointsTo));
      Scry.Cs.finish opts t run0.results (Scry.Cs.Analysis.mk
        (Scry.Cs.findingRows m raw)
        (.some path) (List.length p.rules) rows raw (List.map (fun _ => .false) raw) m p)
        (List.append run0.refused rows) (.not (List.isEmpty run0.refused))

def Scry.Cs.run (args : List String) : EIO Nat := do
  startMs ← EIO.lift Scry.nowMs;
  match Scry.Cs.parseArgs args with
  | .error e => do
    Scry.Cs.sayErr e;
    EIO.pure (Scry.Cs.statusOf .usage)
  | .ok opts => do
    let clock := Scry.Cs.clockOf opts startMs;
    found ← Scry.Cs.attempt (Scry.Cs.discover opts.target);
    match found with
    | .error e => do
      Scry.Cs.sayErr ("scry cs: " ++ e);
      EIO.pure (Scry.Cs.statusOf .usage)
    | .ok t => do
      Scry.Cs.Clock.stage clock "walk" (Nat.repr (List.length t.walk.files) ++ " file(s)");
      -- The CST is only kept for `--bundle` (the `ast` facts read it); plain analysis
      -- drops it, so a 75-file tree's memory does not carry a second copy of every parse.
      let wantStore : Bool := match opts.bundle with
        | .some _ => .true
        | .none => .false;
      run0 ← Scry.Cs.analyseTree opts clock wantStore t.walk.files;
      pack ← match opts.taint with
        | .false => EIO.pure ((.ok .none) : Except String (Option (String × Scry.RulePack)))
        | .true => Scry.Cs.attempt (Scry.Cs.loadPack opts.rules);
      match pack with
      | .error e => Scry.Cs.taintPack opts t run0 e
      | .ok .none =>
        Scry.Cs.taintNone opts t run0 [Scry.Cs.Diag.mk .note (match opts.taint with
            | .true => "taint not run: no rule pack found"
            | .false => "taint not run: --no-taint")
          "(none)" (match opts.taint with
            | .true => "pass --rules FILE"
            | .false => "")]
      | .ok (.some (path, p)) => Scry.Cs.taintOn opts clock t run0 path p
'''))


def main(argv):
    if len(argv) != 2:
        sys.exit("usage: cs-perf2-stages.py CSRCDIR")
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
