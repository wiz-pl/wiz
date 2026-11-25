#!/usr/bin/env python3
"""scry cs: the driver's stages, so `--timeout`/`--max-nodes` have somewhere to act.

    cs-perf2-stages.py CSRCDIR

`Scry.Cs.run` was one nested `match` with the three finishes inline, so a budget could only
be checked before or after the whole tree. This splits it into named stages —
`analyseTree` (parse+lower each file, under `--max-nodes`, checking `--timeout` between
files), `taintPass` (the merged program, under `--max-rounds`), and the three finishes —
with the same behaviour and status codes when no limit is given. Applied after
`cs-perf2-budgetpatch.py` (which adds the options, the clock and the `scry/budget/*` rows).
Each anchor must match once; `tests/cs-budget.wiz` checks the result.
"""
import sys

P = []

P.append(("analyse", '''def Scry.Cs.analyseFile (rel full : String) (wantStore : Bool) : EIO Scry.Cs.FileResult := do
  text ← FS.readFile full;
  st ← Scry.Native.parse "c_sharp" text;
  let errs := Scry.Native.errorCount st;
  cst ← EIO.lift (Scry.Native.toCstStoreIn "c_sharp" rel st);
''', '''/-- A file over `--max-nodes`, as its result: the row names the file, its size and the
limit, and the file is **not** lowered. The C path refuses the whole run for one file; a
tree must keep going, or one huge vendored file would hide every other file's findings.
A parse that already failed is reported as a parse failure instead: the cap is about work
not done, and a broken file's work was never going to be done. -/
def Scry.Cs.tooBig (o : Scry.Cs.Opts) (rel : String) (nodes : Nat) : Scry.Cs.FileResult :=
  Scry.Cs.FileResult.mk rel .true 0 .nil ""
    [Scry.Cs.Diag.mk .error "scry/budget/max-nodes" rel
      (rel ++ ": " ++ Nat.repr nodes ++ " CST nodes exceeds --max-nodes "
        ++ Nat.repr (match o.maxNodes with
          | .some n => n
          | .none => 0) ++ "; not lowered (raise --max-nodes)")]
    .none

/-- `parse "c_sharp"` gives a `ScryStore`; the pipeline is over it. -/
def Scry.Cs.overCap (o : Scry.Cs.Opts) (rel : String) (errs nodes : Nat) : Bool :=
  match Scry.Cs.tooManyNodesRow o rel nodes with
  | .some _ => match errs with
    | 0 => .true
    | _ => .false
  | .none => .false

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
  | .false => Scry.Cs.analyseParsed opts rel text st errs wantStore

def Scry.Cs.analyseParsed (opts : Scry.Cs.Opts) (rel text : String) (st : ScryStore)
    (errs : Nat) (wantStore : Bool) : EIO Scry.Cs.FileResult := do
  let _ := opts;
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
''', '''/-- The tree's results so far and the `--timeout` refusal row, if the deadline expired
while the files were being analysed (`[]` while it has not). -/
structure Scry.Cs.TreeRun where
  results : List Scry.Cs.FileResult
  refused : List Scry.Cs.Diag
  /-- How many files the run got through before it stopped. -/
  done : Nat
  /-- How many it set out to analyse. -/
  total : Nat

partial def Scry.Cs.analyseAll (opts : Scry.Cs.Opts) (clock : Scry.Cs.Clock)
    (wantStore : Bool) (done total : Nat) (acc : List Scry.Cs.FileResult) :
    List (String × String) → EIO Scry.Cs.TreeRun
  | .nil => EIO.pure (Scry.Cs.TreeRun.mk (List.reverse acc) (.nil : List Scry.Cs.Diag) done total)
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
