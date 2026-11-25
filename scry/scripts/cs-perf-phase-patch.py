#!/usr/bin/env python3
"""Patch a copy of `scry/src` so `scry cs` reports where its wall time goes.

    cs-perf-phase-patch.py SRC_DIR

Every patch below is anchored on an exact source line and FAILS LOUDLY when the anchor is
gone (a silent no-op patch would report zero for a phase that may be the whole cost).
Each instrumented point prints `PHASE <name> <ms>` to stderr; the names are cumulative
buckets, so `cs-perf-phase-summary.py` can add them up:

    read      reading the file
    parse     the tree-sitter parse (Native.parse + toCstStoreIn)
    lower     Scry.Cs.lowerCstWithModels, summed over files
    taint     analyzeCModels + originMapOf + findingRows (the whole merged-program pass)
    pt        points-to (a sub-bucket of `taint`)
    summaries the summary fixpoint, all rounds (a sub-bucket of `taint`)
    results   the fixpoint's per-function results pass+growth is inside `summaries`
    bundle    every per-file bundle step: factsOf and the bundle write
    facts     `Scry.Cs.factsOf` alone (a sub-bucket of `bundle`)
    report    reportOf + render + the writes

`PHASE node <path> <nodes>` lines carry the per-file CST size, for the node-count table.
"""
import os
import sys


def edit(path, pairs):
    with open(path) as f:
        s = f.read()
    for name, old, new in pairs:
        if name in s:
            continue
        if s.count(old) != 1:
            sys.exit(f"{path}: anchor for {name!r} occurs {s.count(old)} times, not once")
        s = s.replace(old, new)
    with open(path, "w") as f:
        f.write(s)


def main(argv):
    if len(argv) != 2:
        sys.exit("usage: cs-perf-phase-patch.py SRC_DIR")
    src = argv[1]

    edit(os.path.join(src, "Scry", "CsCmd.wiz"), [
        ("CS_KS",
         "import Scry.WebCmd\n",
         "import Scry.WebCmd\nimport Scry.Budget\n"),
        ("CS_K",
         "/-- One line of the report, on standard output. -/\n",
         """/-- cs-perf: one `PHASE <name> <ms>` line on stderr. -/
def Scry.Cs.phase (name : String) (t0 : Nat) : EIO Unit := do
  t1 ← EIO.lift Clock.monotonic;
  EIO.lift (IO.ePrintln (String.append (String.append (String.append "PHASE " name) " ")
    (Nat.repr (Duration.toMillis (Duration.sub t1 t0)))))

/-- One line of the report, on standard output. -/
"""),
        # analyseFile: read, parse, lower
        ("CS_FILE",
         """def Scry.Cs.analyseFile (rel full : String) (wantStore : Bool) : EIO Scry.Cs.FileResult := do
  text ← FS.readFile full;
  st ← Scry.Native.parse "c_sharp" text;
  let errs := Scry.Native.errorCount st;
  cst ← EIO.lift (Scry.Native.toCstStoreIn "c_sharp" rel st);
  let kept := Scry.Cs.keptStore wantStore cst rel text;
  let lower := fun (_ : Unit) => Scry.Cs.lowerCstWithModels Scry.csModels rel text
      (Scry.Cs.ofStore text cst);
  match Nat.beq errs 0 with
  | .true => do
    let l := lower ();""",
         """def Scry.Cs.analyseFile (rel full : String) (wantStore : Bool) : EIO Scry.Cs.FileResult := do
  p0 ← EIO.lift Clock.monotonic;
  text ← FS.readFile full;
  p1 ← EIO.lift Clock.monotonic;
  Scry.Cs.phase "read" p0;
  st ← Scry.Native.parse "c_sharp" text;
  let errs := Scry.Native.errorCount st;
  cst ← EIO.lift (Scry.Native.toCstStoreIn "c_sharp" rel st);
  p2 ← EIO.lift Clock.monotonic;
  Scry.Cs.phase "parse" p1;
  EIO.lift (IO.ePrintln (String.append (String.append (String.append "PHASE node " rel) " ")
    (Nat.repr (Scry.CstStore.nodeCount cst))));
  let kept := Scry.Cs.keptStore wantStore cst rel text;
  let lower := fun (_ : Unit) => Scry.Cs.lowerCstWithModels Scry.csModels rel text
      (Scry.Cs.ofStore text cst);
  match Nat.beq errs 0 with
  | .true => do
    let l := lower ();
    p3 ← EIO.lift Clock.monotonic;
    Scry.Cs.phase "lower" p2;"""),
        # the merged-program taint pass
        ("CS_TAINT",
         """          let pr := Scry.analyzeCModels Scry.csModels
            (Scry.Cs.resolveCalls (Wil.program funcs)) p;
          let raw := Scry.programFindings pr;
          let m := Scry.Cs.originMapOf results;""",
         """          t0 ← EIO.lift Clock.monotonic;
          let pr := Scry.analyzeCModels Scry.csModels
            (Scry.Cs.resolveCalls (Wil.program funcs)) p;
          t1 ← EIO.lift Clock.monotonic;
          Scry.Cs.phase "taint" t0;
          let raw := Scry.programFindings pr;
          t2 ← EIO.lift Clock.monotonic;
          let m := Scry.Cs.originMapOf results;
          t3 ← EIO.lift Clock.monotonic;
          Scry.Cs.phase "origins" t2;"""),
        # factsOf per file
        ("CS_FACTS",
         """  | .some (.ok store) => let f := Scry.Cs.factsOf store r.text rel base;""",
         """  | .some (.ok store) => do
    f0 ← EIO.lift Clock.monotonic;
    let f := Scry.Cs.factsOf store r.text rel base;
    Scry.Cs.phase "facts" f0;"""),
        ("CS_FACTS_RET",
         """    (rf, f.1, Nat.add base (Scry.CstStore.nodeCount store), f.2)""",
         """    EIO.pure (rf, f.1, Nat.add base (Scry.CstStore.nodeCount store), f.2)"""),
        # the bundle write and the report
        ("CS_BUNDLE",
         """def Scry.Cs.writeBundleOr (opts : Scry.Cs.Opts) (out : String) (t : Scry.Cs.Target)
    (results : List Scry.Cs.FileResult) (analysis : Scry.Cs.Analysis)
    (r : Scry.Cs.Report) (writeSarif : EIO Nat) : EIO Nat := do
  w ← Scry.Cs.attempt (Scry.Cs.writeBundle opts.assets opts.ui out t results analysis r);""",
         """def Scry.Cs.writeBundleOr (opts : Scry.Cs.Opts) (out : String) (t : Scry.Cs.Target)
    (results : List Scry.Cs.FileResult) (analysis : Scry.Cs.Analysis)
    (r : Scry.Cs.Report) (writeSarif : EIO Nat) : EIO Nat := do
  b0 ← EIO.lift Clock.monotonic;
  w ← Scry.Cs.attempt (Scry.Cs.writeBundle opts.assets opts.ui out t results analysis r);
  Scry.Cs.phase "bundle" b0;"""),
        ("CS_REPORT",
         """  let extra := Scry.Cs.coverageOfDiags analysis.coverage;
  let r := Scry.Cs.reportOf opts.target t.kind t.walk results analysis.rulesPath""",
         """  let extra := Scry.Cs.coverageOfDiags analysis.coverage;
  q0 ← EIO.lift Clock.monotonic;
  let r := Scry.Cs.reportOf opts.target t.kind t.walk results analysis.rulesPath"""),
        ("CS_REPORT2",
         """  let status := Scry.Cs.statusOf (.report r opts.failOn);""",
         """  Scry.Cs.phase "report" q0;
  let status := Scry.Cs.statusOf (.report r opts.failOn);"""),
    ])

    print("patched", src)


if __name__ == "__main__":
    main(sys.argv)
