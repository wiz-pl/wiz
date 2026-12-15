import Tests.Elab

set_option compiler.extract_closed false

/-!
# scry-project: the project findings index on Quire and JSON

`Scry.ProjectIO` computes a project's findings a second time from scratch even when only
the report's JSON is wanted. `Scry.ProjectCache.cacheFindings` (`scry/src/Scry/ProjectCache.wiz`,
backed by `lib/Scry/QuireFindings.wiz`) stores the findings **index** — one 32-byte Quire
record per finding, or the same rows as a JSON document — and reads it back on a warm
run. This case runs the real driver over `scry/corpus/project/taint` and asserts:

* both backends round-trip the same rows (the same finding ids, count and fingerprint);
* a warm run is a hit, and the severity index answers the same count as the report;
* a garbage Quire file is a clean `corrupt` miss (rewritten, never a panic), and a
  truncated one is too.

The case needs the project package (`scry/src`, `scry/gen`) and its native shim, so it is
built with `linkRunRoots`; the C compiler the driver runs is the test toolchain's own, so
a node with no `cc` on `PATH` still works.
-/

namespace Tests.Elab

/-- The driver program. `cc` is the test toolchain's C compiler (the driver runs
`cc -E` on each translation unit). -/
def scryProjectSource (cc : String) : String :=
  "import Deriving\nimport Scry.NativeLink\nimport Sys\nimport Text\nimport Json\n" ++
  "import Scry.Project\nimport Scry.ProjectIO\nimport Scry.ProjectTaint\n" ++
  "import Scry.ProjectCache\nimport Scry.QuireFindings\nimport Scry.TaintCmd\n\n" ++
  "def check (label : String) (ok : Bool) : Sys.EIO Unit :=\n" ++
  "  Sys.EIO.lift (match ok with\n" ++
  "    | .true => IO.println (label ++ \": ok\")\n" ++
  "    | .false => IO.bind (IO.println (label ++ \": FAILED\"))\n" ++
  "        (fun _ => Sys.Process.exit 1))\n\n" ++
  "def run : Sys.EIO Unit := do\n" ++
  s!"  let cc := \"{cc}\";\n" ++
  "  tmp ← Sys.FS.createTempDir;\n" ++
  "  built ← Scry.ProjectIO.buildProject \"scry/corpus/project/taint\" .none cc .true .false .false .nil Scry.ProjectCache.CacheOpts.none;\n" ++
  "  pack ← Scry.TaintCmd.loadTaintPack .none;\n" ++
  "  let rep := Scry.ProjectTaint.analyzeProject built.1 pack built.2;\n" ++
  "  let rows := Scry.ProjectTaint.rowsOfReport rep;\n" ++
  "  let id := Scry.ProjectIO.projectIndexId rep.project;\n" ++
  "  check (String.append \"index: \" (String.append (Text.Nat.repr (List.length rows)) \" findings\"))\n" ++
  "    (Nat.lt 0 (List.length rows));\n" ++
  "  let json : Scry.ProjectCache.CacheOpts := Scry.ProjectCache.CacheOpts.mk .true tmp .json;\n" ++
  "  let quire : Scry.ProjectCache.CacheOpts := Scry.ProjectCache.CacheOpts.mk .true tmp .quire;\n" ++
  "  j1 ← Scry.ProjectCache.cacheFindings json id rows;\n" ++
  "  check \"index: json cold\" (Text.String.eq j1.reason \"cold\");\n" ++
  "  j2 ← Scry.ProjectCache.cacheFindings json id rows;\n" ++
  "  check \"index: json hit\" (Text.String.eq j2.reason \"hit\");\n" ++
  "  q1 ← Scry.ProjectCache.cacheFindings quire id rows;\n" ++
  "  check \"index: quire cold\" (Text.String.eq q1.reason \"cold\");\n" ++
  "  q2 ← Scry.ProjectCache.cacheFindings quire id rows;\n" ++
  "  check \"index: quire hit\" (Text.String.eq q2.reason \"hit\");\n" ++
  "  jl ← Scry.ProjectCache.findingsLoad json id;\n" ++
  "  ql ← Scry.ProjectCache.findingsLoad quire id;\n" ++
  "  let same := match jl, ql with\n" ++
  "    | .ok a, .ok b => Bool.and (Nat.beq (List.length a) (List.length b))\n" ++
  "        (Word.UIntN.beq (Scry.QuireFindings.fiPrint a) (Scry.QuireFindings.fiPrint b))\n" ++
  "    | _, _ => Bool.false;\n" ++
  "  check \"index: json and quire hold the same findings\" same;\n" ++
  "  let sev0 := List.length (Text.List.filter (fun r => Nat.beq r.severity 0) rows);\n" ++
  "  qc ← Scry.ProjectCache.findingsQuery quire id 0;\n" ++
  "  check \"index: quire severity query\"\n" ++
  "    (match qc with | .ok n => Nat.beq n sev0 | .error _ => .false);\n" ++
  "  jc ← Scry.ProjectCache.findingsQuery json id 0;\n" ++
  "  check \"index: json severity query\"\n" ++
  "    (match jc with | .ok n => Nat.beq n sev0 | .error _ => .false);\n" ++
  "  let qpath := Scry.ProjectCache.findingsCachePath quire id;\n" ++
  "  Sys.FS.writeFile qpath \"not a quire image\\n\";\n" ++
  "  q3 ← Scry.ProjectCache.cacheFindings quire id rows;\n" ++
  "  check \"index: corrupt quire is a miss\" (Text.String.eq q3.reason \"corrupt\");\n" ++
  "  q4 ← Scry.ProjectCache.cacheFindings quire id rows;\n" ++
  "  check \"index: quire hit after repair\" (Text.String.eq q4.reason \"hit\");\n" ++
  "  qb ← Sys.FS.readBytes qpath;\n" ++
  "  Sys.FS.writeBytes qpath (IO.Bytes.slice qb 0 100);\n" ++
  "  q5 ← Scry.ProjectCache.cacheFindings quire id rows;\n" ++
  "  check \"index: truncated quire is a miss\" (Text.String.eq q5.reason \"corrupt\");\n" ++
  "  Sys.FS.removeAll tmp\n\n" ++
  "def main : IO Unit := Sys.EIO.toIO run\n"

def scryProjectExpected : String :=
  "index: 2 findings: ok\n" ++
  "index: json cold: ok\n" ++
  "index: json hit: ok\n" ++
  "index: quire cold: ok\n" ++
  "index: quire hit: ok\n" ++
  "index: json and quire hold the same findings: ok\n" ++
  "index: quire severity query: ok\n" ++
  "index: json severity query: ok\n" ++
  "index: corrupt quire is a miss: ok\n" ++
  "index: quire hit after repair: ok\n" ++
  "index: truncated quire is a miss: ok\n"

def scryProject : IO Unit := do
  let tc ← toolchain
  linkRunRoots ["scry/src", "scry/gen"] [("main.wiz", scryProjectSource tc.cc)]
    scryProjectExpected

def scryProjectGroup : Group where
  name := "scry-project"
  exercise := "scry: the project findings index on Quire and JSON"
  cases := [
    { name := "findings index: same rows from both backends, corrupt/truncated Quire is a miss",
      run := fun _ => scryProject }
  ]

builtin_initialize registerGroup scryProjectGroup

end Tests.Elab
