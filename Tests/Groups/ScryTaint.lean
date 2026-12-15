import Wiz
import Tests.Harness
import Tests.Elab

/-!
# Tests for scry's taint analyses (`Scry.Analysis`, `Scry.Taint`, `Scry.RuleTaint`,
`Scry.Interproc`, `Scry.Sarif`, `Scry.Certify`)

The corpus is in `scry/src/Scry/TaintExamples.wiz` (the intraprocedural prototype) and
`scry/src/Scry/RuleExamples.wiz` (the rule pack and interprocedural engine); each case
evaluates a summary with `#eval` and compares it with the expected value. Only the final
SARIF-contract fixture case compiles a program (through `Elab.cRunIO`); every other
case is interpreter-only.

The cases cover:

* the intraprocedural prototype: a real flow with its path, a sanitiser kill (and the
  same program without the sanitiser), no flow, a branch merge, a loop fixpoint, the
  false-positive/false-negative pair, the spec parser, the sink argument index, CFG
  edges, dominators, reaching definitions, PDG edges and stratification;
* the `.scry` rule pack: four rules, per-argument sources/sinks, severities, kinds and
  function-name matching;
* interprocedural flow: argument -> parameter, return-value summaries, and a recursive
  parameter fixpoint, with the stitched source -> sink paths;
* per-argument sources and an in-place sanitiser;
* forbidden calls (`gets`, `strcpy`) and per-argument sinks (`fprintf`);
* no false positives on the safe fixtures, and indirect calls stay unknown;
* points-to and memory: same-slot store/load, a known no-alias pair, field sensitivity,
  a location tainted in one function and read in another (the memory summary), known and
  unknown indirect targets, the location lattice's kinds and `locOverlap`;
* external models: the `Scry.Models` effect queries (source/sink/sanitiser/copy/alloc/
  free/unknown), a model sink on `execl` argument 3, and idempotent model rule
  descriptors;
* certificates: a finding's derivation checks, reports its axioms and assumptions, and a
  tampered derivation is rejected;
* SARIF 2.1.0 shape, locations from an origin map, related locations, the JSON
  round-trip through `Json.parse`, `codeFlows`, `primaryLocationLineHash`, and the
  run-level partial notification (the package fixture `scry/tests/sarif-contract.wiz`
  is compiled and diffed against its `.expected` here, so CI runs it in this group);
* the checked e-graph extraction (`Scry.EgraphExtract`): an identity keeps a finding, a
  mask removes exactly one false positive and adds none, a multi-block function and a
  two-definition register are refused, and no corpus program gains an alert.

The prototype cases import only the old modules (so they stay cheap); the rule-pack
cases import the whole taint stack, and the e-graph cases add the e-graph modules.
-/

open Wiz

namespace Tests.ScryTaint

/-- Every `lib/*.wiz`, `lib/*/*.wiz` (as `D.X`) and `scry/src/Scry/*.wiz` (as
`Scry.X`), by module name: one loader for the suite (`Tests.scryLoader`). -/
def libLoader : IO (Name → Option String) := Tests.scryLoader

def prototypeImports : String :=
  "import Deriving\nimport Scry.Analysis\nimport Scry.Taint\nimport Scry.TaintExamples\nimport Text\n"

def ruleImports : String :=
  "import Deriving\nimport Scry.Analysis\n" ++
  "import Scry.Taint\n" ++
  "import Scry.TaintExamples\n" ++
  "import Scry.Rules\n" ++
  "import Scry.Models\n" ++
  "import Scry.RuleTaint\n" ++
  "import Scry.Interproc\n" ++
  "import Scry.Nullness\n" ++
  "import Scry.NullExamples\n" ++
  "import Scry.Sarif\n" ++
  "import Scry.Certify\n" ++
  "import Scry.RuleExamples\n" ++
  "import Json\n" ++
  "import Text\n"

/-- The rule pack plus S2's lowering, for the CLI's pipeline (without tree-sitter: the
case reads a checked-in `scry-cst` spill). -/
def pipelineImports : String :=
  ruleImports ++
  "import Scry.Lower\n" ++
  "import Scry.CstStore\n"

/-- The prototype modules plus the e-graph layer (`Scry.EgraphWil`/`Extract`/`Taint`). -/
def egraphImports : String :=
  "import Deriving\nimport Scry.Analysis\nimport Scry.Taint\nimport Scry.TaintExamples\n" ++
  "import Scry.EgraphWil\nimport Scry.EgraphExtract\nimport Scry.EgraphTaint\nimport Text\n"

/-- Run `body` with `imports` prepended and return the `#eval` message texts. -/
def runProbe (imports body : String) : IO (List String) := do
  let src := imports ++ body ++ "\n"
  let loader ← libLoader
  let s := runFrontend (R := ZeroOneMany) src { trustedModule := Tests.libModule, loader }
  let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render src
  unless errs.isEmpty do
    throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
  pure (s.messages.toList.map (·.text))

/-- `body`'s `#eval` messages are `expected`, in order (each printed as a `Nat`). -/
def evalNats (body : String) (expected : List Nat) : IO Unit := do
  checkEq (expected.map toString) (← runProbe prototypeImports body)

/-- The same with the whole rule-pack stack importable. -/
def evalRuleNats (body : String) (expected : List Nat) : IO Unit := do
  checkEq (expected.map toString) (← runProbe ruleImports body)

/-- The same with the e-graph layer importable. -/
def evalEgraphNats (body : String) (expected : List Nat) : IO Unit := do
  checkEq (expected.map toString) (← runProbe egraphImports body)

/-- `body`'s `#eval` messages are exactly `expected` (e.g. quoted strings). -/
def evalRuleTexts (body : String) (expected : List String) : IO Unit := do
  checkEq expected (← runProbe ruleImports body)

/-- A helper prefix for the prototype cases: `pathCode` encodes a path's length, first
and last point, so a wrong path fails without printing a list. -/
def prelude : String :=
  "def headNat : List Nat → Nat\n" ++
  "  | .nil => 999\n" ++
  "  | .cons x _ => x\n" ++
  "def lastNat : List Nat → Nat\n" ++
  "  | .nil => 999\n" ++
  "  | .cons x .nil => x\n" ++
  "  | .cons _ xs => lastNat xs\n" ++
  "def pathCode (p : List Nat) : Nat :=\n" ++
  "  Nat.add (Nat.mul (List.length p) 1000000)\n" ++
  "    (Nat.add (Nat.mul (headNat p) 1000) (lastNat p))\n"

/-- The e-graph prelude: `diffCode` encodes a `Scry.EgraphTaint.WgeDiff` (before/after alert counts,
added, removed, rewritten statements); `diffSoundCode` adds 1 when no alert was added. -/
def egraphPrelude : String := prelude ++
  "def diffCode (d : Scry.EgraphTaint.WgeDiff) : Nat :=\n" ++
  "  Nat.add (Nat.mul (List.length d.before) 100000)\n" ++
  "    (Nat.add (Nat.mul (List.length d.after) 10000)\n" ++
  "      (Nat.add (Nat.mul d.added 1000)\n" ++
  "        (Nat.add (Nat.mul d.removed 100) (Nat.mul d.rewritten 10))))\n" ++
  "def diffSoundCode (d : Scry.EgraphTaint.WgeDiff) : Nat :=\n" ++
  "  Nat.add (diffCode d) (if Scry.EgraphTaint.wgeTaintSound d then 1 else 0)\n"

/-- The rule-pack prelude: `pathCode3`/`kindsCode` encode a `PathNode` path, and the
helpers read group-ranked rules and JSON objects. -/
def rulePrelude : String := prelude ++
  "def firstFn : List Scry.Rules.PathNode → String\n" ++
  "  | .nil => \"\"\n" ++
  "  | .cons p _ => p.func\n" ++
  "def lastFn : List Scry.Rules.PathNode → String\n" ++
  "  | .nil => \"\"\n" ++
  "  | .cons p .nil => p.func\n" ++
  "  | .cons _ ps => lastFn ps\n" ++
  "def firstPt : List Scry.Rules.PathNode → Nat\n" ++
  "  | .nil => 999\n" ++
  "  | .cons p _ => p.point\n" ++
  "def lastPt : List Scry.Rules.PathNode → Nat\n" ++
  "  | .nil => 999\n" ++
  "  | .cons p .nil => p.point\n" ++
  "  | .cons _ ps => lastPt ps\n" ++
  "def kindCode (k : Scry.Rules.PathKind) : Nat :=\n" ++
  "  match k with\n" ++
  "  | .source => 1 | .param => 2 | .call => 3 | .returnSeed => 4\n" ++
  "  | .returnValue => 5 | .flow => 6 | .sink => 7 | .recursion => 8 | .assumed => 9\n" ++
  "  | .store => 10 | .load => 11 | .alloc => 12 | .free => 13\n" ++
  "def kindsCode : List Scry.Rules.PathNode → Nat\n" ++
  "  | .nil => 0\n" ++
  "  | .cons p ps => Nat.add (Nat.mul 10 (kindsCode ps)) (kindCode p.kind)\n" ++
  "def pathCode3 (p : List Scry.Rules.PathNode) : Nat :=\n" ++
  "  Nat.add (Nat.mul (List.length p) 1000000)\n" ++
  "    (Nat.add (Nat.mul (firstPt p) 1000) (lastPt p))\n" ++
  "def ruleSev : List Scry.Rules.PackRule → String → String\n" ++
  "  | .nil, _ => \"\"\n" ++
  "  | .cons r rest, id => if Text.String.eq (Scry.Rules.PackRule.id r) id then Scry.Rules.Severity.show (Scry.Rules.PackRule.severity r) else ruleSev rest id\n" ++
  "def ruleKind : List Scry.Rules.PackRule → String → String\n" ++
  "  | .nil, _ => \"\"\n" ++
  "  | .cons r rest, id => if Text.String.eq (Scry.Rules.PackRule.id r) id then Scry.Rules.FindingKind.show (Scry.Rules.PackRule.kind r) else ruleKind rest id\n" ++
  "def totalSinks : List Scry.Rules.TaintRule → Nat\n" ++
  "  | .nil => 0\n" ++
  "  | .cons r rest => Nat.add (List.length r.sinks) (totalSinks rest)\n" ++
  "def totalSources : List Scry.Rules.TaintRule → Nat\n" ++
  "  | .nil => 0\n" ++
  "  | .cons r rest => Nat.add (List.length r.sources) (totalSources rest)\n" ++
  "def headJ (d : Json) (l : List Json) : Json :=\n" ++
  "  match l with\n" ++
  "  | .cons x _ => x\n" ++
  "  | .nil => d\n" ++
  "def sarifRun (j : Json) : Json := headJ Json.mkNull (Json.getList j \"runs\")\n" ++
  "def sarifDriver (j : Json) : Json :=\n" ++
  "  match Json.get (sarifRun j) \"tool\" with\n" ++
  "  | .some t => (match Json.get t \"driver\" with | .some d => d | .none => Json.mkNull)\n" ++
  "  | .none => Json.mkNull\n" ++
  "def sarifResults (j : Json) : List Json := Json.getList (sarifRun j) \"results\"\n" ++
  "def firstResult (j : Json) : Json := headJ Json.mkNull (sarifResults j)\n" ++
  "def jStr (j : Json) (k : String) : String := Json.getStr j k\n" ++
  "def jLen (j : Json) (k : String) : Nat := List.length (Json.getList j k)\n" ++
  "def originMap : Scry.Sarif.OriginMap :=\n" ++
  "  [ Scry.Sarif.OriginEntry.mk \"main\" 0 (Scry.Sarif.Origin.mk \"src/demo.c\" 10 5 10 20)\n" ++
  "  , Scry.Sarif.OriginEntry.mk \"main\" 1 (Scry.Sarif.Origin.mk \"src/demo.c\" 11 3 11 12)\n" ++
  "  , Scry.Sarif.OriginEntry.mk \"callee\" 0 (Scry.Sarif.Origin.mk \"src/demo.c\" 20 3 20 9) ]\n" ++
  "def emptyOrigins : Scry.Sarif.OriginMap := []\n"

def group : Group where
  name := "scry-taint"
  exercise := "Scry S4 (intraprocedural dataflow, rule pack, interprocedural taint, SARIF, certificates)"
  parallel := true
  cases := [
    { name := "real flow: getenv -> copy -> add -> system, with its path",
      run := fun _ => evalNats (prelude ++
        "#eval match Scry.Taint.findings Scry.TaintExamples.taintDirect Scry.TaintExamples.demoSpec with\n" ++
        "  | .cons f .nil => pathCode f.path\n  | _ => 0") [4000004] },
    { name := "sanitiser kill: the flow is not reported",
      run := fun _ => evalNats
        "#eval List.length (Scry.Taint.findings Scry.TaintExamples.taintSanitised Scry.TaintExamples.demoSpec)" [0] },
    { name := "the same program is flagged when the sanitiser is not in the spec",
      run := fun _ => evalNats
        "#eval List.length (Scry.Taint.findings Scry.TaintExamples.taintSanitised (Scry.Taint.TaintSpec.mk [\"getenv\"] [] [(\"system\", 0)]))" [1] },
    { name := "no flow: a source and a sink with no data path",
      run := fun _ => evalNats
        "#eval List.length (Scry.Taint.findings Scry.TaintExamples.taintClean Scry.TaintExamples.demoSpec)" [0] },
    { name := "branch merge: the tainted arm reaches the sink",
      run := fun _ => evalNats (prelude ++
        "#eval match Scry.Taint.findings Scry.TaintExamples.taintBranch Scry.TaintExamples.demoSpec with\n" ++
        "  | .cons f .nil => pathCode f.path\n  | _ => 0") [3000008] },
    { name := "loop fixpoint: the only path to the sink goes around the back edge",
      run := fun _ => evalNats (prelude ++
        "#eval match Scry.Taint.findings Scry.TaintExamples.taintLoop Scry.TaintExamples.demoSpec with\n" ++
        "  | .cons f .nil => pathCode f.path\n  | _ => 0") [3005003] },
    { name := "false-positive/false-negative pair, with the positive control",
      run := fun _ => evalNats
        ("#eval Nat.add (Nat.mul (List.length (Scry.Taint.findings Scry.TaintExamples.taintFp Scry.TaintExamples.demoSpec)) 100)\n" ++
         "  (Nat.add (Nat.mul (List.length (Scry.Taint.findings Scry.TaintExamples.taintFn Scry.TaintExamples.demoSpec)) 10)\n" ++
         "           (List.length (Scry.Taint.findings Scry.TaintExamples.taintDirect Scry.TaintExamples.demoSpec)))") [1] },
    { name := "spec parser: the line format parses to the same spec",
      run := fun _ => evalNats
        ("#eval Nat.add (Nat.mul (List.length (Scry.Taint.findings Scry.TaintExamples.taintDirect (Scry.Taint.parseTaintSpec Scry.TaintExamples.demoSpecText))) 10)\n" ++
         "  (List.length (Scry.Taint.findings Scry.TaintExamples.taintSanitised (Scry.Taint.parseTaintSpec Scry.TaintExamples.demoSpecText)))") [10] },
    { name := "sink argument index: the wrong argument is not a sink",
      run := fun _ => evalNats
        "#eval List.length (Scry.Taint.findings Scry.TaintExamples.taintDirect (Scry.Taint.TaintSpec.mk [\"getenv\"] [] [(\"system\", 1)]))" [0] },
    { name := "dominators: entry and branch point dominate the sink, the arm does not",
      run := fun _ => evalNats
        ("#eval match Scry.Analysis.fnInfo Scry.TaintExamples.branchFn with\n" ++
         "  | info =>\n" ++
         "    Nat.add (Nat.mul (if Scry.Analysis.dominates info.g info.dom 0 8 then 1 else 0) 100)\n" ++
         "      (Nat.add (Nat.mul (if Scry.Analysis.dominates info.g info.dom 4 8 then 1 else 0) 10)\n" ++
         "               (if Scry.Analysis.dominates info.g info.dom 3 8 then 1 else 0))") [101] },
    { name := "reaching definitions: two definitions of x at the merge, PDG edges from both",
      run := fun _ => evalNats
        ("#eval match Scry.Analysis.fnInfo Scry.TaintExamples.branchFn with\n" ++
         "  | info =>\n" ++
         "    Nat.add (Nat.mul (List.length (Scry.Analysis.cfgEdges info.g)) 1000)\n" ++
         "      (Nat.add (Nat.mul (List.length (Scry.Analysis.rdForVar info.defs info.rd 8 3)) 10)\n" ++
         "        (Nat.add (if Scry.Analysis.flowHas info 4 8 then 1 else 0)\n" ++
         "          (Nat.add (if Scry.Analysis.flowHas info 6 8 then 2 else 0)\n" ++
         "                   (if Scry.Analysis.flowHas info 0 8 then 4 else 0))))") [10023] },
    { name := "loop reaching definitions: the back-edge definition reaches the sink",
      run := fun _ => evalNats
        ("#eval match Scry.Analysis.fnInfo Scry.TaintExamples.loopFn with\n" ++
         "  | info =>\n" ++
         "    Nat.add (if Scry.Analysis.memNat 6 (Scry.Analysis.rdForVar info.defs info.rd 3 2) then 10 else 0)\n" ++
         "      (if Scry.Analysis.flowHas info 6 3 then 1 else 0)") [11] },
    { name := "the taint Datalog program is stratified (tainted above the sanitiser EDB)",
      run := fun _ => evalNats
        ("#eval match Scry.Datalog.Program.check Scry.Taint.taintProgram with\n" ++
         "  | .none => 999\n" ++
         "  | .some st => Text.List.foldr (fun x acc => Nat.add (Nat.mul x 10) acc) 0 st") [20] },
    { name := "alert tuples are one per sink call and argument",
      run := fun _ => evalNats
        ("#eval match Scry.Taint.alertsInFunc Scry.TaintExamples.branchFn Scry.TaintExamples.demoSpec with\n" ++
         "  | .cons p .nil => Nat.add (Nat.mul p.1 10) p.2\n" ++
         "  | _ => 0") [80] },

    -- The rule pack and the interprocedural engine.
    { name := "rule pack: counts, severities, kinds and name globs",
      run := fun _ => do
        evalRuleNats (rulePrelude ++
          "#eval Nat.add (Nat.mul (List.length Scry.RuleExamples.demoRules.rules) 10000) (Nat.add (Nat.mul (List.length (Scry.Rules.RulePack.taintRules Scry.RuleExamples.demoRules)) 1000) (Nat.add (Nat.mul (List.length (Scry.Rules.RulePack.forbiddenRules Scry.RuleExamples.demoRules)) 100) (Nat.add (Nat.mul (totalSinks (Scry.Rules.RulePack.taintRules Scry.RuleExamples.demoRules)) 10) (totalSources (Scry.Rules.RulePack.taintRules Scry.RuleExamples.demoRules)))))\n" ++
          "#eval if Scry.Rules.nameMatches \"mem*\" \"memcpy\" then 1 else 0\n" ++
          "#eval if Scry.Rules.nameMatches \"strcpy*\" \"astrcpy\" then 1 else 0\n" ++
          "#eval match Scry.Datalog.Program.check Scry.RuleTaint.ruleTaintProgram with | .none => 999 | .some st => List.length st") [42335, 1, 0, 14]
        evalRuleTexts (rulePrelude ++
          "#eval ruleSev Scry.RuleExamples.demoRules.rules \"gets-overflow\"\n" ++
          "#eval ruleKind Scry.RuleExamples.demoRules.rules \"gets-overflow\"")
          ["\"error\"", "\"forbidden\""]
        let text ← IO.FS.readFile "scry/rules/default.scry"
        let lit := (text.replace "\\" "\\\\").replace "\"" "\\\"" |>.replace "\n" "\\n"
        evalRuleNats (rulePrelude ++
          s!"#eval List.length (Scry.Rules.parseRulePack \"{lit}\").rules") [4] },
    { name := "interprocedural: argument taint crosses a direct call to the callee's sink",
      run := fun _ => do
        evalRuleNats (rulePrelude ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.interprocProgram Scry.RuleExamples.demoRules) with | .cons f .nil => pathCode3 f.path | _ => 0\n" ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.interprocProgram Scry.RuleExamples.demoRules) with | .cons f _ => Nat.add (Nat.mul (kindsCode f.path) 100) f.arg | .nil => 0") [4000000, 723100]
        evalRuleTexts (rulePrelude ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.interprocProgram Scry.RuleExamples.demoRules) with | .cons f _ => f.rule | .nil => \"\"\n" ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.interprocProgram Scry.RuleExamples.demoRules) with | .cons f _ => firstFn f.path | .nil => \"\"\n" ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.interprocProgram Scry.RuleExamples.demoRules) with | .cons f _ => lastFn f.path | .nil => \"\"")
          ["\"command-injection\"", "\"main\"", "\"callee\""] },
    { name := "return-value summary: the callee's return reaches the caller's sink",
      run := fun _ => do
        evalRuleNats (rulePrelude ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.returnProgram Scry.RuleExamples.demoRules) with | .cons f .nil => pathCode3 f.path | _ => 0\n" ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.returnProgram Scry.RuleExamples.demoRules) with | .cons f _ => kindsCode f.path | .nil => 0") [4000001, 7451]
        evalRuleTexts (rulePrelude ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.returnProgram Scry.RuleExamples.demoRules) with | .cons f _ => firstFn f.path | .nil => \"\"\n" ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.returnProgram Scry.RuleExamples.demoRules) with | .cons f _ => lastFn f.path | .nil => \"\"")
          ["\"retCallee\"", "\"retMain\""] },
    { name := "recursion: the parameter fixpoint marks x (position 1) tainted",
      run := fun _ => do
        evalRuleNats (rulePrelude ++
          "def prR : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.RuleExamples.recursionProgram Scry.RuleExamples.demoRules\n" ++
          "#eval Nat.add (Nat.mul (List.length (Scry.Interproc.summaryOf prR.summaries \"rec\").params) 10) (if Scry.Analysis.memNat 1 (Scry.Interproc.summaryOf prR.summaries \"rec\").params then 1 else 0)\n" ++
          "#eval match Scry.Interproc.programFindings prR with | .cons f .nil => pathCode3 f.path | _ => 0\n" ++
          "#eval match Scry.Interproc.programFindings prR with | .cons f _ => kindsCode f.path | .nil => 0") [11, 4000001, 7231]
        evalRuleTexts (rulePrelude ++
          "def prR : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.RuleExamples.recursionProgram Scry.RuleExamples.demoRules\n" ++
          "#eval match Scry.Interproc.programFindings prR with | .cons f _ => firstFn f.path | .nil => \"\"\n" ++
          "#eval match Scry.Interproc.programFindings prR with | .cons f _ => lastFn f.path | .nil => \"\"")
          ["\"main\"", "\"rec\""] },
    { name := "per-argument sources, in-place sanitisers, and per-argument sinks",
      run := fun _ => evalRuleNats
        ("#eval List.length (Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.argSourceProgram Scry.RuleExamples.demoRules))\n" ++
         "#eval Nat.add (Nat.mul (List.length (Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.argSanProgram Scry.RuleExamples.demoRules))) 10) (List.length (Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.argSanProgram Scry.RuleExamples.demoRulesNoSan)))\n" ++
         "#eval Nat.add (Nat.mul (List.length (Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.fprintfProgram Scry.RuleExamples.demoRules))) 10) (List.length (Scry.Interproc.programFindings (Scry.Interproc.analyze (Scry.Wil.program [Scry.RuleExamples.safeFormatFn]) Scry.RuleExamples.demoRules)))") [1, 1, 10] },
    { name := "safe fixtures: no false positives across the sanitiser and format cases",
      run := fun _ => evalRuleNats
        "#eval Text.List.foldr (fun p acc => Nat.add (List.length (Scry.Interproc.programFindings (Scry.Interproc.analyze p Scry.RuleExamples.demoRules))) acc) 0 Scry.RuleExamples.safePrograms" [0] },
    { name := "forbidden rules: gets and strcpy are one-node findings with their rules",
      run := fun _ => do
        evalRuleNats (rulePrelude ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.getsProgram Scry.RuleExamples.demoRules) with | .cons f .nil => Nat.add (Nat.mul (List.length f.path) 100) (if Text.String.eq f.rule \"gets-overflow\" then 1 else 0) | _ => 0") [101]
        evalRuleTexts (rulePrelude ++
          "#eval match Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.strcpyProgram Scry.RuleExamples.demoRules) with | .cons f _ => f.rule | .nil => \"\"") ["\"strcpy-overflow\""] },
    { name := "indirect calls stay unknown: no flow and the graph records them",
      run := fun _ => evalRuleNats
        ("#eval Nat.add (Nat.mul (List.length (Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.indirectProgram Scry.RuleExamples.demoRules))) 10)\n" ++
         "  (List.length (Scry.Interproc.analyze Scry.RuleExamples.indirectProgram Scry.RuleExamples.demoRules).graph.indirect)") [2] },
    { name := "memory: store then load is a flow (the prototype's documented false negative)",
      run := fun _ => evalRuleNats (rulePrelude ++
        "def memFindings : List Scry.Rules.RuleFinding :=\n" ++
        "  Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.TaintExamples.taintFn Scry.RuleExamples.demoRules)\n" ++
        "def memPath : List Scry.Rules.PathNode :=\n" ++
        "  match memFindings with\n" ++
        "  | .cons f _ => f.path\n" ++
        "  | .nil => []\n" ++
        "#eval List.length memFindings\n" ++
        "#eval List.length memPath\n" ++
        "#eval kindsCode memPath\n" ++
        "#eval lastPt memPath") [1, 4, 8201, 4] },
    { name := "memory: a store into one object is not a flow from another (known no-alias)",
      run := fun _ => evalRuleNats
        ("#eval Nat.add (Nat.mul (List.length (Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.TaintExamples.taintDistinct Scry.RuleExamples.demoRules))) 10)\n" ++
         "  (List.length (Scry.Interproc.analyze Scry.TaintExamples.taintDistinct Scry.RuleExamples.demoRules).warnings)") [0] },
    { name := "memory: field sensitivity reaches cell 0 but not cell 1",
      run := fun _ => evalRuleNats (rulePrelude ++
        "def fieldFindings : List Scry.Rules.RuleFinding :=\n" ++
        "  Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.TaintExamples.taintFields Scry.RuleExamples.demoRules)\n" ++
        "def fieldPath : List Scry.Rules.PathNode :=\n" ++
        "  match fieldFindings with\n" ++
        "  | .cons f _ => f.path\n" ++
        "  | .nil => []\n" ++
        "#eval List.length fieldFindings\n" ++
        "#eval lastPt fieldPath\n" ++
        "#eval firstPt fieldPath") [1, 8, 0] },
    { name := "memory: an indirect call through a known function pointer propagates",
      run := fun _ => evalRuleNats (rulePrelude ++
        "def prK : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.TaintExamples.indirectKnownProgram Scry.RuleExamples.demoRules\n" ++
        "def kf : List Scry.Rules.RuleFinding := Scry.Interproc.programFindings prK\n" ++
        "#eval List.length kf\n" ++
        "#eval List.length prK.warnings\n" ++
        "#eval List.length prK.graph.indirect\n" ++
        "#eval match kf with\n" ++
        "  | .cons f _ => Nat.add (if Text.String.eq f.func \"knownSink\" then 10 else 0)\n" ++
        "      (if Text.String.eq (firstFn f.path) \"indirectKnown\" then 1 else 0)\n" ++
        "  | .nil => 0") [1, 0, 1, 11] },
    { name := "memory: unresolved indirect calls are unknown and warned",
      run := fun _ => evalRuleNats
        ("#eval Nat.add (Nat.mul (List.length (Scry.Interproc.programFindings (Scry.Interproc.analyze Scry.RuleExamples.indirectProgram Scry.RuleExamples.demoRules))) 10)\n" ++
         "  (List.length (Scry.Interproc.analyze Scry.RuleExamples.indirectProgram Scry.RuleExamples.demoRules).warnings)") [2] },
    { name := "memory: a location tainted in one function is read in another",
      run := fun _ => evalRuleNats (rulePrelude ++
        "def prM : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.TaintExamples.memAcrossProgram Scry.RuleExamples.demoRules\n" ++
        "def mf : List Scry.Rules.RuleFinding := Scry.Interproc.programFindings prM\n" ++
        "def mp : List Scry.Rules.PathNode := match mf with\n" ++
        "  | .cons f _ => f.path\n" ++
        "  | .nil => []\n" ++
        "#eval List.length mf\n" ++
        "#eval List.length prM.warnings\n" ++
        "#eval kindsCode mp\n" ++
        "#eval match mf with\n" ++
        "  | .cons f _ => Nat.add (if Text.String.eq f.func \"memReader\" then 10 else 0)\n" ++
        "      (if Text.String.eq (firstFn f.path) \"memWriter\" then 1 else 0)\n" ++
        "  | .nil => 0") [1, 0, 8201, 11] },
    { name := "points-to: location kinds of a field-sensitive object",
      run := fun _ => evalRuleTexts (rulePrelude ++
        "def ptF := Scry.PointsTo.pointsTo (Scry.Wil.program [Scry.TaintExamples.fieldFn])\n" ++
        "#eval (Scry.PointsTo.locKindAt ptF 0) ++ \"/\" ++ (Scry.PointsTo.locKindAt ptF 1)\n" ++
        "#eval Text.Nat.repr (Nat.add (Nat.mul (Scry.PointsTo.ptLocCount ptF) 10)\n" ++
        "  (Scry.PointsTo.ptVarCount ptF))") ["\"heap/field\"", "\"23\""] },
    { name := "points-to: overlap is exact for constant offsets and wildcard for anyOff",
      run := fun _ => evalRuleNats
        ("def h := Scry.PointsTo.Loc.heap \"f\" 1\n" ++
         "#eval Nat.add (if Scry.PointsTo.locEq (Scry.PointsTo.addOff h 0) h then 100 else 0)\n" ++
         "  (Nat.add (if Scry.PointsTo.locOverlap (Scry.PointsTo.Loc.field h 0) (Scry.PointsTo.Loc.field h 1) then 10 else 0)\n" ++
         "    (Nat.add (if Scry.PointsTo.locOverlap (Scry.PointsTo.Loc.field h 0) (Scry.PointsTo.Loc.anyOff h) then 1 else 0) 0))") [101] },
    { name := "external models: source, sink, sanitiser, copy, alloc and free effects",
      run := fun _ => evalRuleNats (rulePrelude ++
        "def allocShape (s : Option Scry.Models.AllocShape) : Nat :=\n" ++
        "  match s with\n" ++
        "  | .none => 999\n" ++
        "  | .some a => Nat.add (Nat.mul (match a.sizeArg with | .some k => k | .none => 9) 10)\n" ++
        "      (match a.countArg with | .some k => k | .none => 9)\n" ++
        "#eval List.length (Scry.Models.sourcesOf \"getenv\")\n" ++
        "#eval List.length (Scry.Models.sourcesOf \"read\")\n" ++
        "#eval List.length (Scry.Models.sinksOf \"system\")\n" ++
        "#eval List.length (Scry.Models.sinksOf \"execl\")\n" ++
        "#eval Nat.add (Nat.mul (List.length (Scry.Models.copyPairsOf \"strcpy\" 2)) 10)\n" ++
        "  (List.length (Scry.Models.copyPairsOf \"sprintf\" 4))\n" ++
        "#eval allocShape (Scry.Models.allocOf \"malloc\")\n" ++
        "#eval allocShape (Scry.Models.allocOf \"calloc\")\n" ++
        "#eval match Scry.Models.freeArgOf \"free\" with | .some k => k | .none => 9\n" ++
        "#eval List.length (Scry.Models.sansOf \"sanitize\")\n" ++
        "#eval if Scry.Models.isModelled \"mystery_external\" then 0 else 1\n" ++
        "#eval if Scry.Models.isUnknownModel (Scry.Models.modelFor \"mystery_external\") then 1 else 0\n" ++
        "#eval if Scry.Models.RulePack.trustsSanitiser Scry.RuleExamples.demoRules \"sanitize\" then 1 else 0\n" ++
        "#eval if Scry.Models.RulePack.trustsSanitiser Scry.RuleExamples.demoRulesNoSan \"sanitize\" then 0 else 1")
        [1, 1, 1, 8, 13, 9, 10, 0, 1, 1, 1, 1, 1] },
    { name := "external models: a model sink on execl argument 3 is a command-injection finding",
      run := fun _ => do
        evalRuleNats (rulePrelude ++
          "def prE : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.RuleExamples.execModelProgram Scry.RuleExamples.demoRules\n" ++
          "def ef : List Scry.Rules.RuleFinding := Scry.Interproc.programFindings prE\n" ++
          "#eval List.length ef\n" ++
          "#eval match ef with | .cons f _ => f.arg | .nil => 9\n" ++
          "#eval match ef with | .cons f _ => kindsCode f.path | .nil => 0\n") [1, 3, 71]
        evalRuleTexts (rulePrelude ++
          "def prE : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.RuleExamples.execModelProgram Scry.RuleExamples.demoRules\n" ++
          "#eval match Scry.Interproc.programFindings prE with | .cons f _ => f.rule | .nil => \"\"\n" ++
          "#eval match Scry.Interproc.programFindings prE with | .cons f _ => f.name | .nil => \"\"") ["\"command-injection\"", "\"execl\""] },
    { name := "external models: the pack gains model rule descriptors exactly once",
      run := fun _ => evalRuleNats
        ("#eval List.length (Scry.Models.RulePack.withModels Scry.RuleExamples.demoRules).rules\n" ++
         "#eval List.length (Scry.Models.RulePack.withModels (Scry.Models.RulePack.withModels Scry.RuleExamples.demoRules)).rules\n" ++
         "#eval List.length (Scry.Models.RulePack.withModels (Scry.Rules.parseRulePack \"\")).rules") [7, 7, 5] },
    { name := "certificates: the derivation checks, reports axioms, and a tampered one is rejected",
      run := fun _ => do
        evalRuleNats (rulePrelude ++
          "def prI : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.RuleExamples.interprocProgram Scry.RuleExamples.demoRules\n" ++
          "def prR : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.RuleExamples.recursionProgram Scry.RuleExamples.demoRules\n" ++
          "def prG : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.RuleExamples.getsProgram Scry.RuleExamples.demoRules\n" ++
          "#eval match Scry.Certify.certifyAll prI with | .cons c .nil => Nat.add (if c.verified then 100 else 0) (Nat.add (Nat.mul (List.length c.axioms) 10) (List.length c.assumptions)) | _ => 0\n" ++
          "#eval match Scry.Certify.certifyAll prR with | .cons c .nil => Nat.add (if c.verified then 100 else 0) (Nat.add (Nat.mul (List.length c.axioms) 10) (List.length c.assumptions)) | _ => 0\n" ++
          "#eval match Scry.Certify.certifyAll prG with | .cons c .nil => Nat.add (if c.verified then 100 else 0) (Nat.add (Nat.mul (List.length c.axioms) 10) (List.length c.assumptions)) | _ => 0") [131, 131, 110]
        evalRuleTexts (rulePrelude ++
          "def prI : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.RuleExamples.interprocProgram Scry.RuleExamples.demoRules\n" ++
          "#eval match Scry.Certify.certifyAll prI with | .cons c _ => (match Scry.Interproc.findResult prI c.finding.func with | .some r => Scry.Cert.Derivation.check Scry.RuleTaint.ruleTaintProgram r.edb.db { c.derivation with root := 999 } | .none => (.false : Bool)) | .nil => (.false : Bool)") [".false"] },
    { name := "SARIF: version, driver, rules, result, locations, related locations and round-trip",
      run := fun _ => do
        evalRuleNats (rulePrelude ++
          "def prI : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.RuleExamples.interprocProgram Scry.RuleExamples.demoRules\n" ++
          "def sar : Json := Scry.Sarif.sarif \"c\" \"scry\" originMap Scry.RuleExamples.demoRules (Scry.Interproc.programFindings prI)\n" ++
          "def sarNo : Json := Scry.Sarif.sarif \"c\" \"scry\" emptyOrigins Scry.RuleExamples.demoRules (Scry.Interproc.programFindings prI)\n" ++
          "#eval List.length (Json.getList sar \"runs\")\n" ++
          "#eval jLen (sarifDriver sar) \"rules\"\n" ++
          "#eval List.length (sarifResults sar)\n" ++
          "#eval jLen (firstResult sar) \"locations\"\n" ++
          "#eval jLen (firstResult sar) \"relatedLocations\"\n" ++
          "#eval Json.getNat (firstResult sar) \"ruleIndex\"\n" ++
          "#eval match Json.getList (firstResult sar) \"locations\" with | .cons loc _ => (match Json.get loc \"physicalLocation\" with | .some _ => 1 | .none => 0) | .nil => 9\n" ++
          "#eval match Json.getList (firstResult sarNo) \"locations\" with | .cons loc _ => (match Json.get loc \"physicalLocation\" with | .some _ => 1 | .none => 0) | .nil => 9\n" ++
          "#eval match Json.getList (firstResult sarNo) \"locations\" with | .cons loc _ => (match Json.get loc \"logicalLocations\" with | .some _ => 1 | .none => 0) | .nil => 9\n" ++
          -- the R7 fields: codeFlows, the GitHub fingerprint key, and the run-level
          -- invocation for a complete and for a truncated run. Definitions first: some
          -- Wiz frontends treat `#eval` as the end of a declaration block.
          "def inv := headJ Json.mkNull (Json.getList (sarifRun sar) \"invocations\")\n" ++
          "def note := Scry.Budget.terminationNotes (Scry.Datalog.Termination.rounds 2 2)\n" ++
          "def sarT : Json := match Json.parse (Scry.Sarif.renderSarifPartialWith \"c\" \"scry\" originMap Scry.RuleExamples.demoRules (Text.List.map (fun f => (f, .true)) (Scry.Interproc.programFindings prI)) .nil note) with | .ok j => j | .error _ => Json.mkNull\n" ++
          "def invT := headJ Json.mkNull (Json.getList (sarifRun sarT) \"invocations\")\n" ++
          "#eval jLen (firstResult sar) \"codeFlows\"\n" ++
          "#eval match Json.getList (firstResult sar) \"codeFlows\" with | .cons cf _ => (match Json.getList cf \"threadFlows\" with | .cons tf _ => (if Nat.lt 0 (List.length (Json.getList tf \"locations\")) then 1 else 0) | .nil => 0) | .nil => 0\n" ++
          "#eval match Json.get (firstResult sar) \"partialFingerprints\" with | .some fp => (match Json.get fp \"primaryLocationLineHash\" with | .some (.str s) => (if Nat.lt 0 (Text.String.length s) then 1 else 0) | _ => 0) | .none => 0\n" ++
          "#eval match Json.get inv \"executionSuccessful\" with | .some (.bool b) => (if b then 1 else 0) | _ => 0\n" ++
          "#eval match Json.get invT \"executionSuccessful\" with | .some (.bool b) => (if b then 0 else 1) | _ => 0\n" ++
          "#eval List.length (Json.getList invT \"toolExecutionNotifications\")") [1, 4, 1, 1, 3, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1]
        evalRuleTexts (rulePrelude ++
          "def prI : Scry.Interproc.ProgramResult := Scry.Interproc.analyze Scry.RuleExamples.interprocProgram Scry.RuleExamples.demoRules\n" ++
          "def sar : Json := Scry.Sarif.sarif \"c\" \"scry\" originMap Scry.RuleExamples.demoRules (Scry.Interproc.programFindings prI)\n" ++
          "#eval Json.getStr sar \"version\"\n" ++
          "#eval jStr (sarifDriver sar) \"name\"\n" ++
          "#eval jStr (firstResult sar) \"ruleId\"\n" ++
          "#eval jStr (firstResult sar) \"level\"\n" ++
          "#eval match Json.parse (Scry.Sarif.renderSarif \"c\" \"scry\" originMap Scry.RuleExamples.demoRules (Scry.Interproc.programFindings prI)) with | .ok j => Json.getStr j \"version\" | .error e => e")
          ["\"2.1.0\"", "\"scry\"", "\"scry/c/command-injection\"", "\"error\"", "\"2.1.0\""] },
    { name := "SARIF contract fixture: codeFlows, primaryLocationLineHash, partial-run notification (scry/tests/sarif-contract.wiz)",
      run := fun _ => do
        let src ← IO.FS.readFile "scry/tests/sarif-contract.wiz"
        let expected ← IO.FS.readFile "scry/tests/sarif-contract.expected"
        Elab.cRunIO src expected },
    { name := "nullness: allocation, call and literal sources; the guard kills the null",
      run := fun _ => evalRuleNats
        ("#eval List.length (Scry.Nullness.nullDerefWarnings Scry.NullExamples.nullAlloc)\n" ++
         "#eval List.length (Scry.Nullness.nullDerefWarnings Scry.NullExamples.nullChecked)\n" ++
         "#eval List.length (Scry.Nullness.nullDerefWarnings Scry.NullExamples.nullCall)\n" ++
         "#eval List.length (Scry.Nullness.nullDerefWarnings Scry.NullExamples.nullParam)\n" ++
         "#eval List.length (Scry.Nullness.nullDerefWarnings Scry.NullExamples.nullLiteral)\n" ++
         "#eval if Text.String.eq (Scry.RuleTaint.MemWarnKind.show Scry.RuleTaint.MemWarnKind.nullDereference) \"null-dereference\" then 1 else 0\n") [1, 0, 1, 0, 1, 1] },
    { name := "nullness: a constant-false status guard makes the dereference unreachable",
      run := fun _ => evalRuleNats
        ("#eval List.length (Scry.Nullness.nullDerefWarnings Scry.NullExamples.nullStatus)\n" ++
         "#eval List.length (Scry.Nullness.nullDerefWarnings Scry.NullExamples.nullStatusChecked)\n") [1, 0] },
    { name := "nullness: opt-in via Scry.Interproc.analyzeWithNull and reported as a memory diagnostic",
      run := fun _ => do
        evalRuleNats (rulePrelude ++
          "def prN : Scry.Interproc.ProgramResult := Scry.Interproc.analyzeWithNull Scry.NullExamples.nullAlloc Scry.RuleExamples.demoRules\n" ++
          "#eval List.length (Scry.Interproc.programFindings prN)\n" ++
          "#eval List.length (Text.List.filter (fun w => Text.String.eq (Scry.RuleTaint.MemWarnKind.show w.kind) \"null-dereference\") prN.warnings)\n") [0, 1] },
    { name := "path rule: opt-in pack, path sinks, the argv directive and the realpath sanitiser",
      run := fun _ => do
        let text ← IO.FS.readFile "scry/rules/path-traversal.scry"
        let body :=
          s!"def pathPackText : String := {wizStr text}\n" ++
          "def pathPack : Scry.Rules.RulePack := Scry.Rules.parseRulePack pathPackText\n" ++
          "#eval List.length pathPack.rules\n" ++
          "#eval if Scry.Rules.RulePack.sourcesArgv pathPack then 1 else 0\n" ++
          "#eval if Scry.Rules.RulePack.sourcesArgv Scry.RuleExamples.demoRules then 1 else 0\n" ++
          "#eval match Scry.Models.RulePack.taintRuleById pathPack \"path-traversal\" with\n" ++
          "  | .some r => List.length r.sinks\n" ++
          "  | .none => 999\n" ++
          "#eval List.length (Scry.Models.sansOf \"realpath\")\n"
        checkEq ["5", "1", "0", "16", "2"] (← runProbe ruleImports body) },
    { name := "pipeline: C to Wil to rule pack, the CLI's path on a checked-in CST",
      run := fun _ => do
        let csrc ← IO.FS.readFile "scry/tests/fixtures/taint-unsafe.c"
        let cst ← IO.FS.readFile "scry/tests/fixtures/taint-unsafe.cst"
        let body :=
          s!"def source : String := {wizStr csrc}\n" ++
          s!"def spill : String := {wizStr cst}\n" ++
          "def cst : Option Scry.Lower.Cst := match Scry.CstStore.ofText spill with\n" ++
          "  | .ok s => .some (Scry.Lower.Cst.ofStore source s)\n" ++
          "  | .error _ => .none\n" ++
          "def tu : Option Scry.Lower.TU := match cst with\n" ++
          "  | .some c => .some (Scry.Lower.lowerTU \"taint-unsafe.c\" c)\n" ++
          "  | .none => .none\n" ++
          "#eval match tu with | .some t => List.length t.warnings | .none => 999\n" ++
          "#eval match tu with | .some t => List.length (Scry.Interproc.programFindings (Scry.Interproc.analyze (Scry.Wil.program t.funcs) Scry.RuleExamples.demoRules)) | .none => 999\n" ++
          "#eval match tu with\n" ++
          "  | .none => 999\n" ++
          "  | .some t => match Scry.Interproc.programFindings (Scry.Interproc.analyze (Scry.Wil.program t.funcs) Scry.RuleExamples.demoRules) with\n" ++
          "    | .cons f _ => if Text.String.eq f.rule \"command-injection\" then 1 else 0\n" ++
          "    | .nil => 0\n"
        checkEq ["0", "1", "1"] (← runProbe pipelineImports body) },
    { name := "e-graph report pass is read-only: the rewritable program is flagged, the clean one is neither rewritten nor flagged",
      run := fun _ => evalEgraphNats
        ("#eval (Scry.EgraphWil.wgSaturate 4 (Scry.EgraphWil.wgBuildProgram Scry.TaintExamples.taintRewrite).g []).rewrites\n" ++
         "#eval List.length (Scry.Taint.findings Scry.TaintExamples.taintRewrite Scry.TaintExamples.demoSpec)\n" ++
         "#eval (Scry.EgraphWil.wgSaturate 4 (Scry.EgraphWil.wgBuildProgram Scry.TaintExamples.taintClean).g []).rewrites\n" ++
         "#eval List.length (Scry.Taint.findings Scry.TaintExamples.taintClean Scry.TaintExamples.demoSpec)\n" ++
         "#eval (Scry.EgraphWil.wgSaturate 4 (Scry.EgraphWil.wgBuildProgram Scry.TaintExamples.taintDirect).g []).rewrites\n" ++
         "#eval List.length (Scry.Taint.findings Scry.TaintExamples.taintDirect Scry.TaintExamples.demoSpec)") [1, 1, 0, 0, 0, 1] },
    { name := "e-graph extract: x + 0 -> x rewrites one statement and keeps the finding",
      run := fun _ => evalEgraphNats (egraphPrelude ++
        "#eval diffSoundCode (Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintRewrite Scry.TaintExamples.demoSpec 4)") [110011] },
    { name := "e-graph extract: x & 0 -> 0 drops the masked false positive, adds none",
      run := fun _ => evalEgraphNats (egraphPrelude ++
        "#eval diffSoundCode (Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintMasked Scry.TaintExamples.demoSpec 4)") [100111] },
    { name := "e-graph extract: a multi-block function is left alone, taint unchanged",
      run := fun _ => evalEgraphNats (egraphPrelude ++
        "#eval diffSoundCode (Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintBranch Scry.TaintExamples.demoSpec 4)") [110001] },
    { name := "e-graph extract: two definitions of x block the candidate, taint unchanged",
      run := fun _ => evalEgraphNats (egraphPrelude ++
        "#eval diffSoundCode (Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintReassign Scry.TaintExamples.demoSpec 4)") [110001] },
    { name := "e-graph extract: no corpus program gains a taint alert",
      run := fun _ => evalEgraphNats
        ("#eval List.length (Text.List.filter (fun d => Bool.not (Scry.EgraphTaint.wgeTaintSound d))\n" ++
         "  [ Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintDirect Scry.TaintExamples.demoSpec 4\n" ++
         "  , Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintRewrite Scry.TaintExamples.demoSpec 4\n" ++
         "  , Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintSanitised Scry.TaintExamples.demoSpec 4\n" ++
         "  , Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintClean Scry.TaintExamples.demoSpec 4\n" ++
         "  , Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintBranch Scry.TaintExamples.demoSpec 4\n" ++
         "  , Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintLoop Scry.TaintExamples.demoSpec 4\n" ++
         "  , Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintFp Scry.TaintExamples.demoSpec 4\n" ++
         "  , Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintFn Scry.TaintExamples.demoSpec 4\n" ++
         "  , Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintMasked Scry.TaintExamples.demoSpec 4\n" ++
         "  , Scry.EgraphTaint.wgeTaintDiff Scry.TaintExamples.taintReassign Scry.TaintExamples.demoSpec 4\n" ++
         "  ])") [0] }
  ]

builtin_initialize registerGroup group

end Tests.ScryTaint
