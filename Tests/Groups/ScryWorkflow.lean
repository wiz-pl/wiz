import Wiz
import Tests.Harness

/-!
# Workflow identity, triage and store tests (`Scry.Workflow`)

The pure layer: a deterministic finding id, the triage state machine, the JSON store and
the CWE tiers. The end-to-end command (scan/repro/verify) is `scry/tests/workflow.wiz`;
this group keeps the identity/state rules cheap and free of C or a compiler.
-/

open Wiz

namespace Tests.ScryWorkflow

/-- Every `lib/*.wiz` and `lib/*/*.wiz` (as `D.X`), by module name: one loader for the
suite (`Tests.libLoader`, which caches the load for the process). -/
def libLoader : IO (Name → Option String) := Tests.libLoader

def imports : String :=
  "import Deriving\nimport Scry.Workflow\nimport Json\nimport Text\n"

def runProbe (body : String) : IO (List String) := do
  let src := imports ++ body ++ "\n"
  let loader ← libLoader
  let s := runFrontend (R := ZeroOneMany) src { trustedModule := Tests.libModule, loader }
  let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render src
  unless errs.isEmpty do
    throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
  pure (s.messages.toList.map (·.text))

def evalNats (body : String) (expected : List Nat) : IO Unit := do
  checkEq (expected.map toString) (← runProbe body)

/-- The shared fixture: one taint finding with a source -> flow -> sink path. -/
def prelude : String :=
  "def mkFind (rule : String) : Scry.Rules.RuleFinding :=\n" ++
  "  Scry.Rules.RuleFinding.mk rule Scry.Rules.Severity.error \"m\" Scry.Rules.FindingKind.taint \"main\" 3 \"system\" 0\n" ++
  "    [Scry.Rules.PathNode.mk \"main\" 1 0 Scry.Rules.PathKind.source,\n" ++
  "     Scry.Rules.PathNode.mk \"main\" 2 0 Scry.Rules.PathKind.flow,\n" ++
  "     Scry.Rules.PathNode.mk \"main\" 3 0 Scry.Rules.PathKind.sink]\n" ++
  "def f : Scry.Rules.RuleFinding := mkFind \"command-injection\"\n"

def group : Group where
  name := "scry-workflow"
  exercise := "Scry workflow (finding identity, triage machine, JSON store, CWE tiers)"
  parallel := true
  cases := [
    { name := "identity: normalized path, rule and path shape, line hash",
      run := fun _ => evalNats (prelude ++
        "#eval if Text.String.eq (Scry.Workflow.wfId \"c\" f \"src/a.c\") (Scry.Workflow.wfId \"c\" f \"./src/a.c\") then 1 else 0\n" ++
        "#eval if Text.String.eq (Scry.Workflow.wfId \"c\" f \"src/a.c\") (Scry.Workflow.wfId \"c\" (mkFind \"format-string\") \"src/a.c\") then 0 else 1\n" ++
        "#eval if Text.String.eq (Scry.Workflow.wfLineHash \"c\" f \"  system(cmd); \") (Scry.Workflow.wfLineHash \"c\" f \"system(cmd);\") then 1 else 0\n" ++
        "#eval if Text.String.eq (Scry.Workflow.wfLineHash \"c\" f \"system(cmd);\") (Scry.Workflow.wfLineHash \"c\" f \"system(other);\") then 0 else 1\n" ++
        "#eval Nat.add (Nat.mul (List.length f.path) 100) (Nat.add (if Text.String.eq (Scry.Workflow.wfFirstFunc f.path) \"main\" then 10 else 0) (if Text.String.eq (Scry.Workflow.wfLastFunc f.path) \"main\" then 1 else 0))")
        [1, 1, 1, 1, 311] },
    { name := "triage: the state machine's edges and the history",
      run := fun _ => evalNats (prelude ++
        "#eval Nat.add (if Scry.Workflow.wfAllowed .new .confirmed then 100 else 0) (Nat.add (if Scry.Workflow.wfAllowed .new .fixed then 0 else 10) (if Scry.Workflow.wfAllowed .confirmed .fixed then 1 else 0))\n" ++
        "#eval Nat.add (if Scry.Workflow.wfAllowed .falsePositive .triaged then 10 else 0) (if Scry.Workflow.wfAllowed .fixed .triaged then 1 else 0)\n" ++
        "def r0 : Scry.Workflow.WfRecord := Scry.Workflow.WfRecord.mk \"f_x\" \"k\" \"h\" .new [] \"src/a.c\" .none .false Json.mkNull \"art\" .none .none .none .none .none 1 1\n" ++
        "#eval match Scry.Workflow.wfTriage r0 .confirmed \"tester\" \"seen\" 2 with\n" ++
        "  | .ok r => match Scry.Workflow.wfTriage r .fixed \"tester\" \"patched\" 3 with\n" ++
        "    | .ok r2 => Nat.add (Nat.mul (List.length r2.history) 10) (if Text.String.eq (Scry.Workflow.WfState.show r2.state) \"fixed\" then 1 else 0)\n" ++
        "    | .error _ => 0\n" ++
        "  | .error _ => 0\n" ++
        "#eval match Scry.Workflow.wfTriage r0 .fixed \"tester\" \"skip\" 2 with | .error _ => 1 | .ok _ => 0")
        [111, 11, 21, 1] },
    { name := "store: JSON round-trip and the schema check",
      run := fun _ => evalNats (prelude ++
        "def r0 : Scry.Workflow.WfRecord := Scry.Workflow.WfRecord.mk \"f_x\" \"k\" \"h\" .confirmed [] \"src/a.c\" .none .false Json.mkNull \"art\" (.some \"static.json\") .none .none .none .none 1 2\n" ++
        "def st : Scry.Workflow.WfStore := Scry.Workflow.wfUpsert Scry.Workflow.wfEmptyStore r0\n" ++
        "#eval match Scry.Workflow.wfStoreOfText (Scry.Workflow.wfStoreText st) with\n" ++
        "  | .ok s => match Scry.Workflow.wfFind s \"f_x\" with\n" ++
        "    | .some x => Nat.add (if Text.String.eq (Scry.Workflow.WfState.show x.state) \"confirmed\" then 10 else 0) (if Text.String.eq (Scry.Workflow.wfOptStrJson x.staticRel |> Json.render) \"\\\"static.json\\\"\" then 1 else 0)\n" ++
        "    | .none => 0\n" ++
        "  | .error _ => 0\n" ++
        "#eval match Scry.Workflow.wfStoreOfText \"{\\\"schema\\\":\\\"other\\\",\\\"findings\\\":[]}\" with | .error _ => 1 | .ok _ => 0\n" ++
        "#eval Nat.add (Nat.mul (if Text.String.eq (Scry.Workflow.wfCweTier \"command-injection\") \"T1\" then 1 else 0) 100) (Nat.add (Nat.mul (if Text.String.eq (Scry.Workflow.wfCweTier \"use-after-free\") \"T2\" then 1 else 0) 10) (if Text.String.eq (Scry.Workflow.wfCweTier \"gets-overflow\") \"N/A\" then 1 else 0))")
        [11, 1, 111] },
    { name := "candidate: source/plan derivation, rank, verdict and JSON round-trip",
      run := fun _ => evalNats (
        "def src : Scry.Workflow.WfSource := Scry.Workflow.WfSource.mk \"getenv\" \"env\" \"SCRY_CMD\" \"main\" 7 3 0\n" ++
        "def plan := Scry.Workflow.wfPlanFor \"f_abc\" \"command-injection\" \"main\" \"system\" 0 (.some src)\n" ++
        "#eval if Text.String.eq plan.channel \"env\" then 1 else 0\n" ++
        "#eval if Text.String.eq plan.envName \"SCRY_CMD\" then 1 else 0\n" ++
        "#eval if Text.String.contains plan.inputText plan.marker then 1 else 0\n" ++
        "#eval if Text.String.eq (Scry.Workflow.wfCalleeOfLine \"  char *cmd = getenv(\\\"SCRY_CMD\\\");\") \"getenv\" then 1 else 0\n" ++
        "#eval if Text.String.eq (Scry.Workflow.wfChannelOfCallee \"System.Console.ReadLine\") \"stdin\" then 1 else 0\n" ++
        "def ok := Scry.Workflow.wfRankInputOf .true 0 0 2 \"T1\" \"env\" \"SCRY_CMD\" .false\n" ++
        "def dup := Scry.Workflow.wfRankInputOf .true 0 0 2 \"T1\" \"env\" \"SCRY_CMD\" .true\n" ++
        "#eval (Scry.Workflow.wfRank ok).1\n" ++
        "#eval if Text.String.eq (Scry.Workflow.wfVerdict (Scry.Workflow.wfRank ok).1) \"pursue\" then 1 else 0\n" ++
        "#eval if Text.String.eq (Scry.Workflow.wfVerdict (Scry.Workflow.wfRank dup).1) \"reject\" then 1 else 0\n" ++
        "def cand : Scry.Workflow.WfCandidate := Scry.Workflow.WfCandidate.mk \"refined\" 95 \"pursue\" [\"why\"] (.some src) plan\n" ++
        "def rec0 : Scry.Workflow.WfRecord := Scry.Workflow.WfRecord.mk \"f_abc\" \"k\" \"h\" .new [] \"src/a.c\" .none .false Json.mkNull \"art\" .none .none .none (.some cand) (.some \"candidate.json\") 1 2\n" ++
        "#eval match Scry.Workflow.wfStoreOfText (Scry.Workflow.wfStoreText (Scry.Workflow.wfUpsert Scry.Workflow.wfEmptyStore rec0)) with\n" ++
        "  | .ok s => match Scry.Workflow.wfFind s \"f_abc\" with\n" ++
        "    | .some r => match r.candidate with\n" ++
        "      | .some c => Nat.add (if Text.String.eq c.verdict \"pursue\" then 10 else 0) (Nat.add (if Nat.beq c.rank 95 then 1 else 0) (if Text.String.eq c.plan.envName \"SCRY_CMD\" then 100 else 0))\n" ++
        "      | .none => 0\n" ++
        "    | .none => 0\n" ++
        "  | .error _ => 0")
        [1, 1, 1, 1, 1, 95, 1, 1, 111] }
  ]

builtin_initialize registerGroup group

end Tests.ScryWorkflow
