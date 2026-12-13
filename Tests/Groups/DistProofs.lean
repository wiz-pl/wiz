import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- Distributed P0 (`wiz-notes/distributed-proofs.md` §11): the generic temporal/LTS
core, the finite checker with proved soundness, and two-phase-commit safety for all `N`.
The positive instance is the `N = 2` decision projection (`ok`, 45 reachable states);
the broken twin commits a participant without the coordinator and returns a concrete
path. -/
def distProofsGroup : Group where
  name := "dist-proofs"
  exercise := "Distributed P0 (2PC safety)"
  cases := [
    { name := "P1: refinement, fairness, leader safety/liveness and the bridge are axiom-free", run := fun _ =>
        okLibs ("import Dist.Refine\n" ++
          "import Dist.Fairness\n" ++
          "import Dist.Leader\n" ++
          "import Dist.Bridge\n" ++
          "#print axioms Dist.Refine.Refines.safety\n" ++
          "#print axioms Dist.Refine.Refines.safetyInv\n" ++
          "#print axioms Dist.Refine.Refines.comp\n" ++
          "#print axioms Dist.Refine.Refines.liveness_fails\n" ++
          "#print axioms Dist.Fairness.LTS.fairRank\n" ++
          "#print axioms Dist.Leader.safety\n" ++
          "#print axioms Dist.Leader.safety_unique\n" ++
          "#print axioms Dist.Leader.Elect2.live\n" ++
          "#print axioms Dist.Leader.Elect2.idleNoLeader\n" ++
          "#print axioms Dist.Leader.Elect2.idleNotFair\n" ++
          "#print axioms Dist.Bridge.SpecModel.safety\n")
          [
            "'Dist.Refine.Refines.safety' does not depend on any axioms",
            "'Dist.Refine.Refines.safetyInv' does not depend on any axioms",
            "'Dist.Refine.Refines.comp' does not depend on any axioms",
            "'Dist.Refine.Refines.liveness_fails' does not depend on any axioms",
            "'Dist.Fairness.LTS.fairRank' does not depend on any axioms",
            "'Dist.Leader.safety' does not depend on any axioms",
            "'Dist.Leader.safety_unique' does not depend on any axioms",
            "'Dist.Leader.Elect2.live' does not depend on any axioms",
            "'Dist.Leader.Elect2.idleNoLeader' does not depend on any axioms",
            "'Dist.Leader.Elect2.idleNotFair' does not depend on any axioms",
            "'Dist.Bridge.SpecModel.safety' does not depend on any axioms"
          ] },
    { name := "P1: the fair advance chooses a leader", run := fun _ =>
        okLibs ("import Deriving\nimport Dist.Leader\n" ++
          "#eval Dist.Leader.Elect2.leaderB (Dist.Leader.Elect2.advance Dist.Leader.Elect2.init)\n" ++
          "#eval Dist.Leader.Elect2.leaderB Dist.Leader.Elect2.init\n")
          [".true", ".false"] },
    { name := "the library checks, and the safety and checker theorems are axiom-free", run := fun _ =>
        okLibs ("import Dist.TwoPhaseFinite\n" ++
          "#print axioms Dist.TwoPhase.TwoPC.safety\n" ++
          "#print axioms Dist.TwoPhase.TwoPC.safetyDuring\n" ++
          "#print axioms Dist.Checker.Model.check_ok_spec\n" ++
          "#print axioms Dist.Checker.Model.check_bad_spec\n" ++
          "#print axioms Dist.TwoPhaseFinite.TwoPC.Small.twoPC2_checked\n")
          [
            "'Dist.TwoPhase.TwoPC.safety' does not depend on any axioms",
            "'Dist.TwoPhase.TwoPC.safetyDuring' does not depend on any axioms",
            "'Dist.Checker.Model.check_ok_spec' does not depend on any axioms",
            "'Dist.Checker.Model.check_bad_spec' does not depend on any axioms",
            "'Dist.TwoPhaseFinite.TwoPC.Small.twoPC2_checked' does not depend on any axioms"
          ] },
    { name := "positive: the N=2 instance is ok, and the finite safety theorem applies", run := fun _ =>
        okLibs ("import Deriving\nimport Dist.TwoPhaseFinite\n" ++
          "#eval Dist.Checker.Report.show Dist.TwoPhaseFinite.TwoPC.Small.show2 Dist.TwoPhaseFinite.TwoPC.Small.check2\n" ++
          "#print axioms Dist.TwoPhaseFinite.TwoPC.Small.check2_ok\n" ++
          "#print axioms Dist.TwoPhaseFinite.TwoPC.Small.twoPC2_checked\n")
          [
            "\"ok: 45 visited states\"",
            "'Dist.TwoPhaseFinite.TwoPC.Small.check2_ok' does not depend on any axioms",
            "'Dist.TwoPhaseFinite.TwoPC.Small.twoPC2_checked' does not depend on any axioms"
          ] },
    { name := "counterexample: a participant commits before the coordinator, with a concrete path", run := fun _ =>
        okLibs ("import Deriving\nimport Dist.TwoPhaseFinite\n" ++
          "#eval Dist.Checker.Report.show Dist.TwoPhaseFinite.TwoPC.Small.show2 Dist.TwoPhaseFinite.TwoPC.Small.brokenCheck\n" ++
          "#print axioms Dist.TwoPhaseFinite.TwoPC.Small.broken_violation\n")
          [
            "\"bad: c=prepared p0=committed p1=init -> c=prepared p0=prepared p1=init -> c=prepared p0=init p1=init -> c=init p0=init p1=init\"",
            "'Dist.TwoPhaseFinite.TwoPC.Small.broken_violation' does not depend on any axioms"
          ] },
    { name := "bounded traces: `safetyDuring` is axiom-free, and a bounded search is unknown", run := fun _ =>
        okLibs ("import Deriving\nimport Dist.TwoPhaseFinite\n" ++
          "#print axioms Dist.TwoPhase.TwoPC.safetyDuring\n" ++
          "#eval Dist.Checker.Report.show Dist.TwoPhaseFinite.TwoPC.Small.show2 (Dist.TwoPhaseFinite.TwoPC.Small.model2.check 1)\n")
          [
            "'Dist.TwoPhase.TwoPC.safetyDuring' does not depend on any axioms",
            "\"unknown: 1 visited states\""
          ] },
    { name := "the checker's soundness theorems are axiom-free", run := fun _ =>
        okLibs ("import Dist.TwoPhaseFinite\n" ++
          "#print axioms Dist.Checker.Model.check_ok_spec\n" ++
          "#print axioms Dist.Checker.Model.check_bad_spec\n")
          [
            "'Dist.Checker.Model.check_ok_spec' does not depend on any axioms",
            "'Dist.Checker.Model.check_bad_spec' does not depend on any axioms"
          ] },
    { name := "the list equality completeness lemma is axiom-free", run := fun _ =>
        okLibs ("import Dist.TwoPhaseFinite\n" ++
          "#print axioms Dist.TwoPhaseFinite.List.eqBy_complete\n")
          [
            "'Dist.TwoPhaseFinite.List.eqBy_complete' does not depend on any axioms"
          ] },
    { name := "settlement machine: the safe order is ok and the code order prints a bad path", run := fun _ =>
        okLibs ("import Deriving\nimport Scry.CxMachine\n" ++
          "def showInt (a : Int) : String := match a with | .ofNat n => Text.Nat.repr n | .negSucc n => String.append \"-\" (Text.Nat.repr (Nat.succ n))\n" ++
          "def showS (s : Scry.CxMachine.CxState) : String := \"earned=\" ++ showInt s.earned ++ \" pays=\" ++ Text.Nat.repr (List.length s.pays) ++ \" closed=\" ++ Text.Nat.repr (List.length s.closed)\n" ++
          "#print axioms Scry.CxMachine.cxStateEq_sound\n" ++
          "#print axioms Scry.CxMachine.cxStateEq_complete\n" ++
          "#print axioms Scry.CxMachine.cxSpecSafe\n" ++
          "#eval Dist.Checker.Report.show showS Scry.CxMachine.cxSpecCheck\n" ++
          "#print axioms Dist.Checker.Model.check_ok_spec\n")
          [
            "'Scry.CxMachine.cxStateEq_sound' does not depend on any axioms",
            "'Scry.CxMachine.cxStateEq_complete' does not depend on any axioms",
            "'Scry.CxMachine.cxSpecSafe' does not depend on any axioms",
            "\"ok: 114 visited states\"",
            "'Dist.Checker.Model.check_ok_spec' does not depend on any axioms"
          ] },
    { name := "settlement machine: the code order reaches the forbidden state with a concrete path", run := fun _ =>
        okLibs ("import Deriving\nimport Scry.CxMachine\n" ++
          "def showInt (a : Int) : String := match a with | .ofNat n => Text.Nat.repr n | .negSucc n => String.append \"-\" (Text.Nat.repr (Nat.succ n))\n" ++
          "def showS (s : Scry.CxMachine.CxState) : String := \"earned=\" ++ showInt s.earned ++ \" pays=\" ++ Text.Nat.repr (List.length s.pays) ++ \" closed=\" ++ Text.Nat.repr (List.length s.closed)\n" ++
          "#eval Dist.Checker.Report.show showS Scry.CxMachine.cxCodeCheck\n" ++
          "#print axioms Dist.Checker.Model.check_bad_spec\n")
          [
            "\"bad: earned=1 pays=2 closed=2 -> earned=1 pays=1 closed=1 -> earned=1 pays=1 closed=1 -> earned=1 pays=1 closed=1 -> earned=1 pays=0 closed=0 -> earned=1 pays=0 closed=0\"",
            "'Dist.Checker.Model.check_bad_spec' does not depend on any axioms"
          ] },
    { name := "settlement schedule: ingest, transcription and the bounded differential", run := fun _ =>
        okLibs ("import Deriving\nimport Scry.CxCorrectness\n" ++
          "def scheduleText : String := \"{\\\"schedules\\\":[{\\\"name\\\":\\\"synthetic-settlement\\\",\\\"model\\\":\\\"synthetic\\\",\\\"events\\\":[\\n{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"earn\\\",\\\"amount\\\":1},{\\\"op\\\":\\\"readNet\\\"},{\\\"op\\\":\\\"settle\\\",\\\"day\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":0,\\\"inFlight\\\":1,\\\"posted\\\":1,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"inFlight\\\"}],\\\"closed\\\":[0],\\\"seen\\\":null}},\\n{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"readNet\\\"}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":0,\\\"inFlight\\\":1,\\\"posted\\\":1,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"inFlight\\\"}],\\\"closed\\\":[0],\\\"seen\\\":1}},\\n{\\\"actor\\\":\\\"rail\\\",\\\"steps\\\":[{\\\"op\\\":\\\"complete\\\",\\\"index\\\":0}],\\\"point\\\":\\\"cycle.on-its-way-read\\\",\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":1,\\\"inFlight\\\":0,\\\"posted\\\":0,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"done\\\"}],\\\"closed\\\":[0],\\\"seen\\\":1}},\\n{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"settle\\\",\\\"day\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":1,\\\"inFlight\\\":0,\\\"posted\\\":0,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"done\\\"}],\\\"closed\\\":[0,1],\\\"seen\\\":null}}\\n]}]}\"\n" ++
          "def sched := Scry.CxCorrectness.cxIngestSettlement scheduleText\n" ++
          "def schedName : String := match sched with | .some s => s.name | .none => \"\"\n" ++
          "def schedEvents : Nat := match sched with | .some s => List.length s.events | .none => 0\n" ++
          "def transOk (s : Scry.CxCorrectness.CxSchedule) : Bool := match Scry.CxCorrectness.cxCheckSchedule (Scry.CxMachine.cxStep .true) s with | .none => .true | .some _ => .false\n" ++
          "def transcription : Bool := match sched with | .some s => transOk s | .none => .false\n" ++
          "def specOk : Bool := match sched with | .some s => (match Scry.CxCorrectness.cxSpecTraceCheck s with | .ok 7 => .true | _ => .false) | .none => .false\n" ++
          "def codeBad : Bool := match sched with | .some s => (match Scry.CxCorrectness.cxCodeTraceCheck s with | .bad _ => .true | _ => .false) | .none => .false\n" ++
          "def diverges : Bool := match sched with | .some s => Scry.CxCorrectness.cxDivergence (Scry.CxCorrectness.cxSpecTraceCheck s) (Scry.CxCorrectness.cxCodeTraceCheck s) | .none => .false\n" ++
          "def jsonOk : Bool := match sched with | .some s => Text.String.contains (Scry.CxCorrectness.cxDifferentialJson s (Scry.CxCorrectness.cxCheckSchedule (Scry.CxMachine.cxStep .true) s) (Scry.CxCorrectness.cxSpecTraceCheck s) (Scry.CxCorrectness.cxCodeTraceCheck s)) \"scry-correctness/1\" | .none => .false\n" ++
          "def invSpecVerdict (s : Scry.CxCorrectness.CxSchedule) : String := Scry.CxCorrectness.cxInvVerdict (Scry.CxMachine.cxStep .true) (Scry.CxCorrectness.cxScheduleOps s) Scry.CxCorrectness.cxSettlementInv\n" ++
          "def invCodeVerdict (s : Scry.CxCorrectness.CxSchedule) : String := Scry.CxCorrectness.cxInvVerdict (Scry.CxMachine.cxStep .false) (Scry.CxCorrectness.cxScheduleOps s) Scry.CxCorrectness.cxSettlementInv\n" ++
          "def weakSpecVerdict (s : Scry.CxCorrectness.CxSchedule) : String := Scry.CxCorrectness.cxInvVerdict (Scry.CxMachine.cxStep .true) (Scry.CxCorrectness.cxScheduleOps s) Scry.CxCorrectness.cxWeakInv\n" ++
          "def weakCodeVerdict (s : Scry.CxCorrectness.CxSchedule) : String := Scry.CxCorrectness.cxInvVerdict (Scry.CxMachine.cxStep .false) (Scry.CxCorrectness.cxScheduleOps s) Scry.CxCorrectness.cxWeakInv\n" ++
          "def invSpec : Bool := match sched with | .some s => Text.String.eq (invSpecVerdict s) \"ok\" | .none => .false\n" ++
          "def invCode : Bool := match sched with | .some s => Text.String.eq (invCodeVerdict s) \"forbidden state\" | .none => .false\n" ++
          "def weakSpec : Bool := match sched with | .some s => Text.String.eq (weakSpecVerdict s) \"ok\" | .none => .false\n" ++
          "def weakCode : Bool := match sched with | .some s => Text.String.eq (weakCodeVerdict s) \"forbidden state\" | .none => .false\n" ++
          "#eval Text.String.eq schedName \"synthetic-settlement\"\n" ++
          "#eval Nat.beq schedEvents 4\n" ++
          "#eval transcription\n" ++
          "#eval specOk\n" ++
          "#eval codeBad\n" ++
          "#eval diverges\n" ++
          "#eval jsonOk\n" ++
          "#eval invSpec\n" ++
          "#eval invCode\n" ++
          "#eval weakSpec\n" ++
          "#eval weakCode\n")
          [
            ".true", ".true", ".true", ".true", ".true", ".true", ".true",
            ".true", ".true", ".true", ".true"
          ] },
    { name := "reservation schedule: ingest, transcription and the bounded differential", run := fun _ =>
        okLibs ("import Deriving\nimport Scry.CxCorrectness\n" ++
          "def reservationText : String := \"{\\\"name\\\":\\\"synthetic-reservation\\\",\\\"model\\\":\\\"synthetic\\\",\\\"events\\\":[\\n{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"enter\\\",\\\"index\\\":0},{\\\"op\\\":\\\"readFirst\\\",\\\"index\\\":0},{\\\"op\\\":\\\"readSecond\\\",\\\"index\\\":0},{\\\"op\\\":\\\"admit\\\",\\\"index\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":0,\\\"incoming\\\":6,\\\"used\\\":6,\\\"lock\\\":null,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"onItsWay\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"idle\\\"}]}},\\n{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"enter\\\",\\\"index\\\":1},{\\\"op\\\":\\\"readFirst\\\",\\\"index\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":0,\\\"incoming\\\":6,\\\"used\\\":6,\\\"lock\\\":1,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"onItsWay\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"gotFirst:6\\\"}]}},\\n{\\\"actor\\\":\\\"completion\\\",\\\"steps\\\":[{\\\"op\\\":\\\"land\\\",\\\"index\\\":0}],\\\"point\\\":\\\"reservation.gate\\\",\\\"state\\\":{\\\"posted\\\":6,\\\"incoming\\\":0,\\\"used\\\":6,\\\"lock\\\":1,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"done\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"gotFirst:6\\\"}]}},\\n{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"readSecond\\\",\\\"index\\\":1},{\\\"op\\\":\\\"admit\\\",\\\"index\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":6,\\\"incoming\\\":0,\\\"used\\\":6,\\\"lock\\\":null,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"done\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"done\\\"}]}}\\n]}\"\n" ++
          "def rSched := Scry.CxCorrectness.hcIngestReservation reservationText\n" ++
          "def rName : String := match rSched with | .some s => s.name | .none => \"\"\n" ++
          "def rEvents : Nat := match rSched with | .some s => List.length s.events | .none => 0\n" ++
          "def rTrans (s : Scry.CxCorrectness.HcSchedule) : Bool := match Scry.CxCorrectness.hcCheckSchedule (Scry.CxCorrectness.hcStep .holdsFirst 10 (fun _ => 6)) s with | .none => .true | .some _ => .false\n" ++
          "def rTranscription : Bool := match rSched with | .some s => rTrans s | .none => .false\n" ++
          "def rSpec (s : Scry.CxCorrectness.HcSchedule) : Bool := match Scry.CxCorrectness.hcSpecTraceCheckAt 10 (fun _ => 6) s with | .ok 10 => .true | _ => .false\n" ++
          "def rSpecOk : Bool := match rSched with | .some s => rSpec s | .none => .false\n" ++
          "def rCode (s : Scry.CxCorrectness.HcSchedule) : Bool := match Scry.CxCorrectness.hcCodeTraceCheckAt 10 (fun _ => 6) s with | .bad _ => .true | _ => .false\n" ++
          "def rCodeBad : Bool := match rSched with | .some s => rCode s | .none => .false\n" ++
          "def rDiv (s : Scry.CxCorrectness.HcSchedule) : Bool := Scry.CxCorrectness.hcDivergence (Scry.CxCorrectness.hcSpecTraceCheckAt 10 (fun _ => 6) s) (Scry.CxCorrectness.hcCodeTraceCheckAt 10 (fun _ => 6) s)\n" ++
          "def rDiverges : Bool := match rSched with | .some s => rDiv s | .none => .false\n" ++
          "def rInvSpec (s : Scry.CxCorrectness.HcSchedule) : Bool := Text.String.eq (Scry.CxCorrectness.hcInvVerdictAt 10 (Scry.CxCorrectness.hcStep .holdsFirst 10 (fun _ => 6)) (Scry.CxCorrectness.hcScheduleOps s)) \"ok\"\n" ++
          "def rInvSpecOk : Bool := match rSched with | .some s => rInvSpec s | .none => .false\n" ++
          "def rInvCode (s : Scry.CxCorrectness.HcSchedule) : Bool := Text.String.eq (Scry.CxCorrectness.hcInvVerdictAt 10 (Scry.CxCorrectness.hcStep .postedFirst 10 (fun _ => 6)) (Scry.CxCorrectness.hcScheduleOps s)) \"forbidden state\"\n" ++
          "def rInvCodeBad : Bool := match rSched with | .some s => rInvCode s | .none => .false\n" ++
          "def rJson (s : Scry.CxCorrectness.HcSchedule) : Bool := Text.String.contains (Scry.CxCorrectness.hcDifferentialJson s (Scry.CxCorrectness.hcCheckSchedule (Scry.CxCorrectness.hcStep .holdsFirst 10 (fun _ => 6)) s) (Scry.CxCorrectness.hcSpecTraceCheckAt 10 (fun _ => 6) s) (Scry.CxCorrectness.hcCodeTraceCheckAt 10 (fun _ => 6) s)) \"scry-correctness/1\"\n" ++
          "def rJsonOk : Bool := match rSched with | .some s => rJson s | .none => .false\n" ++
          "#eval Text.String.eq rName \"synthetic-reservation\"\n" ++
          "#eval Nat.beq rEvents 4\n" ++
          "#eval rTranscription\n" ++
          "#eval rSpecOk\n" ++
          "#eval rCodeBad\n" ++
          "#eval rDiverges\n" ++
          "#eval rInvSpecOk\n" ++
          "#eval rInvCodeBad\n" ++
          "#eval rJsonOk\n")
          [
            ".true", ".true", ".true", ".true", ".true", ".true", ".true", ".true", ".true"
          ] },
    { name := "corpus-wide: every case in a schedule file is ingested and its event states checked", run := fun _ =>
        okLibs ("import Deriving\nimport Scry.CxCorrectness\n" ++
          "def suiteText : String := \"{\\\"schedules\\\":[{\\\"name\\\":\\\"synthetic-settlement\\\",\\\"model\\\":\\\"synthetic\\\",\\\"events\\\":[{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"earn\\\",\\\"amount\\\":1},{\\\"op\\\":\\\"readNet\\\"},{\\\"op\\\":\\\"settle\\\",\\\"day\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":0,\\\"inFlight\\\":1,\\\"posted\\\":1,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"inFlight\\\"}],\\\"closed\\\":[0],\\\"seen\\\":null}},{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"readNet\\\"}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":0,\\\"inFlight\\\":1,\\\"posted\\\":1,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"inFlight\\\"}],\\\"closed\\\":[0],\\\"seen\\\":1}},{\\\"actor\\\":\\\"rail\\\",\\\"steps\\\":[{\\\"op\\\":\\\"complete\\\",\\\"index\\\":0}],\\\"point\\\":\\\"cycle.on-its-way-read\\\",\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":1,\\\"inFlight\\\":0,\\\"posted\\\":0,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"done\\\"}],\\\"closed\\\":[0],\\\"seen\\\":1}},{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"settle\\\",\\\"day\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":1,\\\"inFlight\\\":0,\\\"posted\\\":0,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"done\\\"}],\\\"closed\\\":[0,1],\\\"seen\\\":null}}]},{\\\"name\\\":\\\"synthetic-settlement-b\\\",\\\"model\\\":\\\"synthetic\\\",\\\"events\\\":[{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"earn\\\",\\\"amount\\\":1},{\\\"op\\\":\\\"readNet\\\"},{\\\"op\\\":\\\"settle\\\",\\\"day\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":0,\\\"inFlight\\\":1,\\\"posted\\\":1,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"inFlight\\\"}],\\\"closed\\\":[0],\\\"seen\\\":null}},{\\\"actor\\\":\\\"rail\\\",\\\"steps\\\":[{\\\"op\\\":\\\"complete\\\",\\\"index\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":1,\\\"inFlight\\\":0,\\\"posted\\\":0,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"done\\\"}],\\\"closed\\\":[0],\\\"seen\\\":null}},{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"readNet\\\"},{\\\"op\\\":\\\"settle\\\",\\\"day\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":1,\\\"inFlight\\\":0,\\\"posted\\\":0,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"done\\\"}],\\\"closed\\\":[0,1],\\\"seen\\\":null}}]}],\\\"holdingCap\\\":[{\\\"name\\\":\\\"synthetic-reservation\\\",\\\"model\\\":\\\"synthetic\\\",\\\"events\\\":[{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"enter\\\",\\\"index\\\":0},{\\\"op\\\":\\\"readFirst\\\",\\\"index\\\":0},{\\\"op\\\":\\\"readSecond\\\",\\\"index\\\":0},{\\\"op\\\":\\\"admit\\\",\\\"index\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":0,\\\"incoming\\\":60000,\\\"used\\\":60000,\\\"lock\\\":null,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"onItsWay\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"idle\\\"}]}},{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"enter\\\",\\\"index\\\":1},{\\\"op\\\":\\\"readFirst\\\",\\\"index\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":0,\\\"incoming\\\":60000,\\\"used\\\":60000,\\\"lock\\\":1,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"onItsWay\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"gotFirst:60000\\\"}]}},{\\\"actor\\\":\\\"completion\\\",\\\"steps\\\":[{\\\"op\\\":\\\"land\\\",\\\"index\\\":0}],\\\"point\\\":\\\"reservation.gate\\\",\\\"state\\\":{\\\"posted\\\":60000,\\\"incoming\\\":0,\\\"used\\\":60000,\\\"lock\\\":1,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"done\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"gotFirst:60000\\\"}]}},{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"readSecond\\\",\\\"index\\\":1},{\\\"op\\\":\\\"admit\\\",\\\"index\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":60000,\\\"incoming\\\":0,\\\"used\\\":60000,\\\"lock\\\":null,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"done\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"done\\\"}]}}]},{\\\"name\\\":\\\"synthetic-reservation-b\\\",\\\"model\\\":\\\"synthetic\\\",\\\"events\\\":[{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"enter\\\",\\\"index\\\":0},{\\\"op\\\":\\\"readFirst\\\",\\\"index\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":0,\\\"incoming\\\":0,\\\"used\\\":0,\\\"lock\\\":0,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"gotFirst:0\\\"}]}},{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"readSecond\\\",\\\"index\\\":0},{\\\"op\\\":\\\"admit\\\",\\\"index\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":0,\\\"incoming\\\":60000,\\\"used\\\":60000,\\\"lock\\\":null,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"onItsWay\\\"}]}},{\\\"actor\\\":\\\"completion\\\",\\\"steps\\\":[{\\\"op\\\":\\\"land\\\",\\\"index\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":60000,\\\"incoming\\\":0,\\\"used\\\":60000,\\\"lock\\\":null,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"done\\\"}]}}]}]}\"\ndef allBadText : String := \"{\\\"schedules\\\":[{\\\"name\\\":\\\"synthetic-settlement\\\",\\\"model\\\":\\\"synthetic\\\",\\\"events\\\":[{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"earn\\\",\\\"amount\\\":1},{\\\"op\\\":\\\"readNet\\\"},{\\\"op\\\":\\\"settle\\\",\\\"day\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":0,\\\"inFlight\\\":1,\\\"posted\\\":1,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"inFlight\\\"}],\\\"closed\\\":[0],\\\"seen\\\":null}},{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"readNet\\\"}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":0,\\\"inFlight\\\":1,\\\"posted\\\":1,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"inFlight\\\"}],\\\"closed\\\":[0],\\\"seen\\\":1}},{\\\"actor\\\":\\\"rail\\\",\\\"steps\\\":[{\\\"op\\\":\\\"complete\\\",\\\"index\\\":0}],\\\"point\\\":\\\"cycle.on-its-way-read\\\",\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":1,\\\"inFlight\\\":0,\\\"posted\\\":0,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"done\\\"}],\\\"closed\\\":[0],\\\"seen\\\":1}},{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"settle\\\",\\\"day\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":1,\\\"inFlight\\\":0,\\\"posted\\\":0,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"done\\\"}],\\\"closed\\\":[0,1],\\\"seen\\\":null}}]}],\\\"holdingCap\\\":[{\\\"name\\\":\\\"synthetic-reservation\\\",\\\"model\\\":\\\"synthetic\\\",\\\"events\\\":[{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"enter\\\",\\\"index\\\":0},{\\\"op\\\":\\\"readFirst\\\",\\\"index\\\":0},{\\\"op\\\":\\\"readSecond\\\",\\\"index\\\":0},{\\\"op\\\":\\\"admit\\\",\\\"index\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":0,\\\"incoming\\\":60000,\\\"used\\\":60000,\\\"lock\\\":null,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"onItsWay\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"idle\\\"}]}},{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"enter\\\",\\\"index\\\":1},{\\\"op\\\":\\\"readFirst\\\",\\\"index\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":0,\\\"incoming\\\":60000,\\\"used\\\":60000,\\\"lock\\\":1,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"onItsWay\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"gotFirst:60000\\\"}]}},{\\\"actor\\\":\\\"completion\\\",\\\"steps\\\":[{\\\"op\\\":\\\"land\\\",\\\"index\\\":0}],\\\"point\\\":\\\"reservation.gate\\\",\\\"state\\\":{\\\"posted\\\":60000,\\\"incoming\\\":0,\\\"used\\\":60000,\\\"lock\\\":1,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"done\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"gotFirst:60000\\\"}]}},{\\\"actor\\\":\\\"authorize\\\",\\\"steps\\\":[{\\\"op\\\":\\\"readSecond\\\",\\\"index\\\":1},{\\\"op\\\":\\\"admit\\\",\\\"index\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"posted\\\":60000,\\\"incoming\\\":0,\\\"used\\\":60000,\\\"lock\\\":null,\\\"phases\\\":[{\\\"index\\\":0,\\\"phase\\\":\\\"done\\\"},{\\\"index\\\":1,\\\"phase\\\":\\\"done\\\"}]}}]}]}\"\ndef negText : String := \"{\\\"name\\\":\\\"synthetic-settlement\\\",\\\"model\\\":\\\"synthetic\\\",\\\"events\\\":[{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"earn\\\",\\\"amount\\\":1},{\\\"op\\\":\\\"readNet\\\"},{\\\"op\\\":\\\"settle\\\",\\\"day\\\":0}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":2,\\\"paid\\\":0,\\\"inFlight\\\":1,\\\"posted\\\":1,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"inFlight\\\"}],\\\"closed\\\":[0],\\\"seen\\\":null}},{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"readNet\\\"}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":0,\\\"inFlight\\\":1,\\\"posted\\\":1,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"inFlight\\\"}],\\\"closed\\\":[0],\\\"seen\\\":1}},{\\\"actor\\\":\\\"rail\\\",\\\"steps\\\":[{\\\"op\\\":\\\"complete\\\",\\\"index\\\":0}],\\\"point\\\":\\\"cycle.on-its-way-read\\\",\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":1,\\\"inFlight\\\":0,\\\"posted\\\":0,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"done\\\"}],\\\"closed\\\":[0],\\\"seen\\\":1}},{\\\"actor\\\":\\\"cycle\\\",\\\"steps\\\":[{\\\"op\\\":\\\"settle\\\",\\\"day\\\":1}],\\\"point\\\":null,\\\"state\\\":{\\\"earned\\\":1,\\\"paid\\\":1,\\\"inFlight\\\":0,\\\"posted\\\":0,\\\"payments\\\":[{\\\"amount\\\":1,\\\"status\\\":\\\"done\\\"}],\\\"closed\\\":[0,1],\\\"seen\\\":null}}]}\"\ndef cases := Scry.CxCorrectness.cxIngestCases suiteText\ndef nCases : Nat := match cases with | .some cs => List.length cs | .none => 0\ndef caseNames : String := match cases with | .some cs => Text.String.intercalate \",\" (Text.List.map Scry.CxCorrectness.cxCaseName cs) | .none => \"\"\ndef namesOk : Bool := Text.String.eq caseNames \"synthetic-settlement,synthetic-settlement-b,synthetic-reservation,synthetic-reservation-b\"\ndef transOk : Bool := match cases with | .some cs => Text.List.all (fun (c : Scry.CxCorrectness.CxCase) => match Scry.CxCorrectness.cxCaseTranscription c with | .none => .true | .some _ => .false) cs | .none => .false\ndef divCount : Nat := match cases with | .some cs => List.length (Text.List.filter (fun (c : Scry.CxCorrectness.CxCase) => (Scry.CxCorrectness.cxCaseReport c .true).diverges) cs) | .none => 0\ndef batchStatus : Nat := match cases with | .some cs => Scry.CxCorrectness.cxBatchStatus (Scry.CxCorrectness.cxBatchOf (Text.List.map (fun (c : Scry.CxCorrectness.CxCase) => Scry.CxCorrectness.cxCaseReport c .true) cs)) | .none => 9\ndef jsonAll : Bool := match cases with | .some cs => Text.List.all (fun (c : Scry.CxCorrectness.CxCase) => Text.String.contains (Scry.CxCorrectness.cxCaseReport c .true).text \"scry-correctness/1\") cs | .none => .false\ndef allBad := Scry.CxCorrectness.cxIngestCases allBadText\ndef allBadStatus : Nat := match allBad with | .some cs => Scry.CxCorrectness.cxBatchStatus (Scry.CxCorrectness.cxBatchOf (Text.List.map (fun (c : Scry.CxCorrectness.CxCase) => Scry.CxCorrectness.cxCaseReport c .true) cs)) | .none => 9\ndef negSchedule := Scry.CxCorrectness.cxIngestSettlement negText\ndef negMsg : String := match negSchedule with | .some s => (match Scry.CxCorrectness.cxCheckSchedule (Scry.CxMachine.cxStep .true) s with | .some m => m | .none => \"\") | .none => \"\"\ndef negOk : Bool := Text.String.contains negMsg \"cycle\"\n#eval Nat.beq nCases 4\n#eval namesOk\n#eval transOk\n#eval Nat.beq divCount 2\n#eval Nat.beq batchStatus 1\n#eval jsonAll\n#eval Nat.beq allBadStatus 0\n#eval negOk\n")
          [".true", ".true", ".true", ".true", ".true", ".true", ".true", ".true"] }
  ]

builtin_initialize registerGroup distProofsGroup

end Tests.Elab
