import Wiz
import Tests.Harness
import Tests.Elab

/-!
# S5: the abstract-interpretation core (`scry/src/Scry/Ai*.wiz`)

The hand-built CFGs in `scry/src/Scry/AiExamples.wiz` exercise the parts of stage S5 that do
not need Wil:

* a loop that needs widening, and one narrowing pass that makes its post-fixpoint
  precise enough for the checker to accept;
* a constant/interval proof (`z = x * y`, so `z = 6`);
* a nullness alarm and an out-of-bounds alarm;
* an overflow alarm;
* a post-fixpoint the checker must reject (an unsound edge);
* the domain operations (join, widen, narrow, width wrap-around).

Every case elaborates a small Wiz program with `lib/` importable and compares the
`#eval` texts, so the values are computed by the Wiz evaluator (the model), not by Lean.
-/

set_option compiler.extract_closed false

open Wiz

namespace Tests.ScryAi

open Tests
open Tests.Elab (okLibs)

/-- The widening case: the widened post-fixpoint is `Top` at the loop head and is
rejected; after `narrowOnce` the body is `[0, 999]` and the checker accepts. -/
def wideningSrc : String := "import Deriving\nimport Scry.AiExamples

#eval Scry.AiDomain.Interval.isTop (Scry.AiExamples.AiEx.valueAt Scry.AiExamples.AiEx.loopCfg Scry.AiExamples.AiEx.loopInv 1 0).itv
#eval Scry.AiFixpoint.accepts Scry.AiExamples.AiEx.m16 Scry.AiExamples.AiEx.loopCfg Scry.AiExamples.AiEx.loopInv
#eval Scry.AiDomain.Interval.hiOpt (Scry.AiExamples.AiEx.valueAt Scry.AiExamples.AiEx.loopCfg Scry.AiExamples.AiEx.loopInvNarrow 2 0).itv
#eval Scry.AiFixpoint.accepts Scry.AiExamples.AiEx.m16 Scry.AiExamples.AiEx.loopCfg Scry.AiExamples.AiEx.loopInvNarrow
"

/-- The constant proof: `x := 2; y := 3; z := x * y`. -/
def constSrc : String := "import Deriving\nimport Scry.AiExamples

#eval Scry.AiFixpoint.accepts Scry.AiExamples.AiEx.m8 Scry.AiExamples.AiEx.constCfg Scry.AiExamples.AiEx.constInv
#eval Scry.AiDomain.Interval.hiOpt (Scry.AiExamples.AiEx.valueAt Scry.AiExamples.AiEx.constCfg Scry.AiExamples.AiEx.constInv 3 2).itv
"

/-- Nullness: the null dereference alarms, a safe array load does not. -/
def nullSrc : String := "import Deriving\nimport Scry.AiExamples

#eval Scry.AiFixpoint.Alarm.has (Scry.AiFixpoint.Alarm.nullDeref 1) (Scry.AiFixpoint.checkCert Scry.AiExamples.AiEx.m8 Scry.AiExamples.AiEx.nullCfg Scry.AiExamples.AiEx.nullInv)
#eval Scry.AiFixpoint.alarmCount (Scry.AiFixpoint.checkCert Scry.AiExamples.AiEx.m8 Scry.AiExamples.AiEx.nullCfg Scry.AiExamples.AiEx.nullInv)
#eval Scry.AiFixpoint.accepts Scry.AiExamples.AiEx.m8 Scry.AiExamples.AiEx.safeArrayCfg Scry.AiExamples.AiEx.safeArrayInv
"

/-- Out of bounds: `p[8]` on an array of length 4. -/
def oobSrc : String := "import Deriving\nimport Scry.AiExamples

#eval Scry.AiFixpoint.Alarm.has (Scry.AiFixpoint.Alarm.outOfBounds 1 8 4) (Scry.AiFixpoint.checkCert Scry.AiExamples.AiEx.m8 Scry.AiExamples.AiEx.oobCfg Scry.AiExamples.AiEx.oobInv)
"

/-- Overflow: `x + 1` with `x` unknown at 8 bits. -/
def ovfSrc : String := "import Deriving\nimport Scry.AiExamples

#eval Scry.AiFixpoint.Alarm.has (Scry.AiFixpoint.Alarm.overflow 0 \"add\") (Scry.AiFixpoint.checkCert Scry.AiExamples.AiEx.m8 Scry.AiExamples.AiEx.ovfCfg Scry.AiExamples.AiEx.ovfInv)
"

/-- An unsound post-fixpoint: `z = 5` where the transfer gives `z = 6`; the checker
reports `unsoundEdge 2 3` and does not accept. -/
def unsoundSrc : String := "import Deriving\nimport Scry.AiExamples

#eval Scry.AiFixpoint.accepts Scry.AiExamples.AiEx.m8 Scry.AiExamples.AiEx.constCfg Scry.AiExamples.AiEx.constBadInv
#eval Scry.AiFixpoint.Alarm.has (Scry.AiFixpoint.Alarm.unsoundEdge 2 3) (Scry.AiFixpoint.checkCert Scry.AiExamples.AiEx.m8 Scry.AiExamples.AiEx.constCfg Scry.AiExamples.AiEx.constBadInv)
"

/-- The domain operations, independent of the CFG. -/
def latticeSrc : String := "import Deriving\nimport Scry.AiExamples

#eval Scry.AiDomain.Interval.le (Scry.AiDomain.Interval.join (Scry.AiDomain.Interval.range 0 2) (Scry.AiDomain.Interval.range 5 7)) (Scry.AiDomain.Interval.range 0 7)
#eval Scry.AiDomain.Interval.contains (Scry.AiDomain.Interval.join (Scry.AiDomain.Interval.range 0 2) (Scry.AiDomain.Interval.range 5 7)) 6
#eval Scry.AiDomain.Interval.isTop (Scry.AiDomain.Interval.widen (Scry.AiDomain.Interval.range 0 2) (Scry.AiDomain.Interval.range 0 3))
#eval Scry.AiDomain.Interval.hiOpt (Scry.AiDomain.Interval.narrow (Scry.AiDomain.Interval.range 0 9) (Scry.AiDomain.Interval.range 0 7))
"

/-- Machine widths: a sum that wraps becomes `Top`, a safe one stays a point, and
unsigned subtraction that would underflow is `Top`. -/
def widthSrc : String := "import Deriving\nimport Scry.AiExamples

#eval Scry.AiDomain.Interval.isTop (Scry.AiCfg.AExpr.eval Scry.AiExamples.AiEx.m8 [] (Scry.AiCfg.AExpr.add (Scry.AiCfg.AExpr.lit 250) (Scry.AiCfg.AExpr.lit 10))).itv
#eval Scry.AiDomain.Interval.hiOpt (Scry.AiCfg.AExpr.eval Scry.AiExamples.AiEx.m8 [] (Scry.AiCfg.AExpr.add (Scry.AiCfg.AExpr.lit 2) (Scry.AiCfg.AExpr.lit 3))).itv
#eval Scry.AiDomain.Interval.isTop (Scry.AiCfg.AExpr.eval Scry.AiExamples.AiEx.m8 [] (Scry.AiCfg.AExpr.sub (Scry.AiCfg.AExpr.lit 5) (Scry.AiCfg.AExpr.lit 9))).itv
"

def scryGroup : Group where
  name := "scry-ai"
  exercise := "S5 (code-analysis-design §4.6, §5.3)"
  parallel := true
  cases := [
    { name := "widening: the loop reaches a post-fixpoint; one narrowing pass lets the checker accept",
      run := fun _ => okLibs wideningSrc [".true", ".false", "Option.some 999", ".true"] },
    { name := "constant/interval proof: z := x * y with x = 2, y = 3 gives z = 6 and no alarm",
      run := fun _ => okLibs constSrc [".true", "Option.some 6"] },
    { name := "nullness: a null dereference alarms, a safe array load does not",
      run := fun _ => okLibs nullSrc [".true", "1", ".true"] },
    { name := "out of bounds: p[8] on a fresh array of length 4 alarms",
      run := fun _ => okLibs oobSrc [".true"] },
    { name := "overflow: x + 1 with x unknown at 8 bits alarms",
      run := fun _ => okLibs ovfSrc [".true"] },
    { name := "an unsound post-fixpoint is rejected (unsoundEdge 2 3)",
      run := fun _ => okLibs unsoundSrc [".false", ".true"] },
    { name := "lattice: join, contains, widen and narrow",
      run := fun _ => okLibs latticeSrc [".true", ".true", ".true", "Option.some 7"] },
    { name := "widths: wrap-around and underflow become Top, a safe sum stays exact",
      run := fun _ => okLibs widthSrc [".true", "Option.some 5", ".true"] }
  ]

builtin_initialize registerGroup scryGroup

end Tests.ScryAi
