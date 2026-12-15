import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-! ## Quantity-polymorphic results (`ResultQ`, `ResultH`)

`ResultQ q A` (lib/Data/Result.wiz) is `Result` with the success value at `%q`: `q = ω` is
`Result` definitionally, `q = 1` has a linear success value, `q = 0` an erased one.
`ResultH q B H` (lib/Region.wiz) is `Result1` with the handle on both branches at `%q`;
`q = 1` is `Result1` definitionally. They are library API added next to `Result` and
`Result1`, which are kept unchanged (no constructor or pattern changes). -/

def rqPrelude : String := "import Data.Result\nimport Region\n"

/-- The aliases: `ResultQ ω`/`Result` and `ResultH 1`/`Result1` are convertible both
ways (`refl`), and the conversion functions round-trip and compute. -/
def rqAliases : String := rqPrelude ++
  "def toR (x : Data.Result.ResultQ ω Nat) : Result Nat := x\n" ++
  "def fromR (x : Result Nat) : Data.Result.ResultQ ω Nat := x\n" ++
  "def eqR (A : Type) : Data.Result.ResultQ ω A = Result A := refl (Result A)\n" ++
  "def eqRb (A : Type) : Result A = Data.Result.ResultQ ω A := refl (Data.Result.ResultQ ω A)\n" ++
  "def eqH (B H : Type) : Region.ResultH 1 B H = Region.Result1 B H := refl (Region.Result1 B H)\n" ++
  "def eqHb (B H : Type) : Region.Result1 B H = Region.ResultH 1 B H := refl (Region.ResultH 1 B H)\n" ++
  "def throughR (x : Result Nat) : Result Nat := Data.Result.ResultQ.toResult (Data.Result.toResultQ x)\n" ++
  "def throughMap (x : Result Nat) : Result Nat := Data.Result.ResultQ.toResult (Data.Result.ResultQ.map (fun (ω n : Nat) => n) (Data.Result.toResultQ x))\n" ++
  "def throughBind (x : Result Nat) : Result Nat := Data.Result.ResultQ.toResult (Data.Result.ResultQ.bind (Data.Result.toResultQ x) (fun (ω n : Nat) => .ok n))\n" ++
  "#reduce throughR (.ok 5)\n" ++
  "#reduce throughMap (.ok 5)\n" ++
  "#reduce throughBind (.ok 5)\n" ++
  "#reduce throughR (.err .overflow)\n"

/-- Construction and elimination at `q = ω`, `q = 1` and `q = 0`. -/
def rqInstances : String := rqPrelude ++
  "def w : Data.Result.ResultQ ω Nat := Data.Result.ResultQ.map Nat.succ (.ok 20)\n" ++
  "def wElim : Nat := Data.Result.ResultQ.elim (fun n => n) (fun _ => 0) w\n" ++
  "def z : Data.Result.ResultQ 0 Nat := .ok 99\n" ++
  "def zElim : Nat := match z with | .ok _ => 7 | .err _ => 0\n" ++
  "def o : Data.Result.ResultQ 1 Nat := Data.Result.ResultQ.bind (.ok 40) (fun (1 n : Nat) => .ok n)\n" ++
  "def oMap : Data.Result.ResultQ 1 Nat := Data.Result.ResultQ.map (fun (1 n : Nat) => n) o\n" ++
  "def oElim : Nat := Data.Result.ResultQ.elim (fun (1 n : Nat) => n) (fun _ => 0) oMap\n" ++
  "#reduce wElim\n#reduce zElim\n#reduce oElim\n"

/-- `ResultH` at `q = ω` (a droppable handle) and `q = 1` (linear). -/
def rqHandle : String := rqPrelude ++
  "def hW : Region.ResultH ω Nat Nat := Region.ResultH.map Nat.succ (.ok 1 2)\n" ++
  "#reduce match hW with | .ok n h => Nat.add n h | .err _ h => h\n" ++
  "inductive Tok where | mk\n" ++
  "def endTok (1 t : Tok) : Nat := match t with | .mk => 0\n" ++
  "def linOk (1 t : Tok) : Region.ResultH 1 Nat Tok := .ok 42 t\n" ++
  "def linBind (1 t : Tok) : Region.ResultH 1 Nat Tok :=\n" ++
  "  Region.ResultH.bind (linOk t) (fun n (1 u : Tok) => .ok (Nat.add n 1) u)\n" ++
  "def asR1 (1 t : Tok) : Region.Result1 Nat Tok := linBind t\n" ++
  "def rt1 (1 x : Region.Result1 Nat Tok) : Region.Result1 Nat Tok := Region.ResultH.toResult1 (Region.Result1.toResultH x)\n" ++
  "def linElim (1 t : Tok) : Nat :=\n" ++
  "  Region.ResultH.elim (fun n (1 u : Tok) => endTok u) (fun _ (1 u : Tok) => endTok u) (linBind t)\n" ++
  "#reduce linElim (.mk)\n"

/-- `ResultH.mapHandle` transforms the handle on both branches and `ResultH.ofResult`
carries one through a plain `Result`; `Result` is the `q = ω` instance of `ResultQ`. -/
def rqHandlePlumbing : String := rqPrelude ++
  "inductive Tok where | mk (n : Nat)\n" ++
  "def Tok.use (1 t : Tok) : Nat := match t with | .mk n => n\n" ++
  "def bump (1 t : Tok) : Tok := match t with | .mk n => .mk (Nat.succ n)\n" ++
  -- q = ω: an ordinary (droppable) handle
  "def w : Region.ResultH ω Nat Nat := Region.ResultH.mapHandle (fun (ω n : Nat) => Nat.add n 1) (.ok 1 2)\n" ++
  "def wN : Nat := Region.ResultH.elim (fun n (ω h : Nat) => Nat.add n h) (fun _ h => h) w\n" ++
  -- q = 1: the handle transform is linear, the mapping function itself unrestricted
  "def l (1 t : Tok) : Region.ResultH 1 Nat Tok := Region.ResultH.mapHandle (fun (1 u : Tok) => bump u) (.ok 7 t)\n" ++
  "def lN (1 t : Tok) : Nat :=\n" ++
  "  Region.ResultH.elim (fun n (1 u : Tok) => Tok.use u) (fun _ (1 u : Tok) => Tok.use u) (l t)\n" ++
  -- a plain Result with a handle attached, on both branches
  "def s (1 t : Tok) : Region.ResultH 1 Nat Tok := Region.ResultH.ofResult t (.ok 3)\n" ++
  "def sN (1 t : Tok) : Nat :=\n" ++
  "  Region.ResultH.elim (fun n (1 u : Tok) => Tok.use u) (fun _ (1 u : Tok) => Tok.use u) (s t)\n" ++
  "def e (1 t : Tok) : Region.ResultH 1 Nat Tok := Region.ResultH.ofResult t (.err .overflow)\n" ++
  "def eN (1 t : Tok) : Nat :=\n" ++
  "  Region.ResultH.elim (fun n (1 u : Tok) => Tok.use u) (fun _ (1 u : Tok) => Tok.use u) (e t)\n" ++
  -- Result.bind/map/elim are the same functions at q = ω (definitionally)
  "def sameBind (x : Result Nat) (f : Nat → Result Nat) : Data.Result.bind x f = Data.Result.ResultQ.bind x f :=\n" ++
  "  refl (Data.Result.bind x f)\n" ++
  "def b (x : Result Nat) : Result Nat := Data.Result.bind x (fun n => .ok (Nat.succ n))\n" ++
  "def m (x : Result Nat) : Result Nat := Data.Result.map Nat.succ x\n" ++
  "def el (x : Result Nat) : Nat := Data.Result.elim (fun n => n) (fun _ => 0) x\n" ++
  "#reduce wN\n#reduce lN (.mk 5)\n#reduce sN (.mk 4)\n#reduce eN (.mk 6)\n" ++
  "#reduce b (.ok 4)\n#reduce b (.err .overflow)\n#reduce m (.ok 3)\n#reduce el (.ok 9)\n#reduce el (.err .divZero)\n"

/-- The compiled program: `q = ω`, `q = 1`, `q = 0` and a `ResultH 1`. -/
def rqRun : String := rqPrelude ++ "import IO\n" ++
  "inductive Tok where | mk\n" ++
  "def endTok (1 t : Tok) : Nat := match t with | .mk => 5\n" ++
  "def errNat (e : Data.Result.Error) : Nat := 0\n" ++
  "def w : Data.Result.ResultQ ω Nat := Data.Result.ResultQ.map (fun (ω n : Nat) => Nat.add n 1) (.ok 20)\n" ++
  "def W : Nat := Data.Result.ResultQ.elim (fun n => n) (fun e => errNat e) w\n" ++
  "def o : Data.Result.ResultQ 1 Tok := Data.Result.ResultQ.bind (.ok (Tok.mk)) (fun (1 t : Tok) => .ok t)\n" ++
  "def O : Nat := match o with | .ok t => endTok t | .err e => errNat e\n" ++
  "def z : Data.Result.ResultQ 0 Nat := .ok 99\n" ++
  "def Z : Nat := match z with | .ok _ => 7 | .err _ => 0\n" ++
  "def h1 : Region.ResultH 1 Nat Tok := Region.ResultH.bind (.ok 1 (Tok.mk)) (fun n (1 t : Tok) => .ok (Nat.add n 40) t)\n" ++
  "def H : Nat := match h1 with | .ok n t => (match t with | .mk => n) | .err e t => (match t with | .mk => errNat e)\n" ++
  "def main : IO Unit := IO.println (IO.Nat.toString (Nat.add W (Nat.add O (Nat.add Z H))))\n"

def rqGroup : Group where
  name := "result-q"
  exercise := "lib/Data/Result.wiz, lib/Region.wiz (quantity-polymorphic results)"
  parallel := true
  cases := [
    { name := "Data.Result.ResultQ ω is Result and Region.ResultH 1 is Region.Result1, definitionally both ways", run := fun _ =>
        okLibs rqAliases [".ok 5", ".ok 5", ".ok 5", ".err .overflow"] },
    { name := "construction and elimination at q = ω, 1, 0", run := fun _ =>
        okLibs rqInstances ["21", "7", "40"] },
    { name := "Region.ResultH: q = ω and a linear q = 1 threaded and converted to Region.Result1", run := fun _ =>
        okLibs rqHandle ["4", "0"] },
    { name := "a q = 0 success value cannot be used at quantity 1", run := fun _ =>
        failsLibs (rqPrelude ++
          "def bad0 (x : Data.Result.ResultQ 0 Nat) : Nat := match x with | .ok a => a | .err _ => 0\n")
          "quantity" },
    { name := "a q = 1 success value cannot be duplicated", run := fun _ =>
        failsLibs (rqPrelude ++
          "def bad1 (x : Data.Result.ResultQ 1 Nat) : Nat × Nat :=\n  match x with | .ok a => (a, a) | .err _ => (0, 0)\n")
          "quantity" },
    { name := "a Region.ResultH 1 handle cannot be duplicated", run := fun _ =>
        failsLibs (rqPrelude ++
          "inductive Tok where | mk\n" ++
          "def endTok (1 t : Tok) : Nat := match t with | .mk => 0\n" ++
          "def bad (1 t : Tok) : Nat × Nat :=\n  match (.ok 1 t : Region.ResultH 1 Nat Tok) with\n  | .ok _ u => (endTok u, endTok u)\n  | .err _ u => (endTok u, endTok u)\n")
          "quantity" },
    { name := "Region.ResultH.mapHandle/ofResult transform a handle on both branches; Result is the ω instance of Data.Result.ResultQ", run := fun _ =>
        okLibs rqHandlePlumbing ["4", "6", "4", "6", ".ok 5", ".err .overflow", ".ok 4", "9", "0"] },
    { name := "a linear handle cannot be duplicated through Region.ResultH.ofResult", run := fun _ =>
        failsLibs (rqPrelude ++
          "inductive Tok where | mk\n" ++
          "def bad (1 t : Tok) : Region.ResultH 1 Nat Tok × Region.ResultH 1 Nat Tok :=\n  (Region.ResultH.ofResult t (.ok 1), Region.ResultH.ofResult t (.ok 2))\n")
          "quantity" },
    { name := "a mapHandle function cannot return a linear handle twice", run := fun _ =>
        failsLibs (rqPrelude ++
          "inductive Tok where | mk\n" ++
          "def bad (1 t : Tok) : Region.ResultH 1 Nat (Tok × Tok) :=\n  Region.ResultH.mapHandle (fun (1 u : Tok) => (u, u)) (.ok 1 t)\n")
          "quantity" },
    { name := "compiled run: Data.Result.ResultQ at ω, 1, 0 and Region.ResultH 1", run := fun _ =>
        cRunLibs rqRun "74\n" }
  ]

builtin_initialize registerGroup rqGroup

end Tests.Elab
