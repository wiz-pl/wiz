import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-! ## Stage 24: separation logic (lib/Logic.wiz, lib/HProp.wiz, lib/Hoare.wiz) -/

def seplogicGroup : Group where
  name := "seplogic"
  exercise := "Stage 24"
  parallel := true
  cases := [
    { name := "13o: the libraries' helper notation stays in them (∷, ▸, +++, ⊕); Hdl's <+> is public", run := fun _ =>
        okLibs ("import HoareTactics\nimport Feral\nimport Hdl.Core\n" ++
          "def l : List Nat := List.cons 1 List.nil\ninfixr:65 \" ⊕ \" => Nat.add\ninfixr:65 \" ▸ \" => Nat.mul\n" ++
          "#check fun (s : List Nat) => List.cons 1 s\n#check fun (s t : String) => String.append s t")
          ["fun s => 1 :: s : List Nat → List Nat", "fun s t => s <+> t : String → String → String"] },
    { name := "the connectives; propext and funext are definitional", run := fun _ => do
        okLibs ("import Logic\n" ++
          "def t1 (P Q : Prop) (h : P ∧ Q) : Q ∧ P := Logic.And.symm h\n" ++
          "def t2 (P Q : Prop) (h : P ∨ Q) : Q ∨ P := Logic.Or.symm h\n" ++
          "def t3 : Logic.Ex (fun (n : Nat) => n = 3) := Logic.Ex.intro (fun (n : Nat) => n = 3) 3 rfl\n" ++
          "def t4 (P Q : Prop) (h : P ↔ Q) : P = Q := Logic.propext h\n" ++
          "def t5 (f : Nat → Nat) : (fun x => f x) = f := Logic.funext (fun x => rfl)\n" ++
          "def t6 (P : Prop) (n : Logic.Not P) (h : P ∨ False) : False := n (Logic.Or.resolveRight h (fun f => f))\n" ++
          "def t7 : Logic.Not (Nat.succ 0 = 0) := fun e => e")
        failsLibs "import Logic\ndef bad (P Q : Prop) (h : P ∨ Q) : P := h P (fun p => p) (fun q => q)" "mismatch" },
    { name := "heap predicates: ⋆ is commutative, associative, with unit emp (equations, no axioms)", run := fun _ =>
        okLibs ("import HProp\n" ++
          "def t1 (H₁ H₂ H₃ : HProp Nat) : (H₁ ⋆ H₂) ⋆ H₃ = H₁ ⋆ (H₂ ⋆ H₃) := HProp.star.assoc H₁ H₂ H₃\n" ++
          "def t2 (H₁ H₂ : HProp Nat) : H₁ ⋆ H₂ = H₂ ⋆ H₁ := HProp.star.comm H₁ H₂\n" ++
          "def t3 (H : HProp Nat) : HProp.emp ⋆ H = H := HProp.star.emp_l H\n" ++
          "def t4 (H₁ H₂ H₃ : HProp Nat) : (H₁ ⋆ H₂) ⋆ H₃ ⊢ H₃ ⋆ (H₂ ⋆ H₁) :=\n" ++
          "  HProp.Entails.trans (HProp.star.comm_entails (H₁ ⋆ H₂) H₃) (HProp.star.mono_r H₃ (HProp.star.comm_entails H₁ H₂))") },
    { name := "the frame property and the wand adjunction", run := fun _ =>
        okLibs ("import HProp\n" ++
          "def t1 (H₁ H₁' H₂ : HProp Nat) (m : H₁ ⊢ H₁') : H₁ ⋆ H₂ ⊢ H₁' ⋆ H₂ := HProp.star.mono_l H₂ m\n" ++
          "def t2 (H₁ H₂ H₃ : HProp Nat) : (H₁ ⋆ H₂ ⊢ H₃) ↔ (H₁ ⊢ H₂ −∗ H₃) := HProp.wand.adjoint H₁ H₂ H₃\n" ++
          "def t3 (H₁ H₂ : HProp Nat) : H₁ ⋆ (H₁ −∗ H₂) ⊢ H₂ := HProp.wand.cancel H₁ H₂\n" ++
          "def t4 : (1 ↦ 5) ⋆ (1 ↦ 6) ⊢ @HProp.hpure Nat False := HProp.pts.same_loc 1 5 6") },
    { name := "a law that doesn't hold has no proof", run := fun _ => do
        failsLibs "import HProp\ndef bad : (1 ↦ 5) ⊢ (1 ↦ 6) := HProp.Entails.refl (1 ↦ 5)" "mismatch"
        failsLibs "import HProp\ndef bad : @HProp.emp Nat ⊢ HProp.hpure False := HProp.Entails.refl HProp.emp" "mismatch"
        -- a wrong rearrangement of a `⋆` chain, the mismatch at the far end (each `⋆` is
        -- four definitions deep: this used to unfold for minutes before failing)
        failsLibsWithin 60 ("import Hoare\n" ++
          "def bad (p a b : Nat) (H K J : HProp Nat) : H ⋆ (K ⋆ (J ⋆ (p ↦ a))) ⊢ K ⋆ (H ⋆ (J ⋆ (p ↦ b))) :=\n" ++
          "  Hoare.HProp.star.swap H K (J ⋆ (p ↦ a))") "mismatch" },
    { name := "a wrong specification is rejected, quickly", run := fun _ => do
        -- swap's specification with the postcondition of the identity
        failsLibsWithin 60 ("import HoareExamples\n" ++
          "def bad (p q a b : Nat) : Hoare.Triple ((p ↦ a) ⋆ (q ↦ b)) (HoareExamples.Prog.swap p q) (fun _ => (p ↦ a) ⋆ (q ↦ b)) :=\n" ++
          "  HoareExamples.Prog.swap_spec p q a b") "mismatch"
        -- a wrong value read back
        failsLibsWithin 60 ("import Hoare\n" ++
          "def bad (l : Nat) : Hoare.Triple (l ↦ 1) (Hoare.Prog.read l) (fun r => HProp.hpure (r = 2) ⋆ (l ↦ 1)) :=\n" ++
          "  Hoare.Triple.read l 1") "mismatch" },
    { name := "wp is a monotone, frame-preserving monad morphism; the triple rules", run := fun _ =>
        okLibs ("import Hoare\n" ++
          "def t1 (c : Hoare.Prog Nat Nat) (f : Nat → Hoare.Prog Nat Nat) : Hoare.wp (Hoare.Prog.bind c f) = Hoare.W.bind (Hoare.wp c) (fun a => Hoare.wp (f a)) := Hoare.wp.bind c f\n" ++
          "def t2 (c : Hoare.Prog Nat Nat) : Hoare.W.Frame (Hoare.wp c) := Hoare.wp.frame c\n" ++
          "def t3 (P H : HProp Nat) (c : Hoare.Prog Nat Nat) (Q : Nat → HProp Nat) (t : Hoare.Triple P c Q) :\n" ++
          "  Hoare.Triple (P ⋆ H) c (fun a => Q a ⋆ H) := Hoare.Triple.frame H t\n" ++
          "def t4 (l : Nat) : Hoare.Triple (l ↦ 1) (Hoare.Prog.bind (Hoare.Prog.read l) (fun v => Hoare.Prog.write l (Nat.succ v))) (fun _ => l ↦ 2) :=\n" ++
          "  Hoare.Triple.bind (Hoare.Triple.read l 1) (fun r => Hoare.Triple.pure (fun e =>\n" ++
          "    @Logic.Eq.substProp Nat (fun (x : Nat) => Hoare.Triple (l ↦ 1) (Hoare.Prog.write l (Nat.succ x)) (fun _ => l ↦ 2)) 1 r (Logic.Eq.symm e) (Hoare.Triple.write l 2 1)))") },
    { name := "13o: separation-logic notation ⌜P⌝, ∃ʰ x, H and ⦃P⦄ c ⦃r, Q⦄, printed back (goals too)", run := fun _ =>
        okLibs ("import HoareTactics\n" ++
          "def w (l : Nat) : ⦃l ↦ 1⦄ Hoare.Prog.write l 2 ⦃_, l ↦ 2⦄ := Hoare.Triple.write l 2 1\n#check w\n#check @Hoare.Triple.ref\n" ++
          "#check fun (l : Nat) => ∃ʰ (n : Nat), l ↦ n ⋆ ⌜n = 1⌝\n" ++
          "#check fun (l : Nat) (Q : Unit → HProp Nat) => ⦃l ↦ 1⦄ Hoare.Prog.write l 2 ⦃Q⦄\n" ++
          "def g (l v : Nat) : ⦃l ↦ v⦄ Hoare.Prog.read l ⦃r, l ↦ v ⋆ ⌜r = v⌝⦄ := by\n  trace_state\n  xgo")
          ["w : (l : Nat) → ⦃l ↦ 1⦄ Hoare.Prog.write Nat l 2 ⦃_, l ↦ 2⦄",
           "Hoare.Triple.ref : {V : Type} → (v : V) → ⦃HProp.emp V⦄ Hoare.Prog.ref V v ⦃l, l ↦ v⦄",
           "fun l => ∃ʰ n, l ↦ n ⋆ ⌜n = 1⌝ : Nat → HProp Nat",
           "fun l Q => ⦃l ↦ 1⦄ Hoare.Prog.write Nat l 2 ⦃Q⦄ : Nat → (Unit → HProp Nat) → Prop",
           "l : Nat\nv : Nat\n⊢ ⦃l ↦ v⦄ Hoare.Prog.read Nat l ⦃r, l ↦ v ⋆ ⌜r = v⌝ ⦄"] },
    { name := "... and in x-tactic failures", run := fun _ =>
        failsLibs "import HoareTactics\ndef h (l : Nat) : (l ↦ 1) ⋆ HProp.emp ⊢ (l ↦ 2) := by xsimpl" "⊢ (l ↦ 1 ⊢ l ↦ 2)" },
    { name := "swap and in-place list reversal are verified", run := fun _ =>
        okLibs ("import HoareExamples\n#check @HoareExamples.Prog.swap_spec\n#check @HoareExamples.Prog.reverse_spec")
          ["HoareExamples.Prog.swap_spec : (p : Nat) → (q : Nat) → (a : Nat) → (b : Nat) → ⦃p ↦ a ⋆ q ↦ b⦄ HoareExamples.Prog.swap p q ⦃_, p ↦ b ⋆ q ↦ a⦄",
           "HoareExamples.Prog.reverse_spec : (L : List Nat) → (fuel : Nat) → (p : Nat) → Nat.lt (List.length Nat L) fuel = .true → ⦃HoareExamples.MList L p⦄ HoareExamples.Prog.reverse fuel p ⦃r, HoareExamples.MList (Text.List.reverse Nat L) r⦄"] },
    { name := "a faulting program has no triple from a satisfiable precondition", run := fun _ =>
        failsLibs ("import Hoare\ndef bad : Hoare.Triple (@HProp.emp Nat) (@Hoare.Prog.fail Nat Unit) (fun (_ : Unit) => @HProp.emp Nat) :=\n" ++
          "  Hoare.Triple.ret () (fun (_ : Unit) => @HProp.emp Nat)") "mismatch" },
    { name := "the programs run on concrete heaps, as adequacy says", run := fun _ =>
        okLibs ("import Deriving\nimport HoareExamples\n" ++
          "#eval HoareExamples.Prog.show (HoareExamples.Prog.swap 1 2) (HoareExamples.Heap.ofList (.cons 10 (.cons 20 .nil)) 1) 3 3\n" ++
          -- the list 1, 2, 3 in cells at 1, 3, 5
          "#eval HoareExamples.Prog.show (HoareExamples.Prog.reverse 10 1) (HoareExamples.Heap.ofList (.cons 1 (.cons 3 (.cons 2 (.cons 5 (.cons 3 (.cons 0 .nil)))))) 1) 7 7\n" ++
          "#eval HoareExamples.Prog.show (HoareExamples.Prog.reverse 2 1) (HoareExamples.Heap.ofList (.cons 1 (.cons 3 (.cons 2 (.cons 5 (.cons 3 (.cons 0 .nil)))))) 1) 7 7\n" ++
          "#eval HoareExamples.Prog.show (Hoare.Prog.bind (Hoare.Prog.ref 7) (fun l => Hoare.Prog.read l)) HProp.Heap.empty 0 2")
          ["Option.some ((), [Option.none, Option.some 20, Option.some 10])",
           -- reversed: the cell at 5 (value 3) points to 3 (value 2), which points to 1 (value 1)
           "Option.some (5, [Option.none, Option.some 1, Option.some 0, Option.some 2, Option.some 1, Option.some 3, Option.some 3])",
           -- not enough fuel: a fault
           "Option.none", "Option.some (7, [Option.some 7, Option.none])"] },
    { name := "xsimpl: cancellation up to AC, ∃ on both sides, pure facts, emp, htop and wands", run := fun _ =>
        okLibs ("import HoareTactics\n" ++
          "def e1 (a b c : HProp Nat) : (a ⋆ b) ⋆ c ⊢ c ⋆ (b ⋆ a) := by xsimpl\n" ++
          "def e2 (p q : Nat) : (p ↦ 1) ⋆ (q ↦ 2) ⊢ HProp.hexists (fun (n : Nat) => (q ↦ n) ⋆ (p ↦ 1)) := by xsimpl\n" ++
          "def e3 (p : Nat) : HProp.hexists (fun (n : Nat) => HProp.hpure (n = 3) ⋆ (p ↦ n)) ⊢ HProp.hexists (fun (m : Nat) => p ↦ m) := by xsimpl\n" ++
          "def e4 (a b : HProp Nat) : HProp.emp ⋆ (a ⋆ HProp.emp) ⋆ b ⊢ b ⋆ a ⋆ HProp.htop ⋆ HProp.emp := by xsimpl\n" ++
          "def e5 (a b c : HProp Nat) : c ⋆ (a ⋆ (a −∗ b)) ⊢ b ⋆ c := by xsimpl\n" ++
          "def e6 (a b : HProp Nat) : a ⊢ b −∗ (a ⋆ b) := by xsimpl\n" ++
          "def e7 (P : Prop) (hP : P) (a : HProp Nat) : a ⊢ HProp.hpure P ⋆ a := by xsimpl\n" ++
          "def e8 (p : Nat) (a : HProp Nat) : HProp.hexists (fun (n : Nat) => HProp.hpure (n = p) ⋆ a) ⊢ a := by\n  xpull as n, h\n  xsimpl") },
    { name := "xsimpl leaves what it cannot prove", run := fun _ => do
        failsLibs "import HoareTactics\ndef bad (a b c : HProp Nat) : a ⋆ b ⊢ c ⋆ a := by xsimpl" "⊢ (b ⊢ c)"
        failsLibs "import HoareTactics\ndef bad (p : Nat) : (p ↦ 1) ⊢ (p ↦ 2) := by xsimpl" "unsolved goals"
        -- a tactic that fails says why, with the goal
        failsLibs "import HoareExamples\ndef bad (p q n : Nat) : Hoare.Triple (p ↦ n) (HoareExamples.Prog.incr q) (fun _ => p ↦ n) := by xstep" "xstep: the precondition has no cell at q"
        failsLibs "import HoareExamples\ndef bad (p q n : Nat) : Hoare.Triple (p ↦ n) (HoareExamples.Prog.incr3 p q) (fun _ => p ↦ n) := by xapp (HoareExamples.Prog.incr_spec q n)" "xapp: the specification is about HoareExamples.Prog.incr q, but the program is" },
    { name := "the x-tactics verify a counter, list length, map and free on mutable lists", run := fun _ =>
        okLibs ("import Deriving\nimport HoareExamples\n#check @HoareExamples.Prog.incr3_spec\n#check @HoareExamples.Prog.counter_spec\n#check @HoareExamples.Prog.length_spec\n" ++
          "#check @HoareExamples.Prog.incrAll.spec\n#check @HoareExamples.Prog.freeAll.spec\n" ++
          "#eval HoareExamples.Prog.show (HoareExamples.Prog.counter) HProp.Heap.empty 0 1\n" ++
          "#eval HoareExamples.Prog.show (HoareExamples.Prog.length 10 1) (HoareExamples.Heap.ofList (.cons 1 (.cons 3 (.cons 2 (.cons 5 (.cons 3 (.cons 0 .nil)))))) 1) 7 0")
          ["HoareExamples.Prog.incr3_spec : (p : Nat) → (q : Nat) → (m : Nat) → (n : Nat) → ⦃p ↦ m ⋆ q ↦ n⦄ HoareExamples.Prog.incr3 p q ⦃_, q ↦ .succ n ⋆ p ↦ .succ (.succ m) ⦄",
           "HoareExamples.Prog.counter_spec : ⦃HProp.emp Nat⦄ HoareExamples.Prog.counter ⦃r, ∃ʰ c, ⌜r = 1⌝ ⋆ c ↦ 1⦄",
           "HoareExamples.Prog.length_spec : (L : List Nat) → (fuel : Nat) → (p : Nat) → Nat.lt (List.length Nat L) fuel = .true → ⦃HoareExamples.MList L p⦄ HoareExamples.Prog.length fuel p ⦃r, ⌜r = List.length Nat L⌝ ⋆ HoareExamples.MList L p⦄",
           "HoareExamples.Prog.incrAll.spec : (L : List Nat) → (f : Nat) → Nat.lt (List.length Nat L) f = .true → (p : Nat) → ⦃HoareExamples.MList L p⦄ HoareExamples.Prog.incrAll f p ⦃_, HoareExamples.MList (HoareExamples.List.incr L) p⦄",
           "HoareExamples.Prog.freeAll.spec : (L : List Nat) → (f : Nat) → Nat.lt (List.length Nat L) f = .true → (p : Nat) → ⦃HoareExamples.MList L p⦄ HoareExamples.Prog.freeAll f p ⦃_, HProp.emp Nat⦄",
           "Option.some (1, [Option.some 1])", "Option.some (3, [])"] },
    { name := "xgo steps through values computed through private structures (Region's Uniq, as Feral lowers)", run := fun _ => do
        let src := "import HoareTactics\nimport Region\n" ++
          "def incrU {0 ρ : Region} (1 r : Region.Uniq ρ Nat) : Region.Result1 Unit (Region.Uniq ρ Nat) :=\n" ++
          "  let 1 (v, r) := Region.Uniq.peek r;\n  Region.Result1.ok () (Region.Uniq.write r (Nat.succ v))\n" ++
          "def back (p : Nat) : Result (Unit × Nat) → Hoare.Prog Nat Unit\n  | .ok x => .set p x.2 (.ret ())\n  | .err e => .fail\n" ++
          "def bumpCell (p : Nat) : Hoare.Prog Nat Unit :=\n  .get p (fun a => back p (Region.Uniq.borrow Region.static a (fun ρ h l r => incrU r)))\n"
        okLibs (src ++ "def bumpCell_spec (p a : Nat) : Hoare.Triple (p ↦ a) (bumpCell p) (fun _ => p ↦ Nat.succ a) := by xgo")
        failsLibs (src ++ "def bad (p a : Nat) : Hoare.Triple (p ↦ a) (bumpCell p) (fun _ => p ↦ a) := by xgo") "unsolved goals" },
    { name := "a wrong specification is not proved by the x-tactics", run := fun _ =>
        failsLibs "import HoareExamples\ndef bad (p n : Nat) : Hoare.Triple (p ↦ n) (HoareExamples.Prog.incr p) (fun _ => p ↦ n) := by xgo" "unsolved goals" },
    { name := "EffHeap: the interpretation respects bind; a verified Eff program is called by its specification", run := fun _ => do
        okLibs ("import Deriving\nimport EffHeap\n" ++
          "def incrBoth (p q : Nat) : Eff (Eff.Row.cons (EffHeap.Cell Nat p) (Eff.Row.cons (EffHeap.Cell Nat q) Eff.Row.nil)) Unit := do\n" ++
          "  a ← EffHeap.Cell.get p;\n" ++
          "  EffHeap.Cell.put p (Nat.succ a);\n" ++
          "  b ← EffHeap.Cell.get q;\n" ++
          "  EffHeap.Cell.put q (Nat.succ b)\n" ++
          "def incrBoth_spec (p q a b : Nat) :\n" ++
          "    Hoare.Triple ((p ↦ a) ⋆ (q ↦ b)) (EffHeap.Eff.toProg (incrBoth p q)) (fun _ => (p ↦ Nat.succ a) ⋆ (q ↦ Nat.succ b)) := by\n" ++
          "  xgo\n" ++
          "-- a verified Eff program called twice, by its specification (not stepped through again)\n" ++
          "def twice (p q : Nat) : Eff (Eff.Row.cons (EffHeap.Cell Nat p) (Eff.Row.cons (EffHeap.Cell Nat q) Eff.Row.nil)) Unit :=\n" ++
          "  Eff.bind (incrBoth p q) (fun _ => incrBoth p q)\n" ++
          "def twice_spec (p q a b : Nat) :\n" ++
          "    Hoare.Triple ((p ↦ a) ⋆ (q ↦ b)) (EffHeap.Eff.toProg (twice p q))\n" ++
          "      (fun _ => (p ↦ Nat.succ (Nat.succ a)) ⋆ (q ↦ Nat.succ (Nat.succ b))) :=\n" ++
          "  EffHeap.Triple.effBind (by\n" ++
          "    xapp (incrBoth_spec p q a b)\n" ++
          "    xapp (incrBoth_spec p q (Nat.succ a) (Nat.succ b)))\n")
        failsLibs ("import EffHeap\n" ++
          "def incrBoth (p q : Nat) : Eff (Eff.Row.cons (EffHeap.Cell Nat p) (Eff.Row.cons (EffHeap.Cell Nat q) Eff.Row.nil)) Unit := do\n" ++
          "  a ← EffHeap.Cell.get p;\n" ++
          "  EffHeap.Cell.put p (Nat.succ a);\n" ++
          "  b ← EffHeap.Cell.get q;\n" ++
          "  EffHeap.Cell.put q (Nat.succ b)\n" ++
          "def incrBoth_spec (p q a b : Nat) :\n" ++
          "    Hoare.Triple ((p ↦ a) ⋆ (q ↦ b)) (EffHeap.Eff.toProg (incrBoth p q)) (fun _ => (p ↦ Nat.succ a) ⋆ (q ↦ Nat.succ b)) := by\n" ++
          "  xgo\n" ++
          "-- a verified Eff program called twice, by its specification (not stepped through again)\n" ++
          "def twice (p q : Nat) : Eff (Eff.Row.cons (EffHeap.Cell Nat p) (Eff.Row.cons (EffHeap.Cell Nat q) Eff.Row.nil)) Unit :=\n" ++
          "  Eff.bind (incrBoth p q) (fun _ => incrBoth p q)\n" ++
          "def twice_spec (p q a b : Nat) :\n" ++
          "    Hoare.Triple ((p ↦ a) ⋆ (q ↦ b)) (EffHeap.Eff.toProg (twice p q))\n" ++
          "      (fun _ => (p ↦ Nat.succ a) ⋆ (q ↦ Nat.succ (Nat.succ b))) :=\n" ++
          "  EffHeap.Triple.effBind (by\n" ++
          "    xapp (incrBoth_spec p q a b)\n" ++
          "    xapp (incrBoth_spec p q (Nat.succ a) (Nat.succ b)))\n") "unsolved goals" },
    { name := "EffHeap: Eff programs over cells are heap programs; separate cells commute without Commute", run := fun _ => do
        okLibs ("import Deriving\nimport EffHeap\n" ++
          "def incrBoth (p q : Nat) : Eff (Eff.Row.cons (EffHeap.Cell Nat p) (Eff.Row.cons (EffHeap.Cell Nat q) Eff.Row.nil)) Unit := do\n" ++
          "  a ← EffHeap.Cell.get p;\n" ++
          "  EffHeap.Cell.put p (Nat.succ a);\n" ++
          "  b ← EffHeap.Cell.get q;\n" ++
          "  EffHeap.Cell.put q (Nat.succ b)\n" ++
          "def incrBoth_spec (p q a b : Nat) :\n" ++
          "    Hoare.Triple ((p ↦ a) ⋆ (q ↦ b)) (EffHeap.Eff.toProg (incrBoth p q)) (fun _ => (p ↦ Nat.succ a) ⋆ (q ↦ Nat.succ b)) := by\n" ++
          "  xgo\n" ++
          "-- the same program, run as a heap program\n" ++
          "def cells (o : Option (Unit × HProp.Heap Nat × Nat)) : Option (Option Nat × Option Nat) := match o with\n" ++
          "  | .some r => .some (r.2.1 1, r.2.1 2)\n" ++
          "  | .none => .none\n" ++
          "#eval cells (Hoare.Prog.run (EffHeap.Eff.toProg (incrBoth 1 2)) (HProp.Heap.union (HProp.Heap.single 1 10) (HProp.Heap.single 2 20)) 3)\n" ++
          "-- reordering two cell operations, as a triple: a proof for one order serves the other\n" ++
          "def swapOrder (p q x y : Nat) (H : HProp Nat) (Q : Nat × Unit → HProp Nat)\n" ++
          "    (k : (ab : Nat × Unit) → Hoare.Triple ((EffHeap.Cell.post p x (@EffHeap.CellOp.get Nat p) ab.1 ⋆ EffHeap.Cell.post q y (@EffHeap.CellOp.put Nat q 7) ab.2) ⋆ H) (Hoare.Prog.ret ab) Q) :\n" ++
          "    Hoare.Triple (((p ↦ x) ⋆ (q ↦ y)) ⋆ H) (Hoare.Prog.bind (EffHeap.Cell.both21 (@EffHeap.CellOp.get Nat p) (@EffHeap.CellOp.put Nat q 7)) (fun ab => Hoare.Prog.ret ab)) Q :=\n" ++
          "  (EffHeap.Cell.commute p q x y EffHeap.CellOp.get (EffHeap.CellOp.put 7) H (fun ab => Hoare.Prog.ret ab) Q k).2\n")
          ["Option.some (Option.some 11, Option.some 21)"]
        failsLibs ("import EffHeap\n" ++
          "def incrBoth (p q : Nat) : Eff (Eff.Row.cons (EffHeap.Cell Nat p) (Eff.Row.cons (EffHeap.Cell Nat q) Eff.Row.nil)) Unit := do\n" ++
          "  a ← EffHeap.Cell.get p;\n" ++
          "  EffHeap.Cell.put p (Nat.succ a);\n" ++
          "  b ← EffHeap.Cell.get q;\n" ++
          "  EffHeap.Cell.put q (Nat.succ b)\n" ++
          "def bad (p q a b : Nat) :\n" ++
          "    Hoare.Triple ((p ↦ a) ⋆ (q ↦ b)) (EffHeap.Eff.toProg (incrBoth p q)) (fun _ => (p ↦ Nat.succ a) ⋆ (q ↦ b)) := by\n" ++
          "  xgo\n") "unsolved goals" },
    { name := "HeapBorrow: a borrow of a heap cell, specified by its functional model", run := fun _ => do
        okLibs ("import HeapBorrow\n" ++
          "def incr (n : Nat) : Result (Unit × Nat) := Result.ok ((), Nat.succ n)\n" ++
          "def t1 (l n : Nat) : Hoare.Triple (l ↦ n) (HeapBorrow.Prog.borrowMut l incr) (fun _ => HProp.hexists (fun (v : Nat) => HProp.hpure (v = Nat.succ n) ⋆ (l ↦ v))) :=\n" ++
          "  HeapBorrow.Prog.borrowMut_spec l n incr (fun _ v => v = Nat.succ n) rfl\n" ++
          "def t2 (l r n m : Nat) : Hoare.Triple ((l ↦ n) ⋆ (r ↦ m)) (HeapBorrow.Prog.borrowMut l incr) (fun _ => (l ↦ Nat.succ n) ⋆ (r ↦ m)) := by\n" ++
          "  xstep\n" ++
          "  xapp (HeapBorrow.Prog.handBack_ok l n () (Nat.succ n))\n" ++
          "def len (n : Nat) : Result Nat := Result.ok (Nat.succ n)\n" ++
          "def t3 (l n : Nat) : Hoare.Triple (l ↦ n) (HeapBorrow.Prog.borrowShr l len) (fun k => HProp.hpure (k = Nat.succ n) ⋆ (l ↦ n)) :=\n" ++
          "  HeapBorrow.Prog.borrowShr_spec l n len (fun k => k = Nat.succ n) rfl\n")
        failsLibs ("import HeapBorrow\n" ++
          "def incr (n : Nat) : Result (Unit × Nat) := Result.ok ((), Nat.succ n)\n" ++
          "def bad (l n : Nat) : Hoare.Triple (l ↦ n) (HeapBorrow.Prog.borrowMut l incr) (fun _ => HProp.hexists (fun (v : Nat) => HProp.hpure (v = n) ⋆ (l ↦ v))) :=\n" ++
          "  HeapBorrow.Prog.borrowMut_spec l n incr (fun _ v => v = n) rfl") "not definitionally equal" }
  ]

builtin_initialize registerGroup seplogicGroup

end Tests.Elab
