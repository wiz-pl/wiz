import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- At least one error, and every error mentions `fragment`, with every library
importable (a sized copattern that fails reports its mismatch once per elaboration
attempt, so `failsLibs`'s exactly-one does not fit). -/
def failsLibsEvery (input : String) (fragment : String) : IO Unit := do
  let s := runFrontend (R := ZeroOneMany) input { trustedModule := Tests.libModule, loader := ← libLoader }
  let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render input
  if errs.isEmpty then throw (IO.userError "expected an error, got none")
  for e in errs do
    unless (e.splitOn fragment).length > 1 do
      throw (IO.userError s!"error does not mention '{fragment}':\n{e}")

/-- The P2.1 laws of `hdl/src/Hdl/Signal.wiz`, by name. The group `#check`s each, so the
rendered statement is the pinned text where the pretty-printer shows it (and a changed
statement always fails the build: the `rfl` proofs are not re-usable), and
`#print axioms`s the clean ones (an axiom or `sorry` fails the case). -/
def hdlSignalLaws : List String := [
  "Hdl.Signal.fix_unfold", "Hdl.Signal.register_fixed_unique", "Hdl.Signal.fix_pure",
  "Hdl.Signal.fix_delay_eq_circuit", "Hdl.Signal.registerS_head", "Hdl.Signal.registerS_eq_register",
  "Hdl.Signal.counter", "Hdl.Signal.counterLoop", "Hdl.Signal.counter_sample",
  "Hdl.Signal.counterLoop_sample", "Hdl.Signal.Eqv.map", "Hdl.Signal.Eqv.zipWith",
  "Hdl.Signal.Eqv.zipWith3", "Hdl.Signal.Eqv.register", "Hdl.Signal.Eqv.registerS",
  "Hdl.Signal.Eqv.mealy", "Hdl.Signal.Eqv.ofCircuit",
  "Hdl.Signal.mapS_head", "Hdl.Signal.mapS_tail", "Hdl.Signal.mapS_at", "Hdl.Signal.mapS_id",
  "Hdl.Signal.mapS_comp", "Hdl.Signal.zipWithS_head", "Hdl.Signal.zipWithS_at", "Hdl.Signal.zipWith3S_at",
  "Hdl.Signal.Eqv.mapS", "Hdl.Signal.Eqv.zipWithS", "Hdl.Signal.Eqv.zipWith3S"]

/-- The laws whose `#print axioms` is clean: the algebraic ones. The four that are only
`#check`ed mention a `Circuit` or compute `BitVec` literals, so they inherit the
library's trusted `Hw HwTy.El` instance and `UIntN` natives (the same trust as
`Hdl.Signal.ofCircuit_at`/`ofCircuit_delay`), not an axiom of the law. -/
def hdlSignalCleanLaws : List String := [
  "Hdl.Signal.fix_unfold", "Hdl.Signal.register_fixed_unique", "Hdl.Signal.fix_pure",
  "Hdl.Signal.registerS_head", "Hdl.Signal.registerS_eq_register", "Hdl.Signal.Eqv.map",
  "Hdl.Signal.Eqv.zipWith", "Hdl.Signal.Eqv.zipWith3", "Hdl.Signal.Eqv.register",
  "Hdl.Signal.Eqv.registerS", "Hdl.Signal.Eqv.mealy",
  "Hdl.Signal.mapS_head", "Hdl.Signal.mapS_tail", "Hdl.Signal.mapS_at", "Hdl.Signal.mapS_id",
  "Hdl.Signal.mapS_comp", "Hdl.Signal.zipWithS_head", "Hdl.Signal.zipWithS_at", "Hdl.Signal.zipWith3S_at",
  "Hdl.Signal.Eqv.mapS", "Hdl.Signal.Eqv.zipWithS", "Hdl.Signal.Eqv.zipWith3S"]

/-- `import Hdl.Signal`, the counter's value sample (the `0, 1, 2, …` datum through the
named `Hdl.Signal.counter`), then the laws. -/
def hdlSignalLawSource : String :=
  "import Hdl.Signal\n#eval Hdl.Signal.sample 10 (Hdl.Signal.map BitVec.toNat (Hdl.Signal.counter (d := Hdl.Core.ClockDomain.sys)))\n"
    ++ String.join (hdlSignalLaws.map (fun n => s!"#check {n}\n"))
    ++ String.join (hdlSignalCleanLaws.map (fun n => s!"#print axioms {n}\n"))

/-- The expected messages, in order: the counter sample, each law's `#check` text, then
the clean `#print axioms` lines. -/
def hdlSignalLawExpected : List String := [
  "[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]",
  "Hdl.Signal.fix_unfold : {d : Hdl.Core.ClockDomain} → {A : Type} → (g : (i : Size) → Signal^i d A → Signal^↑i d A) → Hdl.Signal.Eqv d A (Hdl.Signal.fix d A g) (g ∞ (Hdl.Signal.fix d A g))",
  "Hdl.Signal.register_fixed_unique : {d : Hdl.Core.ClockDomain} → {A : Type} → (init : A) → (h : Signal d A) → Hdl.Signal.Eqv d A h (Hdl.Signal.register d A init h) → Hdl.Signal.Eqv d A h (Hdl.Signal.pure d A init)",
  "Hdl.Signal.fix_pure : {d : Hdl.Core.ClockDomain} → {A : Type} → (init : A) → Hdl.Signal.Eqv d A (Hdl.Signal.fix d A (fun i c => Hdl.Signal.registerS (d.1, d.2.1, d.2.2) A i init (Hdl.Signal.pureS (d.1, d.2.1, d.2.2) A init i))) (Hdl.Signal.pure d A init)",
  "Hdl.Signal.fix_delay_eq_circuit : {d : Hdl.Core.ClockDomain} → (t : Hdl.Core.HwTy) → (init : Hdl.Core.HwTy.El t) → Hdl.Signal.Eqv d (Hdl.Core.HwTy.El t) (Hdl.Signal.fix d (Hdl.Core.HwTy.El t) (fun i c => Hdl.Signal.registerS (d.1, d.2.1, d.2.2) (Hdl.Core.HwTy.El t) i init (Hdl.Signal.pureS (d.1, d.2.1, d.2.2) (Hdl.Core.HwTy.El t) init i))) (Hdl.Signal.ofCircuit d t t (Hdl.Core.Circuit.delay t init) (Hdl.Signal.pure d (Hdl.Core.HwTy.El t) init))",
  "Hdl.Signal.registerS_head : {d : Hdl.Core.ClockDomain} → {A : Type} → {i : Size} → (init : A) → Signal^i d A → init = init",
  "Hdl.Signal.registerS_eq_register : {d : Hdl.Core.ClockDomain} → {A : Type} → (init : A) → (s : Signal d A) → Hdl.Signal.Eqv d A (Hdl.Signal.registerS d A ∞ init s) (Hdl.Signal.register d A init s)",
  "Hdl.Signal.counter : {d : Hdl.Core.ClockDomain} → Signal d (BitVec 8)",
  "Hdl.Signal.counterLoop : Hdl.Core.Circuit (.bits 0) (.bits 8)",
  "Hdl.Signal.counter_sample : {d : Hdl.Core.ClockDomain} → Hdl.Signal.sample d Nat 10 (Hdl.Signal.map d (BitVec 8) Nat (BitVec.toNat 8) (Hdl.Signal.counter d)) = .cons 0 (.cons 1 (.cons 2 (.cons 3 (.cons 4 (.cons 5 (.cons 6 (.cons 7 (.cons 8 (.cons 9 .nil)))))))))",
  "Hdl.Signal.counterLoop_sample : {d : Hdl.Core.ClockDomain} → Hdl.Signal.sample d Nat 10 (Hdl.Signal.map d (BitVec 8) Nat (BitVec.toNat 8) (Hdl.Signal.ofCircuit d (.bits 0) (.bits 8) Hdl.Signal.counterLoop (Hdl.Signal.pure d (BitVec 0) (BitVec.ofNat 0 0)))) = .cons 0 (.cons 1 (.cons 2 (.cons 3 (.cons 4 (.cons 5 (.cons 6 (.cons 7 (.cons 8 (.cons 9 .nil)))))))))",
  "Hdl.Signal.Eqv.map : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → (f : A → B) → {s : Signal d A} → {s' : Signal d A} → Hdl.Signal.Eqv d A s s' → Hdl.Signal.Eqv d B (Hdl.Signal.map d A B f s) (Hdl.Signal.map d A B f s')",
  "Hdl.Signal.Eqv.zipWith : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → {C : Type} → (f : A → B → C) → {a : Signal d A} → {a' : Signal d A} → Hdl.Signal.Eqv d A a a' → {b : Signal d B} → {b' : Signal d B} → Hdl.Signal.Eqv d B b b' → Hdl.Signal.Eqv d C (Hdl.Signal.zipWith d A B C f a b) (Hdl.Signal.zipWith d A B C f a' b')",
  "Hdl.Signal.Eqv.zipWith3 : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → {C : Type} → {D : Type} → (f : A → B → C → D) → {a : Signal d A} → {a' : Signal d A} → Hdl.Signal.Eqv d A a a' → {b : Signal d B} → {b' : Signal d B} → Hdl.Signal.Eqv d B b b' → {c : Signal d C} → {c' : Signal d C} → Hdl.Signal.Eqv d C c c' → Hdl.Signal.Eqv d D (Hdl.Signal.zipWith3 d A B C D f a b c) (Hdl.Signal.zipWith3 d A B C D f a' b' c')",
  "Hdl.Signal.Eqv.register : {d : Hdl.Core.ClockDomain} → {A : Type} → (init : A) → {s : Signal d A} → {s' : Signal d A} → Hdl.Signal.Eqv d A s s' → Hdl.Signal.Eqv d A (Hdl.Signal.register d A init s) (Hdl.Signal.register d A init s')",
  "Hdl.Signal.Eqv.registerS : {d : Hdl.Core.ClockDomain} → {A : Type} → (init : A) → {s : Signal d A} → {s' : Signal d A} → Hdl.Signal.Eqv d A s s' → Hdl.Signal.Eqv d A (Hdl.Signal.registerS d A ∞ init s) (Hdl.Signal.registerS d A ∞ init s')",
  "Hdl.Signal.Eqv.mealy : {d : Hdl.Core.ClockDomain} → {S : Type} → {I : Type} → {O : Type} → (f : S → I → S × O) → (st : S) → {xs : Signal d I} → {xs' : Signal d I} → Hdl.Signal.Eqv d I xs xs' → Hdl.Signal.Eqv d O (Hdl.Signal.mealy d S I O f st xs) (Hdl.Signal.mealy d S I O f st xs')",
  "Hdl.Signal.Eqv.ofCircuit : {d : Hdl.Core.ClockDomain} → {i : Hdl.Core.HwTy} → {o : Hdl.Core.HwTy} → (c : Hdl.Core.Circuit i o) → {xs : Signal d (Hdl.Core.HwTy.El i)} → {xs' : Signal d (Hdl.Core.HwTy.El i)} → Hdl.Signal.Eqv d (Hdl.Core.HwTy.El i) xs xs' → Hdl.Signal.Eqv d (Hdl.Core.HwTy.El o) (Hdl.Signal.ofCircuit d i o c xs) (Hdl.Signal.ofCircuit d i o c xs')",
  "Hdl.Signal.mapS_head : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → (f : A → B) → (s : Signal d A) → f (out s).1 = f (out s).1",
  "Hdl.Signal.mapS_tail : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → (f : A → B) → (s : Signal d A) → scofix (fun j _ => Signal^j d A) (fun j rec idx a => cocon (f (out a).1, rec idx (out a).2.1, fun phantom✝ => (), ())) ∞ (fun phantom✝ => ()) (out s).2.1 = Hdl.Signal.mapS d A B ∞ f (out s).2.1",
  "Hdl.Signal.mapS_at : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → (f : A → B) → (s : Signal d A) → (t : Nat) → Hdl.Signal.at d B (Hdl.Signal.mapS d A B ∞ f s) t = f (Hdl.Signal.at d A s t)",
  "Hdl.Signal.mapS_id : {d : Hdl.Core.ClockDomain} → {A : Type} → (s : Signal d A) → Hdl.Signal.Eqv d A (Hdl.Signal.mapS d A A ∞ (fun x => x) s) s",
  "Hdl.Signal.mapS_comp : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → {C : Type} → (f : B → C) → (g : A → B) → (s : Signal d A) → Hdl.Signal.Eqv d C (Hdl.Signal.mapS d B C ∞ f (Hdl.Signal.mapS d A B ∞ g s)) (Hdl.Signal.mapS d A C ∞ (fun x => f (g x)) s)",
  "Hdl.Signal.zipWithS_head : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → {C : Type} → (f : A → B → C) → (a : Signal d A) → (b : Signal d B) → f (out a).1 (out b).1 = f (out a).1 (out b).1",
  "Hdl.Signal.zipWithS_at : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → {C : Type} → (f : A → B → C) → (a : Signal d A) → (b : Signal d B) → (t : Nat) → Hdl.Signal.at d C (Hdl.Signal.zipWithS d A B C ∞ f a b) t = f (Hdl.Signal.at d A a t) (Hdl.Signal.at d B b t)",
  "Hdl.Signal.zipWith3S_at : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → {C : Type} → {D : Type} → (f : A → B → C → D) → (a : Signal d A) → (b : Signal d B) → (c : Signal d C) → (t : Nat) → Hdl.Signal.at d D (Hdl.Signal.zipWith3S d A B C D ∞ f a b c) t = f (Hdl.Signal.at d A a t) (Hdl.Signal.at d B b t) (Hdl.Signal.at d C c t)",
  "Hdl.Signal.Eqv.mapS : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → (f : A → B) → {s : Signal d A} → {s' : Signal d A} → Hdl.Signal.Eqv d A s s' → Hdl.Signal.Eqv d B (Hdl.Signal.mapS d A B ∞ f s) (Hdl.Signal.mapS d A B ∞ f s')",
  "Hdl.Signal.Eqv.zipWithS : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → {C : Type} → (f : A → B → C) → {a : Signal d A} → {a' : Signal d A} → Hdl.Signal.Eqv d A a a' → {b : Signal d B} → {b' : Signal d B} → Hdl.Signal.Eqv d B b b' → Hdl.Signal.Eqv d C (Hdl.Signal.zipWithS d A B C ∞ f a b) (Hdl.Signal.zipWithS d A B C ∞ f a' b')",
  "Hdl.Signal.Eqv.zipWith3S : {d : Hdl.Core.ClockDomain} → {A : Type} → {B : Type} → {C : Type} → {D : Type} → (f : A → B → C → D) → {a : Signal d A} → {a' : Signal d A} → Hdl.Signal.Eqv d A a a' → {b : Signal d B} → {b' : Signal d B} → Hdl.Signal.Eqv d B b b' → {c : Signal d C} → {c' : Signal d C} → Hdl.Signal.Eqv d C c c' → Hdl.Signal.Eqv d D (Hdl.Signal.zipWith3S d A B C D ∞ f a b c) (Hdl.Signal.zipWith3S d A B C D ∞ f a' b' c')",
  "'Hdl.Signal.fix_unfold' does not depend on any axioms",
  "'Hdl.Signal.register_fixed_unique' does not depend on any axioms",
  "'Hdl.Signal.fix_pure' does not depend on any axioms",
  "'Hdl.Signal.registerS_head' does not depend on any axioms",
  "'Hdl.Signal.registerS_eq_register' does not depend on any axioms",
  "'Hdl.Signal.Eqv.map' does not depend on any axioms",
  "'Hdl.Signal.Eqv.zipWith' does not depend on any axioms",
  "'Hdl.Signal.Eqv.zipWith3' does not depend on any axioms",
  "'Hdl.Signal.Eqv.register' does not depend on any axioms",
  "'Hdl.Signal.Eqv.registerS' does not depend on any axioms",
  "'Hdl.Signal.Eqv.mealy' does not depend on any axioms",
  "'Hdl.Signal.mapS_head' does not depend on any axioms",
  "'Hdl.Signal.mapS_tail' does not depend on any axioms",
  "'Hdl.Signal.mapS_at' does not depend on any axioms",
  "'Hdl.Signal.mapS_id' does not depend on any axioms",
  "'Hdl.Signal.mapS_comp' does not depend on any axioms",
  "'Hdl.Signal.zipWithS_head' does not depend on any axioms",
  "'Hdl.Signal.zipWithS_at' does not depend on any axioms",
  "'Hdl.Signal.zipWith3S_at' does not depend on any axioms",
  "'Hdl.Signal.Eqv.mapS' does not depend on any axioms",
  "'Hdl.Signal.Eqv.zipWithS' does not depend on any axioms",
  "'Hdl.Signal.Eqv.zipWith3S' does not depend on any axioms"]

/-- Stage 34a: Clash-style signals (`hdl/src/Hdl/Signal.wiz`, lane L1 of the Clash HDL plan).
The positive file is `hdl/examples/hdl-signal.wiz`: counters as Mealy machines, registers
with reset and enable, `Hw` code and a derived `Bundle` on signals, an every-cycle
temporal property, and wiz-rv's baud generator as a signal (`Hdl.Signal.ofCircuit`), equal to
`Circuit.trace` for every input and to `Circuit.run` on ten cycles by `rfl`. 34b adds
lane L2/L3: a size-preserving `mapS` (a sized copattern compiled to `scofix`), `+`/`if`
at size `i`, `Hdl.Signal.fix`, the Clash counter and the baud generator check; a register
that keeps the size, a sized copattern that recurses at the same size, and a
combinational loop through `Hdl.Signal.fix` are size errors. Signals of two clock domains
still do not mix. -/
def hdlSignalGroup : Group where
  name := "hdl-signal"
  exercise := "HDL 34a (Clash-style signals)"
  cases := [
    { name := "34a: signals, registers, Hw code and bundles on signals, the baud generator through Hdl.Signal.ofCircuit (hdl/examples/hdl-signal.wiz)", run := fun _ => do
        okLibs (← Tests.hdlRead "examples/hdl-signal.wiz") [
          "[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]",
          "[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]",
          "[7, 0, 1, 2, 3, 4]",
          "[0, 0, 0, 2, 0, 4]",
          "[7, 7, 7, 2, 3, 4]",
          "[1, 2, 3, 4, 5]",
          "[0, 0, 0, 1, 0]",
          "[0, 0, 0, 1, 0]",
          "[0, 2, 4]",
          "[0, 0, 0, 1, 0, 0, 0, 1, 0, 0]",
          "10"] },
    { name := "34a: a register that keeps the size is rejected (a combinational loop as a size error)", run := fun _ => do
        failsLibs "import Hdl.Signal\ndef badReg {d : Hdl.Core.ClockDomain} {A : Type} {i : Size} (init : A) (s : (Signal d A)^i) : (Signal d A)^i\n  | .head => init\n  | .tail => s\n" "builds a value of size ↑s or ∞, not i" },
    { name := "34a: a size-preserving map checks (sized copattern → scofix, lane L2)", run := fun _ => do
        okLibs "import Hdl.Signal\ndef mapS {d : Hdl.Core.ClockDomain} {A B : Type} {i : Size} (f : A → B) (s : (Signal d A)^i) : (Signal d B)^i\n  | .head => f s.head\n  | .tail => mapS f s.tail\n#eval Hdl.Signal.sample 3 (Hdl.Signal.map BitVec.toNat (mapS (d := Hdl.Core.ClockDomain.sys) (i := ∞) (fun (x : BitVec 8) => BitVec.add x (BitVec.ofNat 8 1)) (Hdl.Signal.pureS (i := ∞) (BitVec.ofNat 8 250))))\n"
          ["[251, 251, 251]"] },
    { name := "34a: a sized copattern that recurses at the same size is a size error, not a loop", run := fun _ => do
        failsLibsEvery "import Hdl.Signal\ndef bad {d : Hdl.Core.ClockDomain} {i : Size} (s : (Signal d (BitVec 8))^i) : (Signal d (BitVec 8))^i\n  | .head => s.head\n  | .tail => bad s\n" "type mismatch" },
    { name := "34a: signals of two clock domains do not mix", run := fun _ => do
        failsLibs "import Hdl.Signal\ndef crossDomain (s : Signal Hdl.Core.ClockDomain.sys Nat) : Signal (Hdl.Core.ClockDomain.named \"fast\") Nat := s\n" "type mismatch" },
    { name := "34b: L3 partial: `pureS` (pure at any size) and a numeral at a sized signal check; at ∞ they are `pure`", run := fun _ => do
        okLibs "import Hdl.Signal\ndef p {d : Hdl.Core.ClockDomain} {A : Type} (a : A) : Signal d A := Hdl.Signal.pureS (i := ∞) a\ndef numS {d : Hdl.Core.ClockDomain} {i : Size} : (Signal d (BitVec 8))^i := 3\ndef reg {d : Hdl.Core.ClockDomain} {i : Size} (a : Nat) (s : (Signal d Nat)^i) : (Signal d Nat)^(↑i) := Hdl.Signal.registerS a s\ndef regPure {d : Hdl.Core.ClockDomain} {i : Size} : (Signal d Nat)^(↑i) := reg 0 (Hdl.Signal.pureS (i := i) 5)\n#eval Hdl.Signal.sample 3 (p 5 : Signal Hdl.Core.ClockDomain.sys Nat)\n#eval Hdl.Signal.sample 3 (Hdl.Signal.map BitVec.toNat (numS (d := Hdl.Core.ClockDomain.sys) (i := ∞) : Signal Hdl.Core.ClockDomain.sys (BitVec 8)))\n"
          ["[5, 5, 5]", "[3, 3, 3]"] },
    { name := "34b: L3: `+`/`if` at size i, `Hdl.Signal.fix` counter, and the baud generator (lane L2)", run := fun _ => do
        okLibs "import Hdl.Signal\ndef addS {d : Hdl.Core.ClockDomain} {i : Size} (a b : (Signal d (BitVec 8))^i) : (Signal d (BitVec 8))^i := a + b\ndef ifS {d : Hdl.Core.ClockDomain} {i : Size} (c : (Signal d (BitVec 1))^i) (a b : (Signal d (BitVec 8))^i) : (Signal d (BitVec 8))^i := if c then a else b\ndef counter {d : Hdl.Core.ClockDomain} : Signal d (BitVec 8) := Hdl.Signal.fix (fun (i : Size) (c : (Signal d (BitVec 8))^i) => Hdl.Signal.registerS (BitVec.ofNat 8 0) (c + 1))\n#eval Hdl.Signal.sample 10 (Hdl.Signal.map BitVec.toNat (counter : Signal Hdl.Core.ClockDomain.sys (BitVec 8)))\n#eval Hdl.Signal.sample 3 (Hdl.Signal.map BitVec.toNat (addS (d := Hdl.Core.ClockDomain.sys) (i := ∞) (Hdl.Signal.pureS (i := ∞) (BitVec.ofNat 8 7)) (Hdl.Signal.pureS (i := ∞) (BitVec.ofNat 8 9))))\n"
          ["[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]",
           "[16, 16, 16]"] },
    { name := "34b: a combinational loop through Hdl.Signal.fix is a size error (no register in the body)", run := fun _ => do
        -- `c + 1` keeps the size; the body of `fix` must produce `Signal^(↑i)`, and only
        -- `registerS` raises the size. This is the whole point of the lane.
        failsLibs "import Hdl.Signal\ndef bad {d : Hdl.Core.ClockDomain} : Signal d (BitVec 8) := Hdl.Signal.fix (fun (i : Size) (c : (Signal d (BitVec 8))^i) => c + 1)\n" "rigid mismatch" },
    { name := "34b: raw `scofix` is a term former (the primitive behind the sized definitions)", run := fun _ => do
        okLibs "import Hdl.Signal\ndef raw {d : Hdl.Core.ClockDomain} {A : Type} (g : (i : Size) → (Signal d A)^i → (Signal d A)^(↑i)) : Signal d A := scofix (fun (j : Size) => fun _ => Unit) (fun j rec idx a => g j (rec idx a)) ∞ () ()\n"
          [] },
    { name := "34c.1: `out` of a sized value types its payload at the predecessor, so a shared `let` observation checks (HDL-2.2a)", run := fun _ => do
        -- the body shape `mapS` uses: one observation, kept in a `let`, projected twice.
        -- Before HDL-2.2a the elaborator typed `out`'s payload at `ν^∞` and the kernel
        -- rejected `let p := out s` at `↑i` ("expected ... ν (Signal.desc d A) ...
        -- inferred ... ν^i ...").
        okLibs "import Hdl.Signal\ndef obsHead {d : Hdl.Core.ClockDomain} {A : Type} {i : Size} (s : (Signal d A)^(↑i)) : A :=\n  let p := out s\n  p.1\ndef obsTail {d : Hdl.Core.ClockDomain} {A : Type} {i : Size} (s : (Signal d A)^(↑i)) : (Signal d A)^i :=\n  let p := out s\n  p.2.1\ndef reg7 : (Signal Hdl.Core.ClockDomain.sys (BitVec 8))^(↑∞) :=\n  Hdl.Signal.registerS (i := ∞) (BitVec.ofNat 8 7) (Hdl.Signal.pureS (i := ∞) (BitVec.ofNat 8 0))\n#eval BitVec.toNat (obsHead (i := ∞) reg7)\n#eval Hdl.Signal.sample 2 (Hdl.Signal.map BitVec.toNat (obsTail (i := ∞) reg7))\n"
          ["7", "[0, 0]"] },
    { name := "34c.1: `out` of a value at a size variable is rejected (only ↑s or ∞ is observable)", run := fun _ => do
        failsLibs "import Hdl.Signal\ndef obsVar {d : Hdl.Core.ClockDomain} {A : Type} {i : Size} (s : (Signal d A)^i) : (Signal d A)^i := (out s).2.1\n" "only a value of size ↑s or ∞ can be observed" },
    { name := "34c: P2.1: the fix/register laws, the counter's samples and Hdl.Signal.Eqv congruence, pinned by #check and #print axioms (hdl/src/Hdl/Signal.wiz)", run := fun _ => do
        okLibs hdlSignalLawSource hdlSignalLawExpected },
    { name := "34c: the sized congruences rewrite under a nontrivial input equivalence (mapS/zipWithS/zipWith3S, no axioms)", run := fun _ => do
        -- `mapS id s` is only *equivalent* to `s` (not equal), so each statement below is
        -- not `rfl`: it is the congruence applied to `mapS_id`, and `rewriteSat` uses the
        -- result to rewrite a temporal property's meaning.
        okLibs "import Hdl.Signal\ndef mapSUnder {d : Hdl.Core.ClockDomain} {A B : Type} (f : A → B) (s : Signal d A) :\n    Hdl.Signal.Eqv (Hdl.Signal.mapS (i := ∞) f (Hdl.Signal.mapS (i := ∞) (fun (x : A) => x) s))\n      (Hdl.Signal.mapS (i := ∞) f s) :=\n  Hdl.Signal.Eqv.mapS f (Hdl.Signal.mapS_id s)\ndef zipWithSUnder {d : Hdl.Core.ClockDomain} {A B C : Type} (f : A → B → C) (a : Signal d A) (b : Signal d B) :\n    Hdl.Signal.Eqv (Hdl.Signal.zipWithS (i := ∞) f (Hdl.Signal.mapS (i := ∞) (fun (x : A) => x) a) b)\n      (Hdl.Signal.zipWithS (i := ∞) f a b) :=\n  Hdl.Signal.Eqv.zipWithS f (Hdl.Signal.mapS_id a) (Hdl.Signal.Eqv.refl b)\ndef zipWith3SUnder {d : Hdl.Core.ClockDomain} {A B C D : Type} (f : A → B → C → D)\n    (a : Signal d A) (b : Signal d B) (c : Signal d C) :\n    Hdl.Signal.Eqv (Hdl.Signal.zipWith3S (i := ∞) f a (Hdl.Signal.mapS (i := ∞) (fun (x : B) => x) b) c)\n      (Hdl.Signal.zipWith3S (i := ∞) f a b c) :=\n  Hdl.Signal.Eqv.zipWith3S f (Hdl.Signal.Eqv.refl a) (Hdl.Signal.mapS_id b) (Hdl.Signal.Eqv.refl c)\ndef rewriteSat {d : Hdl.Core.ClockDomain} (f : Nat → Nat) (s : Signal d Nat) (φ : Temporal.TL Nat) :\n    Hdl.Signal.sat (Hdl.Signal.mapS (i := ∞) f (Hdl.Signal.mapS (i := ∞) (fun (x : Nat) => x) s)) φ\n      = Hdl.Signal.sat (Hdl.Signal.mapS (i := ∞) f s) φ :=\n  Hdl.Signal.sat_eqv (mapSUnder f s) φ\n#print axioms mapSUnder\n#print axioms zipWithSUnder\n#print axioms zipWith3SUnder\n#print axioms rewriteSat\n"
          ["'mapSUnder' does not depend on any axioms",
           "'zipWithSUnder' does not depend on any axioms",
           "'zipWith3SUnder' does not depend on any axioms",
           "'rewriteSat' does not depend on any axioms"] },
    { name := "34c: the sized congruence is not weaker than Eqv on the inputs (a mismatched second input is rejected)", run := fun _ => do
        -- `Eqv.mapS f (Eqv.refl s)` concludes about `s` on both sides; stating `s'` fails.
        -- A statement with no input hypothesis (or with the same signal on both sides)
        -- would accept this, so the case pins the hypothesis and the distinct endpoints.
        failsLibs "import Hdl.Signal\ndef bad {d : Hdl.Core.ClockDomain} (f : Nat → Nat) (s s' : Signal d Nat) :\n    Hdl.Signal.Eqv (Hdl.Signal.mapS (i := ∞) f s) (Hdl.Signal.mapS (i := ∞) f s') :=\n  Hdl.Signal.Eqv.mapS f (Hdl.Signal.Eqv.refl s)\n" "type mismatch" },
    { name := "34c: likewise for zipWithS: a hypothesis about the wrong input is rejected", run := fun _ => do
        failsLibs "import Hdl.Signal\ndef bad {d : Hdl.Core.ClockDomain} (f : Nat → Nat → Nat) (a a' b : Signal d Nat) :\n    Hdl.Signal.Eqv (Hdl.Signal.zipWithS (i := ∞) f a b) (Hdl.Signal.zipWithS (i := ∞) f a' b) :=\n  Hdl.Signal.Eqv.zipWithS f (Hdl.Signal.Eqv.refl a) (Hdl.Signal.Eqv.refl b)\n" "type mismatch" } ]

builtin_initialize registerGroup hdlSignalGroup

end Tests.Elab
