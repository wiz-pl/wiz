import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- `lib/FingerTree.wiz`: the level-indexed finger tree, the `Monoid`/`Measure`
interface, the size and measure laws, and the deque laws. The last case also pins the
kernel restriction that forced the level index (the textbook non-uniform tree is
rejected). -/
def fingerTreeGroup : Group where
  name := "finger-tree"
  exercise := "stdlib: lib/FingerTree.wiz"
  parallel := true
  cases := [
    { name := "the tree checks: push, pushFront, append, get and ofList read back", run := fun _ =>
        okLibs ("import FingerTree\n" ++
          "def q : FingerTree.Seq Nat := FingerTree.Seq.push (FingerTree.Seq.push (FingerTree.Seq.push FingerTree.Seq.empty 1) 2) 3\n" ++
          "#term FingerTree.Seq.toList q\n" ++
          "#term FingerTree.Seq.size q\n" ++
          "#term FingerTree.Seq.get q 1\n" ++
          "#term FingerTree.Seq.get q 9\n" ++
          "#term FingerTree.Seq.toList (FingerTree.Seq.ofList [1, 2, 3, 4, 5])\n" ++
          "#term FingerTree.Seq.toList (FingerTree.Seq.pushFront q 0)\n" ++
          "#term FingerTree.Seq.toList (FingerTree.Seq.append q (FingerTree.Seq.ofList [4, 5]))\n")
          [
            ".cons 1 (.cons 2 (.cons 3 .nil))",
            "3",
            ".some 2",
            ".none",
            ".cons 1 (.cons 2 (.cons 3 (.cons 4 (.cons 5 .nil))))",
            ".cons 0 (.cons 1 (.cons 2 (.cons 3 .nil)))",
            ".cons 1 (.cons 2 (.cons 3 (.cons 4 (.cons 5 .nil))))"
          ] },
    { name := "the size and measure laws, over Nat and over a non-commutative monoid", run := fun _ =>
        okLibs ("import FingerTree\n" ++
          "def natLaw : FingerTree.Monoid.Lawful (FingerTree.Monoid.mk 0 Nat.add) :=\n" ++
          "  (Nat.add_assoc, (fun a => rfl, Nat.add_zero))\n" ++
          "instance : FingerTree.Measure Nat Nat := FingerTree.Measure.mk (fun n => n)\n" ++
          "instance : FingerTree.Monoid (List Nat) := FingerTree.Monoid.mk List.nil List.append\n" ++
          "def listLaw : FingerTree.Monoid.Lawful (FingerTree.Monoid.mk List.nil List.append) :=\n" ++
          "  (Data.ListLemmas.List.append_assoc (A := Nat), (fun a => rfl, Data.ListLemmas.List.append_nil))\n" ++
          "instance : FingerTree.Measure Nat (List Nat) := FingerTree.Measure.mk (fun n => List.cons n List.nil)\n" ++
          "def q : FingerTree.Seq Nat := FingerTree.Seq.ofList [1, 2, 3]\n" ++
          "def sizeLaw : FingerTree.Seq.size q = List.length (FingerTree.Seq.toList q) := FingerTree.FT.size_eq q\n" ++
          "def measureLaw : (FingerTree.Seq.measure q : Nat) = (FingerTree.listMeasure (FingerTree.Seq.toList q) : Nat) :=\n" ++
          "  FingerTree.FT.measure_eq natLaw q\n" ++
          "def listMeasureLaw : (FingerTree.Seq.measure q : List Nat) = (FingerTree.listMeasure (FingerTree.Seq.toList q) : List Nat) :=\n" ++
          "  FingerTree.FT.measure_eq listLaw q\n" ++
          "def mq : Nat := FingerTree.Seq.measure q\n" ++
          "def lq : List Nat := FingerTree.Seq.measure q\n" ++
          "#term mq\n" ++
          "#term lq\n" ++
          "#term Nat.beq (FingerTree.Seq.size q) 3\n")
          [
            "6",
            ".cons 1 (.cons 2 (.cons 3 .nil))",
            ".true"
          ] },
    { name := "the deque laws: push, pushFront, catenate, pop, popFront", run := fun _ =>
        okLibs ("import FingerTree\n" ++
          "def q : FingerTree.Seq Nat := FingerTree.Seq.ofList [1, 2, 3]\n" ++
          "def r : FingerTree.Seq Nat := FingerTree.Seq.ofList [4, 5]\n" ++
          "def pushLaw : FingerTree.Seq.toList (FingerTree.Seq.push q 4) = List.append (FingerTree.Seq.toList q) [4] :=\n" ++
          "  FingerTree.FT.toList_push q (.base 4)\n" ++
          "def pushFrontLaw : FingerTree.Seq.toList (FingerTree.Seq.pushFront q 0) = List.append [0] (FingerTree.Seq.toList q) :=\n" ++
          "  FingerTree.FT.toList_pushFront q (.base 0)\n" ++
          "def appendLaw : FingerTree.Seq.toList (FingerTree.Seq.append q r) =\n" ++
          "    List.append (FingerTree.Seq.toList q) (FingerTree.Seq.toList r) := FingerTree.Seq.toList_append q r\n" ++
          "def ofListLaw : FingerTree.Seq.toList q = [1, 2, 3] :=\n" ++
          "  FingerTree.Seq.toList_ofList (A := Nat) [1, 2, 3]\n" ++
          "def appendSizeLaw : FingerTree.Seq.size (FingerTree.Seq.append q r) =\n" ++
          "    Nat.add (FingerTree.Seq.size q) (FingerTree.Seq.size r) := FingerTree.Seq.size_append q r\n" ++
          "def popQ : Option (List Nat × Nat) :=\n" ++
          "  match FingerTree.Seq.pop q with\n" ++
          "  | .some (t, x) => .some (FingerTree.Seq.toList t, x)\n" ++
          "  | .none => .none\n" ++
          "def popFrontQ : Option (List Nat × Nat) :=\n" ++
          "  match FingerTree.Seq.popFront q with\n" ++
          "  | .some (t, x) => .some (FingerTree.Seq.toList t, x)\n" ++
          "  | .none => .none\n" ++
          "#term popQ\n" ++
          "#term popFrontQ\n")
          [
            ".some (.cons 1 (.cons 2 .nil), 3)",
            ".some (.cons 2 (.cons 3 .nil), 1)"
          ] },
    { name := "ten elements across the levels: four pops and popFronts rebuild the middle", run := fun _ =>
        okLibs ("import FingerTree\n" ++
          "def q5 : FingerTree.Seq Nat := FingerTree.Seq.ofList [0, 1, 2, 3, 4]\n" ++
          "def q : FingerTree.Seq Nat := FingerTree.Seq.push (FingerTree.Seq.push (FingerTree.Seq.push (FingerTree.Seq.push (FingerTree.Seq.push q5 5) 6) 7) 8) 9\n" ++
          "def popN : Nat → FingerTree.Seq Nat → Option (FingerTree.Seq Nat × Nat)\n" ++
          "  | .zero, _ => .none\n" ++
          "  | .succ k, s => match FingerTree.Seq.pop s with\n" ++
          "    | .none => .none\n" ++
          "    | .some (t, x) => match k with\n" ++
          "      | .zero => .some (t, x)\n" ++
          "      | .succ _ => popN k t\n" ++
          "def popFrontN : Nat → FingerTree.Seq Nat → Option (FingerTree.Seq Nat × Nat)\n" ++
          "  | .zero, _ => .none\n" ++
          "  | .succ k, s => match FingerTree.Seq.popFront s with\n" ++
          "    | .none => .none\n" ++
          "    | .some (t, x) => match k with\n" ++
          "      | .zero => .some (t, x)\n" ++
          "      | .succ _ => popFrontN k t\n" ++
          "def pop4List : Option (List Nat × Nat) :=\n" ++
          "  match popN 4 q with\n" ++
          "  | .some (t, x) => .some (FingerTree.Seq.toList t, x)\n" ++
          "  | .none => .none\n" ++
          "def front4List : Option (List Nat × Nat) :=\n" ++
          "  match popFrontN 4 q with\n" ++
          "  | .some (t, x) => .some (FingerTree.Seq.toList t, x)\n" ++
          "  | .none => .none\n" ++
          "#term pop4List\n" ++
          "#term front4List\n" ++
          "#term FingerTree.Seq.get q 9\n" ++
          "#term FingerTree.Seq.get q 10\n" ++
          "#term FingerTree.Seq.size q\n" ++
          "#term FingerTree.Seq.toList (FingerTree.Seq.pushFront q 100)\n")
          [
            ".some (.cons 0 (.cons 1 (.cons 2 (.cons 3 (.cons 4 (.cons 5 .nil))))), 6)",
            ".some (.cons 4 (.cons 5 (.cons 6 (.cons 7 (.cons 8 (.cons 9 .nil))))), 3)",
            ".some 9",
            ".none",
            "10",
            ".cons 100 (.cons 0 (.cons 1 (.cons 2 (.cons 3 (.cons 4 (.cons 5 (.cons 6 (.cons 7 (.cons 8 (.cons 9 .nil))))))))))"
          ] },
    { name := "the textbook non-uniform tree is what the kernel rejects (the design note)", run := fun _ =>
        failsLibs ("import FingerTree\n" ++
          "inductive NonUniform (A : Type) where\n" ++
          "  | empty\n" ++
          "  | deep (middle : NonUniform (List A))\n")
          "must use the same parameters" }
  ]

builtin_initialize registerGroup fingerTreeGroup

end Tests.Elab
