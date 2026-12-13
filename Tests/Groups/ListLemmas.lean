import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- `lib/Data/ListLemmas.wiz` (issue #255): the list lemma set, membership with `∈` and
`∀ x ∈ l`, and the Boolean algebra of `lib/Logic.wiz`. -/
def listLemmasGroup : Group where
  name := "list-lemmas"
  exercise := "Issue #255"
  cases := [
    { name := "the library checks, also next to Json, Vec and Functor", run := fun _ => do
        okLibs "import Data.ListLemmas"
        okLibs ("import Json\nimport Vec\nimport Functor\nimport Data.ListLemmas\n" ++
          "#term Text.Nat.repr 42") ["\"42\""] },
    { name := "membership, the binder notation and evals (#check/#eval)", run := fun _ =>
        okLibs ("import Data.ListLemmas\n" ++
          "#check Data.ListLemmas.List.map_map\n" ++
          "#check Data.ListLemmas.List.mem_append\n" ++
          "#check Data.ListLemmas.List.all_eq_true\n" ++
          "#check (fun (x : Nat) (l : List Nat) => ∀ y ∈ l, x ∈ l)\n" ++
          "#term Text.List.map Nat.succ [1, 2, 3]\n" ++
          "#term Text.List.filter (fun x => Nat.lt x 3) [1, 2, 3]\n" ++
          "#term Text.List.reverse [1, 2, 3]\n" ++
          "#term Text.List.any (fun x => Nat.beq x 2) [1, 2, 3]\n" ++
          "#term Text.List.all (fun x => Nat.beq x 2) [1, 2, 3]\n" ++
          "#term Bool.not (Bool.and .true .false)\n" ++
          "#term Bool.or (Bool.not .true) .false\n" ++
          "#check Logic.Bool.and_eq_true\n")
          [
            "Data.ListLemmas.List.map_map : {A : Type} → {B : Type} → {C : Type} → (g : B → C) → (f : A → B) → (l : List A) → Text.List.map B C g (Text.List.map A B f l) = Text.List.map A C (fun x => g (f x)) l",
            "Data.ListLemmas.List.mem_append : {A : Type} → (x : A) → (l : List A) → (m : List A) → (x ∈ List.append A l m ↔ x ∈ l ∨ x ∈ m)",
            "Data.ListLemmas.List.all_eq_true : {A : Type} → (p : A → Bool) → (l : List A) → (Text.List.all A p l = .true ↔ (x : A) → x ∈ l → p x = .true)",
            "fun x l => (y : Nat) → y ∈ l → x ∈ l : Nat → List Nat → Prop",
            ".cons 2 (.cons 3 (.cons 4 .nil))",
            ".cons 1 (.cons 2 .nil)",
            ".cons 3 (.cons 2 (.cons 1 .nil))",
            ".true",
            ".false",
            ".true",
            ".false",
            "Logic.Bool.and_eq_true : (a : Bool) → (b : Bool) → (Bool.and a b = .true ↔ a = .true ∧ b = .true)"
          ] },
    { name := "map fusion, append and length in proofs", run := fun _ =>
        okLibs ("import Data.ListLemmas\n" ++
          "def fusion {A B C : Type} (f : B → C) (g : A → B) (l : List A) :\n" ++
          "    Text.List.map f (Text.List.map g l) = Text.List.map (fun x => f (g x)) l :=\n" ++
          "  Data.ListLemmas.List.map_map f g l\n" ++
          "def fusionTwice {A B C D : Type} (f : C → D) (g : B → C) (h : A → B) (l : List A) :\n" ++
          "    Text.List.map f (Text.List.map g (Text.List.map h l)) = Text.List.map (fun x => f (g (h x))) l :=\n" ++
          "  Logic.Eq.trans (Data.ListLemmas.List.map_map f g (Text.List.map h l))\n" ++
          "    (Data.ListLemmas.List.map_map (fun x => f (g x)) h l)\n" ++
          "def appendAssoc {A : Type} (l m n : List A) :\n" ++
          "    List.append (List.append l m) n = List.append l (List.append m n) :=\n" ++
          "  Data.ListLemmas.List.append_assoc l m n\n" ++
          "def appendNil {A : Type} (l : List A) : List.append l List.nil = l :=\n" ++
          "  Data.ListLemmas.List.append_nil l\n" ++
          "def mapAppend {A B : Type} (f : A → B) (l m : List A) :\n" ++
          "    Text.List.map f (List.append l m) = List.append (Text.List.map f l) (Text.List.map f m) :=\n" ++
          "  Data.ListLemmas.List.map_append f l m\n" ++
          "def lengthReverse {A : Type} (l : List A) : List.length (Text.List.reverse l) = List.length l :=\n" ++
          "  Data.ListLemmas.List.length_reverse l") },
    { name := "filter is sound and complete", run := fun _ =>
        okLibs ("import Data.ListLemmas\n" ++
          "def filteredSound {A : Type} (p : A → Bool) (x : A) (l : List A)\n" ++
          "    (h : x ∈ Text.List.filter p l) : p x = .true :=\n" ++
          "  (Data.ListLemmas.List.filter_sound p x l h).2\n" ++
          "def filteredIn {A : Type} (p : A → Bool) (x : A) (l : List A)\n" ++
          "    (h : x ∈ Text.List.filter p l) : x ∈ l :=\n" ++
          "  (Data.ListLemmas.List.filter_sound p x l h).1\n" ++
          "def filteredBack {A : Type} (p : A → Bool) (x : A) (l : List A)\n" ++
          "    (hx : x ∈ l) (hp : p x = .true) : x ∈ Text.List.filter p l :=\n" ++
          "  Data.ListLemmas.List.filter_complete p x l hx hp\n" ++
          "def filteredAll {A : Type} (p : A → Bool) (l : List A)\n" ++
          "    (h : Text.List.all p (Text.List.filter p l) = .true) : ∀ x ∈ Text.List.filter p l, p x = .true :=\n" ++
          "  (Data.ListLemmas.List.all_eq_true p (Text.List.filter p l)).1 h") },
    { name := "any/all, append and the Boolean bridge", run := fun _ =>
        okLibs ("import Data.ListLemmas\n" ++
          "def anyWitness {A : Type} (p : A → Bool) (l : List A)\n" ++
          "    (h : Text.List.any p l = .true) : ∃ x, x ∈ l ∧ p x = .true :=\n" ++
          "  (Data.ListLemmas.List.any_eq_true p l).1 h\n" ++
          "def allHolds {A : Type} (p : A → Bool) (l : List A)\n" ++
          "    (h : Text.List.all p l = .true) : ∀ x ∈ l, p x = .true :=\n" ++
          "  (Data.ListLemmas.List.all_eq_true p l).1 h\n" ++
          "def anyAppend {A : Type} (p : A → Bool) (l m : List A)\n" ++
          "    (h : Text.List.any p (List.append l m) = .true) :\n" ++
          "    Text.List.any p l = .true ∨ Text.List.any p m = .true :=\n" ++
          "  (Logic.Bool.or_eq_true (Text.List.any p l) (Text.List.any p m)).1\n" ++
          "    (@Logic.Eq.mp' Bool (Text.List.any p (List.append l m))\n" ++
          "      (Bool.or (Text.List.any p l) (Text.List.any p m)) (fun t => t = .true)\n" ++
          "      (Data.ListLemmas.List.any_append p l m) h)\n" ++
          "def allAppend {A : Type} (p : A → Bool) (l m : List A)\n" ++
          "    (h : Text.List.all p (List.append l m) = .true) :\n" ++
          "    Text.List.all p l = .true ∧ Text.List.all p m = .true :=\n" ++
          "  (Logic.Bool.and_eq_true (Text.List.all p l) (Text.List.all p m)).1\n" ++
          "    (@Logic.Eq.mp' Bool (Text.List.all p (List.append l m))\n" ++
          "      (Bool.and (Text.List.all p l) (Text.List.all p m)) (fun t => t = .true)\n" ++
          "      (Data.ListLemmas.List.all_append p l m) h)") },
    { name := "reverse, membership and the Boolean laws", run := fun _ =>
        okLibs ("import Data.ListLemmas\n" ++
          "def reverseAppend {A : Type} (l m : List A) :\n" ++
          "    Text.List.reverse (List.append l m) = List.append (Text.List.reverse m) (Text.List.reverse l) :=\n" ++
          "  Data.ListLemmas.List.reverse_append l m\n" ++
          "def reverseReverse {A : Type} (l : List A) : Text.List.reverse (Text.List.reverse l) = l :=\n" ++
          "  Data.ListLemmas.List.reverse_reverse l\n" ++
          "def memReverse {A : Type} (x : A) (l : List A) : (x ∈ Text.List.reverse l) ↔ x ∈ l :=\n" ++
          "  Data.ListLemmas.List.mem_reverse x l\n" ++
          "def memAppend {A : Type} (x : A) (l m : List A) :\n" ++
          "    (x ∈ List.append l m) ↔ (x ∈ l ∨ x ∈ m) :=\n" ++
          "  Data.ListLemmas.List.mem_append x l m\n" ++
          "def deMorgan (a b : Bool) :\n" ++
          "    Bool.not (Bool.and a b) = Bool.or (Bool.not a) (Bool.not b) :=\n" ++
          "  Logic.Bool.not_and a b\n" ++
          "def andBridge (a b : Bool) (h : Bool.and a b = .true) : a = .true :=\n" ++
          "  ((Logic.Bool.and_eq_true a b).1 h).1\n" ++
          "def absorption (a b : Bool) : Bool.and a (Bool.or a b) = a :=\n" ++
          "  Logic.Bool.and_absorb a b\n" ++
          "def notBridge (a : Bool) : (Bool.not a = .true) ↔ a = .false :=\n" ++
          "  Logic.Bool.not_eq_true a") }
  ]

builtin_initialize registerGroup listLemmasGroup

end Tests.Elab
