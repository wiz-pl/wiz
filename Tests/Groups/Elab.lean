import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- (B1) A library module with a term elaborator: `τ` is elaborated by `tauElab` to
`Nat.zero`, so `#check (τ : Nat)` and `#check τ` both pass in an importer. -/
def termElabDemo : String := "import Prelude\n" ++
  "syntax \"τ\" : term\n" ++
  "def tauElab : TermElab := fun stx => do\n" ++
  "  g ← TacticM.mainGoal;\n" ++
  "  TacticM.assign g (Expr.const \"Nat.zero\")\n" ++
  "attribute [term_elab term.τ] tauElab\n"

def group : Group where
  name := "elab"
  exercise := "Exercises 3.1–3.9"
  cases := [
    { name := "implicit arguments are inserted", run := fun _ =>
        ok (prelude ++ "def t (A : Type) (a : A) : A := id a") },
    { name := "#check shows implicit binders", run := fun _ =>
        ok (prelude ++ "#check id") ["id : {A : Type} → A → A"] },
    { name := "@ makes implicits explicit", run := fun _ =>
        ok (prelude ++ "def t (A : Type) (a : A) : A := @id A a") },
    { name := "implicit lambda insertion", run := fun _ =>
        ok "def id2 : {A : Type} → A → A := fun x => x" },
    { name := "explicit implicit lambda", run := fun _ =>
        ok "def id3 : {A : Type} → A → A := fun {A} x => x" },
    { name := "rule (b): a data implicit is ω by default: a named implicit is usable as data", run := fun _ =>
        okLib "import Prelude\ndef width {n : Nat} : Nat := n\ndef t : {n : Nat} → Nat := fun {n} => n\ndef twice {n : Nat} : Nat := Nat.add n n" },
    { name := "an explicit quantity is authoritative: {0 n} stays erased", run := fun _ => do
        okLib "import Prelude\ndef f {0 n : Nat} (x : Nat) : Nat := x"
        failsLib "import Prelude\ndef bad {0 n : Nat} : Nat := n" "quantity" },
    { name := "an explicit quantity is authoritative: {1 n} must be used once", run := fun _ => do
        okLib "import Prelude\ndef good {1 n : Nat} : Nat := n"
        failsLib "import Prelude\ndef bad {1 n : Nat} : Nat := Nat.add n n" "quantity" },
    -- rule (b), the language decision of 2026-11-16: a bare implicit whose type is a sort or
    -- a proposition is 0 (erased anyway, and printed bare), any other implicit ω; the type
    -- is the one known at the binder, so `{A}` with no type is data (ω)
    { name := "rule (b): a bare implicit whose type is a sort or a proposition is 0", run := fun _ => do
        fails "def leak {A : Type} (x : A) : Type := A" "quantity"
        fails "def leakP {P : Prop} (x : P) : Prop := P" "quantity"
        ok "def leakW {ω A : Type} (x : A) : Type := A"
        okLib ("import Prelude\ndef p {P : Prop} {A : Type} {u : Type 1} {h : True} {n : Nat} {F : Type → Type} (x : Nat) : Nat := x\n" ++
          "def q {0 n : Nat} {ω A : Type} (x : Nat) : Nat := x\n#check @p\n#check @q")
          ["p : {P : Prop} → {A : Type} → {u : Type 1} → {h : True} → {n : Nat} → {F : Type → Type} → Nat → Nat",
           "q : {0 n : Nat} → {ω A : Type} → Nat → Nat"] },
    { name := "rule (b): an implicit with no written type is data (ω), decided at the binder", run := fun _ =>
        okLib "import Prelude\ndef g {A} (x : A) (y : List A) : A := x\n#check @g" ["g : {ω A : Type} → A → List A → A"] },
    { name := "rule (b): the default follows a definition that unfolds to a sort", run := fun _ =>
        fails "def Ty : Type 1 := Type\ndef leak {A : Ty} (x : A) : Type := A" "quantity" },
    -- a recursive definition over an erased index: the definition checks (through the
    -- eliminator), the implementation passes the 0-bound field to the ω parameter `n` (a
    -- data implicit's default): an ordinary quantity error at the binder, not "a bug in Wiz"
    { name := "rule (b): a recursive call passing an erased field to a data implicit is a quantity error at the binder", run := fun _ => do
        let src := "inductive Nat where\n  | zero\n  | succ (n : Nat)\n" ++
          "inductive Vec (A : Type) : Nat → Type where\n  | nil : Vec A .zero\n  | cons {0 n : Nat} (x : A) (xs : Vec A n) : Vec A (.succ n)\n" ++
          "def map {A B : Type} (f : A → B) {n : Nat} : Vec A n → Vec B n\n  | .nil => .nil\n  | .cons x xs => .cons (f x) (map f xs)"
        fails src "in a recursive call of map: its implicit parameter n has the default quantity ω"
        let e := (errors src)[0]!
        if (e.splitOn "bug in Wiz").length > 1 then throw (IO.userError s!"still blames Wiz:\n{e}")
        unless e.startsWith "7:" do throw (IO.userError s!"not reported at the binder (line 7):\n{e}")
        ok (src.replace "{n : Nat}" "{0 n : Nat}") },
    { name := "class instance binders are ω by default: the dictionary can be used twice", run := fun _ =>
        okLib ("import Prelude\nclass Twice (A : Type) where\n  val : A\ninstance : Twice Nat where\n  val := 7\n" ++
          "def addIt {A : Type} [c : Twice A] : A := c.val\ndef twice [c : Twice Nat] : Nat := Nat.add c.val c.val") },
    -- Erasure is type-directed, so a type or a proof is `◾` at any quantity (a bare
    -- `{A : Type}` is 0 anyway, rule (b)); a data implicit used only in types is erased
    -- only when written `{0 n}`: a bare `{n}` (ω) is passed and computed at runtime (here
    -- `Nat.add k 5`).
    { name := "erasure of implicits: a type is ◾, a data index is ◾ only when written {0 n}", run := fun _ =>
        okLib ("import Prelude\ninductive V (A : Type) : Nat → Type where\n  | nil : V A .zero\n" ++
          "def onlyType {n : Nat} (v : V Nat n) (x : Nat) : Nat := x\n" ++
          "def onlyType0 {0 n : Nat} (v : V Nat n) (x : Nat) : Nat := x\n" ++
          "def tyArg {A : Type} (x : A) : A := x\n" ++
          "def caller (k : Nat) (v : V Nat (Nat.add k 5)) : Nat := Nat.add (onlyType v 1) (onlyType0 v 1)\n" ++
          "def caller2 : Nat := tyArg (A := Nat) 3\n#erase caller\n#erase caller2")
          ["caller := (λk. (λv. ((Nat.add (((onlyType ((Nat.add #1) 5)) #0) 1)) (((onlyType0 ◾) #0) 1))))",
           "caller2 := ((tyArg ◾) 3)"] },
    { name := "return type inferred", run := fun _ =>
        ok "def ap (A B : Type) (f : A → B) (a : A) := f a\n#check ap"
          ["ap : (A : Type) → (B : Type) → (A → B) → A → B"] },
    { name := "fun binder types inferred from use", run := fun _ =>
        ok (prelude ++ "def k (A : Type) := comp (fun (x : A) => x) (fun y => y)\n#check k")
          ["k : (A : Type) → A → A"] },
    { name := "holes solved by unification", run := fun _ =>
        ok (prelude ++ "def t (A : Type) (a : A) : A := @id _ a") },
    { name := "unsolvable hole is reported", run := fun _ =>
        fails "def x : Type := _" "could not infer" },
    { name := "Church numerals and #reduce", run := fun _ =>
        ok (church ++ "#reduce add two two") ["fun A s z => s (s (s (s z)))"] },
    { name := "2 + 2 = 4 by refl, with implicit A", run := fun _ =>
        ok (church ++ "def p : Leibniz (add two two) four := lrefl four") },
    { name := "2 + 2 = 2 is a type mismatch", run := fun _ =>
        fails (church ++ "def p : Leibniz (add two two) two := lrefl two") "type mismatch" },
    { name := "type mismatch message", run := fun _ =>
        fails "def bad (A : Type) (a : A) : Type := a" "type mismatch" },
    { name := "unknown identifier", run := fun _ =>
        fails "def bad : Type := Nope" "unknown identifier 'Nope'" },
    { name := "no recursion yet", run := fun _ =>
        fails "def loop (A : Type) : A := loop A" "recursive call to loop in a definition without equations" },
    { name := "linearity is checked by the kernel", run := fun _ =>
        fails "def dup {A : Type} (f : A → A → A) (1 x : A) : A := f x x" "quantity" },
    { name := "erased implicit used at runtime", run := fun _ => do
        fails "def leak {A : Type} (x : A) : Type := A" "quantity"
        fails "def leak0 {0 A : Type} (x : A) : Type := A" "quantity" },
    { name := "binder quantity must match the expected type", run := fun _ =>
        fails "def f : (1 x : Type) → Type := fun (ω x) => x" "quantity" },
    { name := "linear identity checks", run := fun _ =>
        ok "def lid {A : Type} (1 x : A) : A := x" },
    { name := "self-application escapes the hole's scope", run := fun _ => do
        -- (with pruning, the escaping variable is pruned away and the occurs check fires
        -- instead: either is right)
        let errs := errors "def w (A : Type) := fun f => f f"
        unless errs.size == 1 do throw (IO.userError s!"expected one error, got {errs.size}: {errs}")
        unless (errs[0]!.splitOn "scope").length > 1 || (errs[0]!.splitOn "occurs check").length > 1 do
          throw (IO.userError s!"error mentions neither the scope nor the occurs check:\n{errs[0]!}") },
    { name := "occurs check", run := fun _ =>
        fails "def o (A : Type) (g : _ → A) := g g" "occurs" },
    { name := "not a function", run := fun _ =>
        fails "def bad (A : Type) (a : A) : A := a a" "function expected" },
    { name := "let", run := fun _ =>
        ok (prelude ++ "def t (A : Type) (a : A) : A :=\n  let b := id a\n  id b") },
    { name := "a parse error doesn't stop later commands", run := fun _ => do
        let msgs := run "def a : Type := (\ndef b : Type 1 := Type\n#check b"
        checkEq 2 msgs.size
        check ((msgs[1]!.splitOn "b : Type 1").length > 1) s!"{msgs}" },
    { name := "user syntax without an elaborator is reported", run := fun _ =>
        fails "syntax \"magic\" : term\ndef x : Type := magic" "the syntax term.magic has no meaning" },
    { name := "duplicate definition", run := fun _ =>
        fails "def a : Type 1 := Type\ndef a : Type 1 := Type" "already been declared" },
    -- 13i: structure update
    { name := "structure update { s with f := v }: fields, nested values, a polymorphic structure", run := fun _ =>
        okLibs ("import Prelude\nimport Deriving\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++
          "def bump (s : Stats) : Stats := { s with hits := Nat.succ s.hits }\n" ++
          "#eval (bump (Stats.mk 3 4)).hits\n#eval (bump (Stats.mk 3 4)).misses\n" ++
          "def both (s : Stats) : Stats := { s with hits := 0, misses := 10 }\n" ++
          "#eval (both (Stats.mk 3 4)).hits\n#eval (both (Stats.mk 3 4)).misses\n" ++
          "structure Inner where\n  x : Nat\nstructure Outer where\n  inner : Inner\n  n : Nat\n" ++
          "def nest (o : Outer) : Outer := { o with inner := { o.inner with x := 1 }, n := 2 }\n" ++
          "#eval (nest (Outer.mk (Inner.mk 7) 9)).inner.x\n#eval (nest (Outer.mk (Inner.mk 7) 9)).n\n" ++
          "structure Box (A : Type) where\n  val : A\n  tag : Nat\n" ++
          "def retag {A : Type} (b : Box A) (n : Nat) : Box A := { b with tag := n }\n" ++
          "#eval (retag (Box.mk Bool.true 1) 9).tag\n" ++
          "def keeps (s : Stats) : (bump s).misses = s.misses := rfl")
          ["4", "4", "0", "10", "1", "2", "9"] },
    -- (21u) `#eval` prints through `Repr`, and `import Int` promises the numeral form
    -- (`lib/Int.wiz`'s doc block: `#eval (-5 : Int)` is `-5`); the instance lives there.
    { name := "`#eval` prints an Int as a numeral after just `import Int`", run := fun _ =>
        okLibs ("import Prelude\nimport Int\n#eval (-5 : Int)\n#eval ((3 : Int) * 4)\n")
          ["-5", "12"] },
    { name := "structure update: an unknown field, a repeated field, and a non-structure are errors", run := fun _ => do
        failsLibs ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++
          "def f (s : Stats) : Stats := { s with hit := 1 }")
          "Stats has no field 'hit' (its fields are hits, misses)"
        failsLibs ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++
          "def f (s : Stats) : Stats := { s with hits := 1, hits := 2 }")
          "field 'hits' is updated twice"
        failsLibs "import Prelude\ndef f (n : Nat) : Nat := { n with hits := 1 }"
          "structure update needs a value of a structure type" },
    { name := "match_pattern: a definition in pattern position (Lean's `[match_pattern]`)", run := fun _ => do
        -- `attribute [match_pattern] f` lets `f p…` be a pattern: `f`'s body with `p…` for
        -- its parameters (`expandPattern`). Lean needs the same permission; a plain def in
        -- a pattern is refused by both.
        okLibs ("import Deriving\nimport Prelude\ndef pairPat (x y : Nat) : List Nat := [x, y]\n" ++
          "attribute [match_pattern] pairPat\ndef f (xs : List Nat) : Nat := match xs with\n" ++
          "  | pairPat x y => x + y\n  | _ => 0\n#eval f [3, 4]\n#eval f [5, 6, 7]\n")
          ["7", "0"]
        okLibs ("import Deriving\nimport Prelude\ndef nilPat : List Nat := []\nattribute [match_pattern] nilPat\n" ++
          "def g (xs : List Nat) : Nat := match xs with\n  | nilPat => 1\n  | _ => 0\n#eval g []\n#eval g [2]\n")
          ["1", "0"]
        -- the equation form (`def f … | p => …`) goes through the same pattern pass, and a
        -- match_pattern can be nested inside a constructor pattern
        okLibs ("import Deriving\nimport Prelude\ndef pairPat (x y : Nat) : List Nat := [x, y]\n" ++
          "attribute [match_pattern] pairPat\ndef k : List Nat → Nat\n  | pairPat x y => x * 10 + y\n  | _ => 0\n" ++
          "#eval k [3, 4]\ndef nested (xs : List (List Nat)) : Nat := match xs with\n" ++
          "  | List.cons (pairPat a b) _ => a + b\n  | _ => 0\n#eval nested [[5, 6]]\n")
          ["34", "11"]
        failsLibs "import Prelude\ndef add1 (n : Nat) : Nat := n + 1\nattribute [match_pattern] add1"
          "cannot be used as a pattern: its body is not a constructor application"
        failsLibs ("import Prelude\ndef pairPat (x y : Nat) : List Nat := [x, y]\n" ++
          "def f (xs : List Nat) : Nat := match xs with\n  | pairPat x y => x + y\n  | _ => 0")
          "only constructors may be applied in patterns" },
    { name := "deriving DecidableEq: an enumeration and a single-constructor record", run := fun _ =>
        okLibs ("import Deriving\ninductive Status where\n  | pending\n  | completed\n  deriving Text.DecidableEq\n" ++
          "#eval Text.DecidableEq.decide Status.pending Status.pending\n" ++
          "#eval Text.DecidableEq.decide Status.pending Status.completed\n" ++
          "structure Pt where\n  x : Nat\n  y : Bool\n  deriving Text.DecidableEq\n" ++
          "#eval Text.DecidableEq.decide (Pt.mk 1 Bool.true) (Pt.mk 1 Bool.true)\n" ++
          "#eval Text.DecidableEq.decide (Pt.mk 1 Bool.true) (Pt.mk 2 Bool.true)\n" ++
          "#eval Text.DecidableEq.decide (Pt.mk 1 Bool.true) (Pt.mk 1 Bool.false)\n" ++
          "inductive Box (A : Type) where\n  | mk (v : A)\n  deriving Text.DecidableEq\n" ++
          "#eval Text.DecidableEq.decide (Box.mk 7) (Box.mk 7)\n" ++
          "#eval Text.DecidableEq.decide (Option.some 2) (Option.some 2)\n" ++
          "#eval Text.DecidableEq.decide (List.cons 1 List.nil) (List.cons 2 List.nil)\n" ++
          "def cmp (a b : Status) : Bool := Text.DecidableEq.decide a b")
          [ ".true", ".false", ".true", ".false", ".false", ".true", ".true", ".false"] },
    -- (a tuple literal in inference position) The kernel cannot infer the type of a pair,
    -- only check one against a `Σ`, and the projection (`(a, b).2`) infers its scrutinee:
    -- `inferTuple` now writes the `ann` the self-hosted frontend already wrote, so the
    -- term is one the kernel can check at all. The sorts pass then fills the sorts inside
    -- it: the elaborator wraps a lambda it *infers* in `ann … (Π … ⟨hole, hole⟩)`
    -- (`term.fun`), and the pass never descended into the pair, so that hole reached the
    -- kernel ("a Π/Σ/ULift in … without its sorts") before the pair's own missing
    -- annotation could be reported. The helper spelling is the control: checked against a
    -- declared `Σ`, the pair is built without either `ann`, which is why the same law was
    -- accepted through a `toStore` helper (`lib/Optic.wiz`'s GetPut, spelled inline).
    { name := "a projected tuple literal: checked at all, and with the sorts inside it (the inline store law)", run := fun _ =>
        okLibs ("import Prelude\n" ++
          "def projPair (n : Nat) : Nat := (n, n).2\n" ++
          "def proj (n : Nat) : Nat := (n, fun x => x).2 n\n" ++
          "def Store (A S : Type) : Type := A × (A → S)\n" ++
          "def toStore (n : Nat) : Store Nat Nat := (n, fun x => x)\n" ++
          "def projViaHelper (n : Nat) : Nat := (toStore n).2 n\n" ++
          "def P : Prop := (n : Nat) → (n, fun x => x).2 n = n\n" ++
          "def p : P := fun n => rfl") },
    -- `match h : e with`: the equation in an inferred match, and in a tactic's goal
    { name := "the equation of a match is a tactic hypothesis", run := fun _ =>
        okLib "import Prelude
def isZero (n : Nat) : Bool := match n with
  | 0 => .true
  | _ => .false
def f (b : Bool) : Bool := match b with
  | .true => .true
  | .false => .false
def g (n : Nat) : Bool := f (isZero n)
def gEq (n : Nat) : g n = isZero n :=
  match h : isZero n with
  | .true => by unfold g; rw h; rfl
  | .false => by unfold g; rw h; rfl
" },
    { name := "a named match can be inferred", run := fun _ =>
        okLib "import Prelude
def inferred (n : Nat) :=
  match h : n with
  | 0 => Nat.zero
  | _ => Nat.succ Nat.zero
def usesInferred (n : Nat) : Nat := inferred n
" },
    { name := "a match cannot name its equation twice (the second name is reported)", run := fun _ =>
        fails "inductive Nat where\n  | zero\n  | succ (n : Nat)\n\ndef d (n m : Nat) : Nat :=\n  match h : n, h : m with\n  | _, _ => .zero\n"
          "6:16: error: the equation hypothesis 'h' is named twice" },
    { name := "the equation's name belongs before the scrutinee, not in a pattern", run := fun _ =>
        fails "inductive Nat where\n  | zero\n  | succ (n : Nat)\n\ndef d (n : Nat) : Nat :=\n  match h : n with\n  | h : .zero => .zero\n  | _ => .zero\n"
          "7:5: error: a pattern is expected here" },
    -- (B1) term elaborators: `[term_elab k] f` runs `f : TermElab` on the term syntax
    -- `k` in `check` (the expected type) and in `infer` (a fresh type metavariable). The
    -- registration lives in a library module, as a tactic or a macro does.
    { name := "term_elab: a library's handler elaborates its syntax in check and infer", run := fun _ => do
        let loader ← libLoader
        let demo := termElabDemo
        let src := "import Demo\n#check (τ : Nat)\n#check τ\n"
        let s := runFrontend (R := ZeroOneMany) src
          { loader := fun m => if m == "Demo" then some demo else loader m, trustedModule := Tests.libModule }
        let errs := (s.messages.filter (·.severity == .error)).map (·.render src)
        unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
        checkEq (repr ["0 : Nat", "0 : Nat"]).pretty
          (repr (s.messages.toList.map (·.text))).pretty },
    { name := "protected syntax: `import` cannot be taken by a `command` rule or kind", run := fun _ => do
        -- The header is parsed before any module is loaded, so an importer must be readable
        -- without already having elaborated its dependencies. A `command` rule that starts
        -- with `import`, or one that names the `command.import` kind, would break that; the
        -- mechanism is `ParserTables.protectedTokens`/`protectedKinds`, and `import` is its
        -- first user (`Wiz/Parser/Builtin.lean`).
        -- (`import` is also a RESERVED token, so a rule cannot even be written with it: the parser
        -- rejects the word before `addSyntax` runs. The protected-KIND check is what a rule can
        -- still try to take, and that is the assertion below.)
        failsLib "import Prelude\nsyntax \"import\" ident : command\ndef t := 1" "is a keyword"
        -- `import` is reserved, so `(name := import)` cannot be written at all; an extension
        -- can still build the `command.syntax` node whose name is that identifier (the same
        -- way a command macro builds a `command.import` node), so hand `addSyntax` the node
        -- the parser would have produced: the protected KIND is what it must refuse.
        let atom (v : String) : Wiz.Syntax :=
          Wiz.Syntax.node {} "stx.atom" #[Wiz.Syntax.node {} "str" #[.atom {} v]]
        let nameOpt := Wiz.Syntax.node {} "stxName"
          #[.atom {} "(", .atom {} "name", .atom {} ":=", .ident {} "import", .atom {} ")"]
        let cmd : Wiz.Syntax := Wiz.Syntax.node {} "command.syntax" #[
          .atom {} "syntax", Wiz.Syntax.mkNull #[], nameOpt, Wiz.Syntax.mkNull #[],
          Wiz.Syntax.node {} "stx" #[atom "foo"], .atom {} ":", .ident {} "command"]
        match Wiz.addSyntax Wiz.Builtin.tables cmd with
        | .ok _ => throw (IO.userError "a syntax rule took the protected kind command.import")
        | .error e => check ((e.splitOn "is protected").length > 1) e
        -- a rule that merely *mentions* the word elsewhere is not affected
        okLib ("import Prelude\nsyntax \"x\" ident \"import\" : command\ndef t := 1") },
    { name := "term_elab: `local attribute` is visible in its module and gone outside it", run := fun _ => do
        -- Lean's `term_elab` extension is a `ScopedEnvExtension`, so a `local` registration is
        -- visible only in the module that made it. Wiz refused `local` outright ("only a no-op
        -- attribute can be `local`"), and `endModule` had no list to truncate.
        let body : String := "def h : TermElab := fun stx => do\n" ++
          "  g ← TacticM.mainGoal;\n  TacticM.assign g (Expr.const \"Nat.zero\")"
        let demo := "import Prelude\nimport Deriving\nsyntax \"τ\" : term\n" ++ body ++
          "\nattribute [term_elab term.τ] h"
        let loc := "import Prelude\nimport Deriving\nsyntax \"σ\" : term\n" ++ body ++
          "\nlocal attribute [term_elab term.σ] h\ndef inside : Nat := σ"
        let run (src : String) : IO (List String × List String) := do
          let base ← Tests.libLoader
          let ld := fun m => if m == "Demo" then some demo
                             else if m == "Loc" then some loc else base m
          let s := runFrontend (R := ZeroOneMany) src { loader := ld, trustedModule := Tests.libModule }
          pure ((s.messages.filter (·.severity == .error)).map (·.render src) |>.toList,
                (s.messages.filter (·.severity != .error)).map (·.text) |>.toList)
        -- the registration is legal in its own module, and the term elaborates there
        let (e1, i1) ← run "import Loc\n#eval Loc.inside"
        unless e1.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate e1}")
        checkEq (repr i1).pretty (repr ["0"]).pretty
        -- an importer keeps the syntax (`syntax` is not local) but not the registration
        let (e2, _) ← run "import Loc\ndef after : Nat := σ"
        unless e2.length == 1 do
          throw (IO.userError s!"expected one error, got {e2.length}: {e2}")
        unless (e2.head!.splitOn "the syntax term.σ has no meaning").length > 1 do
          throw (IO.userError s!"wrong error: {e2.head!}")
        -- contrast: a plain registration IS replayed by the importer, so the drop above is the
        -- `local` and not the import mechanism
        let (e3, i3) ← run "import Demo\ndef t : Nat := τ\n#eval t"
        unless e3.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate e3}")
        checkEq (repr i3).pretty (repr ["0"]).pretty },
    { name := "term_elab: one kind holds a LIST of elaborators, newest first, and one may decline", run := fun _ => do
        -- Lean's `termElabAttribute` is a `KeyedDeclsAttribute`: a list per node kind, and
        -- `elabUsingElabFnsAux` tries them in order, restoring the state on `unsupportedSyntax`
        -- only. Wiz kept ONE name per kind, so a second registration silently replaced the
        -- first and there was no way to write a fallback.
        let zero : String := "g ← TacticM.mainGoal;\n  TacticM.assign g (Expr.const \"Nat.zero\")"
        let base : String := "import Prelude\nsyntax \"τ\" : term\nsyntax \"β\" : term\n" ++
          "def old : TermElab := fun stx => do\n  " ++ zero ++ "\n" ++
          "def fresh : TermElab := fun stx => do\n  TacticM.unsupportedSyntax \"fresh: not mine\"\n" ++
          "def b1 : TermElab := fun stx => do\n  " ++ zero ++ "\n" ++
          "def b2 : TermElab := fun stx => do\n  g ← TacticM.mainGoal;\n" ++
          "  TacticM.assign g (Expr.const \"Bool.true\")"
        -- (1) `old` survives the later registration for the SAME kind: with one slot per kind
        -- it would be gone and `τ` unhandled. The declinature is what reaches it.
        okLib (base ++ "\nattribute [term_elab term.τ] old\nattribute [term_elab term.τ] fresh\n" ++
          "def t : Nat := τ\n#term t") ["0"]
        -- (2) the NEWEST registration is tried first: `b2` assigns a `Bool` where a `Nat` is
        -- expected, so its failure is what the declaration reports
        failsLib (base ++ "\nattribute [term_elab term.β] b1\nattribute [term_elab term.β] b2\n" ++
          "def u : Nat := β") "type mismatch"
        -- (3) a real failure is not a declinature: it stops the search rather than falling
        -- through to `old` (which would have made `τ` elaborate), so the error is `b2`'s
        failsLib (base ++ "\nattribute [term_elab term.τ] old\nattribute [term_elab term.τ] b2\n" ++
          "def t : Nat := τ") "type mismatch" },
    { name := "term_elab: the handler's term is still checked against the expected type", run := fun _ =>
        failsLib ("import Prelude\nsyntax \"τ\" : term\n" ++
          "def tauElab : TermElab := fun stx => do\n  g ← TacticM.mainGoal;\n  TacticM.assign g (Expr.const \"Nat.zero\")\n" ++
          "attribute [term_elab term.τ] tauElab\ndef bad : Bool := τ\n") "type mismatch" },
    { name := "term_elab: another user syntax kind is still unhandled", run := fun _ =>
        failsLib "import Prelude\nsyntax \"σ\" : term\ndef f : Nat := σ\n"
          "the syntax term.σ has no meaning" },
    -- the registration is not cacheable, so a warm cache re-runs it: a command added after
    -- the cached prefix still sees the handler (a cache `Effect` field would be needed if
    -- `attribute` were cacheable; it is not)
    { name := "term_elab: a warm cache re-runs the registration for a later command", run := fun _ => do
        let loader ← libLoader
        let demo := termElabDemo
        let init : CommandState ZeroOneMany :=
          { loader := fun m => if m == "Demo" then some demo else loader m, trustedModule := Tests.libModule }
        let src1 := "import Demo\ndef x : Nat := τ\n"
        let src2 := src1 ++ "#check (τ : Nat)\n"
        let dir ← IO.FS.createTempDir
        let (s1, _) ← Cache.elaborateCached (some dir) [] src1 init 0
        let errs1 := (s1.messages.filter (·.severity == .error)).map (·.render src1)
        unless errs1.isEmpty do throw (IO.userError s!"unexpected errors (cold):\n{"\n".intercalate errs1.toList}")
        let (s2, _) ← Cache.elaborateCached (some dir) [] src2 init 0
        let errs2 := (s2.messages.filter (·.severity == .error)).map (·.render src2)
        unless errs2.isEmpty do throw (IO.userError s!"unexpected errors (warm):\n{"\n".intercalate errs2.toList}")
        checkEq (repr ["0 : Nat"]).pretty (repr (s2.messages.toList.map (·.text))).pretty },
    -- (B1) the fallback spellings, before any `builtin unit := …`: the kernel formers
    -- keep the names they had (the data table is an override, not a new requirement)
    { name := "the kernel formers keep their spellings when no key is registered", run := fun _ =>
        okLib "import Prelude\n#check Unit\n#check Empty\n#check Qty\n#check Size\n#check True\n#check False\n#check Unit.{2}"
          ["Unit : Type", "Empty : Type", "Qty : Type", "Size : Type", "True : Prop", "False : Prop",
           "Unit.{2} : Type 1"] },
    -- (B1) the data-primitive spellings are data: the kernel formers stay, and `builtin`
    -- gives them a new spelling (the pretty printer follows the table)
    { name := "builtin unit/empty/qty/size: the former's spelling is data", run := fun _ =>
        ok ("builtin unit := MyUnit\nbuiltin empty := MyEmpty\nbuiltin qty := MyQty\nbuiltin size := MySize\n" ++
            "#check (() : MyUnit)\n#check MyUnit\n#check MyEmpty\n#check MyQty\n#check MySize")
          ["() : MyUnit", "MyUnit : Type", "MyEmpty : Type", "MyQty : Type", "MySize : Type"] },
    -- a string literal is `String.mk (List MyChar)`: `builtin char` and `builtin list`
    -- decide the character and list types, and `builtin string` the result type. No
    -- Prelude: the module is its own data-primitive layer.
    { name := "builtin char/list: a string literal uses the registered data primitives", run := fun _ => do
        let src := "inductive Nat where\n  | zero\n  | succ (n : Nat)\n" ++
          "builtin nat := Nat\nbuiltin nat.zero := Nat.zero\nbuiltin nat.succ := Nat.succ\n" ++
          "inductive List (A : Type) where\n  | nil\n  | cons (head : A) (tail : List A)\n" ++
          "builtin list := List\n" ++
          "inductive MyChar where\n  | mk (val : Nat)\n" ++
          "builtin char := MyChar\n" ++
          "inductive String where\n  | mk (data : List MyChar)\n" ++
          "builtin string := String\n" ++
          "def s : String := \"AB\"\n" ++
          "def sEq : s = String.mk (List.cons (MyChar.mk 65) (List.cons (MyChar.mk 66) List.nil)) := rfl\n"
        let errs := errors src
        unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}") },
    { name := "builtin char: a string type that takes another list reports it at the literal", run := fun _ => do
        let src := "inductive Nat where\n  | zero\n  | succ (n : Nat)\n" ++
          "builtin nat := Nat\nbuiltin nat.zero := Nat.zero\nbuiltin nat.succ := Nat.succ\n" ++
          "inductive List (A : Type) where\n  | nil\n  | cons (head : A) (tail : List A)\n" ++
          "inductive MyChar where\n  | mk (val : Nat)\n" ++
          "builtin char := MyChar\n" ++
          "inductive Char where\n  | mk (val : Nat)\n" ++
          "inductive String where\n  | mk (data : List Char)\n" ++
          "builtin string := String\n" ++
          "def s : String := \"A\"\n"
        let errs := errors src
        unless errs.size == 1 do throw (IO.userError s!"expected one error, got {errs.size}: {errs}")
        unless (errs[0]!.splitOn "builtin char").length > 1 do
          throw (IO.userError s!"the error does not name the primitives:\n{errs[0]!}") }
  ]

builtin_initialize registerGroup group

end Tests.Elab
