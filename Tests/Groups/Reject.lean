import Tests.Reject

open Wiz
open Tests.Reject

/-!
# `reject`: programs the elaborator must turn down

A corpus of negative programs: universe and level escapes, `Sort` misuse, instance
problems, ill-typed `implemented_by`, non-structural recursion, missing patterns,
quantity violations, foreign-function mistakes, duplicate declarations, malformed
attributes, bad `deriving`, and private/opaque-type escapes. Each case names the
diagnostic's stable code (or that it has none yet) and the source text its span covers,
and `wiz check` must exit nonzero — see `Tests/Reject.lean`. The `accept:` cases are
neighbours that must stay accepted, so the corpus cannot be gamed by over-rejection; the
`xfail:` cases are programs that should be rejected but are not (a `Tests.note` records
why, and the case fails once the elaborator rejects them).

`lake test -- '=reject'` runs the group. The last cases run the experimental kernel flags
(`--predicative-prop`, `--strict-privacy`) through the command line: they assert the
verdict *and* the message, because the flag (not a `Globals` field) is what is under test.
-/

namespace Tests.RejectGroup

def prelude : String := "import Prelude\n"

def classPrelude : String := prelude ++
  "class Inhabited (A : Type) where\n  default : A\n" ++
  "instance : Inhabited Nat := Inhabited.mk 0\n" ++
  "instance {A : Type} [Inhabited A] : Inhabited (List A) where\n" ++
  "  default := List.cons Inhabited.default List.nil\n"

def streamPrelude : String := prelude ++
  "coinductive Stream (A : Type) where\n  head : A\n  tail : Stream A\n"

/-- A module with every kind of private name: a definition, a constructor and a type,
a structure's constructor and a field, and a structure. -/
def privMod : String := "import Prelude\nprivate def secret : Nat := 42\ndef reveal : Nat := secret\n" ++
  "structure Pos (A : Type) where\n  private mk ::\n  val : A\n" ++
  "def Pos.one : Pos Nat := Pos.mk 1\n" ++
  "private structure Hidden where\n  x : Nat\n" ++
  "inductive Tok where\n  | num (n : Nat)\n  | private secret (n : Nat)\n" ++
  "def Tok.hide (n : Nat) : Tok := Tok.secret n\n" ++
  "def Tok.value (t : Tok) : Nat := match t with\n" ++
  "  | .num n => n\n  | .secret n => Nat.add n 100\n" ++
  "private inductive Color where\n  | red\n  | blue\n" ++
  "def fav : Color := .red\n"

def group : Group where
  name := "reject"
  exercise := "negative corpus: soundness starts at rejection"
  parallel := true
  cases := [
    -- universe and level escapes
    rejected "universe: Type : Type" "def X : Type := Type\n"
      (some "type-mismatch") "Type" "type mismatch" (cli := true),
    rejected "universe: a Type-indexed Π is not small"
      "def T : Type := (A : Type) → A\n"
      (some "type-mismatch") "(A : Type) → A" "type mismatch",
    rejected "universe: Prop := Type" "def X : Prop := Type\n"
      (some "type-mismatch") "Type" "type mismatch",
    rejected "universe: unknown level parameter" "def f (A : Type u) : Type u := A\n"
      none "u" "unknown universe level",
    rejected "universe: too many explicit levels"
      "def id.{u} {A : Sort u} (x : A) : A := x\ndef t := id.{0, 1}\n"
      none "id.{0, 1}" "universe parameters",
    rejected "universe: unsolved level"
      "def id.{u} {A : Sort u} (x : A) : A := x\ndef t := @id\n"
      (some "unsolved-level") "@id" "could not infer",
    rejected "universe: duplicate level parameter"
      "def f.{u, u} (A : Type u) : Type u := A\n"
      (some "kernel-rejected") "def f.{u, u}" "duplicate universe level",
    accepted "accept: a Π into Type is one level up"
      "def f : Type 1 := (A : Type) → A\n" (cli := true),
    accepted "accept: Sort 0 is Prop, a Type" "def X : Type := Sort 0\n",
    accepted "accept: an inferred level at use"
      "def id.{u} {A : Sort u} (x : A) : A := x\ndef t (A : Type 3) (a : A) : A := id a\n",

    -- Sort misuse
    rejected "sort: a Prop-valued variable where a type is expected"
      "def f (A : Sort 0) : A := A\n"
      (some "type-mismatch") "A" "type mismatch",
    rejected "sort: a term where a type is expected"
      (prelude ++ "def f (x : 3) : Nat := x\n")
      (some "type-expected") "3" "type expected" (cli := true),
    rejected "sort: Prop is not a large Π" "def f : Prop := (A : Type) → A\n"
      (some "type-mismatch") "(A : Type) → A" "type mismatch",
    accepted "accept: Prop is impredicative"
      "def True : Prop := (P : Prop) → P → P\ndef trivial : True := fun P p => p\n",

    -- instances
    rejected "instance: missing instance" (classPrelude ++ "def s : String := Inhabited.default\n")
      none "Inhabited.default" "failed to synthesize an instance of Inhabited String" (cli := true),
    rejected "instance: of a non-class" (prelude ++ "instance : Nat := 0\n")
      (some "unknown-class") "instance : Nat := 0" "not a class",
    rejected "instance: a cycle is tabulated, not followed"
      (prelude ++ "class Loop (A : Type) where\n  x : A\n" ++
       "instance {A : Type} [Loop A] : Loop A := Loop.mk Loop.x\n#term (Loop.x : Nat)\n")
      none "Loop.x" "failed to synthesize an instance of Loop Nat",
    rejected "instance: missing field"
      (prelude ++ "class C (A : Type) where\n  x : A\n  y : Nat\n" ++
       "instance : C Nat where\n  x := 1\n")
      (some "missing-field") "instance : C Nat where\n  x := 1" "missing field y",
    rejected "instance: unknown field"
      (prelude ++ "class C (A : Type) where\n  x : A\n" ++
       "instance : C Nat where\n  bogus := 1\n")
      (some "no-such-field") "instance : C Nat where\n  bogus := 1" "has no field bogus",
    rejected "instance: a definition is not a class"
      (prelude ++ "def D : Type := Nat\ninstance : D := 0\n")
      (some "unknown-class") "instance : D := 0" "is not a class",
    rejected "instance: a field has the wrong type"
      (prelude ++ "class C (A : Type) where\n  x : A\n" ++
       "instance : C Nat where\n  x := Bool.true\n")
      (some "type-mismatch") "Bool.true" "type mismatch",
    rejected "instance: a field given twice"
      (prelude ++ "class C (A : Type) where\n  x : A\n" ++
       "instance : C Nat where\n  x := 1\n  x := 2\n")
      (some "named-argument") "x := 2" "already given",
    accepted "accept: a later instance wins"
      (prelude ++ "class Inhabited (A : Type) where\n  default : A\n" ++
       "instance : Inhabited Nat := Inhabited.mk 1\ninstance : Inhabited Nat := Inhabited.mk 2\n" ++
       "#term (Inhabited.default : Nat)\n") (cli := true),
    accepted "accept: a complete instance"
      (prelude ++ "class C (A : Type) where\n  x : A\n  y : Nat\n" ++
       "instance : C Nat where\n  x := 1\n  y := 2\n"),

    -- implemented_by
    rejected "implemented_by: the implementation has the wrong type"
      (prelude ++ "def f (n : Nat) : Nat := n\ndef g (b : Bool) : Nat := 0\n" ++
       "attribute [implemented_by g] f\n")
      none "g" "can't implement f" (cli := true),
    rejected "implemented_by: unknown implementation"
      (prelude ++ "def f (n : Nat) : Nat := n\nattribute [implemented_by nope] f\n")
      (some "unknown-declaration") "nope" "unknown declaration",
    rejected "implemented_by: itself"
      (prelude ++ "def f (n : Nat) : Nat := n\nattribute [implemented_by f] f\n")
      none "f" "implemented by itself",
    rejected "implemented_by: different universe parameters"
      (prelude ++ "def f.{u} (A : Type u) (a : A) : A := a\n" ++
       "def g.{u, v} (A : Type u) (B : Type v) (a : A) : A := a\n" ++
       "attribute [implemented_by g] f\n")
      none "g" "universe parameters",
    rejected "implemented_by: a result with no runtime content"
      (prelude ++ "def f (n : Nat) : Unit := ()\ndef g (n : Nat) : Unit := ()\n" ++
       "attribute [implemented_by g] f\n")
      none "f" "no runtime content",
    rejected "implemented_by: a builtin already has one"
      (prelude ++ "def g (m n : Nat) : Nat := m\nattribute [implemented_by g] Nat.add\n")
      none "Nat.add" "already has an implementation",
    accepted "accept: a well-typed implementation"
      (prelude ++ "def f (n : Nat) : Nat := n\ndef g (n : Nat) : Nat := Nat.succ n\n" ++
       "attribute [implemented_by g] f\n#term f 3\n"),

    -- non-structural recursion
    rejected "recursion: not structural" "import Prelude\ndef f : Nat → Nat\n  | n => f n\n"
      (some "not-structural") "f n" "not structurally smaller" (cli := true),
    rejected "recursion: on a rebuilt argument"
      "import Prelude\ndef f : Nat → Nat\n  | .zero => 0\n  | .succ n => f (Nat.succ n)\n"
      (some "not-structural") "f (Nat.succ n)" "not a recursive field",
    rejected "recursion: without equations"
      "import Prelude\ndef f (g : Nat → Nat) : Nat := f g\n"
      (some "recursive-without-equations") "f" "without equations",
    rejected "recursion: a local variable shadows the definition"
      "import Prelude\ndef f : Nat → Nat\n  | n => let f := n; f\n"
      (some "not-structural") "let f := n; f" "rename a local variable",
    rejected "recursion: a parameter shadows the definition"
      "import Prelude\ndef f (f : Nat) : Nat → Nat\n  | .zero => f\n  | .succ n => f n\n"
      (some "not-structural") "f" "rename a local variable",
    accepted "accept: structural recursion through a list"
      "import Prelude\ndef len : List Nat → Nat\n  | .nil => 0\n  | .cons _ xs => Nat.succ (len xs)\n#term len (.cons 1 (.cons 2 .nil))\n" (cli := true),
    accepted "accept: an explicit partial definition"
      "import Prelude\npartial def f : Nat → Nat\n  | n => f n\n",
    accepted "accept: a mutual block is general recursion"
      ("import Prelude\nmutual\ndef f : Nat → Nat\n  | n => g n\n" ++
       "def g : Nat → Nat\n  | n => f n\nend\n#check f\n"),

    -- the cons notation: `::` is `List.cons`, whose tail must be a list
    rejected "cons: the tail of `1 :: 2` is not a list"
      (prelude ++ "def bad : List Nat := 1 :: 2\n")
      none "2" "failed to synthesize an instance of OfNat (List Nat) 2",
    rejected "cons: `1 :: (2 : Nat)` has a Nat tail"
      (prelude ++ "def bad : List Nat := 1 :: (2 : Nat)\n")
      (some "type-mismatch") "(2 : Nat)" "type mismatch",

    -- missing coverage
    rejected "coverage: match misses a constructor"
      "import Prelude\ndef f (b : Bool) : Nat := match b with\n  | .true => 1\n"
      (some "missing-case") "match b with\n  | .true => 1" "missing case for constructor false" (cli := true),
    rejected "coverage: equations miss a constructor"
      "import Prelude\ndef f : Bool → Nat\n  | .true => 1\n"
      (some "missing-case") "def f : Bool → Nat\n  | .true => 1" "missing case for constructor false",
    rejected "coverage: a copattern misses an observation"
      (streamPrelude ++ "def ones : Stream Nat\n  | .head => 1\n")
      (some "missing-copattern") "def ones : Stream Nat\n  | .head => 1" "missing copattern .tail",
    accepted "accept: a catch-all covers the rest"
      "import Prelude\ndef f (b : Bool) : Nat := match b with\n  | .true => 1\n  | _ => 0\n",
    accepted "accept: complete equations"
      "import Prelude\ndef f : Bool → Nat\n  | .true => 1\n  | .false => 0\n#term f .true\n",

    -- quantities
    rejected "quantity: a linear value is used twice"
      "import Prelude\ndef dup {A : Type} (1 x : A) : A × A := (x, x)\n"
      (some "quantity") "def dup" "used ω" (cli := true),
    rejected "quantity: a linear value is dropped"
      "import Prelude\ndef lose {A : Type} (1 x : A) : Unit := ()\n"
      (some "quantity") "def lose" "used 0",
    xfail "quantity: a linear value captured by an unrestricted closure"
      "import Prelude\ndef bad {A : Type} (1 x : A) : Unit → A := fun _ => x\n"
      "the closure's type is unrestricted, so it may be duplicated while the captured variable is linear; dropping it (`fun _ => ()`) is rejected, and `two (bad x)` is caught, but the definition is accepted",
    rejected "quantity: duplicating a closure that captured a linear value"
      ("import Prelude\ndef bad {A : Type} (1 x : A) : Unit → A := fun _ => x\n" ++
       "def app2 {A : Type} (f : Unit → A) : A × A := (f (), f ())\n" ++
       "def exploit {A : Type} (1 x : A) : A × A := app2 (bad x)\n")
      (some "quantity") "def exploit" "used ω",
    rejected "quantity: an erased value is used at run time"
      "import Prelude\ndef leak {A : Type} (0 x : A) : A := x\n"
      (some "quantity") "def leak" "used 1",
    rejected "quantity: a binder's quantity differs from the type"
      "import Prelude\ndef f : (1 x : Type) → Type := fun (ω x) => x\n"
      (some "binder-mismatch") "x" "binder quantity",
    rejected "quantity: a projection drops a linear component"
      "import Prelude\ndef bad {A : Type} (1 p : A × Nat) : A := p.1\n"
      (some "quantity") "def bad" "cannot project p.1",
    accepted "accept: a linear pair taken apart with let 1"
      ("import Prelude\ndef ok {A : Type} (1 p : A × Nat) : A × Nat :=\n" ++
       "  let 1 (a, b) := p; (a, b)\n"),
    accepted "accept: unrestricted values may be duplicated"
      "import Prelude\ndef ok {A : Type} (x : A) : A × A := (x, x)\n",

    -- foreign functions
    rejected "ffi: a pure foreign result with no runtime content"
      (prelude ++ "extern \"f\" f : Nat → Unit\n")
      none "extern \"f\" f : Nat → Unit" "result must carry" (cli := true),
    rejected "ffi: a foreign argument of an unknown type"
      (prelude ++ "extern \"f\" f : Foo → Nat\n")
      (some "unknown-identifier") "Foo" "unknown identifier",
    rejected "ffi: a foreign function called with too many arguments"
      ("import Prelude\nextern \"strlen\" (header := \"string.h\") strlen : String → Nat\n" ++
       "#check strlen \"a\" \"b\"\n")
      (some "wrong-argument-count") "strlen" "function expected",
    rejected "ffi: glue returns the wrong type"
      (prelude ++ "glue bad (n : Nat) : String := \"return n + 1;\"\n")
      none "\"return n + 1;\"" "expected a string",
    rejected "ffi: glue dereferences a pointer"
      (prelude ++ "glue bad (n : Nat) : Nat := \"return *n;\"\n")
      none "\"return *n;\"" "pointer dereference",
    rejected "ffi: glue calls a function it did not bind"
      (prelude ++ "glue bad (n : Nat) : Nat := \"return system(n);\"\n")
      none "\"return system(n);\"" "unknown C function",
    rejected "ffi: a foreign name declared twice"
      (prelude ++ "extern \"f\" f : Nat → Nat\nextern \"f\" f : Nat → Nat\n")
      (some "duplicate-declaration") "f" "already been declared",
    rejected "ffi: a foreign type declared twice"
      (prelude ++ "foreign_type F\nforeign_type F\n")
      (some "kernel-rejected") "foreign_type F" "already been declared",
    accepted "accept: a well-typed extern"
      ("import Prelude\nimport IO\n" ++
       "extern \"strlen\" (header := \"string.h\") strlen : String → Nat\n") (cli := true),
    accepted "accept: a callback parameter"
      (prelude ++ "extern \"f\" f : (Nat → Nat) → Nat\n"),

    -- duplicate declarations, attributes, builtins
    rejected "declaration: a name declared twice"
      (prelude ++ "def f : Nat := 1\ndef f : Nat := 2\n")
      (some "duplicate-declaration") "f" "already been declared" (cli := true),
    rejected "declaration: a constructor declared twice"
      (prelude ++ "inductive X where\n  | x\n  | x\n")
      (some "duplicate-constructor") "x" "declared twice",
    -- (diagnostics) the cascade guard: a declaration that failed is not later reported as
    -- an unknown identifier. One root error (`type-mismatch` at `Bool.true`); the use of
    -- the failed name says which declaration failed and where, and a use of *that* failing
    -- declaration says the same about it. The record is part of the command's effect, so a
    -- warm run (a re-read of the failing commands from the cache) says it too.
    { name := "diagnostics: a failed declaration is not an unknown identifier (cold and warm cache)"
      run := fun _ => do
        let src := prelude ++ "def broken : Nat := Bool.true\ndef uses : Nat := broken\n"
        let described (s : CommandState ZeroOneMany) : String :=
          "\n".intercalate ((s.messages.filter (·.severity == .error)).toList.map (describe src))
        let checkRun (what : String) (s : CommandState ZeroOneMany) (declAt : String) : IO Unit := do
          let errs := s.messages.filter (·.severity == .error)
          unless (errs.filter (·.code == "type-mismatch")).size == 1 do
            throw (IO.userError s!"{what}: expected exactly one root `type-mismatch`{described s}")
          let unknown := errs.filter fun m => m.text.contains "unknown identifier"
          unless unknown.isEmpty do
            throw (IO.userError s!"{what}: a name the file declares is reported as unknown{described s}")
          let named := errs.any fun m =>
            m.code == "failed-declaration" && m.text.contains "'broken' failed to elaborate" &&
            m.text.contains s!"at {declAt}" && spanPointsAt src m "broken"
          unless named do
            throw (IO.userError s!"{what}: no `failed-declaration` at `broken`, naming its declaration at {declAt}{described s}")
        let s ← frontend src
        checkRun "cold" s "2:1"
        -- a warm run: `broken` and `uses` are replayed from the cache, and `uses2` is new
        -- (it may only say "'uses' failed to elaborate" if the failing command's record
        -- was replayed with it)
        let src2 := src ++ "def uses2 : Nat := Nat.succ uses\n"
        let s2 ← frontend src2
        checkRun "warm" s2 "2:1"
        let namesUses := s2.messages.any fun m =>
          m.code == "failed-declaration" && m.text.contains "'uses' failed to elaborate" &&
          spanPointsAt src2 m "uses"
        unless namesUses do
          let d := "\n".intercalate ((s2.messages.filter (·.severity == .error)).toList.map (describe src2))
          throw (IO.userError s!"warm: the use of the failed `uses` in `uses2` is not `failed-declaration`{d}")
        cliCheck src [] true },
    -- (diagnostics, P1) a failed *type* explains its constructors/projections: after a
    -- failed `inductive T`, a use of `T.mk` is `failed-declaration` naming `T`, not
    -- `unknown identifier` (the exact-name path is the case above; this is the prefix one).
    { name := "diagnostics: a use of a failed type's constructor is a failed declaration (the prefix lookup)"
      run := fun _ => do
        let src := prelude ++ "inductive T where\n  | mk : Nat\ndef u := T.mk\n"
        let s ← frontend src
        let errs := s.messages.filter (·.severity == .error)
        let described := "\n".intercalate (errs.toList.map (describe src))
        let unknown := errs.filter fun m => m.text.contains "unknown identifier"
        unless unknown.isEmpty do
          throw (IO.userError s!"a use of the failed type's constructor is unknown{described}")
        let named := errs.any fun m =>
          m.code == "failed-declaration" && m.text.contains "'T.mk' failed to elaborate" &&
          m.text.contains "its declaration 'T'" && spanPointsAt src m "T.mk"
        unless named do
          throw (IO.userError s!"no `failed-declaration` at `T.mk` naming its type `T`{described}") },
    rejected "attribute: unknown attribute"
      (prelude ++ "def f (n : Nat) : Nat := n\nattribute [bogus] f\n")
      none "bogus" "unknown attribute" (cli := true),
    rejected "attribute: malformed []"
      (prelude ++ "attribute [inline]\n")
      (some "parse-error") "" "expected identifier",
    rejected "attribute: inline of an unknown declaration"
      (prelude ++ "attribute [inline] nope\n")
      (some "unknown-declaration") "nope" "unknown declaration",
    rejected "attribute: a non-macro registered as a macro"
      (prelude ++ "attribute [macro command.def] Nat.add\n")
      none "attribute [macro command.def] Nat.add" "not a macro",
    rejected "attribute: a non-deriver registered as a deriver"
      (prelude ++ "attribute [deriver Nat] Nat.add\n")
      none "attribute [deriver Nat] Nat.add" "not a deriver",
    rejected "attribute: an unknown option"
      (prelude ++ "set_option pp.bogus true\n")
      none "pp.bogus" "unknown option",
    rejected "attribute: local on a definition"
      (prelude ++ "local def x : Nat := 1\n")
      none "local def x : Nat := 1" "can be `local`",
    rejected "builtin: nat.add with the wrong arity"
      ("inductive N where\n  | z\ndef K (a : N) : N := a\nbuiltin nat := N\nbuiltin nat.add := K\n")
      none "builtin nat.add := K" "must take 2 arguments",
    rejected "term_elab: an unknown syntax kind is refused"
      (prelude ++ "def f (stx : Syntax) : TacticM Unit := fun k => Tac.done\n" ++
       "attribute [term_elab term.nope] f\n")
      (some "unknown-syntax") "term.nope" "unknown syntax kind" (cli := true),
    rejected "term_elab: a declaration that is not a TermElab is refused"
      (prelude ++ "syntax \"τ\" : term\nattribute [term_elab term.τ] Nat.zero\n")
      (some "type-mismatch") "attribute [term_elab term.τ] Nat.zero" "is not a term elaborator",
    -- (`local attribute [term_elab …]` is a **scoped** registration now (Lean's
    -- `ScopedEnvExtension`), not a refusal: the old rule was "only a no-op attribute can be
    -- `local`". The scope's end is pinned in `=elab`'s `localTermElabs` case, so this only
    -- checks that the program is accepted.)
    accepted "term_elab: a local registration is accepted (the extension is scoped)"
      (prelude ++ "syntax \"τ\" : term\ndef f (stx : Syntax) : TacticM Unit := fun k => Tac.done\n" ++
       "local attribute [term_elab term.τ] f\n"),

    -- deriving
    rejected "deriving: no deriver for the class"
      (prelude ++ "inductive X where\n  | x\nderiving Frob\n")
      none "Frob" "no deriver for Frob" (cli := true),
    rejected "deriving: an indexed family"
      ("import Deriving\n" ++
       "inductive V (A : Type) : Nat → Type where\n" ++
       "  | nil : V A 0\n" ++
       "  | cons {n : Nat} (x : A) (xs : V A n) : V A (Nat.succ n)\n" ++
       "  deriving Inhabited\n")
      none "Inhabited" "indexed families are not supported",
    rejected "deriving: Inhabited of a recursive type"
      ("import Deriving\ninductive I where\n  | more (i : I)\n  deriving Inhabited\n")
      none "Inhabited" "every constructor of I is recursive",
    accepted "accept: deriving Repr, BEq and Inhabited"
      ("import Deriving\ninductive X where\n  | x\n  | y (n : Nat)\n" ++
       "  deriving Repr, BEq, Inhabited\n#eval Repr.repr (X.y 3)\n") (cli := true),
    accepted "accept: Repr for a mutual family"
      ("import Deriving\nmutual\ninductive Ev where\n  | z\n  | s (o : Od)\n  deriving Repr\n" ++
       "inductive Od where\n  | s (e : Ev)\nend\n"),

    -- private/opaque types
    rejected "opaque: a private constructor cannot be called" "import Priv\ndef x : Tok := Tok.secret 1\n"
      (some "private") "Tok.secret" "is private to module Priv" [("Priv", privMod)] (cli := true),
    rejected "opaque: another module cannot match on the type"
      "import Priv\ndef f (t : Tok) : Nat := match t with\n  | .num n => n\n  | _ => 0\n"
      (some "private") ".num n" "opaque outside module Priv" [("Priv", privMod)],
    rejected "opaque: the recursor is private" "import Priv\ndef f := @Tok.casesOn\n"
      (some "private") "@Tok.casesOn" "is private to module Priv" [("Priv", privMod)],
    rejected "opaque: a private definition" "import Priv\ndef f : Nat := secret\n"
      (some "private") "secret" "is private to module Priv" [("Priv", privMod)],
    rejected "opaque: a private type" "import Priv\ndef f : Color := .red\n"
      (some "private") "Color" "is private to module Priv" [("Priv", privMod)],
    rejected "opaque: a private structure" "import Priv\ndef f : Hidden := Hidden.mk 1\n"
      (some "private") "Hidden" "is private to module Priv" [("Priv", privMod)],
    rejected "opaque: a look-alike does not convert"
      ("import Priv\ninductive Fake where\n  | num (n : Nat)\n  | secret (n : Nat)\n" ++
       "def x : Tok := Fake.secret 1\n")
      (some "type-mismatch") "Fake.secret 1" "type mismatch" [("Priv", privMod)],
    rejected "opaque: a first-order solution cannot forge a private value"
      ("import Priv\nstructure Look (A : Type) where\n  val : A\n" ++
       "inductive G : Look Nat → Type where\n  | mk (l : Look Nat) : G l\n" ++
       "def sel {F : Pos Nat → Type} (p : Pos Nat) (w : F p) : Pos Nat := p\n" ++
       "def forge (x : Look Nat) : Pos Nat := sel _ (G.mk x)\n" ++
       "#term (forge (Look.mk 11)).val\n")
      (some "private") "G.mk x" "hidden outside its module"
      [("Priv", privMod)],
    -- (13b) the message shows the hole, the guess and both types, as a type mismatch does
    rejected "opaque: a forging guess shows the hole, the guess and both types"
      ("import Priv\nstructure Look (A : Type) where\n  val : A\n" ++
       "inductive G : Look Nat → Type where\n  | mk (l : Look Nat) : G l\n" ++
       "def sel {F : Pos Nat → Type} (p : Pos Nat) (w : F p) : Pos Nat := p\n" ++
       "def forge (x : Look Nat) : Pos Nat := sel _ (G.mk x)\n")
      (some "private") "G.mk x" "(implicit argument F)\n  expected: "
      [("Priv", privMod)],
    rejected "opaque: a forging guess names the guess"
      ("import Priv\nstructure Look (A : Type) where\n  val : A\n" ++
       "inductive G : Look Nat → Type where\n  | mk (l : Look Nat) : G l\n" ++
       "def sel {F : Pos Nat → Type} (p : Pos Nat) (w : F p) : Pos Nat := p\n" ++
       "def forge (x : Look Nat) : Pos Nat := sel _ (G.mk x)\n")
      (some "private") "G.mk x" "\n  guess: G\n  its type: "
      [("Priv", privMod)],
    -- (#412) the reason comes first, with the hole named by what it was made for
    rejected "opaque: a forging guess leads with the reason and names the hole"
      ("import Priv\nstructure Look (A : Type) where\n  val : A\n" ++
       "inductive G : Look Nat → Type where\n  | mk (l : Look Nat) : G l\n" ++
       "def sel {F : Pos Nat → Type} (p : Pos Nat) (w : F p) : Pos Nat := p\n" ++
       "def forge (x : Look Nat) : Pos Nat := sel _ (G.mk x)\n")
      (some "private") "G.mk x"
      ("the implicit argument F can't be G: the two types agree only through the definition " ++
       "of Pos (module Priv), hidden outside its module")
      [("Priv", privMod)],
    -- (#412) the free variables are shown by their names (the hole is applied to `x`), not as `#0`
    rejected "opaque: a forging guess names the free variables"
      ("import Priv\nstructure Look (A : Type) where\n  val : A\n" ++
       "inductive G : Look Nat → Type where\n  | mk (l : Look Nat) : G l\n" ++
       "def sel {F : Pos Nat → Type} (p : Pos Nat) (w : F p) : Pos Nat := p\n" ++
       "def forge (x : Look Nat) : Pos Nat := sel _ (G.mk x)\n")
      (some "private") "G.mk x" " x (implicit argument F)\n  expected: Pos Nat → Type\n"
      [("Priv", privMod)],
    accepted "accept: a module's own private names, through its public API (frontend)"
      ("import Priv\ndef x : Nat := Tok.value (Tok.hide 1)\n#term x\n") [("Priv", privMod)],
    -- (the CLI's `modulePrefix`: the imported module's declarations are `Priv.Tok…`)
    acceptedCli "accept: a module's own private names, through its public API (wiz check)"
      ("import Priv\ndef x : Nat := Priv.Tok.value (Priv.Tok.hide 1)\n#term x\n") [("Priv", privMod)],
    rejected "opaque: a first-order solution in equations cannot forge either"
      ("import Priv\nstructure Look (A : Type) where\n  val : A\n" ++
       "inductive G : Look Nat → Type where\n  | mk (l : Look Nat) : G l\n" ++
       "def sel {F : Pos Nat → Type} (p : Pos Nat) (w : F p) : Pos Nat := p\n" ++
       "def forge : Look Nat → Pos Nat\n  | x => sel _ (G.mk x)\n")
      (some "private") "G.mk x" "hidden outside its module"
      [("Priv", privMod)],
    accepted "accept: a first-order solution that uses no opaque shape"
      ("import Priv\nstructure Look (A : Type) where\n  val : A\n" ++
       "inductive G : Look Nat → Type where\n  | mk (l : Look Nat) : G l\n" ++
       "def sel {F : Look Nat → Type} (p : Look Nat) (w : F p) : Look Nat := p\n" ++
       "def forge (x : Look Nat) : Look Nat := sel _ (G.mk x)\n" ++
       "#term (forge (Look.mk 11)).val\n") [("Priv", privMod)] (cli := true),
    -- (#411) where `?F x y := G` is guessed, `?F`'s type is `?A x y → Pos Nat → Type`: the
    -- comparison with `Look Nat → Look Nat → Type` solves `?A` and then fails, so it met a
    -- hole and is not final. It is made again at the end of the declaration, after `q`
    -- has solved `?A := Look Nat`, and the forgery is reported as on the spot (not by the
    -- whole-declaration recheck, whose message starts "a hole solved by shape takes")
    rejected "opaque: a guess compared at the end of the declaration cannot forge either"
      ("import Priv\nstructure Look (A : Type) where\n  val : A\n" ++
       "inductive G : Look Nat → Look Nat → Type where\n  | mk (a b : Look Nat) : G a b\n" ++
       "def sel {A : Type} {F : A → Pos Nat → Type} (a : A) (p : Pos Nat) (w : F a p) (q : A) : Nat := 0\n" ++
       "def forge (x y : Look Nat) : Nat := sel _ _ (G.mk x y) x\n")
      (some "private") "sel"
      ("the implicit argument F can't be G: the two types agree only through the definition " ++
       "of Pos (module Priv), hidden outside its module")
      [("Priv", privMod)],
    -- (#411) its honest neighbour: the comparison meets the holes `?A` and `?b` (`Wrap ?b` is
    -- stuck) where the guess is made, and agrees once `q` and `e` have solved them
    accepted "accept: a guess compared at the end of the declaration that agrees"
      ("import Priv\nstructure Look (A : Type) where\n  val : A\n" ++
       "inductive G : Look Nat → Look Nat → Type where\n  | mk (a b : Look Nat) : G a b\n" ++
       "def Wrap : Bool → Type\n  | .true => Look Nat\n  | .false => Nat\n" ++
       "def sel {A : Type} {b : Bool} {F : A → Wrap b → Type} (a : A) (p : Wrap b) (w : F a p) " ++
       "(q : A) (c : Bool) (e : b = c) : Nat := 0\n" ++
       "def ok (x y : Look Nat) : Nat := sel _ _ (G.mk x y) x .true rfl\n" ++
       "#term ok (Look.mk 1) (Look.mk 2)\n") [("Priv", privMod)],
    rejected "inductive props: large elimination of a non-singleton proposition"
      (prelude ++ "inductive Le : Nat → Nat → Prop where\n  | refl (n : Nat) : Le n n\n  | step {n m : Nat} (h : Le n m) : Le n (.succ m)\n" ++
       "def bad (h : Le 0 0) : Nat := match h with\n  | .refl _ => 0\n  | .step _ => 0\n")
      none ".refl _" "large elimination",
    accepted "accept: singleton elimination of an inductive proposition"
      (prelude ++ "inductive EqP {A : Type} (a : A) : A → Prop where\n  | refl : EqP a a\n" ++
       "def out {A : Type} {a : A} (h : EqP a a) : Nat :=\n  EqP.rec (fun _ _ => Nat) 3 h\n#term out (A := Nat) (a := 0) EqP.refl\n"),
    { name := "modules: two modules declaring one name"
      run := fun _ => do
        let dir ← IO.FS.createTempDir
        let files := [
          ("M/Base.wiz", "inductive Bool where\n  | true\n  | false\n"),
          ("M/A.wiz", "import M.Base\ndef b : Bool := Bool.true\ndef pa : b = Bool.true := refl Bool.true\n"),
          ("M/B.wiz", "import M.Base\ndef b : Bool := Bool.false\ndef pb : b = Bool.false := refl Bool.false\n")]
        for (p, text) in files do
          let f := dir / p
          if let some d := f.parent then IO.FS.createDirAll d
          IO.FS.writeFile f text
        let ms ← Module.loadAll [dir]
        let init : CommandState ZeroOneMany := { loader := fun m => (ms[m]?).map (·.2) }
        let cache ← IO.FS.createTempDir
        let src := "import M.A\nimport M.B\ndef x : Bool := b\n"
        let s := (← Cache.elaborateCached (some cache) [] src init 0).1
        noPanic s.messages
        let clash (s : CommandState ZeroOneMany) : Bool :=
          s.messages.any fun m => m.code == "duplicate-declaration" && m.text.contains "declared by both"
        unless clash s do
          let errs := s.messages.filter (·.severity == .error)
          throw (IO.userError s!"no module-name clash:\n{"\n".intercalate (errs.toList.map (describe src))}")
        let s2 := (← Cache.elaborateCached (some cache) [] src init 0).1
        unless clash s2 do throw (IO.userError "the module-name clash disappeared on a warm cache") },
    -- experimental kernel modes: the flags (not just the `Globals` fields the in-process
    -- tests set), the verdict each changes, and the rendered message
    { name := "kernel mode --predicative-prop: an impredicative Prop is rejected, the same program is accepted without the flag", run := fun _ => do
        let src := "import Prelude\ndef Impr : Prop := (P : Prop) → P → P\n"
        -- impredicative (the default): `(P : Prop) → P → P` is a small proposition
        let some _ ← cliCheckWith [] src [] false | return
        let some out ← cliCheckWith ["--predicative-prop"] src [] true | return
        check (out.contains "Impr: impredicative Π (into Prop over Prop) under predicative Prop")
          s!"the --predicative-prop message changed:\n{out}"
        -- under the flag, a Π whose domain is a variable is still a proposition, and a
        -- declaration's own Π-spine is exempt (`declTypeSpine`: the theorem is never used
        -- as a proof at level 0)
        let okSrc := "import Prelude\ndef f (P : Prop) : Prop := P → P\ndef thm (A : Type) (a : A) : A := a\n"
        discard <| cliCheckWith ["--predicative-prop"] okSrc [] false },
    { name := "kernel mode --strict-privacy: the documented over-rejection class (a proof that quotes an evaluated UIntN)", run := fun _ => do
        -- `hdl/src/Hdl/Mem.wiz` checks normally. With the flag the second check rejects
        -- `Mem.ram1_write_read`: its `rfl` quotes the evaluated `BitVec 1` as
        -- `μ (UIntN.desc 1) …`, which has no name once `UIntN` (a sealed type of another
        -- module) has no definition. This is the "legitimate proof that computes through
        -- a library operation" the documentation says the flag is off for (13b; the file
        -- it names, `Tests/fixtures/feral/lowered/03_get_mut.wiz`, no longer triggers).
        let mem : System.FilePath := System.FilePath.mk "hdl/src/Hdl/Mem.wiz"
        let cache ← corpusCache
        let some _ ← cliRun ["--cache", cache.toString, "-I", "hdl/src"] mem false | return
        let some out ← cliRun ["--strict-privacy", "-I", "hdl/src"] mem true | return
        check (out.contains "Mem.ram1_write_read depends on the definition of UIntN (module Word), which is hidden outside its module")
          s!"the --strict-privacy message changed:\n{out}" },
    { name := "kernel mode --strict-privacy: the first-order forgery it was added for is now rejected without the flag", run := fun _ => do
        -- (13b, `docs/stages/13-language.md`: "this also rejects a forgery that some other
        -- rule left to the kernel"). The only such forgery was the untyped-unification
        -- one; since a guessed solution is type-checked where it is made, the default
        -- elaborator rejects it, so the flag never gets a declaration to check. Pinned
        -- both ways: the verdict and message are the same with and without it.
        let src := "open import Priv\nstructure Look (A : Type) where\n  val : A\n" ++
          "inductive G : Look Nat → Type where\n  | mk (l : Look Nat) : G l\n" ++
          "def sel {F : Pos Nat → Type} (p : Pos Nat) (w : F p) : Pos Nat := p\n" ++
          "def forge (x : Look Nat) : Pos Nat := sel _ (G.mk x)\n"
        let want := "hidden outside its module"
        let some out ← cliCheckWith [] src [("Priv", privMod)] true | return
        check (out.contains want) s!"the default verdict's message changed:\n{out}"
        let some out ← cliCheckWith ["--strict-privacy"] src [("Priv", privMod)] true | return
        check (out.contains want) s!"the --strict-privacy verdict's message changed:\n{out}" }
  ]

builtin_initialize registerGroup group

end Tests.RejectGroup
