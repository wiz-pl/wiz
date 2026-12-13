# Stage 7: type classes

## 7a: glued evaluation

Type classes need to see names: the class in `Add Nat`, the nominal head in
`Monad TacticM`. Evaluation used to unfold every definition eagerly, so those names
disappeared. Now a defined constant evaluates to a **glued** value
`Val.unfold n us sp t`: the head `n` applied to the spine `sp`, with its unfolding
`t` computed lazily (a `Thunk` remembers it), as in smalltt and Lean.

* `vApp` grows a glued spine (lazily), and `quote` keeps the name. So types print as
  `TacticM Nat`, and elaborated terms and meta solutions stay small.
* `whnf` unfolds glued heads. Everything that matches on a value's shape calls it
  first: the kernel's eliminators, `check`/`infer`, erasure, and the elaborator's
  `force`. The exercise code got given `whnf` lines (or a given first match arm) where
  needed.
* `conv`/`convTy` (`convGlued`) and `unify` (`unifyGlued`) first compare two glued
  values with the same head by their spines, and unfold only if that fails. A meta
  is solved with a glued value as is. Outside the pattern fragment, `unify` tries
  the **first-order approximation** (`?m a =?= f b` ↦ `?m =?= f`, `a =?= b`).
* `Decl.inline` (constructors) unfold eagerly, so values still print as `.succ n`.
  `nf` (`#reduce`) evaluates with `Globals.eager`.
* Exercise 3.1 is now `forceMeta` (metas only). `force` also unfolds glued heads.

The prelude now elaborates substantially faster.

## 7b: classes, instances, tabled resolution

```wiz
import Deriving
class HasDefault (A : Type) where
  default : A
instance : HasDefault Nat := HasDefault.mk 0
instance {A : Type} [HasDefault A] : HasDefault (List A) where
  default := List.cons HasDefault.default List.nil
#eval (HasDefault.default : List Nat)       -- [0]
```

* `class` is `structure` plus a record of the class (its fields, and which
  parameters are `outParam`s). It generates methods `C.f : {Δ} → [self : C Δ] → F`.
  A structure's universe is now inferred from its fields when not given.
* `[x : C A]` / `[C A]` binders are `BinderInfo.instImplicit`. Applying a function
  creates a hole and an **instance problem**. It is solved when its non-output
  arguments are known, at the latest at the end of the command. Inside a definition,
  instance binders are local instances.
* `instance (priority := n)? binders : C T := v`, or `where f := …` with the fields
  by name (an unknown field is `no-such-field`, a missing one `missing-field`, and one
  given twice `named-argument`, as in a structure update). The instance is named after
  its type (`instInhabitedNat`). Instances overlap freely (Lean-style): local instances
  first, then higher priority, then later declarations.
* **Resolution** (`Elab/Class.lean`) is tabled, after Selsam, Ullrich & de Moura
  (2020), with generator and consumer nodes and an answer table per normalised goal.
  A subgoal already in the table waits for that goal's answers instead of being
  solved again, so cyclic instances fail instead of looping. Output parameters are
  fresh holes during resolution and are unified with the answer afterwards.
* `do` now works for any `Monad` (`class Monad (m : Type → Type)` in the prelude,
  with an instance for `TacticM`), thanks to glued evaluation and the first-order
  approximation: `?m ?A =?= TacticM Nat` gives `?m := TacticM`.

| #   | Where              | What                                             |
|-----|--------------------|--------------------------------------------------|
| 7.1 | `Elab/Class.lean`  | `applyInstance`: an instance's subgoals          |

Known limitations: no auto-bound implicits (write `{A : Type}`); instance problems
must have no holes left in their arguments by the end of the command; answers must be
complete terms; no default instances or coercions yet.

## 7c: command macros, reflection, `deriving`

```wiz
import Deriving
inductive Shape where
  | circle
  | square
inductive Tree (A : Type) where
  | leaf
  | node (l : Tree A) (x : A) (r : Tree A)
  deriving Text.Repr, Text.BEq, Text.Inhabited
#eval Text.Repr.repr (Tree.node .leaf 1 .leaf)    -- "Tree.node Tree.leaf 1 Tree.leaf"
deriving instance Text.Repr for Shape             -- after the fact
```

* **Command macros.** `attribute [macro command.k] f` with `f : CommandMacro :=
  Syntax → MacroM (List Syntax)` expands one command into any number of commands
  (`runCommandMacro`), built with `` `(command| …) `` quotations. A `Macro` still works
  for commands too.
* **Reflection** (`Elab/Reflect.lean`). `MacroM.getInductive T : MacroM (Option IndView)`
  describes an inductive type or structure: its parameters and indices
  (`ParamView`: name, binder kind, type), its constructors (`CtorView`: short name,
  fields, the indices of its result), each field (`FieldView`: name, kind, type,
  whether it is recursive, and whether it is a proof), and whether it is a structure. `MacroM.getType n` is the
  type of any declaration. Types are **syntax**, printed with binder names and parsed
  back, so a macro can splice them; the facts come from the kernel's declarations
  (`T.desc`, `T.c`), so they also hold for declarations replayed from the cache.
  The requests are two more `Tac` constructors.
* **Deriving.** `inductive … deriving C₁, C₂` (also `structure`) and
  `deriving instance C₁, C₂ for T₁, T₂` run C's **deriver**, a Wiz function
  `Deriver := String → MacroM (List Syntax)` registered with `attribute [deriver C] f`.
  `lib/Deriving.wiz` defines `Inhabited`, `BEq`, `Repr` (`reprPrec : A → Nat → String`) and
  `DecidableEq` (`decide : A → A → Bool`), their derivers, and instances for `Nat`,
  `String`, `Bool`, `Option`, `List`.
  A derived instance has type `{A : Type} → [C A] → … → C (T A …)` (an instance argument
  for each `Type` parameter) and eliminates with `T.rec`, so recursion needs no
  termination check; a structure uses its projections.
* Splicing names: `$x` works wherever the grammar expects an identifier
  (`fun $x => …`, `{$x : $t} → …`, `def $x …`). A name that a quotation introduces
  gets the expansion's scope; names the deriver builds with `✝` in them (`f✝0`) can't
  capture the user's.

| #   | Where              | What                                             |
|-----|--------------------|--------------------------------------------------|
| 7.2 | `lib/Deriving.wiz` | `Deriving.Derive.firstPlain`: the constructor `Inhabited` uses |

Limitations: `BEq` derives for an indexed family too, by a *dependent* motive
(`Deriving.Derive.depMotive`): the recursor binds the indices, so each constructor's method
matches the second value at that constructor's own index. An index that is an explicit
constructor field is compared like any other field, so its type needs a `BEq` instance
(a missing one is an ordinary instance-resolution error); an implicit index is not
compared, because both arguments of `BEq (T Δ ξ)` have the same `ξ`. A family with more
than one index and a recursive field at several of them still hits the elaborator's
dependent-match limitation (a hand-written instance fails the same way). `Inhabited` and
`DecidableEq` still reject indexed families (`Repr` handles them, and so mutual types);
`DecidableEq` is derived only for enumerations and single-constructor records (7g);
quotations can't splice lists (`$xs*`), so derivers fold one-element quotations and use
`Syntax.mkApp`; the self-hosted frontend has no macros yet.
`Inhabited` and `DecidableEq` reject indexed families (`Repr` handles
them, and so mutual types); `DecidableEq` is derived only for enumerations and
single-constructor records (7g); quotations can't splice lists (`$xs*`), so derivers fold
one-element quotations and use `Syntax.mkApp`; the self-hosted frontend has no macros yet.
`Repr String` escapes as the lexer reads (`"a\nb"`), so a `Repr` result is Wiz source;
`Repr (List A)` is hand-written (not derived) and prints `[1, 2, 3]` (13w).

## 7d: deriving with proof fields and in any universe

```wiz
import Deriving
structure Pos where
  n : Nat
  h : Nat.lt 0 n = Bool.true
  deriving Text.Repr, Text.BEq
#eval Text.Repr.repr (Pos.mk 3 (refl Bool.true))   -- "Pos.mk 3 _"
inductive Box.{u} (A : Type u) where          -- Box : Type u → Type u (inferred)
  | mk (x : A)
  deriving Text.Repr, Text.BEq, Text.Inhabited
```

* **Proof fields.** `FieldView` says whether a field is a **proof** (its type is a
  proposition; `Elab/Reflect.lean` asks the kernel's `isProp`). `Repr` shows it as `_`,
  `BEq` doesn't compare it (proofs of a proposition are all equal), and `Inhabited`
  skips a constructor with one (there is no `default` proof).
* **Any universe.** `Inhabited`, `BEq` and `Repr` take `A : Type u`; a derived instance
  takes an instance argument for each `Type` or `Type u` parameter. An `instance` has
  the universe names in its binders and type as its universe parameters
  (`{A : Type u} → [Repr A] → Repr (Box A)`), so derivers need no `.{u}` syntax.
* **Inferred universes.** Without a signature, an `inductive` or `structure` lives in
  the smallest `Type l` that holds its fields: `Box.{u} (A : Type u)` is in `Type u`
  (before, it was put in `Type` and rejected).
* **Through `ULift`.** A field smaller than its type's universe is lifted in the
  description (CoreSpec §4.1, F5 in [Status.md](../Status.md)); the recursor a deriver eliminates
  with hands out `down` of it, whose type is the field's own, so instance resolution
  sees `Nat`, not `ULift Nat` (tested on a type in `Type 1` with a `Nat` field and a
  proof field).

## 7e: numeric classes

```wiz no-check
class Add (A : Type) where
  add : A → A → A                      -- also Sub, Mul, Div, Mod, Neg
class OfNat (A : Type) (n : Nat) where
  ofNat : A
instance {ω w : Nat} : Add (Word.UIntN w) := Add.mk Word.UIntN.add
def mac {ω w : Nat} (a b c : Word.UIntN w) : Word.UIntN w := a * b + c
def x : Word.U8 := 200                      -- OfNat (Word.UIntN 8) 200
```

Decision HD9: `+ - * / %` and prefix `-` are the methods of the Prelude's classes `Add`,
`Sub`, `Mul`, `Div`, `Mod` and `Neg` (`infixl:65 " + " => Add.add`, `syntax:75 "-" term:75`),
with instances for `Nat` that are the natively computed functions (`Add.mk Nat.add`).

* **Numerals.** At the `builtin nat` type a numeral is still the kernel's literal. At
  another type `T` it is `@OfNat.ofNat T n ?i`, with an instance problem `OfNat T n`: the
  literal is an index of the class, as in Lean, so an instance can look at it (Z3 below
  reduces it mod 3; a `Fin n` instance could check the bound). At an unsolved type the
  numeral is a `Nat`, as before: that default is a rule of the numeral elaborator, not a
  default instance, so ordinary arithmetic involves no search beyond `Add Nat`.
* **Conversion.** `a + b` at `Nat` is `Add.add Nat instAddNat a b`, a glued application
  that unfolds to `Nat.add a b`: `2 + 3` computes natively, `rfl : 2 + 3 = 5` and
  `0 + n = n` hold by evaluation, and lemmas stated with `+` (`Nat.add_comm` in
  lib/Vec.wiz) are unchanged.
* **Elaboration order.** An application of a class method with a numeral argument
  (`1 + x`, `Add.add x 1`, `-3`) is elaborated expected type first (in infer mode against
  a fresh type), and a numeral whose type is still a hole waits for the other arguments:
  `1 + x` with `x : Word.U8`, `0 + a` with `a : Int`, `(-3 : Int)` and `def x : Word.U8 := 1 + 2`
  put the numerals at the right type, with no search (a small Lean `binop%`).
* **Signed and unsigned words.** `Word.UIntN w` and `Word.IntN w` have one shape but are sealed
  (22k, docs/stages/22-numbers.md), so they are different types and ordinary resolution
  tells their instances apart: `/` at `Word.I32` is signed and at `Word.U32` unsigned. (An
  interim nominal rule in `Class.lean` did this before the seal; it is gone, so ordinary
  look-alike types still share instances, as they share everything else.)
* **Declared types.** A definition by equations, a copattern definition, an inductive
  type's signature and constructor types solve their instance problems before their
  types are zonked (they used to be zonked at once: `(n : Nat) → n + 0 = n` would have
  left the instance a hole).
* **Compiled code.** A one-method class is unboxed (22i), so `Add.add` erases to
  `λ A self. self` and `instAddNat` to `Nat.add`. The Lean compiler substitutes such
  trivial definitions wherever they are applied (`ETerm.trivialBody`: a variable, a
  projection, a global, `◾`, or a forwarder `f x y`) and projects a method out of an
  instance with several (`ETerm.objBody`, `projOf`): `a * b + a` at `Nat` compiles to
  `prim nat.mul`/`prim nat.add`, as before, with no dictionary; at `Word.U32` it is
  `wiz_word_mul`/`wiz_word_add` (numerals `wiz_word_of_nat`), as `Word.UIntN.add` was. Inlined
  arguments float out of `let`s, and a partial application used once is substituted, so
  the inlined call meets its arguments.
* **Instances** (docs/libraries.md, "Numbers"): `Int` (lib/Int.wiz, printed `-10` through
  `builtin int`), `Word.UIntN w`/`Word.IntN w` and their aliases (lib/Word.wiz), `UInt64`,
  `Float64` (lib/IO.wiz).
* **Literals that don't fit.** A numeral at `Word.UIntN w` above `2^w - 1`, or at `Word.IntN w`
  above `2^(w-1)` (so `-128 : Word.I8` is fine), still wraps around (`OfNat (Word.UIntN w) n` is
  `Word.UIntN.ofNat`), but with a warning: "the numeral 300 does not fit in Word.UIntN 8 (at most
  255): it wraps around to 44" (the elaborator knows these two families by name; an
  `Info.warning` carries it to the command's messages).
* **Errors.** `"a" + 1`: "failed to synthesize an instance of Add String"; `(1 : Bool)`:
  "failed to synthesize an instance of OfNat Bool 1"; `-1 : Nat`: "… Neg Nat".
* **The self-hosted toolchain** has no type classes: its own prelude
  (`selfhost/Frontend.wiz`, `preludeText`) keeps `infixl " + " => Nat.add`, and its
  sources use `+` only at `Nat`, which both frontends accept.

Heterogeneous `HAdd A B C` (Lean's) came next, with default instances: 7f.
Types are structural (two declarations of the same shape are one type), so an instance
for a look-alike type applies too; numerals as patterns: see 13q (`docs/stages/13-language.md`).

## 7f: heterogeneous operators, default instances

```wiz no-check
class HAdd (A B : Type) (C : outParam Type) where
  hAdd : A → B → C                     -- also HSub, HMul, HDiv, HMod, HPow, HAppend
instance instHAdd {A : Type} [Add A] : HAdd A A A := HAdd.mk Add.add
attribute [default_instance] instHAdd
attribute [default_instance 100] instOfNatNat
attribute [binop] HAdd.hAdd
infixl:65 " + " => HAdd.hAdd
instance : HMul Nat V V := HMul.mk (fun k v => V.mk (k * v.x) (k * v.y))  -- scalar × V
```

As in Lean, `+ - * / % ^ ++` are the methods of heterogeneous classes `HAdd A B C` …
(the result type is an `outParam`), and `instHAdd [Add A] : HAdd A A A` connects them to
the homogeneous classes of 7e, whose instances are unchanged. `^` is `HPow A B C` with
`instHPow [Pow A B] : HPow A B A` and `Pow Nat Nat` (`Nat.pow`); `++` is `HAppend`.

* **Default instances.** `attribute [default_instance p] i` (priority `p`, default 1000)
  registers the instance `i` as a default for its class (the instance must have a name:
  `instance instHAdd …`, 7f). When the pending instance problems can make no progress, the
  default instances of the stuck problems are tried, highest priority first and then the
  problems in the order they were made; the first that applies (its conclusion unifies
  with the problem) is committed to, its instance arguments become new problems, and
  resolution resumes. There is no backtracking. This happens at the end of a command, for a
  definition's type before its body is checked, and for a type ascription's type
  (`(rfl : 1 + 1 = 2)`), as Lean elaborates a type to the end.
* **Numerals.** A numeral at an unsolved type `?T` is `@OfNat.ofNat ?T n ?i` with a
  pending problem `OfNat ?T n` (it was a `Nat` at once, 7e): its type is decided by what
  it meets later (`List.cons 1 xs` with `xs : List Word.U8`). One that meets nothing becomes a
  `Nat` through the default instance `instOfNatNat` (priority 100, so `instHAdd` decides
  first: `x + 1` is homogeneous). Zonking turns `@OfNat.ofNat Nat n instOfNatNat` back into
  the literal `n`, so kernel terms, native arithmetic, `rfl` and erasure see what they did
  before. (Without an `OfNat` default instance, as in the self-hosted toolchain's prelude,
  a numeral at a hole is a `Nat` at once, as before.)
* **`binop`** (Lean's `binop%`, without coercions). `attribute [binop] HAdd.hAdd` marks an
  operator whose numeral operands and constructor operands (`.succ n`) take the type of
  its other operands, or else of its result: `x + 1` and `1 + x` at `x : Word.U8` are
  `HAdd Word.U8 Word.U8 ?C` at once (resolved by the ordinary instance `instHAdd`, no default
  needed), `m * .succ n` at `m : Nat` finds `.succ`, and `def x : Word.U8 := 1 + 2` puts both
  numerals at `Word.U8`. `^` is not a `binop`: `x ^ 2` has a `Nat` exponent. The defaults are
  what is left for operands with no known type: `fun x => x + 1` is `Nat → Nat`.
  (Why both: default instances alone would decide `x + 1` at the end of the command,
  so its type would be unknown in between, and every such numeral would be a stuck
  problem; `binop` alone cannot type `fun x => x + 1`. Lean has both for the same reasons.)
* **The worklist.** A pending problem records the holes it waits for (the unsolved holes
  of its non-output class arguments); it is tried again only when one of them is solved
  (`solveMeta` puts the waiting problems on a queue). Before, every new problem and every
  application retried all pending problems: quadratic in a big definition, and with
  numerals deferred there are more of them.
* **Conversion and compiled code.** `a + b` at `Nat` is `HAdd.hAdd Nat Nat Nat (instHAdd
  Nat instAddNat) a b`, which unfolds to `Add.add Nat instAddNat a b` and to `Nat.add a b`:
  `rfl : 2 + 3 = 5`, `a + b = Nat.add a b := rfl` and lemmas stated with `+` hold as
  before. `HAdd` has one method, so `instHAdd` erases to its argument and `a + b` still
  compiles to `prim nat.add` (or `wiz_word_add` at a word).
* **Named instances.** `instance name binders : C args` names the instance (an unnamed
  one is still named after its type, `instAddNat`).
* **HDL signals** (hdl/src/Hdl/Core.wiz) have homogeneous instances `Add (r (bits n))`; through
  `instHAdd` they are the signals' `+` with no change, and `x + 1` at a signal puts the
  numeral at the signal's width.

## 7g: `DecidableEq`, equality as a `Bool`

```
import Deriving
inductive Status where
  | pending
  | completed
  deriving DecidableEq
structure Pt where
  x : Nat
  y : Bool
  deriving DecidableEq
#eval DecidableEq.decide Status.pending Status.completed   -- .false
#eval DecidableEq.decide (Pt.mk 1 Bool.true) (Pt.mk 1 Bool.true)   -- .true
```

`class DecidableEq (A : Type u) where decide : A → A → Bool`. It is the comparison Lean's
`DecidableEq` gives `=`, under the name the machine models use; Wiz has no `Decidable`
proof object, so `decide` is the `Bool` itself (what `if` and `&&` test), not a witness.
The deriver (`deriveDecidableEq`) accepts an enumeration (every constructor is a
constant) and a single-constructor record (no recursive field): an enum compares
constructors, a record compares its explicit data fields with their instances and ignores
proof fields, as `BEq` does. A recursive field or a second constructor is an error,
because the comparison would need the instance being defined. Instances: `Nat`, `String`,
`Bool` (derived), and `Option`/`List` from an element instance. Tests: `elab` ("deriving
DecidableEq …"), `inductive` ("deriving DecidableEq for …", "deriving DecidableEq is
rejected …").
