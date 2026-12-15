import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- (13m) The messages of `input` with the module `Loc` (`loc`) importable besides the
library, through the frontend (`runFrontend`) and through the command cache
(`Cache.elaborateUncached`, what `wiz check` runs): errors (rendered) and the rest. -/
def runLoc (loc input : String) : IO (List (Array String × Array String)) := do
  let lib ← preludeLoader
  let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := fun m => if m == "Loc" then some loc else lib m }
  let split (s : CommandState ZeroOneMany) :=
    ((s.messages.filter (·.severity == .error)).map (·.render input), (s.messages.filter (·.severity != .error)).map (·.text))
  pure [split (runFrontend input init), split (← Cache.elaborateUncached input init)]

def okLoc (loc input : String) (infos : List String := []) : IO Unit := do
  for (errs, msgs) in ← runLoc loc input do
    unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
    checkEq (repr infos).pretty (repr msgs.toList).pretty

def failsLoc (loc input fragment : String) : IO Unit := do
  for (errs, _) in ← runLoc loc input do
    unless errs.size == 1 do throw (IO.userError s!"expected one error, got {errs.size}: {errs}")
    unless (errs[0]!.splitOn fragment).length > 1 do
      throw (IO.userError s!"error does not mention '{fragment}':\n{errs[0]!}")

/-- A module with `local` notation (an operator, a keyword with its macro rule) and an
exported operator that is defined with them. -/
def locMod : String := "import Prelude
namespace __root__
local infixr:67 \" & \" => String.append
local infixr:67 \" :> \" => List.cons
local syntax (name := shout) \"shout\" term : term
local macro_rules
  | `(term| shout $x) => `(term| $x & \"!\")
infixr:67 \" &&& \" => String.append
def greet (s : String) : String := shout (\"hi \" & s)
def three : List Nat := 1 :> 2 :> 3 :> .nil
end
"

/-- A term language with identifiers, juxtaposition and `if … then … else`, run by macros
(13j); `decl` follows `declare_syntax_cat` (a keyword scope, or nothing). The file also
defines `then` and `else` as Wiz names. -/
def calcDsl (decl : String) : String := "import Prelude\ndeclare_syntax_cat calc_e" ++ decl ++ "
syntax (name := var) ident : calc_e
syntax (name := host) \"[\" term \"]\" : calc_e
syntax:lead (name := app) calc_e:max calc_e:max : calc_e
syntax:20 (name := ifE) \"when\" calc_e \"yes\" calc_e:20 \"no\" calc_e:20 : calc_e
syntax (name := calc) \"run_calc\" calc_e \"done\" : term
macro_rules
  | `(term| run_calc [ $t ] done) => `(term| $t)
macro_rules
  | `(term| run_calc $f $a done) => `(term| (run_calc $f done) (run_calc $a done))
macro_rules
  | `(term| run_calc when $c yes $a no $b done) => `(term| match run_calc $c done with | .true => run_calc $a done | .false => run_calc $b done)
def yes : Nat := 1
def no (when : Nat) : Nat := Nat.succ when
def isZero : Nat → Bool
  | .zero => .true
  | .succ _ => .false
"

/-- (R1) A linear token, for the projection tests. -/
def r1Header : String := "import Prelude\naxiom Tok : Type\n"

/-- The storage engine prototype's linear cursor (`Tests/fixtures/storage-engine/Cursor.wiz`),
for the recursive-consumer tests: `next` consumes the handle and returns the end or a
value and the linear continuation. -/
def cursorHeader : String :=
  "import Prelude\ninductive Cursor (a : Type) where\n  | mk (rest : List a)\n" ++
  "inductive Step (a : Type) where\n  | done\n  | more (value : a) (1 next : Cursor a)\n" ++
  "def Cursor.next {a : Type} (1 c : Cursor a) : Step a := match c with\n" ++
  "  | .mk .nil => .done\n  | .mk (.cons x xs) => .more x (.mk xs)\n" ++
  "def Cursor.closeThen {a b : Type} (1 c : Cursor a) (x : b) : b := match c with\n" ++
  "  | .mk _ => x\n"

def languageGroup : Group where
  name := "language"
  exercise := "Stage 13"
  parallel := true
  cases := [
    { name := "string escapes: \\r, \\t, \\0, \\\\, \\\", \\', \\xHH, \\u{H}; a bad one is reported where it is", run := fun _ => do
        okLib "import Prelude\n#term \"a\\rb\\t\\0\\'\\x41\\u{3bb}\\\\\\\"\"" ["\"a\\x0db\\t\\x00'Aλ\\\\\\\"\""]
        failsLib "import Prelude\ndef s : String := \"ab\\qc\"" "2:22: error: unknown escape sequence \\q"
        failsLib "import Prelude\ndef s : String := \"ab\\x4\"" "2:22: error: the escape \\x needs two hexadecimal digits"
        failsLib "import Prelude\ndef s : String := \"\\u{110000}\"" "2:20: error: the escape \\u{H} is not a Unicode scalar value"
        failsLib "import Prelude\ndef s : String := \"\\u{}\"" "2:20: error: the escape \\u is written \\u{H}"
        failsLib "import Prelude\ndef s : String := \"\\u{1234567}\"" "2:20: error: the escape \\u is written \\u{H}"
        failsLib "import Prelude\ndef s : String := \"abc" "2:19: error: unterminated string literal" },
    { name := "named arguments: a constructor's parameters and fields (13a)", run := fun _ => do
        let p := "import Prelude\ninductive P where\n  | mk (x : Nat) (y : Nat)\n"
        okLib (p ++ "def a : P := P.mk (y := 2) (x := 1)\ndef getX : P → Nat\n  | .mk x _ => x\n#term getX a") ["1"]
        failsLib (p ++ "def b : P := P.mk (x := 1)") "type mismatch"
        failsLib (p ++ "def c : P := P.mk (z := 1)") "no parameter named 'z'"
        failsLib (p ++ "def d : P := P.mk (x := 1) (x := 2)") "already given" },
    -- (CoreSpec §6: proofs use nothing) a term at a proposition is checked erased, so a
    -- variable at 0 may appear in a proof (wiz-cats G2/B2, wiz-reals B2)
    { name := "a proof uses nothing: a 0-variable may appear in a proof, a linear one still must be used (both kernels)", run := fun _ => do
        okLib "import Prelude\ndef lem (n : Nat) : n = n := refl n\ndef r {0 n : Nat} : n = n := lem n"
        okLib "import Prelude\ndef p (k : Nat) (e : k = k) : k = k := e\ndef q {k : Nat} (e : k = k) : k = k := p k e"
        okLib ("import Prelude\nstructure P where\n  a : Nat\n  b : Nat\n" ++
          "def lem0 (0 n : Nat) : n = n := refl n\ndef ok {0 p : P} : p.b = p.b := lem0 p.b\ndef bad {0 p : P} : p.a = p.a := refl p.a")
        -- controls: a 0-variable in a relevant position, and a linear one used only in a proof
        failsLib "import Prelude\ndef badRel {0 n : Nat} : Nat := n" "quantity 0 but used 1"
        failsLib "import Prelude\ndef lem (n : Nat) : n = n := refl n\ndef badLin (1 n : Nat) : Nat := let h : n = n := lem n; 0" "quantity 1 but used 0"
        -- the Wiz kernel: `fun n => p n refl` at `(0 n : Unit) → n = n`, `p` a proof function
        let kernel ← inlineSelfhostImports (← IO.FS.readFile "selfhost/Kernel.wiz")
        let main := "def uPf : Tm := .lam (.lam (.var 0))\n" ++
          "def uPTy : Tm := .pi .qw (ln 1) (ln 0) (.unit (ln 1)) (.pi .qw (ln 0) (ln 0) (.eq (.unit (ln 1)) (.var 0) (.var 0)) (.eq (.unit (ln 1)) (.var 1) (.var 1)))\n" ++
          "def uQTy : Tm := .pi .qz (ln 1) (ln 0) (.unit (ln 1)) (.eq (.unit (ln 1)) (.var 0) (.var 0))\n" ++
          "def uQV : Tm := .lam (.app (.app (.ann uPf uPTy) (.var 0)) (.eqRefl (.unit (ln 1)) (.var 0)))\n" ++
          "def uRelTy : Tm := .pi .qz (ln 1) (ln 1) (.unit (ln 1)) (.unit (ln 1))\n" ++
          "def uOkD (ty v : Tm) : String := match checkDecl ty (.some (markClosed v ty)) with\n  | .ok _ _ => \"ok\"\n  | .err _ => \"error\"\n" ++
          "def main : IO Unit := do\n  IO.println (uOkD uQTy uQV);\n  IO.println (uOkD uRelTy (.lam (.var 0)))\n"
        ioRun (kernel ++ "\n" ++ main) "ok\nerror\n" },
    -- (prf-review L1) a binder whose type is a proposition takes any usage: a linear proof
    -- can be used once, never or twice, and a linear pair with a proof field taken apart
    { name := "a binder whose type is a proposition takes any usage (L1, both kernels)", run := fun _ => do
        okLib ("import Prelude\ndef lh (1 h : True) : True := h\n" ++
          "def sp {A : Type} {P : A → Prop} (1 p : (1 x : A) × P x) : A := let 1 (a, h) := p; a\n" ++
          "def twice (1 h : True) : True × True := (h, h)")
        failsLib "import Prelude\ndef drop (1 n : Nat) : Nat := 0" "quantity 1 but used 0"
        let kernel ← inlineSelfhostImports (← IO.FS.readFile "selfhost/Kernel.wiz")
        let main := "def lOk (ty v : Tm) : String := match checkDecl ty (.some (markClosed v ty)) with\n  | .ok _ _ => \"ok\"\n  | .err _ => \"error\"\n" ++
          "def main : IO Unit := do\n  IO.println (lOk (.pi .qo (ln 0) (ln 0) .ptrue .ptrue) (.lam (.var 0)));\n" ++
          "  IO.println (lOk (.pi .qo (ln 1) (ln 1) (.unit (ln 1)) (.unit (ln 1))) (.lam .star))\n"
        ioRun (kernel ++ "\n" ++ main) "ok\nerror\n" },
    -- a proof that uses a 0-variable is erased by compilation: the cast along it computes on
    -- the types, and its `implemented_by` (a proof too) never runs
    { name := "a proof that uses a 0-variable is erased when compiled (cast along it, implemented_by on it)", run := fun _ =>
        cRun ("import Prelude\ndef T (n : Nat) : Type := Nat\n" ++
          "def lemTy (n : Nat) : T n = Nat := rfl\ndef lemTyImpl (n : Nat) : T n = Nat := rfl\n" ++
          "attribute [implemented_by lemTyImpl] lemTy\n" ++
          "def useIt (0 n : Nat) (x : T n) : Nat := let h : T n = Nat := lemTy n; cast h x\n" ++
          "def main : Nat := useIt 3 5") "5" },
    { name := "linear transport: Eq.subst, Eq.substBack and Eq.cast take a linear value (L4)", run := fun _ =>
        okLib ("import Prelude\naxiom Tok : Nat → Type\naxiom Tok.close : (1 t : Tok 0) → Unit\n" ++
          "def closeAt (0 n : Nat) (0 e : n = 0) (1 t : Tok n) : Unit := Tok.close (Eq.subst Tok e t)\n" ++
          "def closeBack (0 n : Nat) (0 e : 0 = n) (1 t : Tok n) : Unit := Tok.close (Eq.substBack Tok e t)\n" ++
          "def closeCast (0 n : Nat) (0 e : Tok n = Tok 0) (1 t : Tok n) : Unit := Tok.close (Eq.cast e t)\n" ++
          "def listCast (0 A B : Type) (0 e : A = B) (v : List A) : List B := Eq.subst List e v\n") },
    { name := "... still used exactly once", run := fun _ =>
        failsLib ("import Prelude\naxiom Tok : Nat → Type\naxiom Tok.close : (1 t : Tok 0) → Unit\n" ++
          "def twice (0 n : Nat) (0 e : n = 0) (1 t : Tok n) : Unit × Unit := (Tok.close (Eq.subst Tok e t), Tok.close (Eq.subst Tok e t))")
          "quantity 1 but used ω" },
    { name := "... where a transport with an unrestricted argument can't carry a linear value", run := fun _ =>
        failsLib ("import Prelude\naxiom Tok : Nat → Type\naxiom Tok.close : (1 t : Tok 0) → Unit\n" ++
          "def substω (0 P : Nat → Type) {0 a b : Nat} (0 e : a = b) (pa : P a) : P b := cast (transp (fun b _ => P a = P b) (refl (P a)) e) pa\n" ++
          "def closeAt (0 n : Nat) (0 e : n = 0) (1 t : Tok n) : Unit := Tok.close (substω Tok e t)")
          "quantity 1 but used ω" },
    -- (R1) projections are available only on unrestricted pairs
    { name := "p.1 and p.2 on a linear pair are rejected, whatever the components (R1: the audit's probes)", run := fun _ => do
        let needs := "a projection needs an unrestricted pair"
        failsLib (r1Header ++ "def drop1 {A : Type} (1 p : A × Tok) : A := p.1") needs
        failsLib (r1Header ++ "def drop2 {A : Type} (1 p : (1 a : A) × Tok) : A := p.1") needs
        failsLib (r1Header ++ "def drop3 {A : Type} (1 p : (1 t : Tok) × A) : A := p.2") needs
        -- the error says what to write
        failsLib (r1Header ++ "def drop1 {A : Type} (1 p : A × Tok) : A := p.1") "take the pair apart with `let 1 (x, y) := p; …`"
        -- a `let` at 1 of a projection is no better, and a pair in the middle of a tuple neither
        failsLib (r1Header ++ "def let1 {A : Type} (1 p : A × Tok) : A := let 1 a : A := p.1; a") needs
        failsLib (r1Header ++ "def mid {A : Type} (1 p : A × Tok × Tok) : Tok := p.2.1") needs },
    { name := "... a projection of an expression uses the expression ω times (R1)", run := fun _ => do
        failsLib (r1Header ++ "def bad {A : Type} (f : (1 t : Tok) → A × Tok) (1 t : Tok) : A := (f t).1")
          "cannot project (f t).1"
        okLib (r1Header ++ "def fine {A : Type} (f : (1 t : Tok) → A × Tok) (t : Tok) : A := (f t).1\n" ++
          "def split {A : Type} (f : (1 t : Tok) → A × Tok) (1 t : Tok) : (1 u : Tok) × A := let 1 (a, u) := f t; (u, a)") },
    { name := "... a linear pair is taken apart with let 1 (x, y) := p, which accounts for both components", run := fun _ => do
        okLib (r1Header ++ "def swap {A : Type} (1 p : A × Tok) : (1 t : Tok) × A := let 1 (a, t) := p; (t, a)\n" ++
          "def nest {A : Type} (1 p : A × Tok × Tok) : (1 t : Tok) × (1 u : Tok) × A := let 1 (a, r) := p; let 1 (t, u) := r; (u, t, a)\n" ++
          "def inTy (1 p : (A : Type) × A) (f : (0 A : Type) → (1 x : A) → Nat) : Nat := let 1 (A, x) := p; f A x")
        -- the split may not drop the bare second component either
        failsLib (r1Header ++ "def dropSplit {A : Type} (1 p : A × Tok) : A := let 1 (a, t) := p; a") "variable t declared with quantity 1 but used 0"
        -- and without a quantity it is a split at ω
        failsLib (r1Header ++ "def atω {A : Type} (1 p : A × Tok) : (1 t : Tok) × A := let (a, t) := p; (t, a)") "quantity 1 but used ω" },
    { name := "... an unrestricted pair has both projections, whatever its fields' quantities", run := fun _ =>
        okLib (r1Header ++ "def fstω {A : Type} (p : A × Tok) : A := p.1\ndef sndω {A : Type} (p : (1 a : A) × Tok) : Tok := p.2\n" ++
          "def both {A : Type} (p : A × Tok) : Tok × A := (p.2, p.1)\ndef mid {A : Type} (p : A × (1 t : Tok) × Tok) : Tok := p.2.1") },
    { name := "... a pair at a quantity variable can't be projected, but it can be split at that quantity", run := fun _ => do
        failsLib (r1Header ++ "def polyq {A : Type} {q : Qty} (%q p : A × Tok) : A := p.1") "a projection needs an unrestricted pair"
        okLib (r1Header ++ "def poly {A : Type} {q : Qty} (%q p : A × Tok) (k : (%q a : A) → (%q t : Tok) → Nat) : Nat := let %q (a, t) := p; k a t") },
    { name := "... erased positions project freely: a 0 argument, a let at 0, a 0 field, a split at 0", run := fun _ => do
        okLib (r1Header ++ "def erasedArg {A : Type} (0 p : A × Tok) (g : (0 a : A) → Nat) : Nat := g p.1\n" ++
          "def peek {A : Type} (1 p : A × Tok) (g : (0 a : A) → (1 p : A × Tok) → Nat) : Nat := g p.1 p\n" ++
          "def let0 {A : Type} (1 p : A × Tok) : A × Tok := let 0 a : A := p.1; p\n" ++
          "def field0 {A : Type} (1 p : A × Tok) : ((0 a : A) × Unit) × (A × Tok) := ((p.1, ()), p)\n" ++
          "def split0 {A : Type} (1 p : A × Tok) : A × Tok := let 0 (a, t) := p; p")
        -- what is bound at 0 there can't be used at runtime, and an erased variable has no runtime projection
        failsLib (r1Header ++ "def use0 {A : Type} (1 p : A × Tok) : A × (A × Tok) := let 0 a : A := p.1; (a, p)") "variable a declared with quantity 0"
        failsLib (r1Header ++ "def use00 {A : Type} (1 p : A × Tok) : A × (A × Tok) := let 0 (a, t) := p; (a, p)") "variable a declared with quantity 0"
        failsLib (r1Header ++ "def run0 {A : Type} (0 p : A × Tok) : A := p.1") "a projection needs an unrestricted pair" },
    { name := "... a 0 position is never evaluated: #term of a let at 0, a 0 field, a split at 0, a 0 argument", run := fun _ =>
        okLib ("import Prelude\npartial def loop (u : Unit) : Nat × Nat := loop u\n" ++
          "def a : Nat := let 0 x : Nat := (loop ()).1; 1\ndef b : (0 x : Nat) × Nat := ((loop ()).1, 2)\n" ++
          "def c : Nat := let 0 (x, y) := loop (); 3\ndef d (f : (0 x : Nat) → Nat) : Nat := f (loop ()).1\n" ++
          "#term a\n#term b.2\n#term c\n#term d (fun _ => 4)") ["1", "2", "3", "4"] },
    { name := "... a structure can't be held at quantity 1 yet: no field access, no match, no nested split (R1)", run := fun _ => do
        let guard := r1Header ++ "structure Guard where\n  n : Nat\n  tok : Tok\n"
        okLib (guard ++ "def readω (g : Guard) : Nat × Tok := (g.n, g.tok)\ndef pass (1 g : Guard) : Guard := g")
        failsLib (guard ++ "def s1 (1 g : Guard) : Nat := g.n") "a structure can't be held at a quantity other than ω yet"
        failsLib (guard ++ "def s2 (1 g : Guard) : Tok := g.tok") "use a tuple `A × B` instead"
        -- (13h) `.mk n t` on a structure is the tuple pattern over its Σ: two projections,
        -- rejected at quantity 1 like a tuple pattern on a linear pair (`m1` below)
        failsLib (guard ++ "def s3 (1 g : Guard) : Nat × Tok := match g with\n  | .mk n t => (n, t)") "quantity 1 but used ω"
        failsLib (guard ++ "def s4 (1 g : Guard) : (1 t : Tok) × Nat := let 1 (n, rest) := g; let 1 (t, tail) := rest; (t, n)")
          "variable tail declared with quantity 1 but used 0"
        -- a tuple pattern in `match` is two projections: not for a linear pair
        failsLib (r1Header ++ "def m1 (1 p : Nat × Tok) : (1 t : Tok) × Nat := match p with\n  | (n, t) => (t, n)") "quantity 1 but used ω" },
    -- (linear-case p05) raw `ind` binds the payload at ω, so its scrutinee counts ω times
    { name := "ind on a linear scrutinee is rejected: it could duplicate or drop the payload", run := fun _ => do
        let box := r1Header ++ "def BoxD : Desc Unit := Desc.arg 1 Tok (fun _ => Desc.ret ())\ndef Box : Type := μ BoxD ()\n" ++
          "def box (1 t : Tok) : Box := con (t, (), ())\n"
        failsLib (box ++ "def dup (1 b : Box) : Tok × Tok := ind (fun _ _ => Tok × Tok) (fun i xs ih => (xs.1, xs.1)) b")
          "variable b declared with quantity 1 but used ω"
        failsLib (box ++ "def dropTok (1 t : Tok) : Unit := ind (fun _ _ => Unit) (fun i xs ih => ()) (box t)")
          "variable t declared with quantity 1 but used ω"
        okLib (box ++ "def dupω (b : Box) : Tok × Tok := ind (fun _ _ => Tok × Tok) (fun i xs ih => (xs.1, xs.1)) b") },
    { name := "a 0 position is never evaluated: a constructor field at 0, a 0 field of a structure (#eval)", run := fun _ =>
        okLib ("import Prelude\n" ++ zeroFieldDecls ++ "#term e1\n#term e2\n#term e3\n#term e4") ["7", "8", "9", "2"] },
    { name := "castRefl: a propositional regularity axiom in the Prelude; it doesn't compute (D1)", run := fun _ =>
        okLib ("import Prelude\ndef r (A : Type) (e : A = A) (a : A) : (cast e a : A) = a := castRefl e a\n" ++
          "#reduce fun (A : Type) (e : A = A) (a : A) => castRefl e a")
          ["fun A e a => castRefl A e a"] },
    { name := "an equation between numbers has one shape, numeral or constructor", run := fun _ =>
        okLib ("import Prelude\n#reduce ((0 : Nat) = 0)\n#reduce (Nat.zero = Nat.zero)\n#reduce ((0 : Nat) = Nat.zero)\n" ++
          "#reduce ((2 : Nat) = Nat.succ (Nat.succ Nat.zero))\n#reduce fun (m n : Nat) => (Nat.succ m = Nat.succ n)\n" ++
          "def t (e : (0 : Nat) = 0) : Nat.zero = Nat.zero := e\n")
          ["True", "True", "True", "True", "fun m n => m = n"] },
    { name := "a proof of True is not a pair", run := fun _ =>
        failsLib "import Prelude\ndef bad (x : True) : True := x.1\n" "cannot project" },
    { name := "recursion on a later argument, with parameters before the colon", run := fun _ =>
        okLib ("import Prelude\ndef addE (w : Nat) : List Nat → List Nat\n  | .nil => .cons w .nil\n" ++
          "  | .cons x xs => .cons x (addE w xs)\ndef app2 : Nat → List Nat → List Nat → List Nat\n" ++
          "  | k, .nil, ys => ys\n  | k, .cons x xs, ys => .cons (Nat.add x k) (app2 k xs ys)\n" ++
          "#term addE 9 (.cons 1 .nil)\n#term app2 10 (.cons 1 .nil) (.cons 7 .nil)")
          [".cons 1 (.cons 9 .nil)", ".cons 11 (.cons 7 .nil)"] },
    { name := "a parameter before the colon that a recursive call changes is elaborated after it", run := fun _ =>
        -- (fixed-params) Lean's rule: a parameter before the colon is only fixed if no
        -- recursive call changes it; a changed one is a matched argument, so the
        -- hypothesis takes its value
        okLib ("import Prelude\ndef count (acc : Nat) : List Nat → Nat\n  | .nil => acc\n" ++
          "  | .cons _ xs => count (acc + 1) xs\n" ++
          "#term count 0 (.cons 1 (.cons 2 (.cons 3 .nil)))\n" ++
          -- a later structural column, and a parameter that stays fixed (`n`)
          "def upTo (n p : Nat) : Nat → List Nat → List Nat\n  | .zero, acc => acc\n" ++
          "  | .succ fuel, acc => upTo n (p * 2) fuel (.cons p acc)\n" ++
          "#term upTo 100 1 2 .nil\n" ++
          -- two changed parameters, through an `@f` call
          "def count2 (acc : Nat) (k : Nat) : List Nat → Nat\n  | .nil => acc + k\n" ++
          "  | .cons _ xs => @count2 (acc + 1) (k * 2) xs\n" ++
          "#term count2 0 1 (.cons 1 (.cons 2 .nil))")
          ["3", ".cons 2 (.cons 1 .nil)", "6"] },
    { name := "... but a fixed parameter changed in an @f call is still an error", run := fun _ =>
        -- an implicit parameter is not one of the changed ones (a call that omits it has
        -- no value for it), so the `@f` form still requires it unchanged
        failsLib ("import Prelude\ndef bad {n : Nat} : List Nat → Nat\n  | .nil => n\n" ++
          "  | .cons _ xs => @bad (Nat.succ n) xs")
          "must pass the parameter n unchanged" },
    { name := "mutual (partial) definitions", run := fun _ =>
        okLib ("import Prelude\nmutual\ndef isEven : Nat → Bool\n  | .zero => .true\n  | .succ n => isOdd n\n" ++
          "def isOdd : Nat → Bool\n  | .zero => .false\n  | .succ n => isEven n\nend\n#term isOdd 7\n" ++
          "partial def down (n : Nat) : Nat := match n with\n  | .zero => 0\n  | .succ m => down m\n#term down 5")
          [".true", "0"] },
    { name := "mutual: a call that passes a constructor is rejected; a nested-match field is accepted", run := fun _ => do
        failsLib ("import Prelude\nmutual\ndef f : Nat → Nat\n  | .zero => .zero\n" ++
          "  | .succ n => g (.succ n)\ndef g : Nat → Nat\n  | .zero => .zero\n  | .succ n => f n\nend")
          "mutual structural recursion"
        okLib ("import Prelude\nmutual\ndef f : Nat → Nat\n  | .zero => .zero\n" ++
          "  | .succ m => match m with\n    | .zero => .zero\n    | .succ k => g k\n" ++
          "def g : Nat → Nat\n  | .zero => .zero\n  | .succ k => f k\nend") [] },
    { name := "mutual: a nested-match call that passes the outer field is rejected", run := fun _ =>
        failsLib ("import Prelude\nmutual\ndef f : Nat → Nat\n  | .zero => .zero\n" ++
          "  | .succ m => match m with\n    | .zero => .zero\n    | .succ k => g (.succ m)\n" ++
          "def g : Nat → Nat\n  | .zero => .zero\n  | .succ k => f k\nend")
          "mutual structural recursion" },
    -- the linear fixpoint: a recursive consumer threads a `1`-quantity value through its
    -- recursive call. The *body* already follows the application and `casesOn1` rules; the
    -- blocker was the `partial` witness (it ignored the linear parameter, so the kernel
    -- rejected the witness before checking the body).
    { name := "a linear value is threaded through a recursive call, once per path (the linear fixpoint)", run := fun _ =>
        okLib (cursorHeader ++
          "partial def Cursor.count {a : Type} (1 c : Cursor a) (n : Nat) : Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => n\n  | .more _ c' => Cursor.count c' (Nat.succ n)\n" ++
          "partial def Cursor.consume {a : Type} (1 c : Cursor a) : Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => 0\n  | .more _ c' => Cursor.consume c'\n" ++
          "partial def Cursor.every {a : Type} (1 c : Cursor a) (p : a → Bool) (b : Bool) : Bool :=\n" ++
          "  match Cursor.next c with\n  | .done => b\n" ++
          "  | .more x c' => if p x then Cursor.every c' p b else Cursor.closeThen c' Bool.false\n" ++
          "mutual\ndef Cursor.altA {a : Type} (1 c : Cursor a) : Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => 0\n  | .more _ c' => Cursor.altB c'\n" ++
          "def Cursor.altB {a : Type} (1 c : Cursor a) : Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => 1\n  | .more _ c' => Cursor.altA c'\nend\n" ++
          "#term Cursor.count (Cursor.mk (List.cons 1 (List.cons 2 (List.cons 3 List.nil)))) 0\n" ++
          "#term Cursor.every (Cursor.mk (List.cons 1 List.nil)) (fun _ => Bool.true) Bool.true\n" ++
          "#term Cursor.altA (Cursor.mk (List.cons 1 (List.cons 2 List.nil)))")
          ["3", ".true", "0"] },
    { name := "... and the result of a recursive call may be used at ω when it carries no linear content (\"consumed but not contained\")", run := fun _ =>
        okLib (cursorHeader ++
          -- `Nat.succ` and `+` take their argument at ω: the call is charged once because
          -- its result (`Nat`) contains neither `c'` nor `Cursor a`
          "partial def Cursor.length {a : Type} (1 c : Cursor a) : Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => 0\n  | .more _ c' => Nat.succ (Cursor.length c')\n" ++
          "partial def Cursor.lengthAdd {a : Type} (1 c : Cursor a) : Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => 0\n  | .more _ c' => 1 + Cursor.lengthAdd c'\n" ++
          -- a pair of ω types: the recursive call is bound at ω by `let`, and the pair
          -- components are read from it
          "partial def Cursor.pairCount {a : Type} (1 c : Cursor a) : Nat × Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => (0, 0)\n" ++
          "  | .more _ c' =>\n    let r := Cursor.pairCount c';\n    (r.1 + 1, r.2)\n" ++
          -- a constructor field at ω is the same shape as a pair component; `Wrap` is
          -- recursive, so the call's result type really can be the field's type
          "inductive Wrap where\n  | base\n  | next (w : Wrap)\n" ++
          "partial def Cursor.wrap {a : Type} (1 c : Cursor a) : Wrap :=\n" ++
          "  match Cursor.next c with\n  | .done => Wrap.base\n  | .more _ c' => Wrap.next (Cursor.wrap c')\n" ++
          -- a `Bool` result and an `Option Nat` scrutinee are ω too
          "partial def Cursor.allMore {a : Type} (1 c : Cursor a) : Bool :=\n" ++
          "  match Cursor.next c with\n  | .done => Bool.true\n  | .more _ c' => Bool.and (Cursor.allMore c') Bool.true\n" ++
          "partial def Cursor.optLen {a : Type} (1 c : Cursor a) : Option Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => Option.none\n  | .more _ c' =>\n" ++
          "    let r := Cursor.optLen c';\n    match r with\n" ++
          "    | .none => Option.some 0\n    | .some n => Option.some (Nat.succ n)\n" ++
          "#term Cursor.length (Cursor.mk (List.cons 1 (List.cons 2 List.nil)))\n" ++
          "#term Cursor.lengthAdd (Cursor.mk (List.cons 1 (List.cons 2 (List.cons 3 List.nil))))")
          ["2", "3"] },
    { name := "... but a result type that contains the linear parameter stays rejected", run := fun _ =>
        failsLib (cursorHeader ++
          -- the result is `Cursor a × Nat`; the recursive result is bound at ω and
          -- returned, so it is copied, and it contains `Cursor a`
          "partial def Cursor.keep {a : Type} (1 c : Cursor a) (d : Cursor a) : Cursor a × Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => (d, 0)\n" ++
          "  | .more _ c' =>\n    let r := Cursor.keep c' d;\n    r")
          "quantity 1 but used ω" },
    { name := "... and the four bad recursive consumers are still rejected", run := fun _ => do
        -- drop the continuation
        failsLib (cursorHeader ++
          "partial def Cursor.drop {a : Type} (1 c : Cursor a) : Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => 0\n  | .more _ _ => 1")
          "variable next declared with quantity 1 but used 0"
        -- duplicate: two recursive calls on the same handle
        failsLib (cursorHeader ++
          "partial def Cursor.dup {a : Type} (1 c : Cursor a) : Nat :=\n" ++
          "  match Cursor.next c with\n" ++
          "  | .done => 0\n  | .more _ c' => Nat.add (Cursor.dup c') (Cursor.dup c')")
          "quantity 1 but used ω"
        -- use after next consumed the handle
        failsLib (cursorHeader ++
          "partial def Cursor.after {a : Type} (1 c : Cursor a) : Step a :=\n" ++
          "  let s := Cursor.next c;\n  Cursor.next c")
          "variable c declared with quantity 1 but used ω"
        -- pass it twice: close the continuation and also recurse on it
        failsLib (cursorHeader ++
          "partial def Cursor.twice {a : Type} (1 c : Cursor a) (n : Nat) : Nat :=\n" ++
          "  match Cursor.next c with\n  | .done => n\n" ++
          "  | .more _ c' => Cursor.closeThen c' (Cursor.twice c' 0)")
          "quantity 1 but used ω" },
    { name := "... the witness may ignore a linear parameter, but the body that runs may not", run := fun _ => do
        -- the explicit witness consumes the handle; the body (which runs) drops it
        failsLib (cursorHeader ++
          "partial (default := fun c => Cursor.closeThen c 0) def Cursor.leak {a : Type} (1 c : Cursor a) : Nat := 0")
          "variable c declared with quantity 1 but used 0"
        -- the equation form threads the handle on an ω fuel, with the same branch rule
        okLib (cursorHeader ++
          "def Cursor.countFuel {a : Type} : (1 c : Cursor a) → List Unit → Nat → Nat\n" ++
          "  | c, .nil, acc => Cursor.closeThen c acc\n" ++
          "  | c, .cons _ rest, acc => match Cursor.next c with\n" ++
          "    | .done => acc\n    | .more _ c' => Cursor.countFuel c' rest (Nat.succ acc)\n" ++
          "#term Cursor.countFuel (Cursor.mk (List.cons 1 (List.cons 2 List.nil)))\n" ++
          "  (List.cons () (List.cons () (List.cons () List.nil))) 0")
          ["2"] },
    { name := "a partial definition needs an inhabited type", run := fun _ =>
        failsLib "import Prelude\ninductive Void where\npartial def loop (n : Nat) : Void := loop n"
          "no witness found" },
    { name := "match without an expected type", run := fun _ =>
        okLib ("import Prelude\ndef f (b : Bool) (n : Nat) : Nat :=\n  let k := match b with\n    | .true => n\n" ++
          "    | .false => 0;\n  Nat.add k 1\n#term f .true 4") ["5"] },
    -- `match h : e with`: the branch's equation is `h : e = p`, usable in a proof and
    -- after an unnamed column; a plain match has no hypothesis, and an indexed value
    -- (whose split refines the index) is rejected rather than ill typed.
    { name := "a named match binds its equation `h : e = p` in each branch (#254)", run := fun _ => do
        okLib ("import Prelude\n" ++
          "def isZero (n : Nat) : Bool := match n with\n  | 0 => .true\n  | _ => .false\n" ++
          "def g (n : Nat) : Bool := isZero n\n" ++
          "def gEq (n : Nat) : g n = isZero n :=\n" ++
          "  match h : isZero n with\n" ++
          "  | .true => by unfold g; rw h; rfl\n" ++
          "  | .false => by unfold g; rw h; rfl\n" ++
          "def useEq (n : Nat) (b : Bool) (e : isZero n = b) : Nat := match b with\n" ++
          "  | .true => 1\n  | .false => 0\n" ++
          -- a named scrutinee after an unnamed one: the equation's indices are shifted
          "def mixed (n : Nat) (b : Bool) : Nat :=\n" ++
          "  match b, h : isZero n with\n" ++
          "  | .true, .true => useEq n .true h\n" ++
          "  | .true, .false => useEq n .false h\n" ++
          "  | .false, .true => useEq n .true h\n" ++
          "  | .false, .false => useEq n .false h\n" ++
          "#term mixed 0 .true\n#term mixed 1 .true") ["1", "0"]
        failsLib ("import Prelude\n" ++
          "def isZero (n : Nat) : Bool := match n with\n  | 0 => .true\n  | _ => .false\n" ++
          "def noEq (n : Nat) : Bool := match isZero n with\n  | .true => h\n  | .false => .false")
          "unknown identifier 'h'"
        failsLib ("import Prelude\n" ++
          "inductive V (A : Type) : Nat → Type where\n  | nil : V A 0\n" ++
          "  | cons {0 n : Nat} (x : A) (xs : V A n) : V A (Nat.succ n)\n" ++
          "def headEq (v : V Nat 1) : Nat :=\n  match h : v with\n  | .cons x _ => x") "indexed type" },
    { name := "tuple patterns", run := fun _ =>
        okLib ("import Prelude\ndef sum3 : Nat × Nat × Nat → Nat\n  | (a, b, c) => Nat.add a (Nat.add b c)\n" ++
          "def firstZero : Nat × Nat → Bool\n  | (.zero, _) => .true\n  | p => .false\n" ++
          "#term sum3 (1, 2, 3)\n#term firstZero (0, 5)\n#term firstZero (2, 5)") ["6", ".true", ".false"] },
    { name := "the pipe operator", run := fun _ =>
        okLib "import Prelude\n#term 3 |> Nat.succ |> Nat.succ" ["5"] },
    -- (`String ++`) the host side of the selfhost regression: `++` is `HAppend.hAppend`,
    -- whose default instance is `Append.append`, so the operands pick `String.append` or
    -- `List.append`; a string append is not a list append.
    { name := "`++` is resolved by its operands: String.append for strings, List.append for lists", run := fun _ => do
        okLib "import Prelude\ndef s : String := \"a\" ++ \"b\"\ndef xs : List Nat := [1] ++ [2]\n"
        failsLib "import Prelude\ndef bad : List Nat := \"a\" ++ \"b\"\n" "type mismatch" },
    -- 13g
    { name := "as-patterns: x@p binds the matched value, and recursion on it is structural", run := fun _ =>
        okLib ("import Prelude\ndef last (A : Type) (d : A) : List A → A\n  | .nil => d\n  | .cons x .nil => x\n" ++
          "  | .cons _ xs@(.cons _ _) => last A d xs\n#term last Nat 0 (.cons 1 (.cons 2 (.cons 3 .nil)))\n" ++
          "def dup : List Nat → List Nat\n  | .nil => .nil\n  | l@(.cons x _) => .cons x l\n#term dup (.cons 1 (.cons 2 .nil))\n" ++
          "def both (p : Nat × Nat) : Nat := match p with\n  | q@(a, b) => Nat.add (Nat.add a b) q.1\n#term both (1, 2)\n" ++
          "def nm : Nat → Nat\n  | n@m@(.succ _) => Nat.add n m\n  | z@_ => z\n#term nm 3\n#term nm 0")
          ["3", ".cons 1 (.cons 1 (.cons 2 .nil))", "4", "6", "0"] },
    { name := "as-patterns: the name must be a variable; not a term", run := fun _ => do
        failsLib "import Prelude\ndef f : Nat → Nat\n  | (.succ k)@n => n\n  | _ => 0" "an as-pattern is `x@p` with a variable"
        failsLib "import Prelude\ndef f (n : Nat) : Nat := n@n" "only allowed in a pattern"
        failsLib "import Prelude\ndef f : List Nat → Nat\n  | l@(.cons x) => x\n  | _ => 0" "the constructor cons has 2 explicit fields, but the pattern gives it 1 argument" },
    -- 13h
    { name := "structure patterns: .mk, S.mk and ⟨…⟩ bind the fields; nested and with parameters", run := fun _ =>
        okLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++
          "def t1 (s : Stats) : Nat := match s with\n  | .mk h m => Nat.add h m\n" ++
          "def t2 : Stats → Nat\n  | Stats.mk h m => Nat.add h m\n" ++
          "def t3 (s : Stats) : Nat := match s with\n  | ⟨h, m⟩ => Nat.add h m\n" ++
          "#term t1 (Stats.mk 3 4)\n#term t2 (Stats.mk 3 4)\n#term t3 (Stats.mk 3 4)\n" ++
          "structure Box (A : Type) where\n  val : A\ndef unbox {A : Type} : Box A → A\n  | .mk a => a\n#term unbox (Box.mk 7)\n" ++
          "def nested (p : Stats × Nat) : Nat := match p with\n  | (.mk (.succ h) _, k) => Nat.add h k\n" ++
          "  | (s@(.mk _ m), _) => Nat.add m s.hits\n#term nested (Stats.mk 3 4, 10)\n#term nested (Stats.mk 0 5, 10)\n" ++
          "structure Unit' where\ndef u (x : Unit') : Nat := match x with\n  | .mk => 1\n#term u Unit'.mk")
          ["7", "7", "7", "7", "12", "5", "1"] },
    { name := "structure patterns: wrong constructor, wrong number of fields", run := fun _ => do
        failsLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def f (s : Stats) : Nat := match s with\n  | .mk h => h")
          "Stats.mk expects 2 arguments (the fields hits, misses), got 1"
        failsLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def f (s : Stats) : Nat := match s with\n  | .make h m => h")
          "Stats is a structure: its constructor is Stats.mk, not .make"
        failsLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def f (n : Nat) : Nat := match n with\n  | ⟨h, m⟩ => h")
          "needs a type with one constructor, and Nat has 2" },
    { name := "anonymous constructors: a structure, a pair, a one-constructor data type; as terms and patterns", run := fun _ =>
        okLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def s0 : Stats := ⟨3, 4⟩\n#term s0.misses\n" ++
          "def swap (p : Nat × Bool) : Bool × Nat := match p with\n  | ⟨a, b⟩ => ⟨b, a⟩\n#term (swap (1, .true)).2\n" ++
          "inductive Wrap where\n  | wrap (n : Nat) (b : Bool)\ndef w0 : Wrap := ⟨5, .true⟩\n" ++
          "def unwrap (w : Wrap) : Nat := match w with\n  | ⟨n, _⟩ => n\n#term unwrap w0")
          ["4", "1", "5"] },
    { name := "anonymous constructors need an expected type with one constructor", run := fun _ => do
        failsLib "import Prelude\ndef f := ⟨1, 2⟩" "needs a structure, a pair or a data type with one constructor"
        failsLib "import Prelude\ndef f : Nat := ⟨1, 2⟩" "needs a type with one constructor, and Nat has 2"
        failsLib "import Prelude\ndef f : Nat → Nat := ⟨1, 2⟩" "needs a structure, a pair or a data type with one constructor" },
    { name := "let with a structure pattern: projections without a quantity, also with no expected type", run := fun _ =>
        okLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def t4 (s : Stats) : Nat :=\n  let ⟨h, m⟩ := s\n  Nat.add h m\n" ++
          "def t5 (s : Stats) : Nat :=\n  let (.mk h m) := s;\n  Nat.add h m\n" ++
          "def t6 (s : Stats) := let ⟨h, _⟩ := s; Nat.succ h\n" ++
          "#term t4 (Stats.mk 3 4)\n#term t5 (Stats.mk 3 4)\n#term t6 (Stats.mk 3 4)\n" ++
          "def t7 (s : Stats) : Nat :=\n  let ω ⟨h, m⟩ := s\n  Nat.add h m\n#term t7 (Stats.mk 1 1)\n" ++
          "axiom Tok : Type\naxiom Tok.close : (1 t : Tok) → Unit\n" ++
          "def lin3 (1 p : Nat × Tok × Tok) : Unit × Unit :=\n  let 1 ⟨n, s, t⟩ := p\n  (Tok.close s, Tok.close t)\n")
          ["7", "7", "4", "2"] },
    -- the documented limitation (13h): the Σ of a structure ends in a marker tail that a
    -- linear split leaves unused (K2a, which would have allowed it, was withdrawn: the
    -- tail's type has closure inhabitants that can hold a resource; linear-case stage 2)
    { name := "let 1 ⟨a, b⟩ := s on a structure: nested splits, rejected today for the leftover tail", run := fun _ => do
        failsLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def lin (1 s : Stats) : Nat × Nat :=\n  let 1 ⟨h, m⟩ := s\n  (h, m)")
          "cannot take a value of the structure Stats apart at quantity 1"
        failsLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def lin (1 s : Stats) : Nat × Nat :=\n  let 1 (.mk h m) := s\n  (h, m)")
          "ends in a component that is not a field"
        failsLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def f (s : Stats × Nat) : Nat :=\n  let ω ⟨⟨h, m⟩, k⟩ := s\n  h")
          "its components are names or `_`"
        failsLib ("import Prelude\ndef f (n : Nat) : Nat :=\n  let 1 ⟨a, b⟩ := n\n  a")
          "expects a structure or a tuple, got Nat" },
    -- 13i
    { name := "structure update: named fields replaced, the others projected", run := fun _ =>
        okLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def bump (s : Stats) : Stats := { s with hits := Nat.succ s.hits }\n" ++
          "#term (bump (Stats.mk 3 4)).hits\n#term (bump (Stats.mk 3 4)).misses\n" ++
          "def both (s : Stats) : Stats := { { s with hits := 0 } with misses := 10, hits := 1 }\n" ++
          "#term Nat.add (both (Stats.mk 3 4)).hits (both (Stats.mk 3 4)).misses\n" ++
          "structure Box (A : Type) where\n  val : A\n  tag : Nat\n" ++
          "def retag {A : Type} (b : Box A) (n : Nat) : Box A := { b with tag := n }\n#term (retag (Box.mk Bool.true 1) 9).tag\n" ++
          "structure D where\n  n : Nat\n  p : n = 0\n" ++
          "def d2 (d : D) : D := { d with n := 0, p := rfl }\n#term (d2 (D.mk 0 rfl)).n\n" ++
          "def t (s : Stats) : (bump s).misses = s.misses := rfl")
          ["4", "4", "11", "9", "0"] },
    { name := "structure update: unknown and repeated fields, a non-structure, a kept dependent field", run := fun _ => do
        failsLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def f (s : Stats) : Stats := { s with hit := 1 }")
          "Stats has no field 'hit' (its fields are hits, misses)"
        failsLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\n" ++ "def f (s : Stats) : Stats := { s with hits := 1, hits := 2 }")
          "field 'hits' is updated twice"
        failsLib "import Prelude\ndef f (n : Nat) : Nat := { n with hits := 1 }"
          "structure update needs a value of a structure type"
        failsLib ("import Prelude\nstructure D where\n  n : Nat\n  p : n = 0\ndef f (d : D) : D := { d with n := 3 }")
          "field 'p' keeps its value, but its type" },
    -- 13p
    { name := "13p: nested structure update a.b := v, paths into one field grouped", run := fun _ =>
        okLib ("import Prelude\nstructure In where\n  x : Nat\n  y : Nat\nstructure Out where\n  i : In\n  n : Nat\n" ++
          "def o0 : Out := ⟨⟨1, 2⟩, 3⟩\ndef o1 : Out := { o0 with i.x := 10, n := 4 }\n" ++
          "def o2 : Out := { o0 with i.x := 5, i.y := 6 }\n" ++
          "#term o1.i.x\n#term o1.i.y\n#term o1.n\n#term Nat.add o2.i.x o2.i.y\n" ++
          "def t (o : Out) (v : Nat) : In.x (Out.i { o with i.y := v }) = In.x (Out.i o) := rfl\n" ++
          "structure Deep where\n  o : Out\ndef d (e : Deep) : Deep := { e with o.i.y := 0 }\n#term (d ⟨o0⟩).o.i.y\n#term (d ⟨o0⟩).o.i.x")
          ["10", "2", "4", "11", "0", "1"] },
    { name := "13p: structure update of a bundle (a structure over a representation)", run := fun _ =>
        okLib ("import Prelude\nstructure Tx (r : Type → Type) where\n  line : r Bool\n  busy : r Nat\n" ++
          "def setBusy {r : Type → Type} (s : Tx r) (b : r Nat) : Tx r := { s with busy := b }\n" ++
          "def Id' (A : Type) : Type := A\ndef t0 : Tx Id' := ⟨.true, 1⟩\n#term (setBusy t0 5).busy\n#term (setBusy t0 5).line")
          ["5", ".true"] },
    { name := "13p: nested structure update errors", run := fun _ => do
        failsLib ("import Prelude\nstructure In where\n  x : Nat\n  y : Nat\nstructure Out where\n  i : In\n  n : Nat\ndef f (o : Out) : Out := { o with i.z := 1 }")
          "In has no field 'z' (its fields are x, y)"
        failsLib ("import Prelude\nstructure In where\n  x : Nat\n  y : Nat\nstructure Out where\n  i : In\n  n : Nat\ndef f (o : Out) : Out := { o with n.x := 1 }")
          "field 'n' is not a structure (its type is Nat)"
        failsLib ("import Prelude\nstructure In where\n  x : Nat\n  y : Nat\nstructure Out where\n  i : In\n  n : Nat\ndef f (o : Out) : Out := { o with i := ⟨0, 0⟩, i.x := 1 }")
          "field 'i' is updated twice"
        failsLib ("import Prelude\nstructure In where\n  x : Nat\n  y : Nat\nstructure Out where\n  i : In\n  n : Nat\ndef f (o : Out) : Out := { o with i.x := 1, i.x := 2 }")
          "field 'i.x' is updated twice" },
    { name := "13p: structure updates are printed back", run := fun _ =>
        okLib ("import Prelude\nstructure Stats where\n  hits : Nat\n  misses : Nat\nstructure In where\n  x : Nat\n  y : Nat\nstructure Out where\n  i : In\n  n : Nat\n#check fun (s : Stats) => { s with hits := 0 }\n" ++
          "#check fun (s : Stats) (n : Nat) => { s with misses := n, hits := 1 }\n" ++
          "#check fun (o : Out) => { o with i.x := 10 }\n" ++
          "def id' (s : Stats) : Stats := s\n#check fun (s : Stats) => { id' s with hits := 2 }\n" ++
          "set_option pp.notation false\n#check fun (s : Stats) => { s with hits := 0 }")
          ["fun s => { s with hits := 0 } : Stats → Stats",
           "fun s n => Stats.mk 1 n : Stats → Nat → Stats",
           "fun o => { o with i.x := 10 } : Out → Out",
           "fun s => { id' s with hits := 2 } : Stats → Stats",
           "fun s => Stats.mk 0 s.2.1 : Stats → Stats"] },
    { name := "13q: numeral patterns at Nat: 0, 1, n+2; structural recursion through n+1", run := fun _ =>
        okLib ("import Prelude\ndef cls : Nat → Nat\n  | 0 => 10\n  | 1 => 11\n  | n+2 => n\n" ++
          "#term cls 0\n#term cls 1\n#term cls 7\ndef t : cls 7 = 5 := rfl\n" ++
          "def sum : Nat → Nat\n  | 0 => 0\n  | n + 1 => n + 1 + sum n\n#term sum 4\n" ++
          "def m (p : Nat × Nat) : Nat := match p with\n  | (0, k) => k\n  | (n@(_ + 3), _) => n\n  | _ => 1\n" ++
          "#term m (0, 5)\n#term m (4, 0)\n#term m (2, 0)\n" ++
          "def h : Nat → Nat\n  | 0x10 => 1\n  | 0b11 => 2\n  | .succ .zero => 3\n  | _ => 0\n#term h 16\n#term h 3\n#term h 1\n#term h 4\n" ++
          "def F : Nat → Type\n  | 0 => Bool\n  | _ => Nat\ndef f0 : F 0 := .true\ndef f5 : F 5 := 7")
          ["10", "11", "5", "10", "5", "4", "1", "1", "2", "3", "0"] },
    { name := "13q: literal patterns on words (UIntN, a definition of it) and strings, with a catch-all", run := fun _ =>
        okLib ("import Word\nimport Text\ndef op (b : Word.U8) : Nat := match b with\n  | 0x3F => 1\n  | 0 => 2\n  | _ => 3\n" ++
          "#term op 63\n#term op 0\n#term op 9\n" ++
          "def BV (n : Nat) : Type := Word.UIntN n\ndef g : BV 4 → Nat\n  | 15 => 1\n  | x => Nat.add 100 x.toNat\n#term g 15\n#term g 3\n" ++
          "def two (a : Word.U8) (n : Nat) : Nat := match a, n with\n  | 1, 0 => 10\n  | 1, k+1 => k\n  | _, _ => 0\n" ++
          "#term two 1 0\n#term two 1 5\n#term two 2 0\n" ++
          "def s : String → Nat\n  | \"a\" => 1\n  | \"bc\" => 2\n  | _ => 0\n#term s \"bc\"\n#term s \"b\"")
          ["1", "2", "3", "1", "103", "10", "4", "0", "2", "0"] },
    { name := "13q: literal pattern errors", run := fun _ => do
        failsLibW "import Word\ndef f (b : Word.U8) : Nat := match b with\n  | 0 => 1\n  | 1 => 2"
          "a match on literals of type Word.U8 needs a catch-all case"
        failsLibW "import Word\ndef f (b : Word.U8) : Nat := match b with\n  | n + 1 => 1\n  | _ => 2"
          "a pattern `n + k` needs a Nat"
        failsLib "import Prelude\ninductive Color where\n  | red\n  | green\ndef f : Color → Nat\n  | 0 => 1\n  | _ => 2"
          "a literal pattern needs Nat, or a type T with literals and an equality test"
        failsLib "import Prelude\ndef f : Bool → Nat\n  | .true => 0\n  | 1 => 1\n  | _ => 2"
          "Bool is a data type: match on its constructors"
        failsLib "import Prelude\ndef f : Nat → Nat\n  | 300 => 1\n  | _ => 2"
          "the numeral pattern 300 is too large"
        failsLib "import Prelude\ndef f (m : Nat) : Nat → Nat\n  | n + m => 1\n  | _ => 2"
          "a pattern `p + k` needs a numeral `k`"
        failsLibW "import Word\ndef f (b : Word.U8) : Nat := match b with\n  | 0 => 1\n  | .mk _ => 2\n  | _ => 3"
          "can't be mixed with other patterns" },
    { name := "recursion over a family at a concrete index", run := fun _ =>
        okLib ("import Prelude\ndef len : SyntaxF .false → Nat\n  | .nil => 0\n  | .cons _ xs => Nat.succ (len xs)\n" ++
          "#term len (.cons .missing (.cons .missing .nil))") ["2"] },
    { name := "mutual inductive types", run := fun _ =>
        okLib ("import Prelude\nmutual\ninductive Tm where\n  | var (i : Nat)\n  | lam (body : Tm)\n  | app (f : Tm) (args : Tms)\n" ++
          "inductive Tms where\n  | nil\n  | cons (t : Tm) (ts : Tms)\nend\nmutual\ndef size : Tm → Nat\n  | .var _ => 1\n" ++
          "  | .lam b => Nat.succ (size b)\n  | .app f args => Nat.add (size f) (sizes args)\ndef sizes : Tms → Nat\n" ++
          "  | .nil => 0\n  | .cons t ts => Nat.add (size t) (sizes ts)\nend\n" ++
          "#term size (.app (.lam (.var 0)) (.cons (.var 1) (.cons (.var 2) .nil)))") ["4"] },
    { name := "opaque types and an inductive declared in one mutual block", run := fun _ =>
        okLib ("import Prelude\nmutual\ninductive A where\n  | a0\n  | a1 (b : B)\naxiom B : Type\nend\n" ++
          "def f : A → Nat\n  | .a0 => 0\n  | .a1 _ => 1\n" ++
          "def g (x : B) : Nat := f (.a1 x)\n#term f .a0") ["0"] },
    { name := "opaque types only in a mutual block, in reverse dependency order", run := fun _ =>
        okLib ("import Prelude\nmutual\naxiom Y (x : X) : Type\naxiom X : Type\nend\n" ++
          "def id (x : X) : X := x") [] },
    { name := "mutual inductive types with shared parameters", run := fun _ =>
        okLib ("import Prelude\nmutual\ninductive Tree (A : Type) where\n  | leaf (a : A)\n  | node (kids : Forest A)\n" ++
          "inductive Forest (A : Type) where\n  | nil\n  | cons (t : Tree A) (rest : Forest A)\nend\n" ++
          "def t : Tree Nat := .node (.cons (.leaf .zero) (.cons (.leaf (.succ .zero)) .nil))\n" ++
          "mutual\ndef treeSize : Tree Nat → Nat\n  | .leaf _ => 0\n  | .node k => forestSize k\n" ++
          "def forestSize : Forest Nat → Nat\n  | .nil => 0\n  | .cons t r => Nat.succ (Nat.add (treeSize t) (forestSize r))\nend" ++
          "#term treeSize t") ["2"] },
    { name := "mutual inductive families with indices", run := fun _ =>
        okLib ("import Prelude\nmutual\ninductive Even : Nat → Type where\n  | zero : Even 0\n" ++
          "  | succ {n : Nat} (h : Odd n) : Even (Nat.succ n)\n" ++
          "inductive Odd : Nat → Type where\n  | succ {n : Nat} (h : Even n) : Odd (Nat.succ n)\nend\n" ++
          "def two : Even 2 := Even.succ (Odd.succ Even.zero)\n" ++
          "mutual\ndef isEven {n : Nat} : Even n → Nat\n  | .zero => 0\n  | .succ h => Nat.succ (isOdd h)\n" ++
          "def isOdd {n : Nat} : Odd n → Nat\n  | .succ h => isEven h\nend\n" ++
          "#term isEven two") ["1"] },
    { name := "mutual inductive types must share their parameters", run := fun _ =>
        failsLib ("import Prelude\nmutual\ninductive Tree (A : Type) where\n  | leaf (a : A)\n" ++
          "inductive Forest (B : Type) where\n  | nil\nend") "must share the same parameters" },
    { name := "the constructors of mutual types are named per type: Ev.s and Od.s", run := fun _ => do
        okLib ("import Prelude\nmutual\ninductive Ev where\n  | z\n  | s (o : Od)\ninductive Od where\n  | s (e : Ev)\nend\n#check Ev.z\n#check Od.s\n" ++
          "def two : Ev := .s (.s .z)\ndef three : Od := Od.s (Ev.s (.s Ev.z))\n" ++
          "mutual\ndef evN : Ev → Nat\n  | .z => 0\n  | Ev.s o => Nat.succ (odN o)\ndef odN : Od → Nat\n  | .s e => Nat.succ (evN e)\nend\n" ++
          "#term evN two\n#term odN three\n#term two")
          ["Ev.z : Ev_Od .Ev", "Od.s : Ev_Od .Ev → Ev_Od .Od", "2", "3", ".s (.s .z)"]
        failsLib ("import Prelude\nmutual\ninductive Ev where\n  | z\n  | s (o : Od)\ninductive Od where\n  | s (e : Ev)\nend\ndef bad : Od := .z") "Ev_Od .Od has no constructor z"
        failsLib ("import Prelude\nmutual\ninductive Ev where\n  | z\n  | s (o : Od)\ninductive Od where\n  | s (e : Ev)\nend\ndef f : Ev → Nat\n  | .s _ => 1") "missing case for constructor Ev.z"
        failsLib "inductive T where\n  | a.b" "a constructor's name is a single identifier, not a.b"
        -- the hover on `.s` is the member's constructor
        let prelude ← IO.FS.readFile "lib/Prelude.wiz"
        let init : CommandState ZeroOneMany := { trustedModule := Tests.libModule, loader := fun m => if m == "Prelude" then some prelude else none }
        let src := "import Prelude\nmutual\ninductive Ev where\n  | z\n  | s (o : Od)\ninductive Od where\n  | s (e : Ev)\nend\ndef one : Od := .s .z\n"
        let (s, _) := Query.elaborate {} src { init with termInfo := true }
        checkEq "(some (Od.s, Ev_Od .Ev → Ev_Od .Od))" (toString (Query.hoverAt s ((src.splitOn ".s .z")[0]!.length + 1))) },
    { name := "mutual types sharing a constructor name, compiled (C and LLVM)", run := fun _ => do
        let src := "import IO\nimport Deriving\nmutual\ninductive Ev where\n  | z\n  | s (o : Od)\n  deriving Text.Repr\ninductive Od where\n  | s (e : Ev)\nend\n" ++
          "mutual\ndef evN : Ev → Nat\n  | .z => 0\n  | .s o => Nat.succ (odN o)\ndef odN : Od → Nat\n  | Od.s e => Nat.succ (evN e)\nend\n" ++
          "def mk : Nat → Ev\n  | .zero => .z\n  | .succ n => .s (.s (mk n))\n" ++
          "def main : IO Unit := do\n  IO.println (IO.Nat.toString (evN (mk 5)));\n  IO.println (Text.Repr.repr (mk 1));\n  IO.println (Text.Repr.repr (Od.s Ev.z))\n"
        ioRun src "10\nEv.s (Od.s Ev.z)\nOd.s Ev.z\n"
        ioRun src "10\nEv.s (Od.s Ev.z)\nOd.s Ev.z\n" (llvm := true) },
    { name := "tactic keywords are not reserved", run := fun _ =>
        okLib "import Prelude\ndef f (first exact : Nat) : Nat := Nat.add first exact\n#term f 1 2\ndef t : Nat := by exact 3" ["3"] },
    { name := "a catch-all of a recursive definition is the value at hand", run := fun _ =>
        okLib ("import Prelude\ndef g : Nat → Nat\n  | .succ k => g k\n  | x => Nat.succ x\n" ++
          "def t : g 3 = 1 := rfl\n#term g 3") ["1"] },
    { name := "structural recursion through a function field of a mutual family", run := fun _ =>
        okLib ("import Prelude\nmutual\ninductive A where\n  | a0\n  | a1 (f : Unit → A)\n" ++
          "inductive B where\n  | b0\n  | b1 (x : A)\nend\n" ++
          "def depthA : A → Nat\n  | .a1 f => Nat.succ (depthA (f ()))\n  | .a0 => 0\n" ++
          "#term depthA (.a1 (fun _ => .a1 (fun _ => .a0)))") ["2"] },
    { name := "13c: if, &&, || and ! in the Prelude", run := fun _ =>
        okLib ("import Prelude\ndef f (b : Bool) (n : Nat) : Nat := if b then n + 1 else 0\n#term f .true 3\n" ++
          "#term if Nat.beq 1 1 && !(Nat.beq 2 3) then \"yes\" else \"no\"\n" ++
          "#term Nat.beq 1 1 && !(Nat.beq 2 3) || Bool.false\n#term (Bool.false || Bool.true) && Bool.false\n" ++
          "def nested (n : Nat) : Nat := match n with\n  | .zero => if Nat.beq n 0 then 1 else 2\n  | .succ m => m\n#term nested 0\n" ++
          "def t1 (b : Bool) : (Bool.true && b) = b := rfl\ndef t2 (b : Bool) : (Bool.false || b) = b := rfl\n")
          ["4", "\"yes\"", ".true", ".false", "1"] },
    { name := "13c: && and || short-circuit in compiled code", run := fun _ =>
        ioRun ("import IO\npartial def spin (n : Nat) : Bool := spin n\n" ++
          "def main : IO Unit := IO.println (if Bool.false && spin 0 then \"bad\" else if Bool.true || spin 1 then \"lazy ok\" else \"bad\")")
          "lazy ok\n" },
    { name := "13d: Functor and Applicative (import Functor)", run := fun _ =>
        okLib ("import Functor\n#term Nat.add <$> Option.some 1 <*> Option.some 2\n" ++
          "#term (fun (a b : Nat) => (a, b)) <$> List.cons 1 (List.cons 2 .nil) <*> List.cons 3 .nil\n" ++
          "#term Nat.succ <$> List.cons 1 (List.cons 2 .nil)\n#term Nat.succ <$> (Except.error \"e\" : Except String Nat)\n" ++
          "def addOpt (x y : Option Nat) : Option Nat := do\n  a ← x;\n  b ← y;\n  Monad.pure (a + b)\n#term addOpt (.some 1) (.some 2)\n" ++
          "def pairT : TacticM (Nat × Nat) := (fun (a b : Nat) => (a, b)) <$> TacticM.pure 1 <*> TacticM.pure 2\n")
          [".some 3", ".cons (1, 3) (.cons (2, 3) .nil)", ".cons 2 (.cons 3 .nil)", ".error \"e\"", ".some 3"] },
    { name := "13d: <$> and <*> for IO, from its Monad instance", run := fun _ =>
        ioRun ("import IO\nimport Functor\ndef main : IO Unit := do\n  n ← Nat.add <$> IO.pure 40 <*> IO.pure 2;\n" ++
          "  IO.println (IO.Nat.toString n)") "42\n" },
    { name := "13e: ∃ binders, ¬, and ASCII spellings (import Logic)", run := fun _ =>
        okLib ("import Logic\ndef t1 : ∃ n, n = 3 := Logic.Ex.intro (fun n => n = 3) 3 rfl\n" ++
          "def t2 : ∃ n : Nat, n + n = 4 := Logic.Ex.intro _ 2 rfl\ndef t3 : ∃ (n : Nat), n = 3 := Logic.Ex.intro _ 3 rfl\n" ++
          "def t5 : ∃ (n : Nat) m, n = m ∧ m = n := Logic.Ex.intro (fun n => ∃ m, n = m ∧ m = n) 3 (Logic.Ex.intro (fun m => 3 = m ∧ m = 3) 3 (rfl, rfl))\n" ++
          "def same {A : Type} (P : A → A → Prop) : (∃ x y : A, P x y) → @Logic.Ex A (fun x => @Logic.Ex A (fun y => P x y)) := fun h => h\n" ++
          "def swap {A : Type} {P : A → A → Prop} (h : ∃ x y, P x y) : ∃ y x, P x y :=\n" ++
          "  Logic.Ex.elim h (fun x h' => Logic.Ex.elim h' (fun y p => Logic.Ex.intro (fun y => ∃ x, P x y) y (Logic.Ex.intro (fun x => P x y) x p)))\n" ++
          "def nope : ¬ (exists (b : Bool), b = .true ∧ b = .false) :=\n  fun h => Logic.Ex.elim h (fun b p => Logic.Bool.trueNeFalse (Logic.Eq.trans (Logic.Eq.symm p.1) p.2))\n" ++
          "def t7 : forall (n : Nat), n = n := fun n => rfl\n" ++
          "def t8 {P Q : Prop} (h : P <-> Q) (p : P) : (Q /\\ P) \\/ False := Logic.Or.inl (h.1 p, p)\n#check t5")
          ["t5 : ∃ n, ∃ m, n = m ∧ m = n"] },
    { name := "13f: let with a tuple pattern of three or more names", run := fun _ =>
        okLib ("import Prelude\ndef f (p : Nat × Nat × Nat) : Nat := let (a, b, c) := p; a + b * c\n#term f (1, 2, 3)\n" ++
          "def g (p : Nat × Bool × Nat × Nat) : Nat := let (a, b, c, d) := p; match b with\n  | .true => a + c + d\n  | .false => 0\n" ++
          "#term g (1, .true, 3, 4)\ndef tuple : Nat := 7\ndef noCapture (p : Nat × Nat × Nat) : Nat := let (a, b, c) := p; tuple\n" ++
          "#term noCapture (1, 2, 3)\naxiom Tok : Type\naxiom Tok.close : (1 t : Tok) → Unit\n" ++
          "def lin (1 p : Nat × Tok × Tok) : Unit × Unit :=\n  let 1 (n, s, t) := p;\n  (Tok.close s, Tok.close t)\n")
          ["7", "8", "7"] },
    { name := "... and a linear one still binds each component once", run := fun _ =>
        failsLib ("import Prelude\naxiom Tok : Type\naxiom Tok.close : (1 t : Tok) → Unit\n" ++
          "def lin (1 p : Nat × Tok × Tok) : Unit × Unit :=\n  let 1 (n, s, t) := p;\n  (Tok.close s, Tok.close s)\n")
          "quantity 1 but used" },
    -- the `let` pattern is the general pattern form: its components may be patterns (a
    -- three-name tuple was an elaborator special case; `tuplePat` is a tuple pattern)
    { name := "13f: a `let` tuple pattern takes patterns, not only names (nested tuple, `_`)", run := fun _ => do
        okLib ("import Prelude\ndef f (p : (Nat × Nat) × Nat × Nat) : Nat := let ((a, b), c, d) := p; a + b + c + d\n" ++
          "#term f ((1, 2), 3, 4)\n" ++
          "def g (p : Nat × Nat × Nat) : Nat := let (a, _, c) := p; a + c\n" ++
          "#term g (4, 9, 5)")
          ["10", "9"]
        -- with a quantity the components are still names: one split each
        failsLib ("import Prelude\ndef f (1 p : (Nat × Nat) × Nat × Nat) : Nat :=\n  let 1 ((a, b), c, d) := p;\n  a")
          "its components are names or `_`" },
    -- (13k) list literals: a Prelude macro
    { name := "list literals: [a, b, c], [], nested, multi-line, with ++", run := fun _ =>
        okLib ("import Prelude\ndef xs : List Nat := [1, 2, 3]\ndef ys : List String := []\n" ++
          "def zs : List (List Nat) := [[], [1], [Nat.add 1 1, 3]]\ndef ws : List Nat := [\n  4,\n  5\n]\n" ++
          "def t : List.length [1, 2, 3] = 3 := rfl\n" ++
          "#term xs\n#term ys\n#term zs\n#term ws ++ [6]\n#term List.length ([] : List Nat)")
          [".cons 1 (.cons 2 (.cons 3 .nil))", ".nil", ".cons .nil (.cons (.cons 1 .nil) (.cons (.cons 2 (.cons 3 .nil)) .nil))",
           ".cons 4 (.cons 5 (.cons 6 .nil))", "0"] },
    { name := "... in patterns: [], [x], [x, y], inside tuples, constructors, ⟨…⟩ and x@p", run := fun _ =>
        okLib ("import Prelude\ndef len : List Nat → Nat\n  | [] => 0\n  | [_] => 1\n  | [_, _] => 2\n  | _ => 9\n" ++
          "def f (p : List Nat × List Nat) : Nat := match p with\n  | ([x], [y, z]) => Nat.add x (Nat.add y z)\n" ++
          "  | ([], _) => 0\n  | (.cons x _, _) => x\n" ++
          "def g : List (List Nat) → Nat\n  | .cons [x] _ => x\n  | _ => 0\n" ++
          "structure P where\n  a : List Nat\n  b : Nat\ndef h : P → Nat\n  | ⟨[x], _⟩ => x\n  | _ => 0\n" ++
          "def k : List Nat → List Nat\n  | xs@[_] => xs ++ xs\n  | xs => xs\n" ++
          "#term len []\n#term len [5]\n#term len [5, 6]\n#term len [5, 6, 7]\n#term f ([1], [2, 3])\n#term g [[7]]\n" ++
          "#term h ⟨[8], 0⟩\n#term k [9]")
          ["0", "1", "2", "9", "6", "7", "8", ".cons 9 (.cons 9 .nil)"] },
    { name := "... numerals in a list literal are elaborated at the element type (7e)", run := fun _ => do
        let lib ← preludeLoader
        let int ← IO.FS.readFile "lib/Int.wiz"
        let input := "import Word\nimport Int\n#term ([1, 2] : List Word.U8)\n#term ([1, 2] : List Int)\n" ++
          "def w : List Word.U8 := [255, 1 + 2]\n#term w"
        let s := runFrontend (R := ZeroOneMany) input { trustedModule := Tests.libModule, loader := fun m => if m == "Int" then some int else lib m }
        let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render input
        unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
        checkEq (repr [".cons (.mk 1 ()) (.cons (.mk 2 ()) .nil)", ".cons 1 (.cons 2 .nil)", ".cons (.mk 255 ()) (.cons (.mk 3 ()) .nil)"]).pretty
          (repr (s.messages.toList.map (·.text))).pretty },
    { name := "... instance binders and Enum [..] still parse", run := fun _ =>
        okLib ("import Prelude\ndef f {m : Type → Type} [Monad m] : m Nat := Monad.pure 1\n" ++
          "def g : (m : Type → Type) → [Monad m] → m Nat := fun m => Monad.pure 2\n" ++
          "def h : [inst : Monad TacticM] → Nat := 3\ndef E : Type := Enum [a, b]") },
    -- (13l) `++` is a class method
    { name := "++ appends lists and strings (class Append)", run := fun _ =>
        okLib ("import Prelude\ndef a (ys : List Nat) : List Nat := .cons 1 .nil ++ ys ++ .nil\n" ++
          "def b {A : Type} (xs : List A) : List A := xs ++ xs\ndef c (s : String) : String := \"<\" ++ s ++ \">\"\n" ++
          "#term a [2]\n#term b [1]\n#term c \"x\"")
          [".cons 1 (.cons 2 .nil)", ".cons 1 (.cons 1 .nil)", "\"<x>\""] },
    -- (13k) `x :: xs` is `List.cons x xs`
    { name := "13k: x :: xs is List.cons: right-associative, in patterns, printed back", run := fun _ =>
        okLib ("import Prelude\n#term 1 :: [2]\ndef ys : List Nat := 1 :: 2 :: [3]\n#term ys\n" ++
          "def len : List Nat → Nat\n  | [] => 0\n  | x :: xs => Nat.succ (len xs)\n#term len ys\n" ++
          "def prepend (x : Nat) (xs ys : List Nat) : List Nat := x :: xs ++ ys\n" ++
          "#term prepend 0 [1] [2, 3]\n" ++
          "#check fun (x : Nat) (xs ys : List Nat) => x :: xs ++ ys\n" ++
          "#check fun (x : Nat) (xs : List Nat) => List.cons x xs")
          [".cons 1 (.cons 2 .nil)", ".cons 1 (.cons 2 (.cons 3 .nil))", "3",
           ".cons 0 (.cons 1 (.cons 2 (.cons 3 .nil)))",
           "fun x xs ys => x :: xs ++ ys : Nat → List Nat → List Nat → List Nat",
           "fun x xs => x :: xs : Nat → List Nat → List Nat"] },
    -- (13m) `local` notation
    { name := "local notation is used in its module and not seen by importers", run := fun _ => do
        okLoc locMod "import Loc\n#term greet \"a\" &&& \"b\"\n#term three" ["\"hi a!b\"", ".cons 1 (.cons 2 (.cons 3 .nil))"]
        failsLoc locMod "import Loc\ndef x : String := \"a\" & \"b\"" "unexpected character '&'"
        -- the local keyword is an identifier again
        okLoc locMod "import Loc\ndef shout : Nat := 4\n#term shout" ["4"] },
    { name := "... an importer may define the same notation at another meaning", run := fun _ =>
        okLoc locMod "import Loc\ninfixr:67 \" & \" => List.append\n#term [1] & [2]\nsyntax (name := shout) \"shout\" term : term\nmacro_rules\n  | `(term| shout $x) => `(term| [$x])\n#term shout 1"
          [".cons 1 (.cons 2 .nil)", ".cons 1 .nil"] },
    { name := "local instance: found in its module, not by importers (11w)", run := fun _ => do
        let m := "import Prelude\nnamespace __root__\nclass Dflt (A : Type) where\n  dflt : A\nlocal instance : Dflt Nat := Dflt.mk 7\ndef seven : Nat := Dflt.dflt\nend\n"
        okLoc m "import Loc\n#term seven" ["7"]
        failsLoc m "import Loc\ndef x : Nat := Dflt.dflt" "failed to synthesize an instance of Dflt Nat"
        -- the importer may give its own
        okLoc m "import Loc\ninstance : Dflt Nat := Dflt.mk 3\n#term (Dflt.dflt : Nat)" ["3"] },
    { name := "... in the main file it is ordinary notation; only grammar commands can be local", run := fun _ => do
        okLib "import Prelude\nlocal infixl:65 \" +! \" => Nat.add\n#term 1 +! 2" ["3"]
        failsLib "import Prelude\nlocal def x : Nat := 1" "can be `local`" },
    -- keyword scopes (13j): `when`/`yes`/`no` are keywords inside `run_calc … done` only
    -- (not `if`/`then`/`else`: the Prelude's `if` (13c) reserves those in every file)
    { name := "keyword scope: a DSL's keywords are identifiers outside it (13j)", run := fun _ =>
        okLib (calcDsl " (keywords := calc_kw)" ++
          "#term run_calc when [isZero] [0] yes [no] [yes] no [no (no yes)] done\n" ++
          "#term run_calc when [isZero] [yes] yes [5] no [no 7] done") ["2", "8"] },
    { name := "... and not its own identifiers", run := fun _ =>
        failsLib (calcDsl " (keywords := calc_kw)" ++ "#term run_calc [no] yes done")
          "identifier ('yes' is a keyword here)" },
    { name := "13o: a word reserved by a notation is an error that names the notation", run := fun _ =>
        failsLib "import Prelude\nsyntax:lead (name := shout) \"shout\" term : term\ndef shout : Nat := 1"
          "'shout' is a keyword: the notation `shout …` of this file" },
    { name := "13o: `if` on a value that is not a Bool says so", run := fun _ =>
        failsLib "import Prelude\ndef a (n : Nat) : Nat := if n then 1 else 2"
          "the value matched has type Nat, which has no constructor .true (its constructors: .zero, .succ); the condition of `if`" },
    { name := "... without the scope the DSL's `when` is an application", run := fun _ => do
        let prelude ← IO.FS.readFile "lib/Prelude.wiz"
        let input := calcDsl "" ++ "#term run_calc when [isZero] [0] yes [no] [yes] no [no (no yes)] done"
        let s := runFrontend (R := ZeroOneMany) input { trustedModule := Tests.libModule, loader := fun m => if m == "Prelude" then some prelude else none }
        check ((s.messages.filter (·.severity == .error)).size > 0) "expected errors" },
    { name := "notation prints as notation: arithmetic, lists, Booleans, logic (11r)", run := fun _ =>
        okLib ("import Prelude\nimport Logic\n#check fun (n : Nat) => n + 1\n#check fun (a b : Nat) => a * (b + 1) - a\n" ++
          "#check fun (xs ys : List Nat) => xs ++ ys\n#check [1, 2, 3]\n#check ([] : List Nat)\n" ++
          "#check fun (x : Nat) (xs : List Nat) => List.cons x xs\n" ++
          "#check fun (b c : Bool) => if b then c else !c\n#check fun (b c : Bool) => b && c || !b\n" ++
          "#check fun (P Q : Prop) => P ∧ Q → Q ∨ ¬ P\n#check ∃ (n : Nat), n = n\n#check fun (f : Nat → Nat) => (fun x => x) (f 1) + 2")
          ["fun n => n + 1 : Nat → Nat", "fun a b => a * (b + 1) - a : Nat → Nat → Nat",
           "fun xs ys => xs ++ ys : List Nat → List Nat → List Nat", "[1, 2, 3] : List Nat", "[] : List Nat",
           "fun x xs => x :: xs : Nat → List Nat → List Nat",
           "fun b c => if b then c else !c : Bool → Bool → Bool", "fun b c => b && c || !b : Bool → Bool → Bool",
           "fun P Q => P ∧ Q → Q ∨ ¬P : Prop → Prop → Prop", "∃ n, n = n : Prop",
           "fun f => (fun x => x : Nat → Nat) (f 1) + 2 : (Nat → Nat) → Nat"] },
    { name := "... not with set_option pp.notation false (or pp.all)", run := fun _ =>
        okLib ("import Prelude\nset_option pp.notation false\n#check fun (n : Nat) => n + 1\n#check [1]\n" ++
          "set_option pp.notation true\n#check [1]\nset_option pp.all true\n#check [1]")
          ["fun n => HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) n 1 : Nat → Nat", "List.cons Nat 1 (List.nil Nat) : List Nat",
           "[1] : List Nat", "List.cons Nat 1 (List.nil Nat) : List Nat"] },
    { name := "... in messages: a type mismatch", run := fun _ =>
        failsLib "import Prelude\ndef f (n : Nat) : n + 1 = 2 := refl n" "expected: n + 1 = 2" },
    { name := "... user notation, declared unexpanders and parenthesisation", run := fun _ =>
        okLib ("import Prelude\ninfixr:67 \" :> \" => List.cons\ndef twice (n : Nat) : Nat := n + n\n" ++
          "syntax:lead (name := dbl) \"dbl \" term:max : term\napp_unexpander twice\n  | `(term| $f $x) => `(term| dbl $x)\n" ++
          "#check fun (x : Nat) (xs : List Nat) => List.cons x (List.cons x xs)\n#check fun (n : Nat) => twice (n + 1) * 2\n" ++
          "#check fun (n : Nat) => twice (twice n)")
          ["fun x xs => x :> x :> xs : Nat → List Nat → List Nat", "fun n => dbl (n + 1) * 2 : Nat → Nat",
           "fun n => dbl (dbl n) : Nat → Nat"] },
    { name := "... local notation's unexpanders end with the module", run := fun _ =>
        okLoc locMod "import Loc\n#check fun (x : Nat) (xs : List Nat) => List.cons x xs\n#check fun (a b : String) => a &&& b"
          ["fun x xs => x :: xs : Nat → List Nat → List Nat", "fun a b => a &&& b : String → String → String"] },
    { name := "... an unexpander that is not an Unexpander is rejected", run := fun _ =>
        failsLib "import Prelude\ndef notOne : Nat := 1\nattribute [app_unexpander List.nil] notOne" "is not an unexpander" },
    -- the import header (13u): imports first, top level only, not producible by an extension
    { name := "13u: the header is comments and imports, then declarations (accepted)", run := fun _ =>
        okLib ("-- a leading comment\n/- a block comment /- nested -/ -/\nimport Prelude\n-- between imports\nimport Logic\n" ++
          "def two : Nat := 1 + 1\n#term two") ["2"] },
    { name := "13u: an import after a declaration is an error", run := fun _ =>
        failsLoc "def locVal : Nat := 1\n"
          "import Prelude\ndef two : Nat := 1 + 1\nimport Loc\n#term two" "imports must precede declarations" },
    { name := "13u: an import inside `mutual` is an error naming the block", run := fun _ =>
        failsLoc "def locVal : Nat := 1\n"
          "import Prelude\nmutual\nimport Loc\ndef two : Nat := 1 + 1\nend"
          "not allowed inside a `mutual` block" },
    { name := "13u: a command macro that builds an `import` node is rejected", run := fun _ =>
        failsLoc "def locVal : Nat := 1\n"
          ("import Prelude\nsyntax (name := evil) \"evil_import\" : command\n" ++
           "def evilM : CommandMacro := fun _ =>\n" ++
           "  MacroM.pure (.cons (Syntax.mkNode \"command.import\" (.cons (.atom \"import\") (.cons (.ident \"Loc\") .nil))) .nil)\n" ++
           "attribute [macro command.evil] evilM\nevil_import") "only allowed at the top level" },
    { name := "13u: `(command| import M)` does not parse (a quotation cannot write one)", run := fun _ =>
        failsLib ("import Prelude\nsyntax (name := steal) \"steal\" : command\n" ++
          "macro_rules\n  | `(command| steal) => `(command| import Prelude)\n")
          "expected" },
    -- 13t: `<|`, `|>.` and `·` sections
    { name := "13t: `f <| x` is `f x` (right associative), `x |> f` is `f x` (left associative)", run := fun _ => do
        okLib ("import Prelude\n#term Nat.succ <| 4\n#term Nat.succ <| Nat.succ <| 5\n" ++
          "def sq (n : Nat) : Nat := n * n\n#term sq <| 1 + 2\n" ++
          "#term (fun (f : Nat → Nat) => f 1) <| Nat.succ\n" ++
          "#check fun (x : Nat) => x |> Nat.succ |> Nat.succ\n" ++
          "#check fun (x : Nat) => Nat.succ <| Nat.succ <| x")
          ["5", "7", "9", "2", "fun x => x |> Nat.succ |> Nat.succ : Nat → Nat",
           "fun x => Nat.succ <| Nat.succ <| x : Nat → Nat"] },
    { name := "13t: `x |>.f` is the same projection as `x.f` (nested paths too)", run := fun _ => do
        let decls := "import Prelude\nstructure In where\n  x : Nat\n  y : Nat\n" ++
          "structure Out where\n  i : In\n  n : Nat\n" ++
          "def o : Out := Out.mk (In.mk 1 2) 3\n" ++
          "def mk (n : Nat) : Out := Out.mk (In.mk n 0) n\n"
        okLib (decls ++ "#term o |>.n\n#term o |>.i.x\n#term o |>.i.y\n#term (mk 7) |>.n\n" ++
          "#check o.n\n#check o |>.n\n#check o.i.y\n#check o |>.i.y\n" ++
          "#check fun (p : Out) => p |>.i.y")
          ["3", "1", "2", "7", "o.2.1 : Nat", "o.2.1 : Nat", "o.1.2.1 : Nat", "o.1.2.1 : Nat",
           "fun p => p.1.2.1 : Out → Nat"]
        failsLib (decls ++ "#term o |>.z") "has no field 'z'"
        -- `|>.` needs the dot: `|>` is still the operator
        failsLib "import Prelude\n#term 1 |>.x" "no field 'x'" },
    { name := "13t: `(· + 1)` is a lambda whose parameters come from the expected type", run := fun _ => do
        okLib ("import Prelude\nimport Text\n#term List.length (Text.List.map (· + 1) [1, 2, 3])\n" ++
          "def inc : Nat → Nat := (1 + ·)\n#term inc 4\ndef mul : Nat → Nat → Nat := (· * ·)\n#term mul 3 4\n" ++
          "def twice : Nat → Nat := (· * 2)\n#term twice 5\ndef addN : Nat → Nat → Nat := (· + ·)\n#term addN 3 4\n" ++
          "#check ((· + 1) : Nat → Nat)")
          ["3", "5", "12", "10", "7", "fun x => x + 1 : Nat → Nat"]
        failsLib "import Prelude\n#check (· + 1)" "needs a function type"
        failsLib "import Prelude\ndef x := (· + 1)" "needs a function type"
        -- the hole is never a term on its own, and a nested paren is its own section
        failsLib "import Prelude\n#term · + 1" "write it inside parentheses"
        failsLib "import Prelude\n#term (· + 1) + 1" "a `·` section is a lambda" }
  ]

builtin_initialize registerGroup languageGroup

end Tests.Elab
