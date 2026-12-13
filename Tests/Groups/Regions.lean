import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-! ## Regions: borrow checking as typing (lib/Region.wiz, Feral RD12) -/

def regionsPush : String :=
  "def push1 {0 ρ : Region} (1 v : Region.Uniq ρ (List Nat)) : Region.Result1 Unit (Region.Uniq ρ (List Nat)) :=\n  let 1 (xs, v) := Region.Uniq.peek v;\n  .ok () (Region.Uniq.write v (List.cons 1 xs))\n"

def regionsLongest : String :=
  "def longest {0 ρa ρb : Region} (0 h : Region.Outlives ρa ρb) (x : Region.Shr ρa Nat) (y : Region.Shr ρb Nat) : Result (Region.Shr ρb Nat) :=\n" ++
  "  match Nat.lt x.val y.val with\n  | .true => .ok y\n  | .false => .ok (Region.Shr.weaken h x)\n"

/-- `swap` through two `&mut`, called on two locals borrowed in nested scopes. -/
def regionsSwap : String := r#"def swap {0 ρ₁ ρ₂ : Region} {A : Type} (1 x : Region.Uniq ρ₁ A) (1 y : Region.Uniq ρ₂ A) : Region.Result1 Unit ((1 _ : Region.Uniq ρ₁ A) × Region.Uniq ρ₂ A) :=
  let 1 (t, x) := Region.Uniq.peek x;
  let 1 (u, y) := Region.Uniq.peek y;
  .ok () (Region.Uniq.write x u, Region.Uniq.write y t)
"#

/-- A linked list through `&mut`: recursion on reborrows of the tails, and a cursor. -/
def regionsList : String := r#"partial def incrAll {0 ρ : Region} (1 l : Region.Uniq ρ (List Nat)) : Region.Result1 Unit (Region.Uniq ρ (List Nat)) :=
  Region.Uniq.reborrow l (fun ρ' h l r =>
    let 1 (v, r) := Region.Uniq.peek r;
    match v with
    | .nil => .ok () r
    | .cons x tail => (match Region.Uniq.borrow ρ' tail (fun ρt ht tail rt => incrAll rt) with
      | .ok q => let (u, tail) := q; .ok () (Region.Uniq.write r (List.cons (Nat.succ x) tail))
      | .err e => .err e r))
partial def pushBack.loop {0 ρ : Region} (x : Nat) (1 cur : Region.Mut ρ (List Nat) (List Nat)) : Region.Mut ρ (List Nat) (List Nat) :=
  let 1 (v, cur) := Region.Mut.peek cur;
  match v with
  | .cons y next => pushBack.loop x (Region.Mut.comp cur (fun (_ : List Nat) => (next, fun (n : List Nat) => List.cons y n)))
  | .nil => Region.Mut.set cur (List.cons x List.nil)
def pushBack {0 ρ : Region} (1 l : Region.Uniq ρ (List Nat)) (x : Nat) : Region.Result1 Unit (Region.Uniq ρ (List Nat)) :=
  .ok () (Region.Mut.release (pushBack.loop x (Region.Mut.whole l)))
def listMain (xs : List Nat) : Result (List Nat) :=
  match Region.Uniq.borrow Region.static xs (fun ρ h xs r =>
    match incrAll r with
    | .ok u r => pushBack r 7
    | .err e r => .err e r) with
  | .ok p => let (u, xs) := p; .ok xs
  | .err e => .err e
"#

/-- Returning one of two `&mut` borrows: `'a : 'b` is the evidence for `Mut.weaken`; the
lender not returned rides along in the backward function (`Mut.alongside`). -/
def regionsPick (bound : Bool := true) : String :=
  let (hb, hx) := if bound then ("(0 h : Region.Outlives ρa ρb) ", "Region.Mut.weaken h (Region.Mut.ofUniq x)") else ("", "Region.Mut.ofUniq x")
  s!"def pick \{0 ρa ρb : Region} {hb}(c : Bool) (1 x : Region.Uniq ρa Nat) (1 y : Region.Uniq ρb Nat) :
    Region.Borrowed (Region.Mut ρb Nat ((1 _ : Region.Uniq ρa Nat) × Region.Uniq ρb Nat)) ((1 _ : Region.Uniq ρa Nat) × Region.Uniq ρb Nat) :=
  match c with
  | .true => .ok (Region.Mut.alongside ({hx}) y (fun (x : Region.Uniq ρa Nat) (y : Region.Uniq ρb Nat) => (x, y)))
  | .false => .ok (Region.Mut.alongside (Region.Mut.ofUniq y) x (fun (y : Region.Uniq ρb Nat) (x : Region.Uniq ρa Nat) => (x, y)))
"

def regionsSetPick : String :=
  "def setPick {0 ρa ρb : Region} (0 h : Region.Outlives ρa ρb) (c : Bool) (1 x : Region.Uniq ρa Nat) (1 y : Region.Uniq ρb Nat) : Region.Result1 Unit ((1 _ : Region.Uniq ρa Nat) × Region.Uniq ρb Nat) :=\n" ++
  "  match pick h c x y with\n  | .ok m => .ok () (Region.Mut.finish (Region.Mut.set m 10))\n  | .err e q => .err e q\n"

/-- Two locals `a := 1` and `b := 2`, borrowed in nested scopes (`outer` first; the outer
handle is threaded through the inner scope), and `body` on the borrows `ra`, `rb`
(evidence `ha`, `hb`); `body` hands back `(ra, rb)` in a `Result1`. -/
def regionsTwo (name outer body : String) : String :=
  let (o, i) := if outer == "a" then ("a", "b") else ("b", "a")
  s!"def {name} : Result (Nat × Nat) :=
  match Region.Uniq.borrow Region.static {if o == "a" then 1 else 2} (fun ρ{o} h{o} {o} r{o} =>
    match Region.Uniq.borrowIn ρ{o} {if i == "a" then 1 else 2} r{o} (fun ρ{i} h{i} {i} r{o} r{i} =>
      match {body} with
      | .ok u q => let 1 (ra, rb) := q; .ok () (r{o}, r{i})
      | .err e q => let 1 (ra, rb) := q; .err e (r{o}, r{i})) with
    | .ok q r => let (u, x) := q; .ok x r
    | .err e r => .err e r) with
  | .ok p => let (x, y) := p; .ok {if o == "a" then "(y, x)" else "(x, y)"}
  | .err e => .err e
"

/-- Shared reborrows, zooms and pair borrows: the `ResultH.mapHandle`/`ofResult` paths of
`Uniq.share(In)`, `Uniq.zoom(In)` and `Uniq.both`. -/
def regionsOptics : String := r#"def share1 {0 ρ : Region} (1 r : Region.Uniq ρ (List Nat)) : Region.Result1 Nat (Region.Uniq ρ (List Nat)) :=
  Region.Uniq.share r (fun ρ' h x => .ok (List.length x.val))
def shareIn1 {0 ρa ρb : Region} (1 r : Region.Uniq ρb (List Nat)) (1 o : Region.Uniq ρa Nat) :
    Region.Result1 Nat ((1 _ : Region.Uniq ρa Nat) × Region.Uniq ρb (List Nat)) :=
  Region.Uniq.shareIn r o (fun ρ' h o x => .ok (List.length x.val) o)
def zoom1 {0 ρ : Region} (1 p : Region.Uniq ρ (Optic.Pair2 Nat Nat)) : Region.Result1 Nat (Region.Uniq ρ (Optic.Pair2 Nat Nat)) :=
  Region.Uniq.zoom Optic.Pair2.fstL p (fun ρ' h t x => let 1 (n, x) := Region.Uniq.peek x; .ok n (Region.Uniq.write x 9))
def both1 {0 ρ : Region} (1 p : Region.Uniq ρ (Nat × Nat)) : Region.Result1 Nat (Region.Uniq ρ (Nat × Nat)) :=
  Region.Uniq.both p (fun ρ' h a b =>
    let 1 (x, a) := Region.Uniq.peek a;
    let 1 (y, b) := Region.Uniq.peek b;
    .ok (Nat.add x y) (a, b))
def tShare : Result (Nat × List Nat) :=
  Region.Uniq.borrow Region.static (List.cons 1 (List.cons 2 List.nil)) (fun ρ h l r => share1 r)
def tShareIn : Result ((Nat × List Nat) × Nat) :=
  Region.Uniq.borrow Region.static 5 (fun ρa ha la ra =>
    Region.Uniq.borrowIn Region.static (List.cons 3 List.nil) ra (fun ρb hb lb ra rb =>
      shareIn1 rb ra))
def tZoom : Result (Nat × Optic.Pair2 Nat Nat) :=
  Region.Uniq.borrow Region.static (Optic.Pair2.mk 1 2) (fun ρ h l r => zoom1 r)
def tBoth : Result (Nat × (Nat × Nat)) :=
  Region.Uniq.borrow Region.static (1, 2) (fun ρ h l r => both1 r)
"#

/-- A returned borrow's spec as `final result` desugars it: one lender scope, the borrow
consumed (`Mut.close`) inside it; `final(result)` is the quantified `fin`, and the lender
comes back with `st.2 fin`. -/
def regionsFinal : String :=
  "def ret_self {0 ρ : Region} (1 v : Region.Uniq ρ Nat) : Region.Borrowed (Region.Mut ρ Nat Nat) (Region.Uniq ρ Nat) :=\n" ++
  "  Region.Borrowed.ok (Region.Mut.whole v)\n" ++
  "def ret_self.Spec (v : Nat) : Prop :=\n" ++
  "  (fin : Nat) → Data.Result.Holds (fun (r : (Nat × Nat)) => (r.1 = v) × (r.2 = fin)) (\n" ++
  "    Region.Uniq.borrow Region.static v (fun ρ1 h1 l1 v =>\n" ++
  "      match ret_self v with\n" ++
  "      | .ok m =>\n" ++
  "        let 1 (cur, m) := Region.Mut.peek m;\n" ++
  "        let 1 u := Region.Mut.close m fin;\n" ++
  "        .ok cur u\n" ++
  "      | .err e u => .err e u))\n" ++
  "def ret_self.spec_holds (v : Nat) : ret_self.Spec v := fun fin => (rfl, rfl)\n"

/-- At least one error mentions `fragment`, allowing a second diagnostic. Used where a
packed linear handle is rejected by both the scope's `RegionFree B` and quantity 1. -/
def failsLibsAny (input : String) (fragment : String) : IO Unit := do
  let s := runFrontend (R := ZeroOneMany) input { trustedModule := Tests.libModule, loader := ← libLoader }
  let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render input
  unless errs.any fun e => (e.splitOn fragment).length > 1 do
    throw (IO.userError s!"no error mentions '{fragment}':\n{"\n".intercalate errs.toList}")

/-- The front end's state for `src`, with every library importable. -/
def libsState (src : String) (unbox : Bool := false) : IO (CommandState ZeroOneMany) := do
  let s := runFrontend (R := ZeroOneMany) src
    { trustedModule := Tests.libModule, loader := ← libLoader, globals := { unboxStructs := unbox } }
  let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render src
  unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
  pure s

/-- The optimised IR of the program computing `n`: `n` and the functions lifted from it. -/
def libsIR (s : CommandState ZeroOneMany) (n : Name) : IO (List String) := do
  match (do
      let code ← (compileReachable s.globals s.builtins [n]).mapError toString
      IR.lowerProgram code (.global n) : Except String (Array IR.Decl)) with
  | .ok decls =>
    pure ((decls.filter (·.name.startsWith n)).toList.map (·.optimize.toString))
  | .error e => throw (IO.userError e)

/-- The objects allocated computing `n` on the checked heap (a leak is an error). -/
def libsAllocs (s : CommandState ZeroOneMany) (n : Name) : IO Nat := do
  match (do
      let code ← (compileReachable s.globals s.builtins [n]).mapError toString
      let decls ← IR.lowerProgram code (.global n)
      let (_, a) ← IR.runProgram (decls.map (·.optimize))
      pure a : Except String Nat) with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{n}: {e}")

def regionsGroup : Group where
  name := "regions"
  exercise := "lib/Region.wiz (Feral lifetimes)"
  parallel := true
  cases := [
    { name := "handles in different regions are different types; regions are inferred", run := fun _ => do
        okLibs ("import Region\ndef same {0 ρ : Region} (m : Region.Mut ρ Nat (List Nat)) : Region.Mut ρ Nat (List Nat) := m\n" ++
          "def get {0 ρ : Region} (x : Region.Shr ρ Nat) : Nat := x.val\n#term Region.Shr.borrow Region.static 4 (fun ρ h x => .ok (get x))") [".ok 4"]
        failsLibs "import Region\ndef bad {0 ρ ρ' : Region} (m : Region.Mut ρ Nat (List Nat)) : Region.Mut ρ' Nat (List Nat) := m" "mismatch"
        failsLibs "import Region\ndef bad {0 ρ ρ' : Region} (x : Region.Shr ρ Nat) : Region.Shr ρ' Nat := x" "mismatch" },
    { name := "a mutable borrow scope hands the lender back", run := fun _ =>
        okLibs ("import Region\n" ++ regionsPush ++
          "#term Region.Uniq.borrow Region.static List.nil (fun ρ h v r => push1 r)") [".ok ((), .cons 1 .nil)"] },
    { name := "outlives evidence from nested scopes lets a reference flow outward", run := fun _ =>
        okLibs ("import Region\n" ++ regionsLongest ++
          "#term Region.Shr.borrow Region.static 3 (fun ρa ha a => Region.Shr.borrow ρa 5 (fun ρb hb b =>\n" ++
          "  match longest hb a b with\n  | .ok r => .ok r.val\n  | .err e => .err e))") [".ok 5"] },
    { name := "without the bound, a &'a is not a &'b", run := fun _ =>
        failsLibs ("import Region\ndef longest {0 ρa ρb : Region} (x : Region.Shr ρa Nat) (y : Region.Shr ρb Nat) : Result (Region.Shr ρb Nat) :=\n" ++
          "  match Nat.lt x.val y.val with\n  | .true => .ok y\n  | .false => .ok x") "mismatch" },
    { name := "returning a borrow of a local is a type error (E0515)", run := fun _ =>
        failsLibs ("import Region\ndef bad {0 ρ : Region} (x : Region.Shr ρ Nat) : Result (Region.Shr ρ Nat) :=\n" ++
          "  Region.Shr.borrow ρ 5 (fun ρy hy y => .ok y)") "mismatch" },
    { name := "a borrow can't outlive its scope (E0597)", run := fun _ =>
        failsLibs ("import Region\n" ++ regionsLongest ++
          "def bad : Result Nat := Region.Shr.borrow Region.static 3 (fun ρa ha a =>\n" ++
          "  match Region.Shr.borrow ρa 5 (fun ρb hb b => longest hb a b) with\n  | .ok r => .ok r.val\n  | .err e => .err e)")
          "escapes the scope" },
    { name := "using the lender while it is mutably borrowed is a type error (E0499/E0502)", run := fun _ => do
        failsLibs ("import Region\n" ++ regionsPush ++
          "def bad : Result (Nat × List Nat) := Region.Uniq.borrow Region.static List.nil (fun ρ h v r =>\n" ++
          "  match push1 r with\n  | .ok u r => .ok (List.length v) r\n  | .err e r => .err e r)") "mismatch"
        failsLibs ("import Region\n" ++ regionsPush ++
          "def bad : Result (Unit × List Nat) := Region.Uniq.borrow Region.static List.nil (fun ρ1 h1 v r1 =>\n" ++
          "  match Region.Uniq.borrowIn ρ1 v r1 (fun ρ2 h2 v r1 r2 => match push1 r2 with\n" ++
          "    | .ok u r2 => .ok () (r1, r2)\n    | .err e r2 => .err e (r1, r2)) with\n" ++
          "  | .ok q r1 => .ok () r1\n  | .err e r1 => .err e r1)") "mismatch" },
    { name := "swap through two &mut, each borrow in its own region", run := fun _ =>
        okLibs ("import Region\n" ++ regionsSwap ++ regionsTwo "t" "a" "swap ra rb" ++ "#term t") [".ok (2, 1)"] },
    { name := "a linked list through &mut: recursion on reborrows of the tails, and a cursor", run := fun _ =>
        okLibs ("import Region\n" ++ regionsList ++ "#term listMain (List.cons 1 (List.cons 2 List.nil))")
          [".ok (.cons 2 (.cons 3 (.cons 7 .nil)))"] },
    { name := "returning one of two &mut borrows needs 'a : 'b (Mut.weaken)", run := fun _ => do
        okLibs ("import Region\n" ++ regionsPick ++ regionsSetPick ++
          regionsTwo "t1" "a" "setPick hb .true ra rb" ++ regionsTwo "t2" "a" "setPick hb .false ra rb" ++ "#term t1\n#term t2")
          [".ok (10, 2)", ".ok (1, 10)"]
        failsLibs ("import Region\n" ++ regionsPick (bound := false)) "mismatch"
        -- the bound pointing the wrong way: b is borrowed first, so only 'b : 'a is known
        failsLibs ("import Region\n" ++ regionsPick ++ regionsSetPick ++ regionsTwo "t" "b" "setPick ha .true ra rb") "mismatch" },
    { name := "a borrow is shortened, never lengthened, and a local's &mut can't be returned (E0515)", run := fun _ => do
        failsLibs ("import Region\ndef bad {0 σ : Region} (1 v : Region.Uniq σ Nat) : Region.Result1 Unit (Region.Uniq σ Nat) :=\n" ++
          "  Region.Uniq.reborrow v (fun ρ h v r => .ok () (Region.Mut.finish (Region.Mut.weaken h (Region.Mut.ofUniq r))))") "mismatch"
        -- (the borrow of `l` would have to leave in the result and be handed back too)
        failsLibs ("import Region\ndef bad {0 ρ : Region} (1 v : Region.Uniq ρ Nat) : Region.Borrowed (Region.Mut ρ Nat (Region.Uniq ρ Nat)) (Region.Uniq ρ Nat) :=\n" ++
          "  match Region.Uniq.borrow ρ 5 (fun ρl hl l rl => .ok (Region.Mut.ofUniq rl) rl) with\n" ++
          "  | .ok p => let (m, n) := p; .ok m\n  | .err e => .err e v") "escapes the scope" },
    { name := "two borrows of different regions are not interchangeable", run := fun _ =>
        failsLibs ("import Region\ndef same {0 ρ : Region} (1 x : Region.Uniq ρ Nat) (1 y : Region.Uniq ρ Nat) : Region.Result1 Unit ((1 _ : Region.Uniq ρ Nat) × Region.Uniq ρ Nat) := .ok () (x, y)\n" ++
          regionsTwo "t" "a" "same ra rb") "mismatch" },
    { name := "linear handles: a scope's handle is used once and handed back on every path (formerly KNOWN GAPs 1 and 3)", run := fun _ => do
        okLibs ("import Region\n" ++
          "def swap {0 ρa ρb : Region} (1 x : Region.Uniq ρa Nat) (1 y : Region.Uniq ρb Nat) : Region.Result1 Unit ((1 _ : Region.Uniq ρa Nat) × Region.Uniq ρb Nat) :=\n" ++
          "  Region.Uniq.read x (fun a x => Region.Uniq.read y (fun b y => Region.Result1.ok () (Region.Uniq.write x b, Region.Uniq.write y a)))\n" ++
          "-- `let mut a := 1; let mut b := 2; swap (&mut a) (&mut b); (a, b)`\n" ++
          "def main : Result (Nat × Nat) :=\n" ++
          "  match Region.Uniq.borrow Region.static 1 (fun ρa ha la x =>\n" ++
          "    match Region.Uniq.borrowIn Region.static 2 x (fun ρb hb lb x y => swap x y) with\n" ++
          "    | .ok ub x => .ok ub.2 x\n" ++
          "    | .err e x => .err e x) with\n" ++
          "  | .ok p => .ok (p.2, p.1)\n" ++
          "  | .err e => .err e\n" ++
          "#term main\n") [".ok (2, 1)"]
        -- E0499 by linearity: one &mut passed twice
        failsLibs ("import Region\n" ++
          "def swap {0 ρa ρb : Region} (1 x : Region.Uniq ρa Nat) (1 y : Region.Uniq ρb Nat) : Region.Result1 Unit ((1 _ : Region.Uniq ρa Nat) × Region.Uniq ρb Nat) :=\n" ++
          "  Region.Uniq.read x (fun a x => Region.Uniq.read y (fun b y => Region.Result1.ok () (Region.Uniq.write x b, Region.Uniq.write y a)))\n" ++
          "-- E0499: one &mut passed twice\n" ++
          "def dup : Result (Unit × Nat) := Region.Uniq.borrow Region.static 1 (fun ρ h l r =>\n" ++
          "  match swap r r with\n" ++
          "  | .ok u q => let 1 (r1, r2) := q; .ok () r1\n" ++
          "  | .err e q => let 1 (r1, r2) := q; .err e r1)\n") "quantity 1"
        -- gap 3 (a handle packed with its region) is now rejected by the scope's
        -- `RegionFree B`; see the R2 case below, which pins that escape. Here quantity 1
        -- is pinned by `swap r r` above.
        -- not forgeable
        failsLibs "import Region\ndef forge {0 ρ : Region} (s : List Nat) : Region.Uniq ρ (List Nat) := Region.Uniq.mk s" "private"
        -- KNOWN GAP (pinned; needs linear lenders and Copy, K3): the lender is an ω value,
        -- so a body that names the Lent token differently still reads it while it is lent (E0502)
        okLibs ("import Region\ndef lender (v : List Nat) : Result (Nat × List Nat) := Region.Uniq.borrow Region.static v (fun ρ h tok r =>\n" ++
          "  .ok (List.length v) (Region.Uniq.write r List.nil))\n#term lender (List.cons 1 List.nil)") [".ok (1, .nil)"] },
    { name := "handles can't be forged outside lib/Region.wiz (private constructors, 13b)", run := fun _ => do
        failsLibs "import Region\ndef forge {0 ρ : Region} : Region.Shr ρ Nat := Region.Shr.mk 5" "'Region.Shr.mk' is private to module Region"
        failsLibs "import Region\ndef forge {0 ρ : Region} (s : List Nat) : Region.Uniq ρ (List Nat) := Region.Uniq.mk s" "private"
        failsLibs "import Region\ndef forge {0 ρ : Region} : Region.Lent ρ Nat := .mk ()" "Region.Lent"
        failsLibs "import Region\ndef forge {0 ρ : Region} : Region.Shr ρ Nat := (5, ())" "Region.Shr"
        failsLibs ("import Region\nstructure MyShr (ρ : Region) (A : Type) where\n  val : A\n" ++
          "def forge {0 ρ : Region} : Region.Shr ρ Nat := MyShr.mk 5") "mismatch"
        -- nor through an equation with a look-alike (the kernel compares by shape; `rfl`
        -- compares in the elaborator's view)
        failsLibs ("import Region\nstructure MyShr (ρ : Region) (A : Type) where\n  val : A\n" ++
          "def forge {ρ : Region} (x : Nat) : Region.Shr ρ Nat := cast rfl (MyShr.mk x : MyShr ρ Nat)") "not definitionally equal" },
    { name := "shared reborrows, zooms and pair borrows keep the lender and hand it back", run := fun _ =>
        okLibs ("import Region\n" ++ regionsOptics ++ "#term tShare\n#term tShareIn\n#term tZoom\n#term tBoth")
          [".ok (2, .cons 1 (.cons 2 .nil))", ".ok ((1, .cons 3 .nil), 5)", ".ok (1, 9, 2, ())", ".ok (3, 1, 2)"] },
    { name := "the profunctor bridges: Uniq.zoomP, Mut.ofLensP and MutOpt.ofPrism keep the lender", run := fun _ =>
        okLibs ("import Region\nimport Logic\n" ++
          "def coprodPrism : Optic.PrismP (Optic.Coprod Nat Bool) (Optic.Coprod Nat Bool) Nat Nat :=\n" ++
          "  Optic.prism (fun c => match c with | .inl a => .inl a | .inr b => .inr (.inr b)) (fun a => .inl a)\n" ++
          "def showC : Optic.Coprod Nat Bool → String\n" ++
          "  | .inl n => \"inl \" ++ Text.Nat.repr n\n  | .inr b => match b with | .true => \"inr true\" | .false => \"inr false\"\n" ++
          "def somePrismTest {0 ρ : Region} (1 r : Region.Uniq ρ (Optic.Coprod Nat Bool)) : Region.Result1 Nat (Region.Uniq ρ (Optic.Coprod Nat Bool)) :=\n" ++
          "  match Region.MutOpt.ofPrism r coprodPrism with\n" ++
          "  | .some m => let 1 (x, m) := Region.Mut.peek m; let 1 u := Region.Mut.release (Region.Mut.set m 9); .ok x u\n" ++
          "  | .none u => .ok 0 u\n" ++
          "def tSome : Result (Nat × Optic.Coprod Nat Bool) :=\n" ++
          "  Region.Uniq.borrow Region.static (Optic.Coprod.inl 5) (fun ρ h l r => somePrismTest r)\n" ++
          "def tNone : Result (Nat × Optic.Coprod Nat Bool) :=\n" ++
          "  Region.Uniq.borrow Region.static (Optic.Coprod.inr Bool.true) (fun ρ h l r => somePrismTest r)\n" ++
          "#term match tSome with | .ok (n, c) => \"some \" ++ Text.Nat.repr n ++ \" \" ++ showC c | .err e => \"err\"\n" ++
          "#term match tNone with | .ok (n, c) => \"none \" ++ Text.Nat.repr n ++ \" \" ++ showC c | .err e => \"err\"\n" ++
          "def fstP : Optic.LensP (Optic.Pair2 Nat Nat) (Optic.Pair2 Nat Nat) Nat Nat := Optic.LensP.ofLens Optic.Pair2.fstL\n" ++
          "def zoomP1 {0 ρ : Region} (1 p : Region.Uniq ρ (Optic.Pair2 Nat Nat)) : Region.Result1 Nat (Region.Uniq ρ (Optic.Pair2 Nat Nat)) :=\n" ++
          "  Region.Uniq.zoomP fstP p (fun ρ' h t x => let 1 (n, x) := Region.Uniq.peek x; .ok n (Region.Uniq.write x 9))\n" ++
          "def borrowP {0 ρ : Region} (1 p : Region.Uniq ρ (Optic.Pair2 Nat Nat)) : Region.Result1 Nat (Region.Uniq ρ (Optic.Pair2 Nat Nat)) :=\n" ++
          "  let 1 m := Region.Mut.ofLensP p fstP;\n" ++
          "  let 1 (n, m) := Region.Mut.peek m;\n" ++
          "  let 1 u := Region.Mut.release (Region.Mut.set m 9);\n" ++
          "  .ok n u\n" ++
          "#term Region.Uniq.borrow Region.static (Optic.Pair2.mk 1 2) (fun ρ h l r => zoomP1 r)\n" ++
          "#term Region.Uniq.borrow Region.static (Optic.Pair2.mk 1 2) (fun ρ h l r => borrowP r)")
          ["\"some 5 inl 9\"", "\"none 0 inr true\"", ".ok (1, 9, 2, ())", ".ok (1, 9, 2, ())"] },
    { name := "a returned borrow's spec: one scope consumes it (final result); double consume and use after the scope are still rejected", run := fun _ => do
        okLibs ("import Region\n" ++ regionsFinal ++
          "#term Region.Uniq.borrow Region.static 3 (fun ρ h l v =>\n" ++
          "  match ret_self v with\n" ++
          "  | .ok m => let 1 (cur, m) := Region.Mut.peek m; let 1 u := Region.Mut.close m 9; .ok cur u\n" ++
          "  | .err e v => .err e v)\n") [".ok (3, 9)"]
        -- the borrow is consumed once, inside the scope: a second consume is a quantity
        -- error, not a silently duplicated handle
        failsLibs ("import Region\n" ++ regionsFinal ++
          "def bad {0 ρ : Region} (1 m : Region.Mut ρ Nat Nat) : Nat :=\n" ++
          "  Nat.add (Region.Mut.finish m) (Region.Mut.finish m)\n") "quantity"
        -- a use after the borrow was closed is rejected too
        failsLibs ("import Region\n" ++ regionsFinal ++
          "def bad {0 ρ : Region} (1 m : Region.Mut ρ Nat Nat) : Nat :=\n" ++
          "  let 1 u := Region.Mut.close m 1;\n" ++
          "  Region.Uniq.end u (fun x => Nat.add (Region.Mut.finish m) x)\n") "quantity" },
    { name := "with --unbox-structs a shared handle is its value at run time and its scope is its body run in place (22i); a linear &mut scope is its body run in place, but for the handle's cell", run := fun _ => do
        let s ← libsState ("import Region\n" ++ regionsPush ++
          "def get {0 ρ : Region} (x : Region.Shr ρ Nat) : Nat := x.val\n" ++
          "def scoped (xs : List Nat) : Result (Unit × List Nat) := Region.Uniq.borrow Region.static xs (fun ρ h v r => push1 r)\n" ++
          "def direct (xs : List Nat) : Result (Unit × List Nat) := .ok ((), List.cons 1 xs)\n" ++
          "def nested (a b : List Nat) : Result (List Nat × List Nat) :=\n" ++
          "  match Region.Uniq.borrow Region.static a (fun ρa ha a ra =>\n" ++
          "    match Region.Uniq.borrowIn ρa b ra (fun ρb hb b ra rb =>\n" ++
          "      match push1 rb with\n      | .ok u rb => .ok () (ra, rb)\n      | .err e rb => .err e (ra, rb)) with\n" ++
          "    | .ok q ra => .ok q.2 ra\n    | .err e ra => .err e ra) with\n" ++
          "  | .ok p => .ok (p.2, p.1)\n  | .err e => .err e\n" ++
          "def t1 : Result (Unit × List Nat) := scoped List.nil\n" ++
          "def t0 : Result (Unit × List Nat) := direct List.nil\n" ++
          "def t2 : Result (List Nat × List Nat) := nested List.nil List.nil\n#run t1\n#term t1\n#run t2\n" ++
          "def shared (xs : List Nat) : Result Nat := Region.Shr.borrow Region.static xs (fun ρ h x => .ok (List.length x.val))\n" ++
          "#run Region.Shr.borrow Region.static 4 (fun ρ h x => .ok (get x))") (unbox := true)
        let msgs := s.messages.toList.map (·.text)
        checkEq [".ok ((), .cons 1 .nil)", ".ok ((), .cons 1 .nil)", ".ok (.nil, .cons 1 .nil)", ".ok 4"] msgs
        -- `x.val` is `x`: no projection
        let getIR ← libsIR s "get"
        check (!getIR.isEmpty && getIR.all fun d => (d.splitOn "proj").length == 1)
          s!"no `get` declaration to check, or a projection:\n{"\n".intercalate getIR}"
        -- a shared borrow's scope is its body run in place: no closure, nothing lifted
        let shIR ← libsIR s "shared"
        check (shIR.length == 1 && shIR.all fun d => (d.splitOn "pap").length == 1)
          s!"shared: a closure:\n{"\n".intercalate shIR}"
        -- a linear `&mut` scope is its body run in place too: the `match`es on the handle
        -- (`T.casesOn1`) are unfolded and their known tags simplified (`simpKnown`), so
        -- nothing is lifted. KNOWN COST: the handle `Uniq` is still a cell (an inductive,
        -- not unboxed like a structure; it cannot be a structure with a linear field while a
        -- linear structure cannot be taken apart).
        -- Objects allocated without the scope / with one / with two nested (before: 3 15
        -- 29), and lifted decls (before: 8 23).
        checkEq "3 4 6" s!"{← libsAllocs s "t0"} {← libsAllocs s "t1"} {← libsAllocs s "t2"}"
        checkEq "1 1" s!"{(← libsIR s "scoped").length} {(← libsIR s "nested").length}" },
    { name := "R2: a scope's result type may not quantify over its fresh region (RegionFree B)", run := fun _ => do
        -- A legal result type: ordinary data, and a user type with the structural instance
        -- its author declared.
        okLibs ("import Region\nstructure P where\n  a : Nat\ninstance : Region.RegionFree P := Region.RegionFree.mk ()\n" ++
          "def okP : Result P := Region.Shr.borrow Region.static 1 (fun ρ h x => .ok (P.mk x.val))\n" ++
          "def useP (p : P) : Nat := p.a\n" ++
          "#term match okP with | .ok p => Result.ok (useP p) | .err e => Result.err e\n" ++
          "def okL : Result (List (Nat × Bool)) :=\n" ++
          "  Region.Shr.borrow Region.static 1 (fun ρ h x => .ok (List.cons (x.val, Bool.true) List.nil))\n" ++
          "#term okL")
          [".ok 1", ".ok (.cons (1, .true) .nil)"]
        -- The hole: `B := (0 r : Region) × Shr r A` is a closed type that packages the
        -- scope's fresh region and the handle. Before RegionFree this was accepted.
        failsLibs ("import Region\ndef esc (v : List Nat) : Result ((0 r : Region) × Region.Shr r (List Nat)) :=\n" ++
          "  Region.Shr.borrow Region.static v (fun ρ h x => .ok (ρ, x))") "Region.RegionFree"
        -- Every scope boundary, not only Shr.borrow, asks for the instance.
        failsLibs ("import Region\ndef esc : Result ((0 r : Region) × Unit) :=\n" ++
          "  Region.scope Region.static (fun ρ h => .ok (ρ, ()))") "Region.RegionFree"
        failsLibs ("import Region\ndef esc {0 ρ : Region} (1 v : Region.Uniq ρ (List Nat)) :\n" ++
          "    Region.Result1 ((0 r : Region) × Region.Shr r (List Nat)) (Region.Uniq ρ (List Nat)) :=\n" ++
          "  Region.Uniq.share v (fun ρ' h x => .ok (ρ', x))") "Region.RegionFree"
        -- A linear handle packed with its region: two errors (the scope's `RegionFree B`
        -- and quantity 1, since the one handle would be in `B` and handed back).
        failsLibsAny ("import Region\ndef esc (v : List Nat) : Result (((0 r : Region) × Region.Uniq r (List Nat)) × List Nat) :=\n" ++
          "  Region.Uniq.borrow Region.static v (fun ρ h l r => .ok (ρ, r) r)") "Region.RegionFree"
        -- The check is not a blanket `True`: a user type without an instance is rejected,
        -- including an existential that hides the same region/handle pair.
        failsLibs ("import Region\nstructure Q where\n  a : Nat\ndef bad : Result Q :=\n" ++
          "  Region.Shr.borrow Region.static 1 (fun ρ h x => .ok (Q.mk x.val))") "Region.RegionFree"
        failsLibs ("import Region\ninductive Esc (A : Type) where\n  | mk (0 r : Region) (x : Region.Shr r A)\n" ++
          "def bad : Result (Esc (List Nat)) :=\n" ++
          "  Region.Shr.borrow Region.static (List.cons 1 List.nil) (fun ρ h x => .ok (Esc.mk ρ x))") "Region.RegionFree"
        -- `Region` itself has no instance, so a pair over it has none either.
        failsLibs ("import Region\ndef need {A : Type} [Region.RegionFree A] : Nat := 0\ndef bad : Nat := need (A := Region)")
          "Region.RegionFree" },
    { name := "R5: linearity is not uniqueness: a &mut scope's allocation cost is measured", run := fun _ => do
        -- The measured numbers (with --unbox-structs). They were 3/15/29 before the linear
        -- scopes were inlined and their known constructor cases unfolded (22i); the handle's
        -- cell remains because `Uniq` is an inductive. `direct` is the same `push1` without a
        -- scope. Linearity is a protocol discipline; it is not a promise of in-place reuse.
        let s ← libsState ("import Region\n" ++ regionsPush ++
          "def direct (xs : List Nat) : Result (Unit × List Nat) := .ok ((), List.cons 1 xs)\n" ++
          "def scoped (xs : List Nat) : Result (Unit × List Nat) :=\n" ++
          "  Region.Uniq.borrow Region.static xs (fun ρ h v r => push1 r)\n" ++
          "def nested (a b : List Nat) : Result (List Nat × List Nat) :=\n" ++
          "  match Region.Uniq.borrow Region.static a (fun ρa ha a ra =>\n" ++
          "    match Region.Uniq.borrowIn ρa b ra (fun ρb hb b ra rb =>\n" ++
          "      match push1 rb with\n" ++
          "      | .ok u rb => .ok () (ra, rb)\n" ++
          "      | .err e rb => .err e (ra, rb)) with\n" ++
          "    | .ok q ra => .ok q.2 ra\n" ++
          "    | .err e ra => .err e ra) with\n" ++
          "  | .ok p => .ok (p.2, p.1)\n" ++
          "  | .err e => .err e\n" ++
          "def t0 : Result (Unit × List Nat) := direct List.nil\n" ++
          "def t1 : Result (Unit × List Nat) := scoped List.nil\n" ++
          "def t2 : Result (List Nat × List Nat) := nested List.nil List.nil") (unbox := true)
        let d ← libsAllocs s "t0"
        let o ← libsAllocs s "t1"
        let n ← libsAllocs s "t2"
        IO.println s!"linear &mut scope allocations (direct, scoped, nested): {d} {o} {n}"
        checkEq "3 4 6" s!"{d} {o} {n}" }
  ]

builtin_initialize registerGroup regionsGroup

end Tests.Elab
