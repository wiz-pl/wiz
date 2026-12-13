import Tests.ElabFix
import Grail.Test
import Tests.Grail

/-!
# Scaling (agent/mem-hunt)

Regression tests for super-linear time or memory: each case scales one dimension of
its input (fields of a structure, …) well past where the old blow-up made it
unusable, and bounds the case's time. The bounds are loose, two orders of magnitude
above what the case takes now: they catch exponential behaviour, not noise.
-/

open Wiz

set_option compiler.extract_closed false

namespace Tests.Scaling


/-- Checking `input` (with the Lean kernel, no library, in a child process:
`tests --check`) succeeds within `secs` seconds. A child process, so that a regression
times out instead of hanging the suite (address space capped at 8 GB, like
`checkDiverges`: the runtime reserves a large thread stack, so a tight cap fails). -/
def checksWithin (secs : Nat) (input : String) : IO Unit := do
  let dir ← IO.FS.createTempDir
  IO.FS.writeFile (dir / "input.wiz") input
  let self ← IO.appPath
  let out ← IO.Process.output { cmd := "sh", cwd := dir, args := #["-c",
    s!"ulimit -v 8000000; exec timeout {secs} \"$0\" --check off input.wiz", self.toString] }
  if out.exitCode == 124 then throw (IO.userError s!"took longer than {secs} s")
  unless out.exitCode == 0 do
    throw (IO.userError s!"exit code {out.exitCode}: {(out.stdout ++ out.stderr).take 1500}")

/-- The same with every library importable (`tests --check-libs`, in a child process). -/
def checksLibsWithin (secs : Nat) (input : String) : IO Unit := do
  let dir ← IO.FS.createTempDir
  let file := dir / "input.wiz"
  IO.FS.writeFile file input
  let self ← IO.appPath
  let out ← IO.Process.output { cmd := "sh", args := #["-c",
    s!"ulimit -v 8000000; exec timeout {secs} \"$0\" --check-libs \"$1\"", self.toString, file.toString] }
  IO.FS.removeDirAll dir
  if out.exitCode == 124 then throw (IO.userError s!"took longer than {secs} s")
  unless out.exitCode == 0 do
    throw (IO.userError s!"exit code {out.exitCode}: {(out.stdout ++ out.stderr).take 1500}")

/-- A bundle `Sn` of `n` leaves (`deriving Bundle`), a step function that reads every
field and packs a new state, and the IR of the step (`#ir`: erasure, lowering and the
backend's optimisations, of the step and of `Sn.pack`). -/
def wideBundle (n : Nat) : String :=
  let S := s!"S{n}"
  let fs := List.range n
  s!"structure {S} (r : Hdl.Core.HwTy → Type) where\n" ++ String.join (fs.map (s!"  l{·} : r (Hdl.Core.HwTy.bits 8)\n")) ++
  "  deriving Hdl.Core.Bundle\n" ++
  s!"def step{n} \{r : Hdl.Core.HwTy → Type} [Hdl.Core.Hw r] (s : {S} r) (x : r (Hdl.Core.HwTy.bits 1)) : r (Hdl.Core.HwTy.prod {S}.code (Hdl.Core.HwTy.bits 8)) :=\n" ++
  String.join (fs.map fun i => s!"  let v{i} := Hdl.Core.Hw.mux x (Hdl.Core.Hw.add s.l{i} s.l{i - 1}) s.l{i};\n") ++
  s!"  Hdl.Core.Hw.pair ({S}.pack ({S}.mk {" ".intercalate (fs.map (s!"v{·}"))})) v0\n#ir step{n}\n"

/-- A function that reads all `n` fields of a right-nested chain of pairs `s₀`
(`yₖ := proj 0 sₖ; sₖ₊₁ := proj 1 sₖ`) and passes them to a call, with nothing to rebuild:
`pack`'s shape, in the IR. -/
def projChain (n : Nat) : IR.Decl := Id.run do
  let mut b : IR.Body := .vdecl (2 * n + 1) (.fap "g" ((List.range n).toArray.map (n + 1 + ·))) (.ret (2 * n + 1))
  for k in (List.range n).reverse do
    b := .vdecl (n + 1 + k) (.proj 0 k) (.vdecl (k + 1) (.proj 1 k) b)
  pure { name := "f", params := #[0], body := b }

/-- The `drop`s and `reset`s of a body. -/
partial def dropsResets : IR.Body → Nat × Nat
  | .vdecl _ (.reset _) b => let (d, r) := dropsResets b; (d, r + 1)
  | .vdecl _ _ b | .dup _ b => dropsResets b
  | .drop _ b => let (d, r) := dropsResets b; (d + 1, r)
  | .case _ alts => alts.foldl (fun (d, r) a => let (d', r') := dropsResets a; (d + d', r + r')) (0, 0)
  | .jdecl _ _ body k => let (d, r) := dropsResets body; let (d', r') := dropsResets k; (d + d', r + r')
  | _ => (0, 0)

/-- Unary numbers, so that the inputs need no library. -/
def natDecl : String := "inductive N where\n  | z\n  | s (n : N)\n"

/-- A structure with `n` fields, its constructor applied, and its last field. -/
def wideStructure (n : Nat) : String :=
  natDecl ++ "structure S where\n" ++ String.join ((List.range n).map (s!"  f{·} : N\n")) ++
  s!"def x : S := S.mk {" ".intercalate ((List.range n).map fun _ => "N.z")}\n" ++
  s!"def y : N := x.f{n - 1}\n"

/-- `H₁ ⋆ (… ⋆ (Hₙ ⋆ (p ↦ a))) ⊢ H₁ ⋆ (… ⋆ (Hₙ ⋆ (p ↦ b)))` "proved" by reflexivity: the
mismatch is at the far end of the chain. -/
def wrongStarChain (n : Nat) : String :=
  let hs := (List.range n).map (s!"H{·}")
  let chain (last : String) := hs.foldr (fun h acc => s!"{h} ⋆ ({acc})") last
  s!"import HProp\ndef bad (p a b : Nat) ({" ".intercalate hs} : HProp Nat) :\n  {chain "p ↦ a"} ⊢ {chain "p ↦ b"} :=\n" ++
  s!"  HProp.Entails.refl ({chain "p ↦ a"})\n"

/-- A class with `n` methods shaped like the HDL's `Hw` (an implicit index, two
arguments), and an instance given by `where`. -/
def wideClass (n : Nat) : String :=
  natDecl ++ "class C (r : N → Type) where\n" ++
  String.join ((List.range n).map (s!"  op{·} : \{n : N} → r n → r n → r n\n")) ++
  "def K (n : N) : Type := N\ninstance : C K where\n" ++
  String.join ((List.range n).map (s!"  op{·} := fun a b => a\n"))

/-- A definition `s : String` of an `n`-character literal (`String.mk [Char.mk …, …]`: a
spine of `n` nested applications), checked by the kernel and then erased, within `secs`
seconds. -/
def longLiteral (n secs : Nat) : IO Unit := do
  let text := String.ofList ((List.range n).map fun i => Char.ofNat (97 + i % 26))
  let input := s!"import Prelude\ndef s : String := \"{text}\"\n"
  let start ← IO.monoMsNow
  let loader ← Tests.Elab.preludeLoader
  let st := runFrontend (R := ZeroOneMany) input { loader }
  let errs := (st.messages.filter (·.severity == .error)).map fun m => m.render input
  unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
  let checked := (← IO.monoMsNow) - start
  match compileReachable st.globals st.builtins ["s"] with
  | .ok code => check (code.contains "s") "s was not erased"
  | .error e => throw (IO.userError (toString e))
  let ms := (← IO.monoMsNow) - start
  unless ms ≤ secs * 1000 do
    throw (IO.userError s!"took {ms} ms ({checked} ms to check; bound: {secs} s)")

/-- The peak resident set size of this process in MB (`VmHWM`), after resetting it
(`clear_refs`), around `act`. -/
def peakOf {α : Type} (act : Unit → IO α) : IO (α × Nat) := do
  try IO.FS.writeFile "/proc/self/clear_refs" "5" catch _ => pure ()
  let a ← act ()
  pure (a, ← Tests.ElabFix.peakMB)

/-- The program's IR, reference counted by both `Decl.insertRC` (one pass) and the
specification `insertRC`, with the borrow signatures `optimizeProgram` uses: the
declarations on which they differ. -/
def rcMismatches (st : CommandState ZeroOneMany) (root : Name) : IO (List Name) := do
  let code ← match compileReachable st.globals st.builtins [root] with
    | .ok c => pure c
    | .error e => throw (IO.userError (toString e))
  let decls ← match IR.lowerProgram code (.global root) with
    | .ok d => pure d
    | .error e => throw (IO.userError e)
  let decls := (IR.hoistConsts decls).map fun d => { d with body := (IR.elimDead d.body).1 }
  let bs := IR.inferBorrow decls
  pure <| decls.toList.filterMap fun d =>
    let σ : IR.BorrowSigs := { fns := bs.fns, jps := (bs.jps.get? d.name).getD {} }
    if (d.insertRC σ).toString == (d.insertRCSpec σ).toString then none else some d.name

/-! `reuseAcross` as it was before it remembered the drops it could not pair (exponential
along a chain of projections; see `Wiz.IR.pairDrop`): the specification it must agree
with exactly. -/
namespace ReuseSpec
open IR

mutual
partial def pairDrop (size : Std.HashMap Var Nat) (parent : Std.HashMap Var Var) (x : Var)
    (rest : Body) : Body × Bool :=
  let rest := partsFirst size parent x rest
  let tok := insertReuse.tokenBase + x
  match size.get? x |>.bind (claimAcross tok · rest) with
  | some rest' => (.vdecl tok (.reset x) rest', true)
  | none => (rest, false)

partial def partsFirst (size : Std.HashMap Var Nat) (parent : Std.HashMap Var Var) (x : Var) :
    Body → Body
  | .vdecl y e rest =>
    let (size, parent) := noteBinding size parent y e
    .vdecl y e (partsFirst size parent x rest)
  | .dup y rest => .dup y (partsFirst size parent x rest)
  | .drop y rest =>
    if descends parent y x then
      match pairDrop size parent y rest with
      | (.vdecl tok e rest', true) => .vdecl tok e (partsFirst size parent x rest')
      | (rest', _) => .drop y (partsFirst size parent x rest')
    else .drop y (partsFirst size parent x rest)
  | b => b
end

partial def reuseAcross (size : Std.HashMap Var Nat := {}) (parent : Std.HashMap Var Var := {}) :
    Body → Body
  | .vdecl x e rest =>
    let (size, parent) := noteBinding size parent x e
    .vdecl x e (reuseAcross size parent rest)
  | .drop x rest =>
    match pairDrop size parent x rest with
    | (.vdecl tok e rest', true) => .vdecl tok e (reuseAcross size parent rest')
    | (rest', _) => .drop x (reuseAcross size parent rest')
  | .dup x rest => .dup x (reuseAcross size parent rest)
  | .case x alts => .case x (alts.map (reuseAcross size parent))
  | .jdecl j ps body k => .jdecl j ps (reuseAcross {} {} body) (reuseAcross size parent k)
  | b => b

end ReuseSpec

/-- The declarations of a program (lowered, as `optimizeProgram` gets them) on which
`reuseAcross` and its specification differ, after reference counting with the program's
borrow signatures (as in `Decl.optimize`); and how many were compared. -/
def reuseMismatches (decls : Array IR.Decl) : List Name × Nat :=
  let decls := (IR.hoistConsts decls).map fun d => { d with body := (IR.elimDead d.body).1 }
  let bs := IR.inferBorrow decls
  let bad := decls.toList.filterMap fun d =>
    let σ : IR.BorrowSigs := { fns := bs.fns, jps := (bs.jps.get? d.name).getD {} }
    let b := IR.dropScalars (d.insertRC σ).body
    if (IR.reuseAcross {} {} b).toString == (ReuseSpec.reuseAcross {} {} b).toString then none else some d.name
  (bad, decls.size)

/-- The lowered IR of everything reachable from `roots`. -/
def loweredOf (st : CommandState ZeroOneMany) (roots : List Name) : IO (Array IR.Decl) := do
  let code ← match compileReachable st.globals st.builtins roots with
    | .ok c => pure c
    | .error e => throw (IO.userError (toString e))
  let extra := (roots.drop 1).toArray.map fun n => (n, ETerm.global n)
  match IR.lowerProgram code (.global (roots.headD "_")) extra with
    | .ok d => pure d
    | .error e => throw (IO.userError e)

/-- `act` within `secs` seconds and `mb` megabytes (peak RSS, reset first). -/
def within {α : Type} (secs mb : Nat) (act : Unit → IO α) : IO α := do
  let start ← IO.monoMsNow
  let (a, peak) ← peakOf act
  let ms := (← IO.monoMsNow) - start
  unless ms ≤ secs * 1000 && peak ≤ mb do
    throw (IO.userError s!"took {ms} ms and {peak} MB (bounds: {secs} s, {mb} MB)")
  pure a

/-! ### IR bodies from files (Tests/data/reuse/*.ir)

Function bodies as the backend saw them, written in a prefix form, one token per item
(`Decl`: name, number of parameters, parameters, body):
`V x e` binding, `C x n alts…` case, `R x` return, `J j n ps… body k` join point, `M j n args…`
jump, `D x` dup, `P x` drop, `U` unreachable; expressions `E` ◾, `L n`, `K tag n args…`,
`Q i x` projection, `F f n args…`, `A f n args…` (pap), `X f n args…` (ap), `O op n args…`,
`S x` reset, `Z tok tag n args…` reuse. They come from wiz-rv's core (`St.pack`,
`coreStep`'s lambdas, …), lowered, constants hoisted and dead code removed. -/
/-- The number of instructions of an IR body. -/
partial def irSize : IR.Body → Nat
  | .vdecl _ _ b | .dup _ b | .drop _ b => irSize b + 1
  | .case _ alts => alts.foldl (fun n a => n + irSize a) 1
  | .jdecl _ _ body k => irSize body + irSize k + 1
  | _ => 1

namespace IRText

abbrev P := StateT (List String) (Except String)

def tok : P String := do
  match ← get with
  | t :: ts => set ts; pure t
  | [] => throw "unexpected end"
def num : P Nat := do
  let t ← tok
  match t.toNat? with
  | some n => pure n
  | none => throw s!"expected a number, got {t}"
def nums : P (Array Nat) := do
  let n ← num
  let mut xs := #[]
  for _ in [0:n] do xs := xs.push (← num)
  pure xs

def expr : P IR.Expr := do
  match ← tok with
  | "E" => pure .erased
  | "L" => return .lit (← num)
  | "K" => let t ← num; return .ctor t (← nums)
  | "Q" => let i ← num; return .proj i (← num)
  | "F" => let f ← tok; return .fap f (← nums)
  | "A" => let f ← tok; return .pap f (← nums)
  | "X" => let f ← num; return .ap f (← nums)
  | "O" =>
    let f ← tok
    let p := match IR.PrimOp.ofKey? f with
      | some p => p
      | none => .extern f
    return .prim p (← nums)
  | "S" => return .reset (← num)
  | "Z" => let t ← num; let g ← num; return .reuse t g (← nums)
  | t => throw s!"bad expression {t}"

partial def body : P IR.Body := do
  match ← tok with
  | "V" => let x ← num; let e ← expr; return .vdecl x e (← body)
  | "C" =>
    let x ← num; let n ← num
    let mut alts := #[]
    for _ in [0:n] do alts := alts.push (← body)
    return .case x alts
  | "R" => return .ret (← num)
  | "J" => let j ← num; let ps ← nums; let b ← body; return .jdecl j ps b (← body)
  | "M" => let j ← num; return .jmp j (← nums)
  | "D" => let x ← num; return .dup x (← body)
  | "P" => let x ← num; return .drop x (← body)
  | "U" => pure .unreachable
  | t => throw s!"bad body {t}"

def decl (text : String) : Except String IR.Decl := do
  let toks := ((text.replace "\n" " ").splitOn " ").filter (· ≠ "")
  let (d, _) ← (do
    let name ← tok
    let params ← nums
    return ({ name, params, body := ← body } : IR.Decl)).run toks
  pure d

end IRText
/-- A structure of `n` numbers and a function adding every field (`s.f0 + … + s.f(n-1)`). -/
def wideSum (n : Nat) : String :=
  s!"structure W{n} where\n" ++ String.join ((List.range n).map (s!"  f{·} : Nat\n")) ++
  s!"def sum{n} (s : W{n}) : Nat := " ++ " + ".intercalate ((List.range n).map (s!"s.f{·}")) ++ "\n"

/-- The projections in an IR body. -/
partial def projCount : IR.Body → Nat
  | .vdecl _ (.proj _ _) b => projCount b + 1
  | .vdecl _ _ b | .dup _ b | .drop _ b => projCount b
  | .case _ alts => alts.foldl (fun n a => n + projCount a) 0
  | .jdecl _ _ body k => projCount body + projCount k
  | _ => 0

/-- A bundle `Bn` of `n` leaves, `deriving Hdl.Core.Bundle` alone. -/
def plainBundle (n : Nat) : String :=
  s!"structure B{n} (r : Hdl.Core.HwTy → Type) where\n" ++ String.join ((List.range n).map (s!"  l{·} : r (Hdl.Core.HwTy.bits 8)\n")) ++
  "  deriving Hdl.Core.Bundle\n"

/-- The number of instructions of an IR body, without the projections. (Reading field k
of a structure, a right-nested Σ, is k projections wherever it is written; the simplifier
shares them since 15j: see `projCount`.) -/
partial def bodySize : IR.Body → Nat
  | .vdecl _ (.proj _ _) b => bodySize b
  | .vdecl _ _ b | .dup _ b | .drop _ b => bodySize b + 1
  | .case _ alts => alts.foldl (fun n a => n + bodySize a) 1
  | .jdecl _ _ body k => bodySize body + bodySize k + 1
  | _ => 1

/-- The lowered IR of the derived `pack` and `unpack` of bundles of `ns` leaves (each
field: (size of `pack`, size of `unpack`)), with every library importable. -/
def bundleIRSizes (ns : List Nat) : IO (List (Nat × Nat)) := do
  let src := "import Hdl.Core\n" ++ String.join (ns.map plainBundle)
  let st := runFrontend (R := ZeroOneMany) src { trustedModule := Tests.libModule, loader := ← Tests.Elab.libLoader }
  let errs := (st.messages.filter (·.severity == .error)).map fun m => m.render src
  unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
  ns.mapM fun n => do
    let size (f : String) : IO Nat := do
      let ds ← loweredOf st [s!"B{n}.{f}"]
      match ds.find? (·.name == s!"B{n}.{f}") with
      | some d => pure (bodySize d.body)
      | none => throw (IO.userError s!"no IR for B{n}.{f}")
    pure (← size "pack", ← size "unpack")

/-- A list of `n` numerals written out: `List.cons 0 (List.cons 1 (… List.nil))`. -/
def listSource (n : Nat) : String :=
  String.join ((List.range n).map (s!"List.cons {·} (")) ++ "List.nil" ++ String.ofList (List.replicate n ')')

/-- The self-hosted program's module graph (root + loader): the checked-in sources, with
the package root as the module root (`selfhost.Cli` is `selfhost/Cli.wiz`). -/
def selfhostGraph : IO (String × (Name → Option String)) := do
  let root ← IO.FS.readFile "selfhost/Main.wiz"
  let closure ← Wiz.Module.loadClosure ["lib", "."] root
  pure (root, fun m => (closure[m]?).map (·.2))

/-- Elaborate the self-hosted module graph, or fail. -/
def elabSelfhostGraph (unbox : Bool := false) : IO (CommandState ZeroOneMany) := do
  let (root, loader) ← selfhostGraph
  let st := runFrontend (R := ZeroOneMany) root
    { loader, trustedModule := Tests.libModule, globals := { unboxStructs := unbox } }
  let errs := (st.messages.filter (·.severity == .error)).map fun m => m.render root
  unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
  pure st

/-- Elaborate `src` (with the library), or fail. -/
def elabOk (src : String) (unbox : Bool := false) : IO (CommandState ZeroOneMany) := do
  let prelude ← IO.FS.readFile "lib/Prelude.wiz"
  let ioLib ← IO.FS.readFile "lib/IO.wiz"
  let stdLib ← IO.FS.readFile "lib/Std.wiz"
  let effLib ← IO.FS.readFile "lib/Eff.wiz"
  let sysLib ← IO.FS.readFile "lib/Sys.wiz"
  let loader : Name → Option String := fun m =>
    if m == "Prelude" then some prelude else if m == "IO" then some ioLib else if m == "Std" then some stdLib
    else if m == "Eff" then some effLib else if m == "Sys" then some sysLib else none
  let st := runFrontend (R := ZeroOneMany) src { loader, globals := { unboxStructs := unbox } }
  let errs := (st.messages.filter (·.severity == .error)).map fun m => m.render src
  unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
  pure st

/-- A program with an `n`-character string literal (`s`, printed by `main`). -/
def literalProgram (n : Nat) : String :=
  let text := String.ofList ((List.range n).map fun i => Char.ofNat (97 + i % 26))
  s!"import IO\ndef s : String := \"{text}\"\ndef main : IO Unit := IO.println s\n"

/-- Milliseconds to erase `f`, a match on a constructor with `n` fields (returning the
last one): elaboration is not counted. -/
def eraseMatchMs (n : Nat) : IO Nat := do
  let fields := " ".intercalate ((List.range n).map (s!"x{·}"))
  let src := s!"import Prelude\ninductive T where\n  | mk {" ".intercalate ((List.range n).map (s!"(x{·} : Nat)"))}\n" ++
    s!"def f (t : T) : Nat := match t with\n  | .mk {fields} => x{n - 1}\n"
  let st ← elabOk src
  let start ← IO.monoMsNow
  match compileReachable st.globals st.builtins ["f"] with
  | .ok code => check (code.contains "f") "f was not erased"
  | .error e => throw (IO.userError (toString e))
  pure ((← IO.monoMsNow) - start)

/-! ### Direct hypotheses against the template (kernel-eval-2, P2)

`vHyps` computes an induction's hypotheses on a canonical description directly; its
definition is `Templates.hypsTm` (`vHypsTemplate`). They must agree, as read back, on every
description: every global whose type ends in `Desc I`, applied to variables, at every
constructor (the tags enumerated, the other fields variables). -/

/-- The descriptions among `g`'s globals: the level, `I` and `D`, after applying each to
fresh variables (levels from 0). -/
def descsOf (g : Globals ZeroOneMany) : Array (Name × Level × Val ZeroOneMany × Val ZeroOneMany × Nat) := Id.run do
  let mut out := #[]
  for n in g.order do
    let some d := g.find? n | continue
    if d.value.isNone then continue
    let mut ty := whnf (eval g [] d.type)
    let mut v : Val ZeroOneMany := eval g [] (.const n (d.levelParams.map Level.param))
    let mut k := 0
    for _ in [0:12] do
      match ty with
      | .pi _ _ _ _ B _ =>
        ty := whnf (Closure.inst g B (Val.var k)); v := vApp g v (Val.var k); k := k + 1
      | _ => break
    if let .desc l I := ty then out := out.push (n, l, I, v, k)
  pure out

/-- Payloads for `D`: the tags enumerated (at most `budget` in all), other fields fresh
variables from level `k`. -/
partial def payloads (g : Globals ZeroOneMany) (D : Val ZeroOneMany) (k budget : Nat) :
    List (Val ZeroOneMany × Nat) :=
  if budget == 0 then [] else
  match whnf D with
  | .darg _ S E => match tagField? S with
    | some (ls, lifted) =>
      (List.range ls.length).flatMap fun t =>
        let tg : Val ZeroOneMany := if lifted then .up (.tag ls t) else .tag ls t
        (payloads g (vApp g E tg) k (budget / ls.length)).map fun (r, k') => (.pair tg r, k')
    | none => (payloads g (vApp g E (Val.var k)) (k + 1) budget).map fun (r, k') => (.pair (Val.var k) r, k')
  | .drec _ _ E | .dhrec _ _ _ E => (payloads g E (k + 1) budget).map fun (r, k') => (.pair (Val.var k) r, k')
  | _ => [(Val.var k, k + 1)]

/-- The descriptions (and payloads) on which `vHyps` and the template read back differently. -/
def hypsMismatches (g : Globals ZeroOneMany) (extra : List (Name × Level × Val ZeroOneMany × Val ZeroOneMany × Nat) := [])
    (direct : Globals ZeroOneMany → Level → Level → (I D X P f i xs : Val ZeroOneMany) → Val ZeroOneMany := vHyps) :
    Nat × List String := Id.run do
  let mut n := 0
  let mut bad := []
  for (name, l, I, D, k) in (descsOf g).toList ++ extra do
    for (xs, k') in payloads g D k 64 do
      -- X P f i: variables above everything else
      let (X, P, f, i) := (Val.var k', Val.var (k' + 1), Val.var (k' + 2), Val.var (k' + 3))
      let L := k' + 4
      let a := quote g L (direct g l .zero I D X P f i xs)
      let b := quote g L (vHypsTemplate g l .zero I D X P f i xs)
      n := n + 1
      unless a == b do bad := s!"{name}: {a.pretty []} vs {b.pretty []}" :: bad
  pure (n, bad)

/- `libApart`, `libSourceExcept` and `allLibSource` live in `Tests.Elab`, so every
whole-library loader (this Desc sweep and the trust ledger) uses the same per-module
exclusions. `libApart` is empty since the e-graph collapse, so `allLibSource` is all of
`lib/`. -/

/-! The Desc sweep (direct induction hypotheses against the template, P2) is one check
over two inputs: `lib/` imported at once, and every example. It ran as one case (up to
31 min in CI, most of it the examples, each elaborating its imports from source), so it
is split into cases that can run in different shards: one for `lib/`, and
`descExampleChunks` for the examples, chunk `k` taking the sorted files at positions `k`
mod `descExampleChunks`. (A third case loaded each `libApart` backend on its own; there
are none now that `Scry.EgraphNative` is a compatibility import of `Scry.Egraph`.)
Together they check the same inputs with the same assertions; `descSweepPartition` checks
that the chunks cover every example exactly once. They are the group `desc-sweep`, which
sets `parallel := true` so a shard's `--jobs N` runs them N at a time; they share no path
and none asserts on wall time, so this is the safe way to use the shard's jobs on the
sweep. -/
/-- The `.wiz` files directly in `examples/` and the HDL package's `hdl/examples/`,
sorted by path. The HDL examples moved with their package (`separate-repos.md` §1.2);
the sweep still checks them, resolving `Hdl.*` from the root package's `root` setting. -/
def exampleFiles : IO (Array System.FilePath) := do
  let mut fs := #[]
  for dir in ["examples", "hdl/examples"] do
    for e in ← System.FilePath.readDir dir do
      if e.path.extension == some "wiz" then fs := fs.push e.path
  pure (fs.qsort (·.toString < ·.toString))

/-- Does `s` contain `frag` (the substring test the rest of the suite uses)? -/
def hasSub (s frag : String) : Bool := (s.splitOn frag).length > 1

/-- Does an example use `native_refl` in code (not in a comment)? That declaration is
accepted only with `--trust-native`, so the sweep must pass the flag for the file; the
current examples that need it say so in their skip reason, but a file need not be a skip
test to use it. -/
def usesNativeRefl (src : String) : Bool :=
  (src.splitOn "\n").any fun line =>
    hasSub ((line.splitOn "--").headD "") "native_refl"

/-- What the frontend needs to elaborate an example, beyond its `-- test:` kind: the
`--trust-native` flag (a `native_refl` in the file, or a skip reason that names it) and
the C preprocessor (an `import_c` header). -/
structure ExampleMode where
  /-- the marker's kind, from the same parser the examples group uses (`Grail.TestKind`) -/
  kind : Grail.TestKind
  trustNative : Bool
  preprocess : Bool
  deriving Repr

/-- What the Desc sweep does with an example. `skip` carries the reason its marker gives,
so a skipped example is never silent. -/
inductive SweepMode where
  | check
  | run
  | skip (reason : String)
  deriving Repr, BEq

/-- Classify an example the way the examples group does (the marker is
`Grail.TestKind.ofSource`, so an unknown marker is an error, not a guess), plus the
frontend capabilities the file needs. `sweepModeOf` decides what to do with a skip: a
reason that only names `--trust-native` is a capability the sweep supplies, while an
on-demand or another group's test stays skipped. -/
def exampleModeOf (src : String) : Except String ExampleMode := do
  let kind ← Grail.TestKind.ofSource src
  let reasonNeedsTrust := match kind with
    | .skip r => hasSub r "--trust-native"
    | _ => false
  pure { kind, trustNative := usesNativeRefl src || reasonNeedsTrust,
         preprocess := hasSub src "import_c \"" }

/-- Does a skip reason say another test group owns the file? (`hdl-verified-native`
says the `hdl-verified` group runs it; the sweep leaves that work to its owner rather than
duplicating a multi-minute native check.) -/
def ownedElsewhere (reason : String) : Bool := hasSub reason "test group runs it"

/-- Is a skip an explicit on-demand test (too slow or too memory-hungry for the suite)?
`hdl-verified-full` says "on demand: about ten minutes"; its own documentation says it is
run on demand only, and its native checks exceed the suite's memory cap. -/
def onDemand (reason : String) : Bool := hasSub reason "on demand"

/-- The sweep's action for a classified example. A skip reason that only asks for
`--trust-native` is a requirement the sweep can meet (it passes the flag and checks the
file: see `Tests/data/desc-sweep/skip-trust.wiz`), but an on-demand test or one another
group owns is skipped for the reason it names. -/
def sweepModeOf (m : ExampleMode) : SweepMode :=
  match m.kind with
  | .check => .check
  | .run => .run
  | .skip reason =>
    if m.trustNative && !onDemand reason && !ownedElsewhere reason then .check
    else .skip reason

/-- How many cases the examples of the Desc sweep are split into. -/
def descExampleChunks : Nat := 6

/-- Chunk `k` of `fs`: the files at positions `k` mod `descExampleChunks`. -/
def exampleChunk (fs : Array System.FilePath) (k : Nat) : Array System.FilePath := Id.run do
  let mut out := #[]
  for i in [0:fs.size] do
    if i % descExampleChunks == k then out := out.push fs[i]!
  pure out

/-- The Desc sweep on `lib/` imported at once (all modules but the apart backends), with
the stuck descriptions, and the check that a wrong variant is caught. The pre-split case
asserted one bound over lib, the apart backends and the examples together (`> 1000`);
since the parts run as separate cases, this part asserts its own floor: before Hdl moved
to its package the lib sweep compared 787 descriptions (measured); Hdl's 32 modules were
about a quarter of that, so the lib-only floor is 500, which still catches a loader that
stopped early. -/
def descSweepLib : IO Unit := do
  let loader ← Tests.Elab.libLoader
  let lib := runFrontend (R := ZeroOneMany) (← Tests.Elab.allLibSource) { trustedModule := Tests.libModule, loader }
  let errs := lib.messages.filter (·.severity == .error)
  unless errs.isEmpty do throw (IO.userError s!"the library has errors: {(errs.toList.take 3).map (·.text)}")
  -- (the comparison can fail: a variant with the pairs swapped is caught)
  let swapped := fun g l v I D X P f i xs => match vHyps g l v I D X P f i xs with
    | .pair a b => .pair b a
    | h => h
  check (!(hypsMismatches lib.globals (direct := swapped)).2.isEmpty) "a wrong variant was not caught"
  -- stuck: the whole description a variable, and an `arg` whose rest is a variable
  let w : Val ZeroOneMany := .qlit QuantitySyntax.explicitDefault
  let stuck := [("a variable", Level.zero, (.unit 0 : Val ZeroOneMany), Val.var 0, 1),
    ("arg then a variable", .zero, .unit 0, .darg w (.sort 0) (Val.var 0), 1),
    ("rec then a variable", .zero, .unit 0, .drec w .tt (.darg w (.sort 0) (Val.var 0)), 1)]
  let (n, bad) := hypsMismatches lib.globals stuck
  unless bad.isEmpty do throw (IO.userError s!"lib: {bad.take 3}")
  check (n > 500) s!"only {n} cases"

/-- The examples that deliberately show an error (their `.expected` golden holds it):
`procmacro` throws from a macro, `syntax` prints the rejected-syntax diagnostic. The
sweep below treats an error in any other example as a failure, and an allow-listed file
that stops erroring as one too. -/
def errorExamples : List String := ["examples/procmacro.wiz", "examples/syntax.wiz"]

/-- The examples the Desc sweep deliberately skips, because their markers name a reason
the sweep cannot satisfy here (a benchmark, a golden another group owns, or an on-demand
cost). A new skip, or one of these that stops skipping, fails `descSweepModes`: skipping
is a decision, not a way to hide a failure. -/
def descSweepSkips : List String :=
  [ "examples/closed-table-bench.wiz"
  , "examples/natives-bench.wiz"
  , "examples/plot.wiz"
  , "examples/scry-datalog-bench.wiz"
  , "hdl/examples/hdl-crc-link.wiz"
  , "hdl/examples/hdl-sim-bench.wiz"
  , "hdl/examples/hdl-verified-full.wiz"
  , "hdl/examples/hdl-verified-native.wiz" ]

/-- The example whose skip reason is an on-demand cost: the sweep records that it needs
`--trust-native` (so its classification is complete) but skips it for the reason it
names. It is verified separately, with `--trust-native` and enough memory. -/
def descSweepOnDemandExamples : List String := ["hdl/examples/hdl-verified-full.wiz"]

/-- The examples whose frontend path needs the C preprocessor (`import_c`). -/
def descSweepPreprocessExamples : List String :=
  [ "examples/glue.wiz", "examples/import_c.wiz" ]

/-- Classify the example at `p`, failing loudly when its marker is unknown (rather than
guessing `check`, as the old sweep did). -/
def exampleModeAt (p : System.FilePath) : IO ExampleMode := do
  match exampleModeOf (← IO.FS.readFile p) with
  | .ok m => pure m
  | .error e => throw (IO.userError s!"{p}: {e}")

/-- The toolchain with the root package's settings, and its module roots (`lib/` and
`Tests/fixtures/feral/lib/` for `feral-core`), as the examples group's runner gets them. -/
def exampleEnv : IO (Toolchain × List System.FilePath) := do
  let tc ← toolchain
  match ← Grail.readConfig tc (← Tests.Grail.binId tc) "lib" "." with
  | .ok (pkg, machine) =>
    let tc ← Tests.Grail.withSettings tc pkg machine
    -- `tc.searchPath` carries the manifest's `root` settings (for packages that left
    -- `lib/`, like `scry/src` and `hdl/src`); an example imports those modules too.
    pure (tc, ← Module.roots (Grail.libRootsOf "." pkg.targets ++ tc.searchPath))
  | .error e => throw (IO.userError s!"cannot read grail.wiz: {e}")

/-- Elaborate an example the way `wiz check`/`wiz run` does: the toolchain's library as
the first module root and the package's other roots, `import_c` headers preprocessed,
`link_c`/`include_str` resolved relative to the example, and `--trust-native` for a file
that needs it. (The old sweep passed only the library loader: `glue.wiz` failed as
un-preprocessed, `resources.wiz` could not find `FeralCore`, and a `native_refl` example
failed without the flag.) -/
def elaborateExample (p : System.FilePath) (src : String) (trustNative : Bool) :
    IO (CommandState ZeroOneMany) := do
  let (tc, roots) ← exampleEnv
  let closure ← Module.loadClosure roots src
  let lib : Std.HashMap Name String := closure.fold (fun m n (_, s) => m.insert n s) {}
  let headers ← Build.preprocessHeaders tc (String.join (src :: lib.values))
  let dir := p.parent.getD "."
  let sources ← Module.cSourceTable tc.linkPath dir src closure
  let includes ← Module.includeTable dir src closure
  let own := Module.fromFirstRoot roots closure
  pure (runFrontend (R := ZeroOneMany) src
    { loader := (lib[·]?), cHeaders := (headers[·]?),
      cSources := some (Module.cSourceResolver sources),
      includes := some (Module.includeResolver includes),
      trustedModule := own.contains, trustNative })

/-- Run a `-- test: run` example: compile `main` through C, compare its output with the
example's `.expected`, and return `false` only when the C toolchain is missing (the caller
skips the chunk, as the examples group does). A program that ran and failed is the
example's failure. -/
def runExample (p : System.FilePath) (st : CommandState ZeroOneMany) : IO Bool := do
  -- The root package sets `libs "-lm"` (`grail.wiz`), and the examples group runs a
  -- `run` test with its package's settings; `import_c.wiz` needs `-lm` for `pow`/`sqrt`.
  let (tc, _) ← exampleEnv
  let dir ← IO.FS.createTempDir
  let result ← Build.runGlobal tc st "main" dir (timeout := some 300)
  IO.FS.removeDirAll dir
  match result with
  | .error e =>
    if e.isToolchain then
      skipMissing "no toolchain"
      pure false
    else throw (IO.userError s!"{p}: run failed: {e.message}")
  | .ok out =>
    let expectedFile := p.withExtension "expected"
    unless ← expectedFile.pathExists do
      throw (IO.userError s!"{p}: a run test needs {expectedFile}")
    let expected ← IO.FS.readFile expectedFile
    check (out.trimAscii == expected.trimAscii)
      s!"{p}: output differs from {expectedFile}:\nexpected: {expected}\nactual:   {out}"
    pure true

/-- Check one example as its marker says: skip it (for the reason it names), check it, or
run it. Returns `false` only when a `run` example could not be built for lack of a C
toolchain. -/
def sweepExample (p : System.FilePath) : IO Bool := do
  let src ← IO.FS.readFile p
  let mode ← exampleModeAt p
  match sweepModeOf mode with
  | .skip _ => pure true
  | .check | .run =>
    let st ← elaborateExample p src mode.trustNative
    let errored := st.messages.any (·.severity == .error)
    if errorExamples.contains p.toString then
      -- the two files that demonstrate a diagnostic must keep doing so
      unless errored do throw (IO.userError s!"{p}: expected an error, got none")
      pure true
    else if errored then
      let first := match (st.messages.filter (·.severity == .error))[0]? with
        | some m => m.render src
        | none => ""
      throw (IO.userError s!"examples with errors (only {errorExamples} may fail):\n{p}: {first}")
    else
      let (_, bad) := hypsMismatches st.globals
      unless bad.isEmpty do throw (IO.userError s!"{p}: {bad.take 3}")
      if mode.kind == .run then runExample p st else pure true

/-- The Desc sweep on chunk `k` of the examples: every example is classified by its
`-- test:` marker (an unknown one is an error), skip tests are skipped for their named
reason, run tests are run, and a trust-native or `import_c` file gets the flag or the
preprocessing the frontend path would give it. -/
def descSweepExamples (k : Nat) : IO Unit := do
  let fs := exampleChunk (← exampleFiles) k
  check (!fs.isEmpty) s!"chunk {k} of the examples is empty"
  for p in fs do
    -- the chunks are long (several examples take minutes), so a CI log shows which file
    -- the case is on
    progress p.toString
    unless ← sweepExample p do
      skipMissing "no toolchain"
      return

/-- The sweep's classification agrees with the examples' markers: every example has a
known `-- test:` marker, every skip reason is nonempty and on the expected list, an
on-demand skip records the `--trust-native` need it names but stays skipped, and the
`import_c` examples are run with preprocessing. -/
def descSweepModes : IO Unit := do
  let fs ← exampleFiles
  let mut skipped : Array String := #[]
  for p in fs do
    let mode ← exampleModeAt p
    match sweepModeOf mode with
    | .skip reason =>
      check (!reason.trimAscii.isEmpty) s!"{p}: -- test: skip needs a reason"
      skipped := skipped.push p.toString
    | .check | .run => pure ()
  let got := (skipped.qsort (· < ·)).toList
  check (got == descSweepSkips)
    s!"the Desc sweep skips {got}, expected {descSweepSkips} \
      (a new skip is a decision: name it in descSweepSkips, or fix the example)"
  for f in descSweepOnDemandExamples do
    let mode ← exampleModeAt f
    check mode.trustNative s!"{f}: its skip reason names --trust-native, but its mode does not record it"
    match sweepModeOf mode with
    | .skip reason =>
      check (onDemand reason) s!"{f}: its on-demand skip was not honoured: {reason}"
    | .check | .run => throw (IO.userError s!"{f}: an on-demand skip was run in the sweep")
  for f in descSweepPreprocessExamples do
    let mode ← exampleModeAt f
    check mode.preprocess s!"{f}: its import_c header would not be preprocessed"
    check (sweepModeOf mode == .run) s!"{f}: it says -- test: run, but the sweep does not run it"

/-- Fixtures for every branch of the classification (`Tests/data/desc-sweep/`): a check
(default), a run, a skip with a reason (its body does not check, so elaborating it would
fail), a `native_refl` file (refused without `--trust-native`), an `import_c` file
(refused without preprocessing), a skip whose reason only names `--trust-native` (the
flag is supplied and the file checked), an on-demand skip that names the flag too (honoured
as a skip), and an unknown marker (an error). -/
def descSweepFixtures : IO Unit := do
  let dir : System.FilePath := "Tests/data/desc-sweep"
  let mode (f : String) := exampleModeAt (dir / f)
  let checkMode (f : String) (action : SweepMode) (trust preprocess : Bool) : IO Unit := do
    let m ← mode f
    check (sweepModeOf m == action) s!"{f}: classified as {repr (sweepModeOf m)}, expected {repr action}"
    check (m.trustNative == trust) s!"{f}: trustNative is {m.trustNative}, expected {trust}"
    check (m.preprocess == preprocess) s!"{f}: preprocess is {m.preprocess}, expected {preprocess}"
  checkMode "check.wiz" .check false false
  checkMode "run.wiz" .run false false
  checkMode "skip.wiz" (.skip "a fixture: its body does not check") false false
  checkMode "trust.wiz" .check true false
  checkMode "import_c.wiz" .check false true
  checkMode "skip-trust.wiz" .check true false
  checkMode "skip-on-demand.wiz"
    (.skip "on demand: a fixture: it needs --trust-native and is too slow for the suite") true false
  match exampleModeOf (← IO.FS.readFile (dir / "unknown.wiz")) with
  | .error e => check (hasSub e "unknown test kind") s!"{e} does not name the unknown kind"
  | .ok m => throw (IO.userError s!"an unknown marker was taken for {repr (sweepModeOf m)}")
  -- and through the sweep's own path, so each branch is exercised, not only classified
  for f in ["check.wiz", "run.wiz", "skip.wiz", "trust.wiz", "import_c.wiz", "skip-trust.wiz",
      "skip-on-demand.wiz"] do
    unless ← sweepExample (dir / f) do
      skipMissing "no toolchain"
      return

/-- The example chunks cover `examples/` exactly once: their concatenation, sorted, is
the sorted file list (and no chunk is empty). -/
def descSweepPartition : IO Unit := do
  let fs ← exampleFiles
  let chunks := (List.range descExampleChunks).map (exampleChunk fs)
  let all := (chunks.foldl (· ++ ·) #[]).qsort (·.toString < ·.toString)
  check (all.map (·.toString) == fs.map (·.toString))
    s!"the chunks cover {all.size} files, examples/ has {fs.size}"
  check (chunks.all (!·.isEmpty)) s!"{fs.size} examples leave a chunk of {descExampleChunks} empty"

/-- `n` matches on a `len`-element list, checked by `refl`. -/
def listMatchProgram (len n : Nat) : String :=
  "import Prelude\n" ++
  "def rep : Nat → List Nat\n  | .zero => .nil\n  | .succ k => .cons 1 (rep k)\n" ++
  s!"def l : List Nat := rep {len}\n" ++
  "def isNil : List Nat → Bool\n  | .nil => .true\n  | .cons _ _ => .false\n" ++
  "def count : Nat → Nat\n  | .zero => 0\n  | .succ k => match isNil l with\n    | .true => count k\n    | .false => Nat.add 1 (count k)\n" ++
  s!"def t : count {n} = {n} := refl {n}\n"

/-- (icestick-cpu C7) A structurally recursive call in every alternative of a `match` on
a type with nullary constructors, on a `len`-element list, checked by `refl`. The
alternative of a nullary constructor is an argument of `T.casesOn`, not a `fun`, so it was
evaluated whatever the tag: each alternative ran the recursive call on the whole tail, the
work doubling per element (n = 20: 11 s, 910 MB). -/
def matchAltsProgram (len : Nat) : String :=
  "import Prelude\n" ++
  "inductive T where\n  | a (s : String)\n  | b\n  | c\n" ++
  "inductive U where\n  | a\n  | b\n  | c\n" ++
  "def f : Nat → List T → Nat\n  | k, .nil => k\n  | k, .cons t ts => match t with\n    | .a s => f k ts\n    | _ => f (Nat.succ k) ts\n" ++
  "def g : Nat → List U → Nat\n  | k, .nil => k\n  | k, .cons u us => match u with\n    | .a => g k us\n    | .b => g (Nat.succ k) us\n    | .c => g (Nat.succ k) us\n" ++
  "def rep {A : Type} (x : A) : Nat → List A\n  | .zero => .nil\n  | .succ k => .cons x (rep x k)\n" ++
  s!"def t1 : f 0 (rep T.b {len}) = {len} := refl {len}\n" ++
  s!"def t2 : g 0 (rep U.c {len}) = {len} := refl {len}\n"

/-- A structurally recursive function whose recursive call is under a `fun`. -/
def hypUnderBinder : String :=
  "def sumF : List Nat → Nat → Nat\n  | .nil => fun k => k\n  | .cons x xs => fun k => sumF xs (Nat.add k x)\n"

/-- A circuit with a chain of 1500 adders and xors, and a counter on long traces. -/
def hdlScaleSrc : String := "import Hdl.Core
def u8 : Hdl.Core.HwTy := Hdl.Core.HwTy.bits 8
def chainOf {r : Hdl.Core.HwTy → Type} [Hdl.Core.Hw r] : Nat → r u8 → r u8 → r u8
  | .zero, x, y => x
  | .succ k, x, y => let z := Hdl.Core.Hw.xor (Hdl.Core.Hw.add x y) (Hdl.Core.Hw.lit 8 k); chainOf k z x
def big : Hdl.Core.Circuit u8 u8 := Hdl.Core.Circuit.mk u8 (BitVec.ofNat 8 1) (fun s x => let y := chainOf 1500 s x; Hdl.Core.Hw.pair y y)
def Rng.trace : Nat → Nat → List Nat
  | .zero, _ => .nil
  | .succ k, s => .cons (Nat.mod s 256) (Rng.trace k (Nat.mod (s * 1103515245 + 12345) 2147483648))
def ok : Bool × Nat := let xs := Rng.trace 100 7; (Text.BEq.beq (Hdl.Core.Circuit.runPacked big xs) (Hdl.Core.Circuit.simNet .true big xs), Hdl.Core.Netlist.size (Hdl.Core.Circuit.netlist \"big\" big))
#term ok
def ctr : Hdl.Core.Circuit u8 u8 := Hdl.Core.Circuit.mk u8 (BitVec.ofNat 8 0) (fun s x => Hdl.Core.Hw.pair (Hdl.Core.Hw.add s x) s)
def Rep.go : Nat → List (Hdl.Core.HwTy.El u8) → List (Hdl.Core.HwTy.El u8)
  | .zero, acc => acc
  | .succ k, acc => Rep.go k (List.cons (BitVec.ofNat 8 3) acc)
def n : Nat := List.length (Hdl.Core.Circuit.run ctr (Rep.go 200000 List.nil))
#term n
def m : Nat := List.length (Hdl.Core.Netlist.simulate (Hdl.Core.Circuit.netlist \"c\" ctr) (Hdl.Core.map (fun (v : Hdl.Core.HwTy.El u8) => List.cons (BitVec.toNat v) List.nil) (Rep.go 200000 List.nil)))
#term m
"

/-- A RAM read every cycle for 50000 cycles, written in the first only: a disabled write is
the memory itself (no extra function per cycle), so each read costs the number of enabled
writes, and the run is linear (it was quadratic: artix-target, wiz-rv). -/
def hdlMemScaleSrc : String := "import Hdl.Core
def m4 : Hdl.Core.HwTy := Hdl.Core.HwTy.mem 4 8
def ram : Hdl.Core.Circuit (Hdl.Core.HwTy.prod (Hdl.Core.HwTy.bits 1) (Hdl.Core.HwTy.bits 8)) (Hdl.Core.HwTy.bits 8) :=
  Hdl.Core.Circuit.mk m4 (fun (a : BitVec 4) => BitVec.ofNat 8 0)
    (fun s x => Hdl.Core.Hw.pair (Hdl.Core.Hw.memWrite s (Hdl.Core.Hw.fst x) (Hdl.Core.Hw.lit 4 5) (Hdl.Core.Hw.snd x)) (Hdl.Core.Hw.memRead s (Hdl.Core.Hw.lit 4 5)))
def off (m : Hdl.Core.HwTy.El m4) (a : BitVec 4) (d : BitVec 8) : Hdl.Core.HwTy.El.memWrite m (BitVec.ofNat 1 0) a d = m := rfl
def Rep.go : Nat → List (Hdl.Core.HwTy.El (Hdl.Core.HwTy.prod (Hdl.Core.HwTy.bits 1) (Hdl.Core.HwTy.bits 8))) → List (Hdl.Core.HwTy.El (Hdl.Core.HwTy.prod (Hdl.Core.HwTy.bits 1) (Hdl.Core.HwTy.bits 8)))
  | .zero, acc => List.cons (BitVec.ofNat 1 1, BitVec.ofNat 8 42) acc
  | .succ k, acc => Rep.go k (List.cons (BitVec.ofNat 1 0, BitVec.ofNat 8 7) acc)
def last : List (Hdl.Core.HwTy.El (Hdl.Core.HwTy.bits 8)) → Nat
  | .nil => 0
  | .cons x .nil => BitVec.toNat x
  | .cons _ xs => last xs
def r : Nat := last (Hdl.Core.Circuit.run ram (Rep.go 50000 List.nil))
#term r
"

/-- hdl-temporal-uart's record-eq-eta repro (`wiz-notes/perf-repros/record-eq-eta`): a Mealy
machine whose state is a record of 10 fields, and the one-line lemma about its next state. -/
def recordEqEta : String :=
  "import Prelude\ndef Trace (A : Type) : Type := Nat → A\ndef Mealy (S I O : Type) : Type := S → I → S × O\n" ++
  "def Mealy.stateAt {S I O : Type} (m : Mealy S I O) (s0 : S) (xs : Trace I) : Nat → S\n  | .zero => s0\n" ++
  "  | .succ t => (m (Mealy.stateAt m s0 xs t) (xs t)).1\n" ++
  "structure Bits8 where\n  b0 : Bool\n  b1 : Bool\n  b2 : Bool\n  b3 : Bool\n  b4 : Bool\n  b5 : Bool\n  b6 : Bool\n  b7 : Bool\n" ++
  "def Bits8.zero : Bits8 := Bits8.mk .false .false .false .false .false .false .false .false\n" ++
  "def S : Type := Nat × (Nat × Bits8)\n" ++
  "def spec (s : S) (x : Bool × Bits8) : S × Bool :=\n  (match Nat.beq s.1 0 with\n    | .true => (match x.1 with\n" ++
  "      | .true => (10, (0, x.2))\n      | .false => (match Nat.beq s.2.1 3 with\n        | .true => (0, (0, s.2.2))\n" ++
  "        | .false => (0, (Nat.succ s.2.1, s.2.2))))\n    | .false => (match Nat.beq s.2.1 3 with\n" ++
  "      | .true => (Nat.sub s.1 1, (0, s.2.2))\n      | .false => (s.1, (Nat.succ s.2.1, s.2.2))),\n   s.2.2.b0)\n" ++
  "def s0 : S := (0, (0, Bits8.zero))\n" ++
  "def tSlow (xs : Trace (Bool × Bits8)) (t : Nat) :\n" ++
  "    Mealy.stateAt spec s0 xs (Nat.succ t) = (spec (Mealy.stateAt spec s0 xs t) (xs t)).1 := rfl\n"

/-- (F25) A body with `n` nested join points, binding `2 n` distinct locals: the shape the
C backend's local collection walks. -/
def joinChain (n : Nat) : IR.Body := Id.run do
  let mut b : IR.Body := .ret 0
  for i in [0:n] do
    b := .jdecl i #[2 * i, 2 * i + 1] (.ret 0) b
  b

def group : Group where
  name := "scaling"
  exercise := "super-linear time and memory"
  cases := [
    -- `Level.normalize (imax a b)` normalised `b` twice: 2^n on the chain of `imax`es
    -- that is a telescope's sort (`S.mk`'s type, the class's methods)
    { name := "a structure with 64 fields (Level.normalize was exponential: 24 took 49 s)", run := fun _ =>
        checksWithin 60 (wideStructure 64) },
    { name := "a class with 48 Hw-like methods and an instance (was exponential: 16 took 4 s)", run := fun _ =>
        checksWithin 60 (wideClass 48) },
    -- a failed unification of glued definitions tried every order of unfolding, and the
    -- same comparisons again under the fresh variables of each unfolded `Ex`: a wrong
    -- `⋆` law took minutes to be rejected
    { name := "a wrong law about a chain of 16 ⋆ is rejected (was exponential: one ⋆ took over 120 s)", run := fun _ =>
        Tests.Elab.failsLibsWithin 60 (wrongStarChain 16) "mismatch" },
    -- the kernel's application and pair rules, and erasure's spines, evaluated every
    -- argument for the codomain, which a non-dependent Π doesn't mention: O(n²) on a
    -- nested spine (4000 characters: 32 s to build)
    -- the kernel's first `.1` rule (Q1) evaluated the pair to find the second part's
    -- fields, so `(Circuit.netlistS c).1` (hdl/src/Hdl/Core.wiz) ran the netlist builder at
    -- check time and overflowed the stack; here the second part takes 2^40 steps to
    -- evaluate. (R1: the rule no longer looks at the components at all.)
    { name := "p.1 is checked without evaluating p", run := fun _ =>
        checksWithin 60 (natDecl ++
          "def blow : N → N × N\n  | .z => (N.z, N.z)\n  | .s n => let (a, b) := blow n; let (c, d) := blow n; (a, d)\n" ++
          s!"def big : N × (N × N) := (N.z, blow {String.join ((List.range 40).map fun _ => "(N.s ")}N.z{String.mk (List.replicate 40 ')')})\n" ++
          "def y : N := big.1\n") },
    { name := "a 20000-character string literal is checked and erased in linear time", run := fun _ =>
        longLiteral 20000 60 },
    -- the C backend collected a body's locals by appending each join's parameters to the
    -- accumulator and de-duplicating the result as a list: quadratic in the locals (50000
    -- joins: the old collector took about 30 s here, the linear one about 0.5 s)
    { name := "a body with 50000 nested joins collects its locals in linear time (F25)", run := fun _ => do
        let locals ← within 10 2000 fun _ => pure (C.bound (joinChain 50000))
        checkEq 100000 locals.size },
    -- reuse across `case` (`reuseAcross`) tried a drop it could not pair again from each
    -- enclosing search, and the drop's parts with it: along the chain of projections
    -- that reads a structure's fields without rebuilding it (a bundle's `pack`),
    -- exponential in the number of fields. The iCEstick IR blaster's 19-field state
    -- (`#ir blasterStep` took over 5 min); here 16 leaves took 9 s, 20 leaves 115 s. The IR
    -- of all three now takes well under a second: the bound is mostly elaboration.
    -- wiz-rv's core (Tests/data/reuse: St.pack, St.unpack, decode, two coreStep lambdas):
    -- built with a toolchain without the fix above, `wiz build` spent 840 s per pass in
    -- `reuseAcross` (St.pack 368 s at 822 instructions); with it, about 0.1 s in all
    { name := "reuse across case on wiz-rv's core bodies (were minutes each without the remembered failed drops)", run := fun _ => do
        let files := ["St.pack", "St.unpack", "decode", "coreStep.lam1464", "coreStep.lam7502"]
        let ds ← files.mapM fun f => do
          match IRText.decl (← IO.FS.readFile s!"Tests/data/reuse/{f}.ir") with
          | .ok d => pure d
          | .error e => throw (IO.userError s!"{f}: {e}")
        let _ ← within 20 1000 fun _ => pure (ds.map (·.optimize)) },
    { name := "reuse across case along a 200-step projection chain with nothing to reuse (was exponential)", run := fun _ => do
        let d ← within 10 1000 fun _ => pure (projChain 200).optimize
        -- the chain's 200 cells are dropped, none reset (there is nothing to reuse them for)
        checkEq (200, 0) (dropsResets d.body) },
    { name := "reuse across case, remembering the drops it failed to pair, agrees with its specification", run := fun _ => do
        let examples ← ["examples/std.wiz", "examples/io.wiz", "examples/effects.wiz"].mapM (fun (f : String) => IO.FS.readFile f)
        for p in examples do
          let (bad, _) := reuseMismatches (← loweredOf (← elabOk p) ["main"])
          unless bad.isEmpty do throw (IO.userError s!"they differ on {bad}")
        let (bad, _) := reuseMismatches #[projChain 12]
        unless bad.isEmpty do throw (IO.userError "they differ on the projection chain") },
    { name := "the IR of a step over bundles of 8, 16 and 32 fields (reuse was exponential: 20 took 115 s)", run := fun _ =>
        checksLibsWithin 240 ("import Hdl.Core\n" ++ String.join ([8, 16, 32].map wideBundle)) },
    -- field k of a structure (a right-nested Σ) is k projections: reading every field
    -- was n²/2 of them; the simplifier shares the projections already bound (15j)
    { name := "reading every field of a 32- and a 64-field structure takes a linear number of projections (15j)", run := fun _ => do
        let st ← elabOk ("import Prelude\n" ++ wideSum 32 ++ wideSum 64)
        let counts ← [32, 64].mapM fun n => do
          let ds ← loweredOf st [s!"sum{n}"]
          match ds.find? (·.name == s!"sum{n}") with
          | some d => pure (projCount d.body)
          | none => throw (IO.userError s!"no IR for sum{n}")
        -- one projection to each field and one to each of the n - 1 tails reached
        checkEq [63, 127] counts },
    -- `deriving Bundle` wrote field k of `S.unpack` as `Hw.fst (Hw.snd^k x)`, and each
    -- `Hw.pair`/`Hw.snd` took the literal code of the rest of the product as an implicit
    -- argument, which is relevant (`{ω a b : HwTy}`): quadratic code (cubic in `unpack`),
    -- about n^2.7 to elaborate and compile (wiz-rv's 20-field core state: a 14k-line IR
    -- function). Now `unpack` is a chain of `let`s and every tail of the code a definition:
    -- linear (but for `pack`'s field projections: see `bodySize`). `#ir` before → after:
    -- unpack, 32 fields 169k → 2.9k lines, 48 fields 567k → 4.4k; pack, 64 fields 39k → 9k.
    { name := "deriving Bundle: pack and unpack of 32 and 64 fields are linear in the fields (unpack was cubic)", run := fun _ => do
        let r ← within 240 3000 fun _ => bundleIRSizes [32, 64]
        let [(p32, u32), (p64, u64)] := r | throw (IO.userError "two bundles expected")
        -- twice the fields, at most 2.25 times the code (quadratic: 4, cubic: 8)
        unless 4 * p64 ≤ 9 * p32 && 4 * u64 ≤ 9 * u32 do
          throw (IO.userError s!"not linear: pack {p32} → {p64}, unpack {u32} → {u64}")
        unless p64 ≤ 200 * 64 && u64 ≤ 200 * 64 do
          throw (IO.userError s!"too large: pack {p64}, unpack {u64} at 64 fields") },
    -- `insertRC` recomputed the free variables of the rest of the body at each binding
    -- (and kept them while handling the rest): quadratic in time and space along a chain
    -- of bindings, the constant a literal becomes (6000 characters: 18 000 bindings, about
    -- 10 s and 4 GB)
    { name := "the IR of a 6000-character literal is reference counted in linear time and space", run := fun _ => do
        let st ← elabOk (literalProgram 6000)
        let r ← within 30 1000 fun _ => pure (Build.irProgram st "main")
        let .ok (decls, _) := r | throw (IO.userError "no IR")
        check (decls.size > 0) "no declarations" },
    -- the parser kept the state from before each alternative (`orElse`, `tryAlternative`)
    -- while the alternative ran: every memo and token-table insertion in it copied the
    -- whole table (20000 elements: over 5 GB; now under 200 MB)
    { name := "an 8000-element nested term parses in linear time and space", run := fun _ => do
        let r ← within 30 400 fun _ => pure (parseCategory Builtin.tables "term" (listSource 8000))
        match r with
        | .ok _ => pure ()
        | .error e => throw (IO.userError e) },
    -- checking an application solved each argument's placeholder by evaluating the
    -- argument (and `inferApp` instantiated each codomain with it): quadratic along a
    -- nested spine
    { name := "a 16000-element list written out is elaborated in linear time and space", run := fun _ => do
        let _ ← within 30 1000 fun _ => elabOk s!"import Prelude\ndef l : List Nat := {listSource 16000}\n"
        pure () },
    -- erasure re-inferred the body of each `split` with the kernel (a match's tree of
    -- nested splits was checked again once per level), `erasable` recomputed the sort of
    -- the rest of the telescope at each field, and each step of a field's projection chain
    -- `p.2.2.….1` asked for the type of the rest of the chain, evaluating `p` each time.
    -- 400 fields: 46 s before, under 1 s now (still super-linear: about ×6 per doubling)
    { name := "a match on a 400-field constructor is erased within 10 s (was 46 s)", run := fun _ => do
        let ms ← eraseMatchMs 400
        unless ms ≤ 10000 do throw (IO.userError s!"took {ms} ms (bound: 10 s)") },
    -- (the price of the shortcut: it believes the sort a Π/Σ carries. The kernel validates
    -- it in every term erasure is given, a definition's implementation for the compiler
    -- included, so there is no unchecked term to make an exception for: the flag
    -- `sortNotesChecked` that this case used to test is gone; Status.md, T1)
    { name := "erasure believes a Π's sort, and the kernel rejects a wrong one wherever erasure could read it", run := fun _ => do
        -- `Type → Type` marked as a proposition: erasure would take its values for proofs
        let w : Val ZeroOneMany := .qlit QuantitySyntax.explicitDefault
        let ty : Val ZeroOneMany := .pi "x" .default w (.sort 1) (.mk [] (.sort 1)) ⟨2, 0⟩
        check (erasable { globals := {} } ty) "the annotation is read"
        -- so no declaration may carry it: not in its type, its value, or its implementation
        let bad : Term ZeroOneMany := .pi "x" .default (.qlit QuantitySyntax.explicitDefault) (.sort 1) (.sort 1) ⟨2, 0⟩
        let good : Term ZeroOneMany := .pi "x" .default (.qlit QuantitySyntax.explicitDefault) (.sort 1) (.sort 1) ⟨2, 2⟩
        let d (type value : Term ZeroOneMany) (impl : Option (Term ZeroOneMany)) : Decl ZeroOneMany :=
          { name := "T", type, value := some value, impl }
        check ((addDecl {} (d (.sort 2) good none)) matches .ok _) "the unmarked type was rejected"
        check ((addDecl {} (d (.sort 2) good (some good))) matches .ok _) "a good implementation was rejected"
        check ((addDecl {} (d (.sort 2) bad none)) matches .error _) "a wrong sort was accepted in a value"
        check ((addDecl {} (d (.sort 2) good (some bad))) matches .error _)
          "a wrong sort was accepted in an implementation (erasure would believe it)"
        let idT (t : Term ZeroOneMany) : Term ZeroOneMany := .pi "f" .default (.qlit QuantitySyntax.explicitDefault) t (t.lift 1) ⟨2, 2⟩
        check ((addDecl {} { name := "i", type := idT good, value := some (.lam "f" (.var 0)) }) matches .ok _)
          "the identity on Type → Type was rejected"
        check ((addDecl {} { name := "i", type := idT bad, value := some (.lam "f" (.var 0)) }) matches .error _)
          "a wrong sort was accepted in a declaration's type" },
    -- (kernel-eval) `ind` computed the hypotheses of a constructor by value, and the
    -- hypothesis of a recursive field is `ind` on it: a `match` (`T.casesOn`, which ignores
    -- them) on a list ran through the whole tail. 1000 matches on a 2000-element list:
    -- 2 million `ind` steps per evaluation of the statement (the elaborator's and the
    -- kernel's); now a hypothesis is computed when used (`Val.lazyInd`)
    { name := "a match on a list does not run through its tail (1000 matches on 2000 elements)", run := fun _ => do
        let _ ← within 30 1000 fun _ => elabOk (listMatchProgram 2000 1000)
        pure () },
    -- (#256) `rfl` over a machine run behind one definition. Conversion computes the
    -- equation at the data type (`Option Int`) to a Σ, and `rfl` used to build a
    -- structural proof over every field, re-evaluating the run at each step: three
    -- completions did not finish in two minutes (and exceeded 5 GB), while the same
    -- equation inline checked in seconds. A computed data equation now carries its
    -- original sides (`markDataEq`), so `rfl` is one `refl`; definitional unfoldings are
    -- memoised (`memoThunk`). Before: over 120 s; now about 5 s.
    { name := "a machine run behind a definition is not re-evaluated per field (three completions, #256)", run := fun _ => do
        let src ← IO.FS.readFile "Tests/data/rfl-shared-run.wiz"
        checksLibsWithin 30 src },
    -- the same laziness must not lose a hypothesis that is used, here under a binder
    { name := "a recursive call used under a `fun` is still computed (lazy hypotheses)", run := fun _ => do
        let _ ← elabOk ("import Prelude\n" ++ hypUnderBinder ++ "def t : sumF (.cons 1 (.cons 2 (.cons 3 .nil))) 0 = 6 := refl 6\n")
        let loader ← Tests.Elab.preludeLoader
        let st := runFrontend (R := ZeroOneMany) ("import Prelude\n" ++ hypUnderBinder ++
          "def t : sumF (.cons 1 (.cons 2 (.cons 3 .nil))) 0 = 7 := refl 7\n") { loader }
        check (st.messages.any (·.severity == .error)) "a wrong sum was accepted" },
    -- (icestick-cpu C7) every alternative of a `match` calling the function recursively:
    -- exponential while a hypothesis was computed by value (the alternatives of nullary
    -- constructors are evaluated as arguments); linear with `Val.lazyInd` on constructors
    { name := "a recursive call in every alternative of a match is computed once per element (C7)", run := fun _ => do
        let _ ← within 30 1000 fun _ => elabOk (matchAltsProgram 200)
        pure () },
    -- (P2) the Desc sweep is the separate group `descGroup` below: its cases are
    -- independent, so `--jobs` can run them together without putting a wall-clock-sensitive
    -- `scaling` case in the same pool.
    -- (P3) a universe-polymorphic definition unfolds at the cached levels (0, 1, 2) and at
    -- others alike, and a wrong statement at a cached level is still rejected
    { name := "a polymorphic definition unfolds the same at cached and uncached levels", run := fun _ => do
        let src := "import Prelude\ndef pick.{u} (A : Type u) (a b : A) (c : Bool) : A := match c with\n  | .true => a\n  | .false => b\n" ++
          "def t0 : pick Nat 1 2 .false = 2 := refl 2\n" ++
          "def t1 : pick Type Nat Bool .true = Nat := refl Nat\n" ++
          "def t2 : pick (Type 1) Type (Type → Type) .true = Type := refl Type\n" ++
          "def t5 : pick (Type 4) (Type 3) (Type 3 → Type 3) .false = (Type 3 → Type 3) := refl (Type 3 → Type 3)\n"
        let _ ← elabOk src
        let loader ← Tests.Elab.preludeLoader
        let st := runFrontend (R := ZeroOneMany) (src ++ "def bad : pick Type Nat Bool .true = Bool := refl Bool\n") { loader }
        check (st.messages.any (·.severity == .error)) "a wrong unfolding was accepted" },
    -- the elaborator's sort pass (`Sorts.type`) no longer evaluates an equation to learn
    -- that it is a proposition; the kernel still checks every sort note itself
    { name := "a wrong sort note on a Π into an equation is rejected by the kernel", run := fun _ => do
        let w : Term ZeroOneMany := .qlit QuantitySyntax.explicitDefault
        let ty (σ : BinderSorts) : Term ZeroOneMany := .pi "X" .default w (.sort 1) (.eqTy (.var 0) (.var 0)) σ
        let d (σ : BinderSorts) : Decl ZeroOneMany :=
          -- (a `fun` at a proposition carries its proof marker, P2)
          { name := "r", type := ty σ, value := some (.prf .zero (.lam "X" (.reflTy (.var 0)))) }
        -- (mandatory sorts: a missing note is a hole, which the kernel rejects; the
        -- domain is `Sort 1 : Sort 2`, the codomain an equation in `Sort 0`)
        check ((addDecl {} (d .hole)) matches .error _) "a Π without its sorts was accepted"
        check ((addDecl {} (d ⟨2, 0⟩)) matches .ok _) "the right sort note was rejected"
        check ((addDecl {} (d ⟨1, 0⟩)) matches .error _) "a wrong sort note (the domain's sort for `Sort 1`) was accepted"
        check ((addDecl {} (d ⟨2, 1⟩)) matches .error _) "a wrong sort note (Type for a proposition) was accepted" },
    { name := "one-pass reference counting agrees with the specification (insertRC)", run := fun _ => do
        let examples ← ["examples/std.wiz", "examples/io.wiz", "examples/effects.wiz"].mapM (fun (f : String) => IO.FS.readFile f)
        for p in examples ++ [literalProgram 300] do
          let bad ← rcMismatches (← elabOk p) "main"
          unless bad.isEmpty do throw (IO.userError s!"they differ on {bad}") },
    -- the netlist interpreter appended to its list of node values and looked arguments up
    -- by position: O(n²) per cycle (FINDINGS.md G6 of the iCEstick project: traces were
    -- cut to 6000 cycles); now a random-access list, O(n log n). Here 3258 nodes for 100
    -- cycles (the old interpreter: about 5·10⁸ list steps), compared with the values;
    -- then `Circuit.run` and `Netlist.simulate` on a 200000-cycle trace.
    -- (the normal Prelude puts the library in Hdl.Core's import closure: the measured
    -- elaboration is 146–168 s on CI against the 120 s guard of the embedded-prelude
    -- tree; the O(n log n) assertions themselves are unchanged)
    { name := "the HDL's netlist simulation is O(n log n) per cycle; long traces run", run := fun _ =>
        within 240 1500 fun _ => Tests.Elab.okLibs hdlScaleSrc ["(.true, 3258)", "200000", "200000"] },
    -- a disabled memory write is the memory itself at values (`off` by `rfl`), so a RAM's
    -- value simulation is linear in cycles: 50000 cycles of reads after one write
    { name := "the HDL's value simulation of a memory is linear in cycles (a disabled write adds nothing)", run := fun _ =>
        within 240 1500 fun _ => Tests.Elab.okLibs hdlMemScaleSrc ["42"] },
    -- (wiz-notes/wishful/conv-sigma-eta-neutral.md, hdl-temporal-uart's record-eq-eta) two
    -- stuck values of a record type were η-split into their fields, each of which compared
    -- the whole stuck value again (a Mealy machine with a 10-field state: 101 s before)
    { name := "two stuck values of a record type are compared once, not field by field (record-eq-eta)", run := fun _ => do
        let _ ← within 8 1000 fun _ => elabOk recordEqEta
        pure () },
    -- ... and η still decides when the neutral comparison fails: stuck values whose fields
    -- are equal by η at `Unit`, a pair against a neutral, and an inequality
    { name := "η at Σ and Π still applies when two neutrals differ", run := fun _ => do
        let _ ← elabOk ("import Prelude\n" ++
          "def u (h : Nat → Unit × Unit) (k : Unit × Unit → Type) (x : k (h 0)) : k (h 1) := x\n" ++
          "def f (h : Nat → Nat → Unit) (k : (Nat → Unit) → Type) (x : k (h 0)) : k (h 1) := x\n" ++
          "def p (q : Nat × Bool) (k : Nat × Bool → Type) (x : k q) : k (q.1, q.2) := x\n")
        let loader ← Tests.Elab.preludeLoader
        let st := runFrontend (R := ZeroOneMany)
          "import Prelude\ndef w (h : Nat → Nat × Nat) (k : Nat × Nat → Type) (x : k (h 0)) : k (h 1) := x\n" { loader }
        check (st.messages.any (·.severity == .error)) "two different stuck pairs were taken as equal" }]

/-- The Desc sweep: the direct induction hypotheses are the template's on every description
of `lib/` (once with every module imported, once per alternative backend loaded on its
own) and on the examples, in `descExampleChunks` cases, plus the check that the example
chunks cover every example exactly once. The nine cases read the same library but write
nothing and share no fixed path, and none of them asserts on wall time, so `parallel`
lets a shard run them `--jobs N` at a time. It was the long tail of the `scaling` group
(1330 s measured in `.github/test-timings.json`) with no way to use the shard's jobs. -/
def descGroup : Group where
  name := "desc-sweep"
  exercise := "the Desc sweep: induction hypotheses over lib/ and examples/"
  parallel := true
  cases := [
    { name := "direct induction hypotheses agree with the template on every Desc in lib/ (imported at once), and on stuck descriptions", run := fun _ =>
        descSweepLib }] ++
    (List.range descExampleChunks).map (fun k => ({
        name := s!"direct induction hypotheses agree with the template on every Desc in examples/, part {k + 1} of {descExampleChunks}", run := fun _ =>
          descSweepExamples k } : Case)) ++ [
    { name := "the Desc sweep honours every example's `-- test:` marker, --trust-native and import_c", run := fun _ =>
        descSweepModes },
    { name := "the Desc sweep's classification branches are each exercised by a fixture", run := fun _ =>
        descSweepFixtures },
    { name := "the Desc sweep's parts of examples/ cover every example exactly once", run := fun _ =>
        descSweepPartition }]


/-! ### A probe (`tests --probe-checker [unbox] [rc]`): where building the self-hosted checker spends
its time and memory, phase by phase, and whether the one-pass reference counting agrees
with the specification on all of it. -/

def rss : IO String := do
  let s ← IO.FS.readFile "/proc/self/status"
  let get (k : String) : String := ((s.splitOn "\n").find? (·.startsWith k)).getD "" |>.drop k.length |>.trimAscii.toString
  pure s!"rss {get "VmRSS:"}, peak {get "VmHWM:"}"

def probeChecker (opts : List String := []) : IO Unit := do
  let t0 ← IO.monoMsNow
  let say (what : String) : IO Unit := do
    IO.eprintln s!"[{((← IO.monoMsNow) - t0) / 1000} s] {what}: {← rss}"
    try IO.FS.writeFile "/proc/self/clear_refs" "5" catch _ => pure ()
  say "start"
  let st ← elabSelfhostGraph (unbox := opts.contains "unbox")
  say s!"frontend ({st.globals.decls.size} globals)"
  let code ← match compileReachable st.globals st.builtins ["main"] with
    | .ok c => pure c
    | .error e => throw (IO.userError (toString e))
  say s!"erasure ({code.size} definitions)"
  let decls ← match IR.lowerProgram code (.global "main") with
    | .ok d => pure d
    | .error e => throw (IO.userError e)
  say s!"lowering ({decls.size} declarations)"
  let hoisted := IR.hoistConsts decls
  say s!"hoisting ({hoisted.size} declarations)"
  let opt := IR.optimizeProgram hoisted
  say s!"optimizeProgram ({opt.size} declarations)"
  let c := C.program opt true (Build.extraC st)
  say s!"C ({c.length} characters, hash {hash c})"
  -- (the specification is quadratic in space: about 4.7 GB here, so only on request)
  if opts.contains "rc" then
    let bad ← rcMismatches st "main"
    say s!"reference counting: one pass and specification differ on {bad.length} declarations {bad.take 10}"

/-- `tests --probe-reuse-ir FILE…`: the time of each of `Decl.optimize`'s stages on each
body, with every parameter owned (as `inferBorrow` runs it). -/
def probeReuseIR (files : List String) : IO UInt32 := do
  for f in files do
    let d ← match IRText.decl (← IO.FS.readFile f) with
      | .ok d => pure d
      | .error e => throw (IO.userError s!"{f}: {e}")
    let t0 ← IO.monoMsNow
    let b1 ← IO.lazyPure fun _ => (IR.elimDead d.body).1
    let d2 ← IO.lazyPure fun _ => ({ d with body := b1 } : IR.Decl).insertRC {}
    let b3 ← IO.lazyPure fun _ => IR.dropScalars d2.body
    let t1 ← IO.monoMsNow
    let b4 ← IO.lazyPure fun _ => IR.reuseAcross {} {} b3
    let t2 ← IO.monoMsNow
    let b5 ← IO.lazyPure fun _ => IR.insertReuse b4
    let t3 ← IO.monoMsNow
    IO.println s!"{d.name}: size {irSize d.body} → {irSize b5}; elimDead+RC {t1 - t0} ms, reuseAcross {t2 - t1} ms, insertReuse {t3 - t2} ms"
  pure 0

/-- A probe (`tests --probe-reuse`): `reuseAcross` agrees with its specification on the IR
of every definition of each `lib/` module, and of the self-hosted checker and compiler. -/
def probeReuse : IO UInt32 := do
  let loader ← Tests.Elab.libLoader
  let mut failures := 0
  for m in ← Tests.Elab.libModuleNames do
    let st := runFrontend (R := ZeroOneMany) s!"import {m}\n" { trustedModule := Tests.libModule, loader }
    let mine := st.globals.order.toList.filter fun n =>
      st.globals.declModule[n]? == some m && ((st.globals.find? n).bind (·.value)).isSome
    if mine.isEmpty then continue
    try
      let (bad, k) := reuseMismatches (← loweredOf st mine)
      IO.println s!"{m}: {k} declarations, {bad.length} differ {bad.take 5}"
      unless bad.isEmpty do failures := failures + 1
    catch e => IO.println s!"{m}: not compiled ({(toString e).take 120})"
  -- one program: the checker role is the compiler's `check --plain`
  let (root, graphLoader) ← selfhostGraph
  for (what, prog, graphLoader) in [("selfhost (checker role)", root, graphLoader)] do
    let st := runFrontend (R := ZeroOneMany) prog { trustedModule := Tests.libModule, loader := graphLoader }
    let errs := (st.messages.filter (·.severity == .error)).map fun m => m.render prog
    unless errs.isEmpty do throw (IO.userError s!"{what}: unexpected errors:\n{"\n".intercalate (errs.toList.take 5)}")
    let (bad, k) := reuseMismatches (← loweredOf st ["main"])
    IO.println s!"{what}: {k} declarations, {bad.length} differ {bad.take 5}"
    unless bad.isEmpty do failures := failures + 1
  pure (if failures == 0 then 0 else 1)

/-- This module's test groups, which `Tests/Main.lean` runs: one per line, in sorted
order, so that branches adding groups rarely touch the same lines. A new group also
needs a selector in a shard's list in `.github/test-shards.json` (or an entry in
`.github/test-shard-exclusions.json` that says why it runs nowhere); `check-shards`
fails when it has neither. -/
def groups : List Group :=
  descGroup ::
  group ::
  []

end Tests.Scaling

