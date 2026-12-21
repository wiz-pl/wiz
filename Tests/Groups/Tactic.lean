import Tests.Elab
import Wiz.HostM
import Wiz.HostMFfi

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- (6h S2) The messages of `input` with the module `SimpLoc` (`loc`) importable besides
the library, through the frontend and through the command cache (`Cache.elaborateUncached`):
errors (rendered) and the rest. -/
def runSimpLoc (loc input : String) : IO (List (Array String × Array String)) := do
  let lib ← libLoader
  let init : CommandState ZeroOneMany :=
    { trustedModule := Tests.libModule, loader := fun m => if m == "SimpLoc" then some loc else lib m }
  let split (s : CommandState ZeroOneMany) :=
    ((s.messages.filter (·.severity == .error)).map (·.render input),
     (s.messages.filter (·.severity != .error)).map (·.text))
  pure [split (runFrontend input init), split (← Cache.elaborateUncached input init)]

/-- No errors, and these messages, with `SimpLoc` importable. -/
def okSimpLoc (loc input : String) (infos : List String := []) : IO Unit := do
  for (errs, msgs) in ← runSimpLoc loc input do
    unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
    checkEq (repr infos).pretty (repr msgs.toList).pretty

/-- Exactly one warning, mentioning `fragment` (with every library importable). -/
def warnsLibs (input fragment : String) : IO Unit := do
  let s := runFrontend (R := ZeroOneMany) input { trustedModule := Tests.libModule, loader := ← libLoader }
  let errs := (s.messages.filter (·.severity == .error)).map (·.render input)
  unless errs.isEmpty do throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
  let ws := (s.messages.filter (·.severity == .warning)).map (·.render input)
  unless ws.size == 1 do throw (IO.userError s!"expected one warning, got {ws.size}: {ws}")
  unless (ws[0]!.splitOn fragment).length > 1 do
    throw (IO.userError s!"warning does not mention '{fragment}':\n{ws[0]!}")

/-- A language server with `src` open: the server and what it sent (the diagnostics). -/
def tacticLsp (src : String) : IO (LSP.Server × Array Lean.Json) := do
  let prelude ← IO.FS.readFile "lib/Prelude.wiz"
  let srv : LSP.Server :=
    { libs := ({} : Std.HashMap String (String × String)).insert "Prelude" ("lib/Prelude.wiz", prelude), trusted := ["Prelude"] }
  let json (s : String) : Lean.Json := (Lean.Json.parse s).toOption.get!
  let (srv, _) ← LSP.handle srv (json "{\"jsonrpc\":\"2.0\",\"id\":0,\"method\":\"initialize\",\"params\":{}}")
  LSP.handle srv (Lean.Json.mkObj [("jsonrpc", "2.0"), ("method", "textDocument/didOpen"),
    ("params", Lean.Json.mkObj [("textDocument", Lean.Json.mkObj [("uri", "file:///t.wiz"), ("version", (1 : Nat)), ("text", src)])])])

/-- A recursive representation predicate in the style of separation logic, for `unfold`. -/
def unfoldPrelude : String := "import Prelude
def len : List Nat → Nat
  | .nil => 0
  | .cons _ xs => Nat.succ (len xs)
def Wrap (n : Nat) : Prop := n = n
def And' (A B : Prop) : Prop := (R : Prop) → (A → B → R) → R
def Pred : Type := Nat → Prop
def ex (J : Nat → Pred) : Pred := fun h => (R : Prop) → ((n : Nat) → J n h → R) → R
def cell (p x n : Nat) : Pred := fun h => h = Nat.add p (Nat.add x n)
def star (A B : Pred) : Pred := fun h => And' (A h) (B h)
def MList : List Nat → Nat → Pred
  | .nil, p => fun h => p = 0
  | .cons x L, p => ex (fun n => star (cell p x n) (MList L n))
def Ent (A B : Pred) : Prop := (h : Nat) → A h → B h
"

/-- Data in goals, and a tactic `dump` that traces the goal as a tree of head names. -/
def reflectPrelude : String := "import Prelude
inductive Vec (A : Type) : Nat → Type where
  | nil : Vec A 0
  | cons {n : Nat} (x : A) (xs : Vec A n) : Vec A (Nat.succ n)
inductive Prog : Type where
  | ret (n : Nat)
  | get (l : Nat) (k : Nat → Prog)
def swap (p : Nat) : Prog := Prog.get p (fun v => Prog.ret v)
def P (xs : List Nat) : Prop := True
def Q (c : Prog) : Prop := True
def V {n : Nat} (v : Vec Bool n) : Prop := True
def Expr.dumpL : Nat → List Expr → String
  | .zero, _ => \"…\"
  | _, .nil => \"\"
  | .succ f, .cons e es => String.append \" \" (String.append (match Expr.view e with
      | .const n .nil => n
      | .const n args => String.append \"(\" (String.append n (String.append (Expr.dumpL f args) \")\"))
      | .var i .nil => \"#\"
      | .var i args => String.append \"(#\" (String.append (Expr.dumpL f args) \")\")
      | .lit n => \"lit\"
      | .sort u => \"Sort\"
      | .pi _ _ _ _ _ => \"Π\"
      | .lam x b => String.append \"(λ\" (String.append x (String.append \".\" (String.append (Expr.dumpL f (.cons b .nil)) \")\")))
      | .other _ _ => \"?\") (Expr.dumpL f es))
def Expr.dump (e : Expr) : String := Expr.dumpL 1000 (.cons e .nil)
syntax (name := dump) \"dump\" : tactic
def dumpTac : Tactic := fun _ => do
  g ← TacticM.mainGoal;
  ty ← TacticM.goalType g;
  TacticM.trace (Expr.dump ty)
attribute [tactic tactic.dump] dumpTac
"


/-- The typed witness (`elabTm`/`evalTm`) on host-issued type references:
compile a Wiz reader that elaborates and evaluates a term `Stx`, then run it through
the host interpreter with the environment snapshot. -/
def checkTypedWitness : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (ctx : Elab.Ctx) (s : Elab.Stx) (ty : Elab.Ty ctx) : Elab.HostM String := do\n" ++
    "  t ← Elab.elabTmOp ctx s ty;\n" ++
    "  v ← Elab.evalTmOp ctx ty t;\n" ++
    "  e ← Elab.valExprOp ctx ty v;\n" ++
    "  match e with\n" ++
    "  | .lit n => Elab.HostM.pure (Text.Nat.repr n)\n" ++
    "  | .const n => Elab.HostM.pure n\n" ++
    "  | _ => Elab.HostM.pure \"opaque\"\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"typed witness source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let tyNat : Wiz.HostRef.TyRef ZeroOneMany := { term := .const "Nat" [] }
  let tyBool : Wiz.HostRef.TyRef ZeroOneMany := { term := .const "Bool" [] }
  let tyString : Wiz.HostRef.TyRef ZeroOneMany := { term := .const "String" [] }
  let ctx0 : Wiz.HostRef.CtxRef ZeroOneMany := { ctx := {}, id := 0 }
  let ctxArg := Wiz.HostM.encodeCtx ctx0
  let runOne (stx : Syntax) (ty : Wiz.HostRef.TyRef ZeroOneMany) (want : String) : IO Unit := do
    let arg := Wiz.HostMFfi.encodeStx stx
    match Wiz.HostMFfi.checkStx arg with
    | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
    | .ok () => pure ()
    let f := Wiz.run code [] (.global "reader")
    let f := Wiz.apply code f ctxArg
    let f := Wiz.apply code f arg
    let f := Wiz.apply code f (Wiz.HostM.encodeTy ty)
    match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
        (Wiz.HostMFfi.encodeSource "") f with
    | .error e => throw (IO.userError s!"runHostMIn: {e}")
    | .ok (v, _) => match v.toString? with
      | some s => checkEq want s
      | none => throw (IO.userError s!"the reader returned a non-String (tag {v.tag?})")
  -- nat: the elaborated `natLit` reflects to `Expr.lit`; evalTm reifies, whnfs, reflects
  runOne (.node info "term.num" #[.node info "num" #[.atom info "42"]]) tyNat "42"
  -- bool: the type-directed reflect (`reflectT`) encodes the constructor by name
  runOne (.node info "term.ident" #[.ident info "Bool.true"]) tyBool "Bool.true"
  -- string: the literal has no `Expr` constructor, so the value is an opaque handle
  runOne (.node info "term.str" #[.node info "str" #[.atom info "hi"]]) tyString "opaque"


/-- The hybrid trampoline: a `HostM` caller `call`s a `HostMRes` callee and the callee
itself `call`s another `HostMRes` callee; each call changes the result code (Nat -> String
inside the callee, String -> Nat for the caller) and the host applies one frame per call.
Checks the final `Nat`: `((7 + 1) as a string).length = 1`. -/
def checkTrampoline : IO Unit := do
  let src := "import Elab\n" ++
    "def inner (s : Elab.Stx) : Elab.HostMRes .nat := Elab.HostMRes.pure 7\n" ++
    "def middle (_ : Unit) : Elab.HostMRes .string :=\n" ++
    "  @Elab.HostMRes.call .stx .nat .string inner Elab.StxF.missing (fun n => Elab.HostMRes.pure (Text.Nat.repr (Nat.add n 1)))\n" ++
    "def top : Elab.HostM Nat :=\n" ++
    "  @Elab.HostM.call Nat .unit .string middle () (fun s => Elab.HostM.pure (Text.String.length s))\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"trampoline source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["top"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile top: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"top has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "top")
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"the trampoline returned {v.tag?} (expected Nat 1)")


/-- The inference request: `checkTm` on a numeral returns the dependent pair (its `Ty`
code, the `Tm`); `evalTm` on the pair's `t.1`/`t.2` gives the value. -/
def checkInference : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (s : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  t ← Elab.checkTmOp ctx s;\n" ++
    "  v ← Elab.evalTmOp ctx t.1 t.2;\n" ++
    "  e ← Elab.valExprOp ctx t.1 v;\n" ++
    "  match e with\n" ++
    "  | .lit n => Elab.HostM.pure n\n" ++
    "  | _ => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"inference source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let stx : Syntax := .node info "term.num" #[.node info "num" #[.atom info "42"]]
  let arg := Wiz.HostMFfi.encodeStx stx
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 42 => pure ()
    | _ => throw (IO.userError s!"checkTm returned {v.tag?} (expected Nat 42)")


/-- Opaque host references and retained metadata: infer a list length (creating and
solving an implicit metavariable), ask `tmType` for its type reference, elaborate a second
numeral at that reference, evaluate and read it back; also extend the context with two
fresh universe-level variables and make their `Sort` types. The returned env must retain
the metavariables made by the earlier request. -/
def checkHostRefs : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (s1 s2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  p ← Elab.checkTmOp ctx s1;\n" ++
    "  ty ← Elab.tmTypeOp ctx p.1 p.2;\n" ++
    "  t ← Elab.elabTmOp ctx s2 ty;\n" ++
    "  v ← Elab.evalTmOp ctx ty t;\n" ++
    "  e ← Elab.valExprOp ctx ty v;\n" ++
    "  fl ← Elab.freshLevelOp ctx;\n" ++
    "  fl2 ← Elab.freshLevelOp ctx;\n" ++
    "  st1 ← Elab.sortAtOp fl.ctx fl.level;\n" ++
    "  st2 ← Elab.sortAtOp fl2.ctx fl2.level;\n" ++
    "  match e with\n" ++
    "  | .lit n => Elab.HostM.pure n\n" ++
    "  | _ => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"host refs source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let num (n : String) : Syntax := .node info "term.num" #[.node info "num" #[.atom info n]]
  let ident (n : String) : Syntax := .node info "term.ident" #[.ident info n]
  let app (f : Syntax) (args : Array Syntax) : Syntax :=
    .node info "term.app" #[f, .node info "null" args]
  -- `List.length (List.cons 42 List.nil)`: inferring it creates and solves the implicit
  -- element-type metavariable, so the updated env must carry metavariable state.
  let withMeta := app (ident "List.length") #[app (ident "List.cons") #[num "42", ident "List.nil"]]
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f (Wiz.HostMFfi.encodeStx withMeta)
  let f := Wiz.apply code f (Wiz.HostMFfi.encodeStx (num "42"))
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, hs) => match v with
    | .nat 42 =>
      unless hs.metaState.metas.size > 0 do
        throw (IO.userError "the HostM continuation did not preserve metavariable state")
    | _ => throw (IO.userError s!"host refs reader returned {v.tag?} (expected Nat 42)")

/-- A closed context has no rigid universe variables, so a host reference carrying one is
rejected at the boundary. -/
def checkLevelScope : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (ctx : Elab.Ctx) (ty : Elab.Ty ctx) (s : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  t ← Elab.elabTmOp ctx s ty;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"level scope source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let stxArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "0"]])
  let ctxArg := Wiz.HostM.encodeCtx ({ ctx := {}, id := 0 } : Wiz.HostRef.CtxRef ZeroOneMany)
  let tyArg := Wiz.HostM.encodeTy
    ({ term := .sort (.param "u"), sort? := some (.succ (.param "u")), ctxId := 0 } :
      Wiz.HostRef.TyRef ZeroOneMany)
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f ctxArg
  let f := Wiz.apply code f tyArg
  let f := Wiz.apply code f stxArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e =>
    unless e.contains "universe variables outside the context" do
      throw (IO.userError s!"unexpected level-scope error: {e}")
  | .ok _ => throw (IO.userError "a closed context accepted a type with a rigid universe variable")

/-- The command-level state requests: `spans` (the term's ranges), `freshMeta` (0, 1),
`report` (`info` "hello") and `option` (`pp.notation`); the reader returns the sum of the
fresh numbers and the span count (4), and the case checks the message list and the
counter in the returned context. -/
def checkCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (s : Elab.Stx) : Elab.HostM String := do\n" ++
    "  a ← Elab.freshMetaOp \"a\";\n" ++
    "  b ← Elab.freshMetaOp \"b\";\n" ++
    "  Elab.reportOp .info \"hello\";\n" ++
    "  sps ← Elab.spansOp s;\n" ++
    "  o ← Elab.optionOp \"pp.notation\";\n" ++
    "  t ← Elab.optionOp \"trace.elab\";\n" ++
    "  u ← Elab.optionOp \"no.such.option\";\n" ++
    "  match o with\n" ++
    "  | .some ov => match t with\n" ++
    "    | .some tv => match u with\n" ++
    "      | .none => Elab.HostM.pure (String.append ov (String.append tv (Text.Nat.repr (Nat.add (Nat.add a b) (List.length sps)))) )\n" ++
    "      | .some _ => Elab.HostM.pure \"bad-unknown\"\n" ++
    "    | .none => Elab.HostM.pure \"bad-trace\"\n" ++
    "  | .none => Elab.HostM.pure \"none\"\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"commands source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let stx : Syntax := .node info "term.num" #[.node info "num" #[.atom info "42"]]
  let arg := Wiz.HostMFfi.encodeStx stx
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, hs) =>
    match v.toString? with
    | some s => checkEq "truefalse4" s
    | none => throw (IO.userError s!"the reader returned a non-String (tag {v.tag?})")
    match hs.messages with
    | [("info", msg)] => checkEq "hello" msg
    | _ => throw (IO.userError "expected exactly one info message")
    checkEq 2 hs.metaState.metas.size


/-- The remaining command-level requests: `lookup` finds a kernel definition, command
elaboration submits core declarations through `declareCore` that `lookup` then sees,
and `unify` compares two elaborated terms at a host type definitionally (1 vs 1 true,
1 vs 2 false). -/
def checkQueries : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (ctx : Elab.Ctx) (ty : Elab.Ty ctx) (cmd : Elab.Stx) (s1 s2 s3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  d ← Elab.lookupOp \"Nat.add\";\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  e ← Elab.lookupOp \"Probe.x\";\n" ++
    "  t1 ← Elab.elabTmOp ctx s1 ty;\n" ++
    "  t2 ← Elab.elabTmOp ctx s2 ty;\n" ++
    "  t3 ← Elab.elabTmOp ctx s3 ty;\n" ++
    "  u1 ← Elab.unifyOp ctx ty t1 t2;\n" ++
    "  u2 ← Elab.unifyOp ctx ty t1 t3;\n" ++
    "  let v := (match d with\n" ++
    "    | .some _ => (match e with\n" ++
    "      | .some _ => (if u1 then (if u2 then 0 else 4) else 0)\n" ++
    "      | .none => 0)\n" ++
    "    | .none => 0);\n" ++
    "  Elab.HostM.pure v\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"queries source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let stxOf (n : String) : Wiz.RVal :=
    Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info n]])
  let cmdText := "def Probe.x : Nat := 41"
  let cmd ← match parseCommand cmdText.toList.toArray st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse Probe.x command: {e.render cmdText}")
    | .ok (cmd, _) => pure cmd
  let cmdArg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx cmdArg with
  | .error e => throw (IO.userError s!"the command Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let tyNat : Wiz.HostRef.TyRef ZeroOneMany := { term := .const "Nat" [] }
  let ctx0 : Wiz.HostRef.CtxRef ZeroOneMany := { ctx := {}, id := 0 }
  let ctxArg := Wiz.HostM.encodeCtx ctx0
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f ctxArg
  let f := Wiz.apply code f (Wiz.HostM.encodeTy tyNat)
  let f := Wiz.apply code f cmdArg
  let f := Wiz.apply code f (stxOf "1")
  let f := Wiz.apply code f (stxOf "1")
  let f := Wiz.apply code f (stxOf "2")
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 4 => pure ()
    | _ => throw (IO.userError s!"the query reader returned {v.tag?} (expected Nat 4)")




/-- Opaque contexts and open terms: bind a variable in a context, elaborate a term
referring to it, evaluate and reflect the open value. -/
def checkOpenTerm : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (numStx varStx : Elab.Stx) : Elab.HostM String := do\n" ++
    "  ctx0 ← Elab.emptyCtxOp;\n" ++
    "  p ← Elab.checkTmOp ctx0 numStx;\n" ++
    "  ctx1 ← Elab.bindCtxOp ctx0 \"n\" Elab.Qty.many p.1;\n" ++
    "  ty1 ← Elab.weakenTyOp ctx1 ctx0 p.1;\n" ++
    "  t ← Elab.elabTmOp ctx1 varStx ty1;\n" ++
    "  v ← Elab.evalTmOp ctx1 ty1 t;\n" ++
    "  ctx2 ← Elab.bindCtxOp ctx1 \"m\" Elab.Qty.many ty1;\n" ++
    "  ty2 ← Elab.weakenTyOp ctx2 ctx1 ty1;\n" ++
    "  t2 ← Elab.weakenTmOp ctx2 ctx1 ty1 ty2 t;\n" ++
    "  v2 ← Elab.weakenValOp ctx2 ctx1 ty1 ty2 v;\n" ++
    "  ctx3 ← Elab.defineCtxOp ctx2 \"k\" Elab.Qty.one ty2 t2;\n" ++
    "  ty3 ← Elab.weakenTyOp ctx3 ctx2 ty2;\n" ++
    "  v3 ← Elab.weakenValOp ctx3 ctx2 ty2 ty3 v2;\n" ++
    "  e ← Elab.valExprOp ctx3 ty3 v3;\n" ++
    "  match e with\n" ++
    "  | .var i => Elab.HostM.pure (Text.Nat.repr i)\n" ++
    "  | _ => Elab.HostM.pure \"not-var\"\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"open term source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let numArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "0"]])
  let varArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "n"])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f numArg
  let f := Wiz.apply code f varArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v.toString? with
    | some s => checkEq "2" s
    | none => throw (IO.userError s!"open-term reader returned a non-String (tag {v.tag?})")

/-- Weakening rejects a target that is not an extension of the source context. -/
def checkWeakenRejects : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (numStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx0 ← Elab.emptyCtxOp;\n" ++
    "  p ← Elab.checkTmOp ctx0 numStx;\n" ++
    "  ctx1 ← Elab.bindCtxOp ctx0 \"n\" Elab.Qty.many p.1;\n" ++
    "  ty1 ← Elab.weakenTyOp ctx1 ctx0 p.1;\n" ++
    "  ty0 ← Elab.weakenTyOp ctx0 ctx1 ty1;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"weaken reject source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let numArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "0"]])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f numArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e =>
    unless e.contains "does not extend" do
      throw (IO.userError s!"unexpected weaken error: {e}")
  | .ok _ => throw (IO.userError "weakenTy accepted a non-extension target")

/-- Binder quantities cross the boundary; a quantity variable is a de Bruijn index of a
`Qty`-typed binder and is validated by the host. -/
def checkQty : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (qtyStx natStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx0 ← Elab.emptyCtxOp;\n" ++
    "  pQ ← Elab.checkTmOp ctx0 qtyStx;\n" ++
    "  ctx1 ← Elab.bindCtxOp ctx0 \"q\" Elab.Qty.many pQ.1;\n" ++
    "  pN ← Elab.checkTmOp ctx1 natStx;\n" ++
    "  ctx2 ← Elab.bindCtxOp ctx1 \"x\" (Elab.Qty.var 0) pN.1;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"qty source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile qty reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"qty reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let qtyArg := Wiz.HostMFfi.encodeStx (.node info "term.omega" #[.atom info "ω"])
  let natArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "0"]])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f qtyArg
  let f := Wiz.apply code f natArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"qty reader returned {v.tag?} (expected Nat 1)")

/-- Core declarations from commands other than a single `def`: inductive, coinductive,
mutual block, and a user command macro expanding to two declarations. Each command is
elaborated lazily through `elabCommand`/`declareCore`, then all names are looked up. -/
def checkCoreDecls : IO Unit := do
  let src := "import Elab\n" ++
    "syntax (name := paircmd) \"paircmd\" : command\n" ++
    "def pairM : CommandMacro := fun _ =>\n" ++
    "  MacroM.pure (.cons `(command| def Probe.a : Nat := 1)\n" ++
    "              (.cons `(command| def Probe.b : Nat := 2) .nil))\n" ++
    "attribute [macro command.paircmd] pairM\n" ++
    "def reader (cInd cCo cMut cPair : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cInd;\n" ++
    "  Elab.elabCommand cCo;\n" ++
    "  Elab.elabCommand cMut;\n" ++
    "  Elab.elabCommand cPair;\n" ++
    "  i ← Elab.lookupOp \"Probe.Ind\";\n" ++
    "  co ← Elab.lookupOp \"Probe.Co\";\n" ++
    "  f ← Elab.lookupOp \"Probe.f\";\n" ++
    "  a ← Elab.lookupOp \"Probe.a\";\n" ++
    "  b ← Elab.lookupOp \"Probe.b\";\n" ++
    "  let n := (match i with | .some _ => 1 | .none => 0);\n" ++
    "  let n := Nat.add n (match co with | .some _ => 1 | .none => 0);\n" ++
    "  let n := Nat.add n (match f with | .some _ => 1 | .none => 0);\n" ++
    "  let n := Nat.add n (match a with | .some _ => 1 | .none => 0);\n" ++
    "  let n := Nat.add n (match b with | .some _ => 1 | .none => 0);\n" ++
    "  Elab.HostM.pure n\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"core decls source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let args ← [
    "inductive Probe.Ind where\n  | mk (n : Nat)",
    "coinductive Probe.Co where\n  obs : Nat",
    "mutual\ndef Probe.f : Nat := 1\ndef Probe.g : Nat := 2\nend",
    "paircmd"
  ].mapM parse
  let f := Wiz.run code [] (.global "reader")
  let f := args.foldl (fun f a => Wiz.apply code f a) f
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 5 => pure ()
    | _ => throw (IO.userError s!"core decls reader returned {v.tag?} (expected Nat 5)")

/-- Concrete command elaboration yields core declarations as a list: committing the
first core declaration of a mutual definition makes only that declaration visible; the
rest stay invisible until their `declareCore` steps run. -/
def checkLazyCoreDecls : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ds ← Elab.elabCommandStx cmd;\n" ++
    "  match ds with\n" ++
    "  | .nil => Elab.HostM.pure 0\n" ++
    "  | .cons d rest => do\n" ++
    "    Elab.declareCoreOp d;\n" ++
    "    a ← Elab.lookupOp \"Probe.f\";\n" ++
    "    b ← Elab.lookupOp \"Probe.g\";\n" ++
    "    Elab.declareCores rest;\n" ++
    "    c ← Elab.lookupOp \"Probe.g\";\n" ++
    "    let r := match a with | .some _ => 1 | .none => 0;\n" ++
    "    let r := match b with | .none => r | .some _ => 0;\n" ++
    "    let r := match c with | .some _ => r | .none => 0;\n" ++
    "    Elab.HostM.pure r\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"lazy core decls source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let cmdText := "mutual\ndef Probe.f : Nat := 1\ndef Probe.g : Nat := 2\nend"
  let cmd ← match parseCommand cmdText.toList.toArray st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{cmdText}`: {e.render cmdText}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"lazy core decls reader returned {v.tag?} (expected Nat 1)")

/-- A command that adds no declarations still updates the persistent HostM command
environment: `set_option pp.notation false` is visible to the next HostM option query
and to the next command. -/
def checkCommandEnv : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (optCmd defCmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand optCmd;\n" ++
    "  o ← Elab.optionOp \"pp.notation\";\n" ++
    "  Elab.elabCommand defCmd;\n" ++
    "  y ← Elab.lookupOp \"Probe.y\";\n" ++
    "  let r := match o with | .some s => if Text.String.eq s \"false\" then 1 else 0 | .none => 0;\n" ++
    "  let r := match y with | .some _ => r | .none => 0;\n" ++
    "  Elab.HostM.pure r\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"command env source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let optArg ← parse "set_option pp.notation false"
  let defArg ← parse "def Probe.y : Nat := 3"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f optArg
  let f := Wiz.apply code f defArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"command env reader returned {v.tag?} (expected Nat 1)")

/-- Type elaboration crosses the HostM boundary: a type syntax becomes a `Ty ctx`
reference that can be used by term elaboration and evaluation. -/
def checkTypeElab : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (tyStx tmStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  ty ← Elab.checkTypeOp ctx tyStx;\n" ++
    "  t ← Elab.elabTmOp ctx tmStx ty;\n" ++
    "  v ← Elab.evalTmOp ctx ty t;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"checkType source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let tyArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Nat"])
  let tmArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "7"]])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f tyArg
  let f := Wiz.apply code f tmArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"checkType reader returned {v.tag?} (expected Nat 1)")

/-- A Wiz layer can build and commit closed core declarations: elaborate a type and
value, `declareDef`/`declareAxiom`, then see both through `lookup` and use the new
definition in later elaboration. -/
def checkCoreBuilders : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (tyStx tmStx xStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  ty ← Elab.checkTypeOp ctx tyStx;\n" ++
    "  val ← Elab.elabTmOp ctx tmStx ty;\n" ++
    "  Elab.declareDefOp ctx \"Probe.built\" ty val;\n" ++
    "  Elab.declareAxiomOp ctx \"Probe.ax\" ty;\n" ++
    "  x ← Elab.elabTmOp ctx xStx ty;\n" ++
    "  v ← Elab.evalTmOp ctx ty x;\n" ++
    "  e ← Elab.valExprOp ctx ty v;\n" ++
    "  d1 ← Elab.lookupOp \"Probe.built\";\n" ++
    "  d2 ← Elab.lookupOp \"Probe.ax\";\n" ++
    "  match e with\n" ++
    "  | .lit n => match d1 with\n" ++
    "    | .some _ => match d2 with\n" ++
    "      | .some _ => Elab.HostM.pure n\n" ++
    "      | .none => Elab.HostM.pure 0\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "  | _ => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"core builders source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let tyArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Nat"])
  let tmArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "41"]])
  let xArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Probe.built"])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f tyArg
  let f := Wiz.apply code f tmArg
  let f := Wiz.apply code f xArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 41 => pure ()
    | _ => throw (IO.userError s!"core builders reader returned {v.tag?} (expected Nat 41)")

/-- `tmExpr` reflects an elaborated term without evaluating it: the constant
`Bool.true` comes back as `Expr.const "Bool.true"`. -/
def checkTmExpr : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (tyStx tmStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  ty ← Elab.checkTypeOp ctx tyStx;\n" ++
    "  t ← Elab.elabTmOp ctx tmStx ty;\n" ++
    "  e ← Elab.tmExprOp ctx ty t;\n" ++
    "  match e with\n" ++
    "  | .const n => if Expr.nameEq n \"Bool.true\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "  | _ => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"tmExpr source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let tyArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Bool"])
  let tmArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Bool.true"])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f tyArg
  let f := Wiz.apply code f tmArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"tmExpr reader returned {v.tag?} (expected Nat 1)")

/-- `lookupInductive` exposes the structured `IndView` of an inductive declaration
(its name and constructors) to Wiz code. -/
def checkLookupInductive : IO Unit := do
  let src := "import Elab\n" ++
    "inductive Probe.Color where\n" ++
    "  | red\n" ++
    "  | green\n" ++
    "  | blue\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  v ← Elab.lookupInductiveOp \"Probe.Color\";\n" ++
    "  match v with\n" ++
    "  | .some iv =>\n" ++
    "    if Expr.nameEq (IndView.name iv) \"Probe.Color\"\n" ++
    "    then Elab.HostM.pure (List.length (IndView.ctors iv))\n" ++
    "    else Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"lookupInductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 3 => pure ()
    | _ => throw (IO.userError s!"lookupInductive reader returned {v.tag?} (expected Nat 3)")

/-- `tyExpr` reflects an elaborated type into the shallow `Expr` view. -/
def checkTyExpr : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (tyStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  ty ← Elab.checkTypeOp ctx tyStx;\n" ++
    "  e ← Elab.tyExprOp ctx ty;\n" ++
    "  match e with\n" ++
    "  | .const n => if Expr.nameEq n \"Nat\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "  | _ => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"tyExpr source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let tyArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Nat"])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f tyArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"tyExpr reader returned {v.tag?} (expected Nat 1)")

/-- `lookupTypeSyntax` returns a declaration's type as surface syntax, not just a
printed string. -/
def checkLookupTypeSyntax : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.typed : Nat := 7\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  v ← Elab.lookupTypeSyntaxOp \"Probe.typed\";\n" ++
    "  match v with\n" ++
    "  | .some stx => match stx with\n" ++
    "    | .node k _ => if Expr.nameEq k \"term.ident\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "    | _ => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"lookupTypeSyntax source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"lookupTypeSyntax reader returned {v.tag?} (expected Nat 1)")

/-- A named level variable added to a context is available to type elaboration:
`checkType` accepts `Type u` only when `u` is declared in the context. -/
def checkNamedLevel : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (tyStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  fl ← Elab.namedLevelOp ctx \"u\";\n" ++
    "  ty ← Elab.checkTypeOp fl.ctx tyStx;\n" ++
    "  st ← Elab.sortAtOp fl.ctx fl.level;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"namedLevel source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let tyStx ← match parseCategory st.tables "term" "Type u" with
    | .error e => throw (IO.userError s!"cannot parse `Type u`: {e}")
    | .ok stx => pure stx
  let tyArg := Wiz.HostMFfi.encodeStx tyStx
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f tyArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"namedLevel reader returned {v.tag?} (expected Nat 1)")

/-- `lookupValueSyntax` returns a definition's body as surface syntax and `none` for
an axiom. -/
def checkLookupValueSyntax : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.typed : Nat := 7\n" ++
    "axiom Probe.axm : Nat\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  v ← Elab.lookupValueSyntaxOp \"Probe.typed\";\n" ++
    "  a ← Elab.lookupValueSyntaxOp \"Probe.axm\";\n" ++
    "  match v with\n" ++
    "  | .some stx => match stx with\n" ++
    "    | .node k _ =>\n" ++
    "      if Expr.nameEq k \"term.num\"\n" ++
    "      then match a with\n" ++
    "        | .none => Elab.HostM.pure 1\n" ++
    "        | .some _ => Elab.HostM.pure 0\n" ++
    "      else Elab.HostM.pure 0\n" ++
    "    | _ => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"lookupValueSyntax source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"lookupValueSyntax reader returned {v.tag?} (expected Nat 1)")

/-- `ctxBinders` exposes context binders outermost first, with names, quantities, and
type syntax. -/
def checkCtxBinders : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (numStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx0 ← Elab.emptyCtxOp;\n" ++
    "  p ← Elab.checkTmOp ctx0 numStx;\n" ++
    "  ctx1 ← Elab.bindCtxOp ctx0 \"q\" Elab.Qty.many p.1;\n" ++
    "  ty1 ← Elab.weakenTyOp ctx1 ctx0 p.1;\n" ++
    "  ctx2 ← Elab.bindCtxOp ctx1 \"x\" Elab.Qty.one ty1;\n" ++
    "  bs ← Elab.ctxBindersOp ctx2;\n" ++
    "  match bs with\n" ++
    "  | .cons b1 rest =>\n" ++
    "    match rest with\n" ++
    "    | .cons b2 _ =>\n" ++
    "      if Expr.nameEq b1.name \"q\"\n" ++
    "      then if Expr.nameEq b2.name \"x\"\n" ++
    "        then match b1.ty with\n" ++
    "          | .node k _ =>\n" ++
    "            if Expr.nameEq k \"term.ident\"\n" ++
    "            then match b2.qty with\n" ++
    "              | Elab.Qty.one => Elab.HostM.pure (List.length bs)\n" ++
    "              | _ => Elab.HostM.pure 0\n" ++
    "            else Elab.HostM.pure 0\n" ++
    "          | _ => Elab.HostM.pure 0\n" ++
    "        else Elab.HostM.pure 0\n" ++
    "      else Elab.HostM.pure 0\n" ++
    "    | _ => Elab.HostM.pure 0\n" ++
    "  | .nil => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"ctxBinders source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let numArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "0"]])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f numArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 2 => pure ()
    | _ => throw (IO.userError s!"ctxBinders reader returned {v.tag?} (expected Nat 2)")

/-- Structured declaration lookup carries the declaration's universe level parameters. -/
def checkDeclLevelParams : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.poly.{u} (A : Type u) : Type u := A\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  d ← Elab.lookupOp \"Probe.poly\";\n" ++
    "  match d with\n" ++
    "  | .some x => Elab.HostM.pure (List.length x.levelParams)\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"decl level params source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"decl level params reader returned {v.tag?} (expected Nat 1)")

/-- `lookupBuiltin` exposes the builtin registry (`nat` maps to `Nat`). -/
def checkLookupBuiltin : IO Unit := do
  let src := "import Elab\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  b ← Elab.lookupBuiltinOp \"nat\";\n" ++
    "  match b with\n" ++
    "  | .some n => if Expr.nameEq n \"Nat\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"lookupBuiltin source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"lookupBuiltin reader returned {v.tag?} (expected Nat 1)")

/-- Simple closed `def`/`axiom` commands are elaborated in Wiz through the core
primitives; the test runs with host command callbacks unavailable. -/
def checkWizSimpleCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (defCmd axCmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand defCmd;\n" ++
    "  Elab.elabCommand axCmd;\n" ++
    "  d ← Elab.lookupOp \"Probe.simple\";\n" ++
    "  a ← Elab.lookupOp \"Probe.simpleAx\";\n" ++
    "  let n := (match d with | .some _ => 1 | .none => 0);\n" ++
    "  let n := Nat.add n (match a with | .some _ => 1 | .none => 0);\n" ++
    "  Elab.HostM.pure n\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz simple command source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    match parseCommand text.toList.toArray st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let defArg ← parse "def Probe.simple : Nat := 42"
  let axArg ← parse "axiom Probe.simpleAx : Nat"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f defArg
  let f := Wiz.apply code f axArg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 2 => pure ()
    | _ => throw (IO.userError s!"wiz simple command reader returned {v.tag?} (expected Nat 2)")

/-- The Wiz simple-command path handles universe parameters by extending the context with
named levels before type/value elaboration. -/
def checkWizUniverseCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  d ← Elab.lookupOp \"Probe.idType\";\n" ++
    "  match d with\n" ++
    "  | .some x => Elab.HostM.pure (List.length x.levelParams)\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz universe command source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "def Probe.idType.{u} : Type u → Type u := fun A => A"
  let cmd ← match parseCommand text.toList.toArray st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"wiz universe command reader returned {v.tag?} (expected Nat 1)")

/-- The Wiz simple-command path also handles term binders by wrapping the command's
binders into `forall`/`fun` syntax for type/value elaboration. -/
def checkWizBinderCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (defCmd axCmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand defCmd;\n" ++
    "  Elab.elabCommand axCmd;\n" ++
    "  d ← Elab.lookupOp \"Probe.binderDef\";\n" ++
    "  a ← Elab.lookupOp \"Probe.binderAx\";\n" ++
    "  let n := (match d with | .some _ => 1 | .none => 0);\n" ++
    "  let n := Nat.add n (match a with | .some _ => 1 | .none => 0);\n" ++
    "  Elab.HostM.pure n\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz binder command source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    match parseCommand text.toList.toArray st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let defArg ← parse "def Probe.binderDef (x : Nat) : Nat := x"
  let axArg ← parse "axiom Probe.binderAx (n : Nat) : Nat"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f defArg
  let f := Wiz.apply code f axArg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 2 => pure ()
    | _ => throw (IO.userError s!"wiz binder command reader returned {v.tag?} (expected Nat 2)")

/-- `set_option` commands handled in Wiz go through the `setOption` primitive and
update the persistent option environment. -/
def checkWizSetOption : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  o ← Elab.optionOp \"pp.notation\";\n" ++
    "  match o with\n" ++
    "  | .some v => if Expr.nameEq v \"false\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz set_option source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "set_option pp.notation false"
  let cmd ← match parseCommand text.toList.toArray st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"wiz set_option reader returned {v.tag?} (expected Nat 1)")

/-- `elabTmOpt` returns `some` on success and rolls back to `none` on failure. -/
def checkElabTmOpt : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (tyStx goodStx badStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  ty ← Elab.checkTypeOp ctx tyStx;\n" ++
    "  g ← Elab.elabTmOptOp ctx goodStx ty;\n" ++
    "  b ← Elab.elabTmOptOp ctx badStx ty;\n" ++
    "  match g with\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 1\n" ++
    "    | .some _ => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"elabTmOpt source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let tyArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Nat"])
  let goodArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "42"]])
  let badArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Bool.true"])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f tyArg
  let f := Wiz.apply code f goodArg
  let f := Wiz.apply code f badArg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.metaState.metas.size == 0 do
        throw (IO.userError "elabTmOpt left metavariables after a failed elaboration")
    | _ => throw (IO.userError s!"elabTmOpt reader returned {v.tag?} (expected Nat 1)")

/-- `tyLevel` returns the concrete universe level of a type (`Nat : Type 0` is level 1). -/
def checkTyLevel : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (tyStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  ty ← Elab.checkTypeOp ctx tyStx;\n" ++
    "  l ← Elab.tyLevelOp ctx ty;\n" ++
    "  match l with\n" ++
    "  | .some n => if Nat.beq n 1 then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"tyLevel source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let tyArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Nat"])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f tyArg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"tyLevel reader returned {v.tag?} (expected Nat 1)")

/-- `checkTypeOpt` and `checkTmOpt` return `none` transactionally on failed
elaboration and `some` on success. -/
def checkTypeTmOpt : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (tyStx tmStx badTyStx badTmStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  a ← Elab.checkTypeOptOp ctx tyStx;\n" ++
    "  b ← Elab.checkTypeOptOp ctx badTyStx;\n" ++
    "  c ← Elab.checkTmOptOp ctx tmStx;\n" ++
    "  d ← Elab.checkTmOptOp ctx badTmStx;\n" ++
    "  match a with\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => match c with\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 1\n" ++
    "        | .some _ => Elab.HostM.pure 0\n" ++
    "      | .none => Elab.HostM.pure 0\n" ++
    "    | .some _ => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"type/tm opt source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let tyArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Nat"])
  let tmArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "42"]])
  let badTyArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "42"]])
  let badTmArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "NoSuch.thing"])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f tyArg
  let f := Wiz.apply code f tmArg
  let f := Wiz.apply code f badTyArg
  let f := Wiz.apply code f badTmArg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"type/tm opt reader returned {v.tag?} (expected Nat 1)")

/-- `lookupMacroRules` exposes the syntax-rule macro registry for a syntax kind. -/
def checkLookupMacroRules : IO Unit := do
  let src := "import Elab\n" ++
    "syntax (name := probe) \"probeMacro!\" : term\n" ++
    "macro_rules\n" ++
    "  | `(term| probeMacro!) => `(term| 42)\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  rs ← Elab.lookupMacroRulesOp \"term.probe\";\n" ++
    "  match rs with\n" ++
    "  | .cons _ rest => match rest with\n" ++
    "    | .nil => Elab.HostM.pure 1\n" ++
    "    | .cons _ _ => Elab.HostM.pure 2\n" ++
    "  | .nil => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"lookupMacroRules source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"lookupMacroRules reader returned {v.tag?} (expected Nat 1)")

/-- `unifyTy` checks definitional equality of two elaborated types. -/
def checkUnifyTy : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (ty1Stx ty2Stx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  a ← Elab.checkTypeOp ctx ty1Stx;\n" ++
    "  b ← Elab.checkTypeOp ctx ty2Stx;\n" ++
    "  e1 ← Elab.unifyTyOp ctx a a;\n" ++
    "  e2 ← Elab.unifyTyOp ctx a b;\n" ++
    "  if e1 then if e2 then Elab.HostM.pure 0 else Elab.HostM.pure 1 else Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"unifyTy source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let natArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Nat"])
  let boolArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Bool"])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f natArg
  let f := Wiz.apply code f boolArg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"unifyTy reader returned {v.tag?} (expected Nat 1)")

/-- `ctxLevels` reports rigid universe level variables declared in a context. -/
def checkCtxLevels : IO Unit := do
  let src := "import Elab\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  l0 ← Elab.ctxLevelsOp ctx;\n" ++
    "  fl ← Elab.namedLevelOp ctx \"u\";\n" ++
    "  l1 ← Elab.ctxLevelsOp fl.ctx;\n" ++
    "  match l0 with\n" ++
    "  | .nil => match l1 with\n" ++
    "    | .cons n .nil => if Expr.nameEq n \"u\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "    | _ => Elab.HostM.pure 0\n" ++
    "  | .cons _ _ => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"ctxLevels source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"ctxLevels reader returned {v.tag?} (expected Nat 1)")

/-- `lookupHandlers` exposes registered Wiz-function handlers for a registry. -/
def checkLookupHandlers : IO Unit := do
  let src := "import Elab\n" ++
    "syntax (name := probeCmd) \"probeCmd\" : command\n" ++
    "def probeCmdM : CommandMacro := fun _ => MacroM.pure .nil\n" ++
    "attribute [macro command.probeCmd] probeCmdM\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  hs ← Elab.lookupHandlersOp Elab.Registry.commandMacro;\n" ++
    "  match hs with\n" ++
    "  | .cons h _ => if Expr.nameEq h.kind \"command.probeCmd\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "  | .nil => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"lookupHandlers source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"lookupHandlers reader returned {v.tag?} (expected Nat 1)")

/-- `namespacePrefix` and `resolveName` expose current namespace resolution. -/
def checkNamespaceResolve : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.x : Nat := 1\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  p ← Elab.namespacePrefixOp;\n" ++
    "  r ← Elab.resolveNameOp \"Probe.x\";\n" ++
    "  b ← Elab.resolveNameOp \"__root__\";\n" ++
    "  if Expr.nameEq p \"\"\n" ++
    "  then match r with\n" ++
    "    | .some n => if Expr.nameEq n \"Probe.x\"\n" ++
    "      then match b with\n" ++
    "        | .none => Elab.HostM.pure 1\n" ++
    "        | .some _ => Elab.HostM.pure 0\n" ++
    "      else Elab.HostM.pure 0\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "  else Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"namespace resolve source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"namespace resolve reader returned {v.tag?} (expected Nat 1)")

/-- `namespace`/`end`/`open` commands run in Wiz: simple declarations are prefixed by
the current namespace and opened namespaces resolve while elaborating values. -/
def checkWizNamespaceCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.z : Nat := 7\n" ++
    "def reader (nsCmd defCmd prefixedCmd endCmd openCmd openDefCmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand nsCmd;\n" ++
    "  Elab.elabCommand defCmd;\n" ++
    "  Elab.elabCommand prefixedCmd;\n" ++
    "  Elab.elabCommand endCmd;\n" ++
    "  d1 ← Elab.lookupOp \"Probe.y\";\n" ++
    "  dq ← Elab.lookupOp \"Probe.q\";\n" ++
    "  Elab.elabCommand openCmd;\n" ++
    "  Elab.elabCommand openDefCmd;\n" ++
    "  d2 ← Elab.lookupOp \"w\";\n" ++
    "  match d1 with\n" ++
    "  | .some _ => match dq with\n" ++
    "    | .some _ => match d2 with\n" ++
    "      | .some _ => Elab.HostM.pure 1\n" ++
    "      | .none => Elab.HostM.pure 0\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz namespace command source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    match parseCommand text.toList.toArray st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let nsArg ← parse "namespace Probe"
  let defArg ← parse "def y : Nat := 5"
  let prefixedArg ← parse "def Probe.q : Nat := 8"
  let endArg ← parse "end Probe"
  let openArg ← parse "open Probe"
  let openDefArg ← parse "def w : Nat := z"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f nsArg
  let f := Wiz.apply code f defArg
  let f := Wiz.apply code f prefixedArg
  let f := Wiz.apply code f endArg
  let f := Wiz.apply code f openArg
  let f := Wiz.apply code f openDefArg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"wiz namespace command reader returned {v.tag?} (expected Nat 1)")

/-- `lookupClasses` and `lookupInstances` expose the class/instance registries. -/
def checkLookupClassesInstances : IO Unit := do
  let src := "import Elab\n" ++
    "class ProbeC (α : Type) where\n" ++
    "  val : α\n" ++
    "instance : ProbeC Nat where\n" ++
    "  val := 7\n" ++
    "def hasClass (name : String) : List Elab.ClassView → Bool\n" ++
    "  | .nil => .false\n" ++
    "  | .cons c rest => if Expr.nameEq c.name name then .true else hasClass name rest\n" ++
    "def hasInst (cls : String) : List Elab.InstanceView → Bool\n" ++
    "  | .nil => .false\n" ++
    "  | .cons i rest => if Expr.nameEq i.cls cls then .true else hasInst cls rest\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  cs ← Elab.lookupClassesOp;\n" ++
    "  is ← Elab.lookupInstancesOp;\n" ++
    "  if hasClass \"ProbeC\" cs\n" ++
    "  then if hasInst \"ProbeC\" is then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "  else Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"lookupClasses/Instances source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"lookupClasses/Instances reader returned {v.tag?} (expected Nat 1)")

/-- `tmWhnf` reduces an elaborated term to weak head normal form. -/
def checkTmWhnf : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (tyStx tmStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  ty ← Elab.checkTypeOp ctx tyStx;\n" ++
    "  t ← Elab.elabTmOp ctx tmStx ty;\n" ++
    "  w ← Elab.tmWhnfOp ctx ty t;\n" ++
    "  e ← Elab.tmExprOp ctx ty w;\n" ++
    "  match e with\n" ++
    "  | .lit n => Elab.HostM.pure n\n" ++
    "  | _ => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"tmWhnf source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let tyArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Nat"])
  let ident (n : String) : Syntax := .node info "term.ident" #[.ident info n]
  let num (n : String) : Syntax := .node info "term.num" #[.node info "num" #[.atom info n]]
  let tmStx : Syntax := .node info "term.app" #[
    .node info "term.app" #[ident "Nat.add", .node info "null" #[num "1"]],
    .node info "null" #[num "2"]]
  let tmArg := Wiz.HostMFfi.encodeStx tmStx
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f tyArg
  let f := Wiz.apply code f tmArg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 3 => pure ()
    | _ => throw (IO.userError s!"tmWhnf reader returned {v.tag?} (expected Nat 3)")

/-- `lookupSimpLemmas` exposes registered `[simp]` lemmas. -/
def checkLookupSimpLemmas : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.simpL : 1 + 0 = 1 := rfl\n" ++
    "attribute [simp] Probe.simpL\n" ++
    "def hasSimp (name : String) : List Elab.SimpLemmaView → Bool\n" ++
    "  | .nil => .false\n" ++
    "  | .cons l rest => if Expr.nameEq l.name name then .true else hasSimp name rest\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  ls ← Elab.lookupSimpLemmasOp;\n" ++
    "  if hasSimp \"Probe.simpL\" ls then Elab.HostM.pure 1 else Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"lookupSimpLemmas source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"lookupSimpLemmas reader returned {v.tag?} (expected Nat 1)")

/-- Typed holes: `freshHole` allocates an unsolved hole, `solveHole` assigns a term
(transactionally; solving twice returns `false`), and `instantiateHole` reads the solved
term back (in an open context, with the binder abstracted correctly). -/
def checkTypedHoles : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (numStx varStx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx0 ← Elab.emptyCtxOp;\n" ++
    "  p ← Elab.checkTmOp ctx0 numStx;\n" ++
    "  ctx1 ← Elab.bindCtxOp ctx0 \"n\" Elab.Qty.many p.1;\n" ++
    "  ty1 ← Elab.weakenTyOp ctx1 ctx0 p.1;\n" ++
    "  h ← Elab.freshHoleOp ctx1 ty1 \"probe\";\n" ++
    "  before ← Elab.instantiateHoleOp ctx1 ty1 h;\n" ++
    "  t ← Elab.elabTmOp ctx1 varStx ty1;\n" ++
    "  ok ← Elab.solveHoleOp ctx1 ty1 h t;\n" ++
    "  again ← Elab.solveHoleOp ctx1 ty1 h t;\n" ++
    "  after ← Elab.instantiateHoleOp ctx1 ty1 h;\n" ++
    "  match before with\n" ++
    "  | .some _ => Elab.HostM.pure 0\n" ++
    "  | .none => if ok then (if again then Elab.HostM.pure 0 else (match after with\n" ++
    "      | .none => Elab.HostM.pure 0\n" ++
    "      | .some t' => do\n" ++
    "        e ← Elab.tmExprOp ctx1 ty1 t';\n" ++
    "        match e with\n" ++
    "        | .var i => Elab.HostM.pure (Nat.succ i)\n" ++
    "        | _ => Elab.HostM.pure 0)) else Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"typed holes source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let numArg := Wiz.HostMFfi.encodeStx (.node info "term.num" #[.node info "num" #[.atom info "0"]])
  let varArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "n"])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f numArg
  let f := Wiz.apply code f varArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"typed holes reader returned {v.tag?} (expected Nat 1)")

/-- `prettyTy` and `prettyTm` render elaborated types/terms as surface syntax. -/
def checkPretty : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (stx : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  ctx ← Elab.emptyCtxOp;\n" ++
    "  o ← Elab.checkTmOptOp ctx stx;\n" ++
    "  match o with\n" ++
    "  | .none => Elab.HostM.pure 0\n" ++
    "  | .some p => do\n" ++
    "    s ← Elab.prettyTmOp ctx p.1 p.2;\n" ++
    "    t ← Elab.prettyTyOp ctx p.1;\n" ++
    "    if Text.String.eq s \"Bool.true\" then\n" ++
    "      if Text.String.eq t \"Bool\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "    else Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"pretty source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let info : SourceInfo := { start := 0, stop := 2 }
  let stxArg := Wiz.HostMFfi.encodeStx (.node info "term.ident" #[.ident info "Bool.true"])
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f stxArg
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"pretty reader returned {v.tag?} (expected Nat 1)")

/-- `tmNf` normalizes under binders, and Wiz elaborates `#reduce` using it without
host command fallback. -/
def checkTmNfAndReduce : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"reduce command source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "#reduce Nat.add 1 2"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", msg)] => checkEq "3" msg
      | _ => throw (IO.userError s!"unexpected #reduce messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"reduce reader returned {v.tag?} (expected Nat 1)")

/-- Wiz elaborates `#check` using inference, pretty printing (with declaration
`keepFrom` metadata), and info reporting, without host command callbacks. -/
def checkWizCheckCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.k (a : Nat) : (b : Nat) → Nat := Nat.add a\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz check command source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "#check Probe.k"
  let c2 ← parse "#check fun (x : Nat) => x"
  let c3 ← parse "#check Bool.true"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  let f := Wiz.apply code f c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", m1), ("info", m2), ("info", m3)] =>
        checkEq "Probe.k : Nat → (b : Nat) → Nat" m1
        checkEq "fun x => x : Nat → Nat" m2
        checkEq "Bool.true : Bool" m3
      | _ => throw (IO.userError s!"unexpected #check messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz check reader returned {v.tag?} (expected Nat 1)")

/-- Wiz elaborates `#print axioms` using the axiom-dependency query and reports the
same dependency/no-dependency messages. -/
def checkWizPrintAxiomsCommand : IO Unit := do
  let src := "import Elab\n" ++
    "axiom Probe.ax : Nat\n" ++
    "def Probe.useAx : Nat := Probe.ax\n" ++
    "def Probe.noAx : Nat := 0\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"print axioms source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "#print axioms Probe.useAx"
  let c2 ← parse "#print axioms Probe.noAx"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", m1), ("info", m2)] =>
        checkEq "'Probe.useAx' depends on axioms: [Probe.ax]" m1
        checkEq "'Probe.noAx' does not depend on any axioms" m2
      | _ => throw (IO.userError s!"unexpected #print axioms messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"print axioms reader returned {v.tag?} (expected Nat 1)")

/-- Declarations made through Wiz's `declareDef`/`declareAxiom` carry `typeWritten`, so a
later Wiz-side `#check` keeps the written Π binder names after the value's lambdas. -/
def checkWizDeclareDefMetadata : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (defCmd checkCmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand defCmd;\n" ++
    "  Elab.elabCommand checkCmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz declareDef metadata source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let defCmd ← parse "def Probe.p (a : Nat) : (b : Nat) → Nat := Nat.add a"
  let checkCmd ← parse "#check Probe.p"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f defCmd
  let f := Wiz.apply code f checkCmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", msg)] => checkEq "Probe.p : Nat → (b : Nat) → Nat" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz declareDef metadata reader returned {v.tag?} (expected Nat 1)")

/-- Wiz elaborates `register_attribute` and `register_option` (including string values and
`set_option` on the new registrations), and reports duplicate registrations. -/
def checkWizRegisterCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (r1 r2 r3 r4 r5 r6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand r1;\n" ++
    "  Elab.elabCommand r2;\n" ++
    "  Elab.elabCommand r3;\n" ++
    "  Elab.elabCommand r4;\n" ++
    "  Elab.elabCommand r5;\n" ++
    "  Elab.elabCommand r6;\n" ++
    "  a ← Elab.optionOp \"Probe.answer\";\n" ++
    "  b ← Elab.optionOp \"Probe.label\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 0\n" ++
    "  | .some av => match b with\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "    | .some bv => if Text.String.eq av \"7\" then\n" ++
    "        (if Text.String.eq bv \"done\" then Elab.HostM.pure 1 else Elab.HostM.pure 0)\n" ++
    "      else Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz register source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let r1 ← parse "register_attribute Probe.tag"
  let r2 ← parse "register_attribute Probe.tag"
  let r3 ← parse "register_option Probe.answer : Nat := 42"
  let r4 ← parse "register_option Probe.label : String := \"init\""
  let r5 ← parse "set_option Probe.answer 7"
  let r6 ← parse "set_option Probe.label \"done\""
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f r1
  let f := Wiz.apply code f r2
  let f := Wiz.apply code f r3
  let f := Wiz.apply code f r4
  let f := Wiz.apply code f r5
  let f := Wiz.apply code f r6
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", msg)] => checkEq "attribute 'Probe.tag' is already registered" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz register reader returned {v.tag?} (expected Nat 1)")

/-- Wiz elaborates simple definitions without a written type (inferring the type and
marking `typeWritten := false`), including parameter binders. -/
def checkWizInferredDefs : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (d1 d2 c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand d1;\n" ++
    "  Elab.elabCommand d2;\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inferred defs source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let d1 ← parse "def Probe.u (x : Nat) := x"
  let d2 ← parse "def Probe.c := 5"
  let c1 ← parse "#check Probe.u"
  let c2 ← parse "#check Probe.c"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f d1
  let f := Wiz.apply code f d2
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", m1), ("info", m2)] =>
        checkEq "Probe.u : Nat → Nat" m1
        checkEq "Probe.c : Nat" m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inferred defs reader returned {v.tag?} (expected Nat 1)")

/-- `lookupDeclTerms` exposes a declaration's type and optional value as opaque typed
references in a context carrying its level parameters. -/
def checkLookupDeclTerms : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.f : Nat := 5\n" ++
    "axiom Probe.ax : Nat\n" ++
    "def reader : Elab.HostM Nat := do\n" ++
    "  o ← Elab.lookupDeclTermsOp \"Probe.f\";\n" ++
    "  match o with\n" ++
    "  | .none => Elab.HostM.pure 0\n" ++
    "  | .some d => match d.value with\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "    | .some tm => do\n" ++
    "      s ← Elab.prettyTyOp d.ctx d.ty;\n" ++
    "      e ← Elab.tmExprOp d.ctx d.ty tm;\n" ++
    "      if Text.String.eq s \"Nat\" then\n" ++
    "        (match e with\n" ++
    "        | .lit n => if Nat.beq n 5 then do\n" ++
    "            a ← Elab.lookupDeclTermsOp \"Probe.ax\";\n" ++
    "            (match a with\n" ++
    "            | .none => Elab.HostM.pure 0\n" ++
    "            | .some ax => match ax.value with\n" ++
    "              | .none => Elab.HostM.pure 1\n" ++
    "              | .some _ => Elab.HostM.pure 0)\n" ++
    "          else Elab.HostM.pure 0\n" ++
    "        | _ => Elab.HostM.pure 0)\n" ++
    "      else Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"lookupDeclTerms source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let f := Wiz.run code [] (.global "reader")
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := st.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
      (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, _) => match v with
    | .nat 1 => pure ()
    | _ => throw (IO.userError s!"lookupDeclTerms reader returned {v.tag?} (expected Nat 1)")

/-- Wiz elaborates `builtin key := name`, resolves the name, reports duplicate errors,
and exposes the registered builtin through `lookupBuiltin`. -/
def checkWizBuiltinCommand : IO Unit := do
  let src := "import Elab\n" ++
    "inductive Probe.MyChar where\n" ++
    "  | mk\n" ++
    "def reader (b1 b2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand b1;\n" ++
    "  Elab.elabCommand b2;\n" ++
    "  v ← Elab.lookupBuiltinOp \"char\";\n" ++
    "  match v with\n" ++
    "  | .none => Elab.HostM.pure 0\n" ++
    "  | .some n => if Expr.nameEq n \"Probe.MyChar\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz builtin source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let b1 ← parse "builtin char := Probe.MyChar"
  let b2 ← parse "builtin char := Probe.MyChar"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f b1
  let f := Wiz.apply code f b2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", msg)] => checkEq "builtin char is already registered (as Probe.MyChar); a builtin can be registered only once" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz builtin reader returned {v.tag?} (expected Nat 1)")

/-- Wiz elaborates `#erase` via `eraseDeclText`, reporting the erased term text. -/
def checkWizEraseCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.e (n : Nat) : Nat := n\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz erase source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "#erase Probe.e"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", msg)] => checkEq "Probe.e := (λn. #0)" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz erase reader returned {v.tag?} (expected Nat 1)")

/-- Result-returning elaboration primitives let Wiz simple commands report errors
themselves and continue instead of aborting or falling back to the host. -/
def checkWizElabResult : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (d1 c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand d1;\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz elab result source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let d1 ← parse "def Probe.bad : Nat := Bool.true"
  let c1 ← parse "#check definitelyNoSuchName"
  let c2 ← parse "#check Bool.true"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f d1
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", e1), ("error", e2), ("info", info)] =>
        unless e1.contains "type mismatch" do
          throw (IO.userError s!"unexpected elab error: {e1}")
        unless e1.contains "expected: Nat" do
          throw (IO.userError s!"unexpected elab error: {e1}")
        unless e2.contains "unknown identifier" do
          throw (IO.userError s!"unexpected check error: {e2}")
        checkEq "Bool.true : Bool" info
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz elab result reader returned {v.tag?} (expected Nat 1)")

/-- Wiz `#print axioms`/`#erase` report resolution/unknown-declaration errors themselves
via `resolveNameResult` without host fallback. -/
def checkWizResolveResult : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz resolve result source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "#print axioms definitelyNoSuchName"
  let c2 ← parse "#erase definitelyNoSuchName"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "unknown declaration 'definitelyNoSuchName'" m1
        checkEq "unknown declaration 'definitelyNoSuchName'" m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz resolve result reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `local set_option`, `local register_attribute`, and
`local register_option` (including duplicate reporting and option updates). -/
def checkWizLocalCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  o ← Elab.optionOp \"Probe.localopt\";\n" ++
    "  match o with\n" ++
    "  | .some v => if Text.String.eq v \"9\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz local source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "local register_attribute Probe.localtag"
  let c2 ← parse "local register_attribute Probe.localtag"
  let c3 ← parse "local register_option Probe.localopt : Nat := 5"
  let c4 ← parse "local set_option Probe.localopt 9"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  let f := Wiz.apply code f c3
  let f := Wiz.apply code f c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", msg)] => checkEq "attribute 'Probe.localtag' is already registered" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz local reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `attribute [tag] target` for a no-op flag attribute via
`lookupAttribute` and `applyNoopAttribute`, including unknown-target and argument errors. -/
def checkWizAttributeCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.f : Nat := 5\n" ++
    "def reader (reg c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand reg;\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz attribute source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let reg ← parse "register_attribute Probe.tag"
  let c1 ← parse "attribute [Probe.tag] Probe.f"
  let c2 ← parse "attribute [Probe.tag] nope"
  let c3 ← parse "attribute [Probe.tag 1] Probe.f"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f reg
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  let f := Wiz.apply code f c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "unknown declaration 'nope'" m1
        checkEq "attribute '[Probe.tag]' takes no arguments" m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz attribute reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `#term` through inference plus the erased-interpreter readback primitive. -/
def checkWizTermCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz term source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "#term Nat.add 1 2"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", msg)] => checkEq "3" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz term reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `#eval` via `checkTmResult`, `Text.Repr.repr` elaboration, and
`runTermString` (with Bool readback through `runTermText`). -/
def checkWizEvalCommand : IO Unit := do
  let src := "import Elab\nimport Deriving\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz eval source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "#eval Nat.add 1 2"
  let c2 ← parse "#eval Bool.true"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", m1), ("info", m2)] =>
        checkEq "3" m1
        checkEq ".true" m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz eval reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `set_option` failures through `setOptionResult` with host-style
error messages while applying valid options. -/
def checkWizSetOptionErrors : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  o ← Elab.optionOp \"pp.notation\";\n" ++
    "  match o with\n" ++
    "  | .some v => if Text.String.eq v \"false\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz set_option errors source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "set_option pp.notation false"
  let c2 ← parse "set_option nope true"
  let c3 ← parse "set_option pp.notation 3"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  let f := Wiz.apply code f c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        unless m1.contains "unknown option 'nope'" do
          throw (IO.userError s!"unexpected unknown-option message: {m1}")
        checkEq "option 'pp.notation' expects `true` or `false`" m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz set_option errors reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `local register_attribute` followed by `local attribute [tag] f`
through local-aware no-op attribute application. -/
def checkWizLocalAttribute : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.f : Nat := 5\n" ++
    "def reader (r1 c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand r1;\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz local attr source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let r1 ← parse "local register_attribute Probe.tag"
  let c1 ← parse "local attribute [Probe.tag] Probe.f"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f r1
  let f := Wiz.apply code f c1
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz local attr reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `#run` through inference and the IR evaluator readback primitive. -/
def checkWizRunCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz run source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "#run Nat.add 1 2"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", msg)] => checkEq "3" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz run reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `#ir` via name resolution and the declaration IR text primitive. -/
def checkWizIrCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.id (n : Nat) : Nat := n\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz ir source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "#ir Probe.id"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", msg)] => checkEq "def Probe.id x0 :=\n  ret x0" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz ir reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `#plot` via `Plot.widget` lookup, application elaboration, and
`runTermString`, reporting the widget string. -/
def checkWizPlotCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def Plot.widget (x : Nat) : String := \"WIZ_WIDGET: ok\"\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz plot source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "#plot 1"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", msg)] => checkEq "WIZ_WIDGET: ok" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz plot reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `link_c`/`link_lib` via link path resolution and link-state primitives. -/
def checkWizLinkCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz link source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "link_c \"ok.c\""
  let c2 ← parse "link_c \"missing.c\""
  let c3 ← parse "link_lib \"m\""
  let c4 ← parse "link_lib \"bad lib\""
  let c5 ← parse "link_c \"ok.c\""
  let c6 ← parse "link_lib \"m\""
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  let base := { st.toCommandEnv with
    cSources := some (fun _ rel => if rel == "ok.c" then some "/tmp/ok.c" else none) }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "link_c: no file missing.c (paths are relative to the .wiz file)" m1
        checkEq "link_lib: give the library's name, as in link_lib \"m\" for -lm" m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      checkEq #["/tmp/ok.c"] hs.base.linkC
      checkEq #["m"] hs.base.linkLibs
    | _ => throw (IO.userError s!"wiz link reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `[macro]`, `[tactic]` and `[deriver]` handler registration via
`checkHasType` and `registerHandler`, including `local` macro/tactic wrappers. -/
def checkWizHandlerAttributes : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.mac : Macro := ListLit.expand\n" ++
    "def Probe.cmd : CommandMacro := fun _ => MacroM.throw \"cmd\"\n" ++
    "def Probe.tac : Tactic := Tactic.exact\n" ++
    "def Probe.der : Deriver := fun _ => MacroM.throw \"der\"\n" ++
    "def Probe.bad : Nat := 0\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz handler attr source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "attribute [macro term.p1] Probe.mac",
    "attribute [macro command.p2] Probe.cmd",
    "attribute [tactic tactic.p3] Probe.tac",
    "attribute [deriver Probe.D] Probe.der",
    "attribute [macro term.bad] Probe.bad",
    "attribute [tactic tactic.bad] Probe.bad",
    "attribute [deriver Probe.E] Probe.bad",
    "local attribute [macro term.lm] Probe.mac",
    "local attribute [tactic tactic.lt] Probe.tac"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        unless m1.startsWith "Probe.bad is not a macro:" do
          throw (IO.userError s!"unexpected macro error: {m1}")
        unless m2.startsWith "Probe.bad is not a tactic:" do
          throw (IO.userError s!"unexpected tactic error: {m2}")
        unless m3.startsWith "Probe.bad is not a deriver:" do
          throw (IO.userError s!"unexpected deriver error: {m3}")
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.procMacros.contains ("term.p1", "Probe.mac")) "missing proc macro"
      check (hs.base.procMacros.contains ("term.lm", "Probe.mac")) "missing local proc macro"
      check (hs.base.cmdMacros.contains ("command.p2", "Probe.cmd")) "missing command macro"
      check (hs.base.tactics.contains ("tactic.p3", "Probe.tac")) "missing tactic"
      check (hs.base.tactics.contains ("tactic.lt", "Probe.tac")) "missing local tactic"
      check (hs.base.derivers.contains ("Probe.D", "Probe.der")) "missing deriver"
      check (!hs.base.procMacros.any fun (k, _) => k == "term.bad") "bad macro registered"
      check (!hs.base.tactics.any fun (k, _) => k == "tactic.bad") "bad tactic registered"
      check (!hs.base.derivers.any fun (k, _) => k == "Probe.E") "bad deriver registered"
      checkEq (base.localProcs.length + 1) hs.base.localProcs.length
      checkEq (base.localTactics.length + 1) hs.base.localTactics.length
    | _ => throw (IO.userError s!"wiz handler attr reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles generic `[inline]` and `[term_elab k]` attributes via the attribute
action view, `builtinKeysOf`, `installInline`, `hasSyntaxKind`, and `registerHandler`. -/
def checkWizGenericAttributes : IO Unit := do
  let src := "import Elab\n" ++
    "syntax (name := probeTau) \"tau!\" : term\n" ++
    "def Probe.f (n : Nat) : Nat := n\n" ++
    "axiom Probe.ax : Nat\n" ++
    "def Probe.tau : TermElab := fun stx => do\n" ++
    "  g ← TacticM.mainGoal;\n" ++
    "  TacticM.assign g (Expr.const \"Nat.zero\")\n" ++
    "def Probe.bad : Nat := 0\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz generic attr source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "attribute [inline] Probe.f",
    "attribute [inline] Probe.f",
    "attribute [inline] nope",
    "attribute [inline] Probe.ax",
    "attribute [term_elab term.nope] Probe.bad",
    "attribute [term_elab term.probeTau] Probe.bad",
    "attribute [term_elab term.probeTau] Probe.tau",
    "local attribute [term_elab term.probeTau] Probe.tau",
    "local attribute [inline] Probe.f"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4),
         ("error", m5), ("error", m6)] =>
        checkEq "Probe.f is a builtin, foreign or inline function already" m1
        checkEq "unknown declaration 'nope'" m2
        checkEq "Probe.ax has no definition to inline" m3
        unless m4.contains "unknown syntax kind 'term.nope'" do
          throw (IO.userError s!"unexpected syntax-kind error: {m4}")
        unless m5.startsWith "Probe.bad is not a term elaborator:" do
          throw (IO.userError s!"unexpected term-elab error: {m5}")
        unless m6.startsWith "only a no-op attribute can be `local`; 'inline'" do
          throw (IO.userError s!"unexpected local error: {m6}")
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.builtins.contains ("inline", "Probe.f")) "inline not recorded"
      check (hs.base.termElabs.contains ("term.probeTau", "Probe.tau")) "term_elab not recorded"
      checkEq (base.localTermElabs.length + 1) hs.base.localTermElabs.length
    | _ => throw (IO.userError s!"wiz generic attr reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `match_pattern`, `default_instance`, and `binop` attributes using
the match-pattern, instance, and class registries. -/
def checkWizRegistryAttributes : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.pairPat (a b : Nat) : Nat := Nat.add a b\n" ++
    "def Probe.nonPat (n : Nat) : Nat → Nat := fun x => x\n" ++
    "instance Probe.instInh : Text.Inhabited Nat := Text.Inhabited.mk 7\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz registry attr source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "attribute [match_pattern] Probe.pairPat",
    "attribute [match_pattern] Probe.pairPat",
    "attribute [match_pattern] Probe.nonPat",
    "attribute [default_instance] Probe.instInh",
    "attribute [default_instance 500] Probe.instInh",
    "attribute [default_instance] Probe.missing",
    "attribute [binop] Text.Inhabited.default",
    "attribute [binop] Nat.add"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("warning", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "duplicate `[match_pattern]` registration for 'Probe.pairPat'" m1
        checkEq "'Probe.nonPat' cannot be used as a pattern: its body is not a constructor application" m2
        checkEq "Probe.missing is not an instance" m3
        checkEq "Nat.add is not a method of a class" m4
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.matchPats.any fun (n, _, _) => n == "Probe.pairPat") "match_pattern not installed"
      check (hs.base.instances.any fun j =>
        j.name == "Probe.instInh" && j.isDefault && j.priority == 500) "default instance missing"
      check (hs.base.classes.any fun c => c.name == "Text.Inhabited" && c.binop) "binop class not marked"
    | _ => throw (IO.userError s!"wiz registry attr reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `attribute [hint]` and `[hint kind]` via `isConstructor`,
`lookupSimpLemmas`, and `registerSimpLemma`, including local wrappers. -/
def checkWizHintAttributes : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.thm : Nat := 1\n" ++
    "def Probe.thm2 : Nat := 2\n" ++
    "def Probe.thm3 : Nat := 3\n" ++
    "axiom Probe.ax : Nat\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz hint attr source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "attribute [hint] Probe.thm",
    "attribute [hint 500] Probe.thm",
    "attribute [hint] Probe.ax",
    "attribute [hint intro] Nat.succ",
    "attribute [hint intro] Probe.thm2",
    "local attribute [hint elim] Probe.thm3"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("warning", m1), ("error", m2), ("error", m3)] =>
        checkEq "duplicate `[hint]` registration for 'Probe.thm': it is already in the hint set (kept once, at its first priority)" m1
        checkEq "'Probe.ax' has no definition: a hint must be a theorem, not an axiom" m2
        checkEq "'Nat.succ' is a constructor, not a theorem: a hint must have a proof" m3
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.simpLemmas.any fun e =>
        e.hint && e.name == "Probe.thm" && e.priority == 1000 && e.kind == "apply") "hint apply missing"
      check (hs.base.simpLemmas.any fun e =>
        e.hint && e.name == "Probe.thm2" && e.priority == 1000 && e.kind == "intro") "hint intro missing"
      check (hs.base.simpLemmas.any fun e =>
        e.hint && e.name == "Probe.thm3" && e.priority == 1000 && e.kind == "elim") "local hint missing"
      checkEq (base.localSimps.length + 1) hs.base.localSimps.length
    | _ => throw (IO.userError s!"wiz hint attr reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `export` via FFI signature, builtin-key, and builtin-entry primitives. -/
def checkWizExportCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.add (a b : Nat) : Nat := Nat.add a b\n" ++
    "def Probe.badFfi : Type := Nat\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz export source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "export \"wiz_probe_add\" Probe.add",
    "export \"wiz_probe_add\" Probe.add",
    "export \"bad-name\" Probe.add",
    "export \"wiz_probe_ty\" Probe.add : Nat",
    "export \"wiz_probe_badffi\" Probe.badFfi",
    "export \"wiz_probe_missing\" Probe.nope",
    "export \"wiz_probe_add2\" Probe.add : Nat → Nat → Nat"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4), ("error", m5)] =>
        checkEq "wiz_probe_add is exported already" m1
        checkEq "bad-name is not a C identifier" m2
        unless m3.startsWith "Probe.add has type " && m3.endsWith ", not Nat" do
          throw (IO.userError s!"unexpected type-mismatch message: {m3}")
        checkEq "an exported function's arguments must be Nat, UInt64, Float64, String, Bool, a foreign pointer or a Wiz data type, and its result one of those (not a foreign pointer) or Unit, maybe in IO" m4
        checkEq "unknown declaration 'Probe.nope'" m5
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.builtins.contains ("export:wiz_probe_add:nn:n:pure", "Probe.add")) "first export missing"
      check (hs.base.builtins.contains ("export:wiz_probe_add2:nn:n:pure", "Probe.add")) "typed export missing"
    | _ => throw (IO.userError s!"wiz export reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `app_unexpander` and `attribute [app_unexpander c] f` with syntax
normalization, rule validation, and PP registry installation. -/
def checkWizUnexpanders : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.f (n : Nat) : Nat := n\n" ++
    "def Probe.f2 (n : Nat) : Nat := n\n" ++
    "def Probe.mac : Macro := fun _ => MacroM.throw \"mac\"\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz unexpander source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "app_unexpander Probe.f\n  | `(term| $h $a) => `(term| Probe.f $a)",
    "attribute [app_unexpander Probe.f] Probe.mac",
    "attribute [app_unexpander Nat.add] Probe.f",
    "attribute [app_unexpander Probe.missing] Probe.mac",
    "app_unexpander Probe.f\n  | `(term| 5) => `(term| Probe.f 0)",
    "local app_unexpander Probe.f2\n  | `(term| $h $a) => `(term| Probe.f $a)"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        unless m1.startsWith "Probe.f is not an unexpander (a `Syntax → MacroM Syntax`):" do
          throw (IO.userError s!"unexpected unexpander type error: {m1}")
        checkEq "unknown constant Probe.missing" m2
        checkEq "an unexpander's pattern is an application `$_ $x …` (or `$_`)" m3
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.ppUser.any fun e => e.head == "Probe.f" && e.arity == 1) "rule unexpander missing"
      check (hs.base.ppUser.any fun e => e.head == "Probe.f" && e.arity == 0) "fn unexpander missing"
      check (hs.base.ppUser.any fun e => e.head == "Probe.f2" && e.arity == 1) "local unexpander missing"
      checkEq (base.localPP.length + 1) hs.base.localPP.length
    | _ => throw (IO.userError s!"wiz unexpander reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `foreign_type` declarations via concrete sorts, axiom insertion,
and foreign-type metadata registration. -/
def checkWizForeignType : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.f : Nat := 1\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz foreign_type source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "foreign_type Probe.F",
    "foreign_type Probe.F",
    "foreign_type Probe.Fin (finalizer := \"fclose\")",
    "foreign_type Probe.Cty (finalizer := \"f\") (c := \"T\")",
    "foreign_type Probe.Cty2 (c := \"S\")"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1)] =>
        unless m1.contains "already been declared" do
          throw (IO.userError s!"unexpected duplicate error: {m1}")
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.globals.contains "Probe.F") "foreign_type declaration missing"
      check (hs.base.foreignTypes.contains ("Probe.Fin", "fclose")) "finalizer missing"
      check (hs.base.foreignTypes.contains ("Probe.Cty2", "")) "empty finalizer missing"
      check (hs.base.builtins.contains ("ctype:T", "Probe.Cty")) "ctype builtin missing"
      check (hs.base.builtins.contains ("ctype:S", "Probe.Cty2")) "ctype2 builtin missing"
      check (hs.base.globals.builtinOf? "ctype:T" == some "Probe.Cty") "globals ctype missing"
    | _ => throw (IO.userError s!"wiz foreign_type reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `attribute [simp]` via equation shape classification, simp
registry checks, warnings, and registration. -/
def checkWizSimpAttributes : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.f (n : Nat) : Nat := n\n" ++
    "def Probe.good (n : Nat) : Probe.f n = n := rfl\n" ++
    "def Probe.same (n : Nat) : n = n := rfl\n" ++
    "def Probe.loop (n : Nat) : Probe.f n = Probe.f (Probe.f n) := rfl\n" ++
    "def Probe.cond (n : Nat) : n = 0 → Probe.f n = Probe.f n := fun _ => rfl\n" ++
    "def Probe.good2 (n : Nat) : Probe.f n = n := rfl\n" ++
    "axiom Probe.ax : Nat\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz simp attr source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "attribute [simp] Probe.good",
    "attribute [simp] Probe.good",
    "attribute [simp] Probe.same",
    "attribute [simp] Probe.loop",
    "attribute [simp] Probe.cond",
    "attribute [simp] Probe.ax",
    "attribute [simp] Nat.succ",
    "attribute [simp] nope",
    "local attribute [simp 500] Probe.good2"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("warning", m1), ("warning", m2), ("warning", m3),
         ("error", m4), ("error", m5), ("error", m6), ("error", m7)] =>
        checkEq "duplicate `[simp]` registration for 'Probe.good': it is already in the simp set (kept once, at its first priority)" m1
        checkEq "`[simp]` lemma 'Probe.same' does not simplify: its two sides are the same" m2
        checkEq "possibly looping simp theorem 'Probe.loop': its right side contains its left side as a proper subterm" m3
        checkEq "'Probe.cond' is a conditional simp lemma (it has a premise before the equation); dischargers are S3, so it cannot be registered yet" m4
        checkEq "'Probe.ax' has no definition: a simp lemma must be a theorem, not an axiom" m5
        checkEq "'Nat.succ' is a constructor, not an equation: a simp lemma must be an equation after its binders" m6
        checkEq "unknown declaration 'nope'" m7
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.simpLemmas.any fun e =>
        !e.hint && e.name == "Probe.good" && e.priority == 1000) "simp good missing"
      check (hs.base.simpLemmas.any fun e => !e.hint && e.name == "Probe.same") "simp same missing"
      check (hs.base.simpLemmas.any fun e => !e.hint && e.name == "Probe.loop") "simp loop missing"
      check (hs.base.simpLemmas.any fun e =>
        !e.hint && e.name == "Probe.good2" && e.priority == 500) "local simp missing"
      checkEq (base.localSimps.length + 1) hs.base.localSimps.length
    | _ => throw (IO.userError s!"wiz simp attr reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `lint-set` and `lint` commands via lint key validation and
lint-set header/rule registry primitives. -/
def checkWizLintCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.runner (s : String) : String := s\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz lint source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "lint-set \"probe\" \"wiz-lint/1\" [decl, spans]",
    "lint-set \"bad\" \"wiz-lint/1\" [decl, nope]",
    "lint W501 \"no-raw\" api warning declaration [decl, spans] Probe.runner",
    "lint W502 \"bad\" fuzz warning declaration [decl] Probe.runner",
    "lint W503 \"bad\" api bogus declaration [decl, nope] Probe.runner",
    "lint W504 \"bad\" api warning declaration [decl] Probe.missing"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4), ("error", m5)] =>
        checkEq "unknown lint capability 'nope'" m1
        checkEq "unknown lint category 'fuzz'" m2
        checkEq "unknown lint severity 'bogus'" m3
        checkEq "unknown lint capability 'nope'" m4
        checkEq "the lint rule W504 names 'Probe.missing', which is not declared above it" m5
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      checkEq "bad" hs.base.lintSetDecl.name
      checkEq "wiz-lint/1" hs.base.lintSetDecl.abi
      check (hs.base.lintSetDecl.capabilities == [Wiz.Lint.Capability.decl]) "lint capabilities wrong"
      checkEq 4 hs.base.lintSetDecl.rules.size
      check (hs.base.lintSetDecl.rules.any fun r =>
        r.code == "W501" && r.category == .api && r.defaultSeverity == .warning &&
        r.requires == [.decl, .spans] && r.runner == "Probe.runner") "W501 wrong"
      check (hs.base.lintSetDecl.rules.any fun r =>
        r.code == "W502" && r.category == .api && r.defaultSeverity == .warning) "W502 wrong"
      check (hs.base.lintSetDecl.rules.any fun r =>
        r.code == "W503" && r.defaultSeverity == .warning && r.requires == [.decl]) "W503 wrong"
      check (hs.base.lintSetDecl.rules.any fun r =>
        r.code == "W504" && r.runner == "Probe.missing") "W504 wrong"
    | _ => throw (IO.userError s!"wiz lint reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `attribute [implemented_by g] f` via declaration type queries,
runtime shape checks, and the kernel implementation installation primitive. -/
def checkWizImplementedBy : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.model (n : Nat) : Nat := n\n" ++
    "def Probe.impl (n : Nat) : Nat := n\n" ++
    "def Probe.wrong (b : Bool) : Nat := 0\n" ++
    "def Probe.u (n : Nat) : Unit := ()\n" ++
    "def Probe.uImpl (n : Nat) : Unit := ()\n" ++
    "def Probe.id1.{u} {A : Type u} (x : A) : A := x\n" ++
    "def Probe.id2 {A : Type} (x : A) : A := x\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz implemented_by source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "attribute [implemented_by Probe.impl] Probe.model",
    "attribute [implemented_by Probe.missing] Probe.model",
    "attribute [implemented_by Probe.impl] Probe.missingf",
    "attribute [implemented_by Probe.model] Probe.model",
    "attribute [implemented_by Probe.impl] Nat.add",
    "attribute [implemented_by Probe.uImpl] Probe.u",
    "attribute [implemented_by Probe.id2] Probe.id1",
    "attribute [implemented_by Probe.wrong] Probe.model"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4),
         ("error", m5), ("error", m6), ("error", m7)] =>
        checkEq "unknown declaration 'Probe.missing'" m1
        checkEq "unknown declaration 'Probe.missingf'" m2
        checkEq "Probe.model can't be implemented by itself" m3
        checkEq "Nat.add is a builtin or foreign function: it already has an implementation" m4
        checkEq "Probe.u's result has no runtime content (Unit, a type, …): its implementation could only matter through an effect, which compiled code may drop; return IO or data instead" m5
        checkEq "Probe.id2 has 0 universe parameters, Probe.id1 has 1" m6
        checkEq "Probe.wrong can't implement Probe.model: its type Bool → Nat is not Probe.model's type Nat → Nat" m7
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      match hs.base.globals.find? "Probe.model" with
      | some d =>
        check (match d.impl with
          | some (.const n []) => n == "Probe.impl"
          | _ => false) "Probe.model implementation missing or wrong"
      | none => throw (IO.userError "Probe.model is not declared")
    | _ => throw (IO.userError s!"wiz implemented_by reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private` wrappers around simple def/axiom commands by marking and
renaming the declarations in the current module. -/
def checkWizPrivateCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "private def Secret.value (n : Nat) : Nat := Nat.succ n",
    "private axiom Secret.ax : Nat"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let e := st.toCommandEnv
  let base := { e with module := "PrivTest", globals := { e.globals with module := "PrivTest" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      let hidden := "_private.PrivTest._0.Secret.value"
      let hiddenAx := "_private.PrivTest._0.Secret.ax"
      check (hs.base.globals.contains hidden) "private def not renamed"
      check (hs.base.globals.contains hiddenAx) "private axiom not renamed"
      check (!hs.base.globals.contains "Secret.value") "public private def name leaked"
      check (!hs.base.globals.contains "Secret.ax") "public private axiom name leaked"
      checkEq (some "PrivTest") hs.base.globals.privates[hidden]?
      checkEq (some "PrivTest") hs.base.globals.privates[hiddenAx]?
    | _ => throw (IO.userError s!"wiz private reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `extern` commands via type-shape queries: Pi peeling, FFI kind
classification, foreign finalizer lookup, callbacks, and builtin-key registration. -/
def checkWizExternCommand : IO Unit := do
  let src := "import Elab\nimport IO\n" ++
    "axiom Probe.Handle : Type\n" ++
    "def Probe.Thing (n : Nat) : Nat := n\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz extern source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "extern \"c_add\" Probe.c_add : Nat → Nat → Nat",
    "extern \"c_log\" (header := \"log.h\") Probe.c_log : String → IO Unit",
    "extern \"h_open\" Probe.h_open : Nat → Probe.Handle",
    "extern \"c_cb\" Probe.c_cb : (Nat → Nat) → Nat",
    "extern \"c_cb2\" Probe.c_cb2 : (Nat → IO Nat) → Nat",
    "extern \"c_id\" Probe.c_id : {A : Type} → A → A",
    "extern \"c_unit\" Probe.c_unit : Nat → Unit"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let e := st.toCommandEnv
  let base := { e with foreignTypes := ("Probe.Handle", "close_handle") :: e.foreignTypes }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "a foreign function that takes a callback in IO must be in IO itself" m1
        checkEq "a foreign function's result must carry something at run time: this one returns Unit, a proposition, a type or another value with no runtime content (outside IO), so compiled code may drop the call. A pure extern returns data; an effect belongs in IO (`… → IO Unit`)" m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      let keys : List (String × String) := [
        ("extern:c_add:nn:n:pure::", "Probe.c_add"),
        ("extern:c_log:s:v:io:log.h:", "Probe.c_log"),
        ("extern:h_open:n:p:pure::close_handle", "Probe.h_open"),
        ("extern:c_cb:k[n/n]:n:pure::", "Probe.c_cb"),
        ("extern:c_id:ew:w:pure::", "Probe.c_id")]
      for (key, name) in keys do
        check (hs.base.builtins.contains (key, name)) s!"extern key missing: {key} -> {name}"
        check (hs.base.globals.builtinOf? key == some name) s!"globals extern key missing: {key}"
        check (hs.base.globals.contains name) s!"extern declaration missing: {name}"
      check (!hs.base.globals.contains "Probe.c_unit") "failed extern declared Probe.c_unit"
      check (!hs.base.globals.contains "Probe.c_cb2") "failed extern declared Probe.c_cb2"
    | _ => throw (IO.userError s!"wiz extern reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `macro_rules` commands via the installMacroRule primitive,
validating quote patterns/templates and reporting malformed rules. -/
def checkWizMacroRules : IO Unit := do
  let src := "import Elab\n" ++
    "syntax (name := probe) \"probeMacro!\" : term\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz macro_rules source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "macro_rules\n  | `(term| probeMacro!) => `(term| 42)",
    "macro_rules\n  | 5 => 6"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1)] =>
        checkEq "a macro rule is `| `(cat| pattern) => `(cat| template)`" m1
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      checkEq (base.macros.length + 1) hs.base.macros.length
      match hs.base.macros with
      | r :: _ =>
        check (r.kind == "term.probe") s!"macro rule kind wrong: {r.kind}"
        check (r.pattern.kind == "term.probe") "macro rule pattern wrong"
      | [] => throw (IO.userError "macro rule not installed")
    | _ => throw (IO.userError s!"wiz macro_rules reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `declare_syntax_cat` and `syntax` commands through parser-table
category/rule primitives, including scope conflicts, protected checks, generated kinds,
raw atoms, and PP refresh. -/
def checkWizSyntaxCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz syntax source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "declare_syntax_cat ProbeCat",
    "syntax (name := probeKw) \"probeKw\" term : ProbeCat",
    "declare_syntax_cat ProbeCat (keywords := probe)",
    "syntax (name := bad) \"bad\" : UnknownCat",
    "declare_syntax_cat ScopedCat (keywords := probe)"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "syntax category ProbeCat is already declared, without a keyword scope" m1
        checkEq "unknown syntax category UnknownCat" m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.tables.cats.contains "ProbeCat") "ProbeCat category missing"
      check (hs.base.tables.cats.contains "ScopedCat") "ScopedCat category missing"
      check (hs.base.tables.kinds.contains "ProbeCat.probeKw") "probeKw kind missing"
      match hs.base.tables.cats["ScopedCat"]? with
      | some cat => check (cat.scope == some "probe") "scope missing"
      | none => throw (IO.userError "ScopedCat category missing")
      check (hs.base.globals.pp.formats.contains "ProbeCat.probeKw") "probeKw format missing"
      match Wiz.parseCategory hs.base.tables "ProbeCat" "probeKw 41" with
      | .ok syn =>
        match syn with
        | .node _ k _ => check (k == "ProbeCat.probeKw") "probeKw did not parse to its kind"
        | _ => throw (IO.userError s!"probeKw parsed to unexpected syntax: {repr syn}")
      | .error e => throw (IO.userError s!"probeKw parse failed: {e}")
    | _ => throw (IO.userError s!"wiz syntax reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `notation` and `infix*` commands through parser-table rule and
macro-rule installation with pattern variables, precedence, and PP refresh. -/
def checkWizNotationCommands : IO Unit := do
  let src := "import Elab\n" ++
    "axiom Probe.add : Nat → Nat → Nat\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz notation source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "notation \"probeNot\" x:0 => Probe.add x 1",
    "infixl:65 \" <+> \" => Probe.add"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.tables.kinds.contains "term.probeNot") "notation kind missing"
      check (hs.base.tables.kinds.contains "term.<+>") "infix kind missing"
      check (hs.base.globals.pp.formats.contains "term.probeNot") "notation format missing"
      check (hs.base.globals.pp.formats.contains "term.<+>") "infix format missing"
      checkEq (base.macros.length + 2) hs.base.macros.length
      check (hs.base.macros.any fun r =>
        r.kind == "term.probeNot" && r.vars == ["x"]) "notation macro rule wrong"
      check (hs.base.macros.any fun r =>
        r.kind == "term.<+>" && r.vars == ["a", "b"]) "infix macro rule wrong"
      match Wiz.parseCategory hs.base.tables "term" "probeNot 41",
            Wiz.parseCategory hs.base.tables "term" "1 <+> 2" with
      | .ok syn1, .ok syn2 =>
        match syn1, syn2 with
        | .node _ k1 _, .node _ k2 _ =>
          check (k1 == "term.probeNot") s!"notation parsed to {k1}"
          check (k2 == "term.<+>") s!"infix parsed to {k2}"
        | _, _ => throw (IO.userError "notation/infix parsed to non-node syntax")
      | .error e, _ => throw (IO.userError s!"probeNot parse failed: {e}")
      | _, .error e => throw (IO.userError s!"infix parse failed: {e}")
    | _ => throw (IO.userError s!"wiz notation reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `local` wrappers around declare_syntax_cat, syntax, macro_rules,
notation and infix by installing the entries with local metadata. -/
def checkWizLocalSyntaxCommands : IO Unit := do
  let src := "import Elab\n" ++
    "axiom Probe.id : Nat → Nat\n" ++
    "axiom Probe.add : Nat → Nat → Nat\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz local syntax source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "local declare_syntax_cat LocalCat",
    "local syntax (name := localKw) \"localKw\" term : LocalCat",
    "local macro_rules\n  | `(term| 1) => `(term| 2)",
    "local notation \"localNot\" x:0 => Probe.id x",
    "local infixl:65 \" <=> \" => Probe.add"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.tables.cats.contains "LocalCat") "local category missing"
      check (hs.base.tables.kinds.contains "LocalCat.localKw") "local syntax kind missing"
      check (hs.base.tables.kinds.contains "term.localNot") "local notation kind missing"
      check (hs.base.tables.kinds.contains "term.<=>") "local infix kind missing"
      checkEq (base.macros.length + 3) hs.base.macros.length
      check (hs.base.localCats.contains "LocalCat") "localCats not recorded"
      check (hs.base.localKinds.contains "LocalCat.localKw") "local syntax kind not local"
      check (hs.base.localKinds.contains "term.localNot") "local notation kind not local"
      check (hs.base.localKinds.contains "term.<=>") "local infix kind not local"
      checkEq (base.localRules.length + 3) hs.base.localRules.length
    | _ => throw (IO.userError s!"wiz local syntax reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `sealed inductive` by declaring and registering the private seal axiom
via seal-name/key queries and `markPrivateOnly`, then elaborating the inner inductive. -/
def checkWizSealedCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz sealed source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "sealed inductive Probe.Sealed where\n  | mk : Probe.Sealed"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  let e := st.toCommandEnv
  let base := { e with module := "SealMod", globals := { e.globals with module := "SealMod" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      let sealDecl := "Probe.Sealed.seal✝"
      check (hs.base.globals.contains "Probe.Sealed") "sealed type missing"
      check (hs.base.globals.contains "Probe.Sealed.mk") "sealed constructor missing"
      check (hs.base.globals.contains sealDecl) "seal declaration missing"
      check (hs.base.builtins.contains ("seal:Probe.Sealed", sealDecl)) "seal builtin missing"
      check (hs.base.globals.builtinOf? "seal:Probe.Sealed" == some sealDecl) "globals seal builtin missing"
      checkEq (some "SealMod") hs.base.globals.privates[sealDecl]?
    | _ => throw (IO.userError s!"wiz sealed reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private foreign_type` by marking the unrenamed foreign type private,
and qualifies foreign_type names with the current namespace. -/
def checkWizPrivateForeignType : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private foreign_type source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let cs ← ["private foreign_type Font (finalizer := \"close_font\")",
            "foreign_type LocalPtr"].mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let e := st.toCommandEnv
  let base := { e with module := "PrivFT", globals := { e.globals with module := "PrivFT", namespacePrefix := "NS" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.globals.contains "NS.Font") "private foreign type missing"
      check (hs.base.globals.contains "NS.LocalPtr") "qualified foreign type missing"
      check (hs.base.foreignTypes.contains ("NS.Font", "close_font")) "private finalizer missing"
      check (hs.base.foreignTypes.contains ("NS.LocalPtr", "")) "qualified foreign type finalizer missing"
      checkEq (some "PrivFT") hs.base.globals.privates["NS.Font"]?
      check (hs.base.globals.privates["NS.LocalPtr"]? == none) "public foreign type marked private"
    | _ => throw (IO.userError s!"wiz private foreign_type reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private` wrappers around non-declaration side commands (attributes,
syntax, notation, macro_rules, local) by running the corresponding simple handlers. -/
def checkWizPrivateSideCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.id (n : Nat) : Nat := n\n" ++
    "def Probe.thm (n : Nat) : Probe.id n = n := rfl\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private side source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "private attribute [simp] Probe.thm",
    "private declare_syntax_cat PrivCat",
    "private syntax (name := privKw) \"privKw\" term : term",
    "private notation \"privNot\" x:0 => Probe.id x",
    "private macro_rules\n  | `(term| 1) => `(term| 2)",
    "private local macro_rules\n  | `(term| 3) => `(term| 4)"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.simpLemmas.any fun e => e.name == "Probe.thm") "private simp attr missing"
      check (hs.base.tables.cats.contains "PrivCat") "private syntax category missing"
      check (hs.base.tables.kinds.contains "term.privKw") "private syntax kind missing"
      check (hs.base.tables.kinds.contains "term.privNot") "private notation kind missing"
      checkEq (base.macros.length + 3) hs.base.macros.length
      checkEq (base.localRules.length + 1) hs.base.localRules.length
    | _ => throw (IO.userError s!"wiz private side reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles the native-representation form of `implemented_by`, including
constructor-shape/target queries, validation, and builtin registration. -/
def checkWizNativeImplementedBy : IO Unit := do
  let src := "import Elab\n" ++
    "sealed inductive Probe.Sealed where\n  | private mk (toNat : Nat)\n" ++
    "extern \"wiz_probe_impl\" Probe.impl : Nat → Probe.Sealed\n" ++
    "extern \"wiz_probe_get\" Probe.get : Probe.Sealed → Nat\n" ++
    "extern \"wiz_probe_bad_impl\" Probe.badImpl : Bool → Probe.Sealed\n" ++
    "extern \"wiz_probe_bad_get\" Probe.badGet : Nat → Nat\n" ++
    "inductive Probe.Plain where\n  | private mk (n : Nat)\n" ++
    "extern \"wiz_probe_plain_impl\" Probe.plainImpl : Nat → Probe.Plain\n" ++
    "extern \"wiz_probe_plain_get\" Probe.plainGet : Probe.Plain → Nat\n" ++
    "sealed inductive Probe.Open where\n  | mk (n : Nat)\n" ++
    "extern \"wiz_probe_open_impl\" Probe.openImpl : Nat → Probe.Open\n" ++
    "extern \"wiz_probe_open_get\" Probe.openGet : Probe.Open → Nat\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz native implemented_by source errors:\n{"\n".intercalate errs.toList}")
  let refSrc := src ++ "attribute [implemented_by Probe.impl Probe.get] Probe.Sealed.mk\n"
  let refSt := runFrontend (R := ZeroOneMany) refSrc
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let refErrs := (refSt.messages.filter (·.severity == .error)).map (·.render refSrc)
  unless refErrs.isEmpty do
    throw (IO.userError s!"host native implemented_by reference errors:\n{"\n".intercalate refErrs.toList}")
  let refKeys := refSt.globals.builtins.filter fun (k, _) => k.startsWith "repr:Probe.Sealed:"
  let expectedKey ← match refKeys with
    | [(k, _)] => pure k
    | _ => throw (IO.userError s!"expected one native representation key, got {repr refKeys}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "attribute [implemented_by Probe.impl Probe.get] Probe.missingF",
    "attribute [implemented_by Probe.impl Probe.missingGet] Probe.Sealed.mk",
    "attribute [implemented_by Probe.impl Probe.get] Probe.get",
    "attribute [implemented_by Probe.badImpl Probe.get] Probe.Sealed.mk",
    "attribute [implemented_by Probe.impl Probe.badGet] Probe.Sealed.mk",
    "attribute [implemented_by Probe.plainImpl Probe.plainGet] Probe.Plain.mk",
    "attribute [implemented_by Probe.openImpl Probe.openGet] Probe.Open.mk",
    "attribute [implemented_by Probe.impl Probe.get] Probe.Sealed.mk",
    "attribute [implemented_by Probe.impl Probe.get] Probe.Sealed.mk"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4),
         ("error", m5), ("error", m6), ("error", m7), ("error", m8)] =>
        checkEq "unknown declaration 'Probe.missingF'" m1
        checkEq "unknown declaration 'Probe.missingGet'" m2
        checkEq "Probe.get is not a constructor with exactly one runtime field" m3
        check ((m4.splitOn "can't implement Probe.Sealed.mk: its type").length > 1) m4
        check ((m4.splitOn "is not Probe.Sealed.mk's type").length > 1) m4
        checkEq "Probe.badGet must take a value of Probe.Sealed as its last argument" m5
        checkEq "a native representation needs `sealed inductive Probe.Plain`: a look-alike of an unsealed type is the same type" m6
        checkEq "a native representation needs a private constructor (`| private mk …`): Probe.Open's module keeps the invariant its natives rely on" m7
        checkEq "Probe.Sealed.mk is not a constructor with exactly one runtime field" m8
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.builtins.contains (expectedKey, "Probe.Sealed.mk")) s!"native repr key missing: {expectedKey}"
      check (hs.base.globals.builtinOf? expectedKey == some "Probe.Sealed.mk") "globals native repr key missing"
    | _ => throw (IO.userError s!"wiz native implemented_by reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `instance` commands: named and anonymous instances, priorities,
binders, universe-parameter inference, and `where` field construction/order. -/
def checkWizInstanceCommands : IO Unit := do
  let src := "import Elab\n" ++
    "class Probe.C (A : Type) where\n  val : Nat\n" ++
    "class Probe.Pair (A B : Type) where\n  fst : A\n  snd : B\n" ++
    "class Probe.Box.{u} (A : Type u) where\n  val : Nat\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz instance source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "instance Probe.natC : Probe.C Nat where\n  val := 7",
    "instance (priority := 500) Probe.boolC : Probe.C Bool := Probe.C.mk 3",
    "instance Probe.pairRev : Probe.Pair Nat Bool where\n  snd := Bool.true\n  fst := 1",
    "instance Probe.listC {A : Type} : Probe.C (List A) where\n  val := 0",
    "instance : Probe.C Unit := Probe.C.mk 4",
    "instance Probe.boxPoly {A : Type u} : Probe.Box A where\n  val := 5",
    "instance Probe.byC : Probe.C Nat := by exact Probe.C.mk 8"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      for n in ["Probe.natC", "Probe.boolC", "Probe.pairRev", "Probe.listC",
          "instProbeCUnit", "Probe.boxPoly", "Probe.byC"] do
        unless hs.base.globals.contains n do
          throw (IO.userError s!"missing instance declaration {n}")
      let inst (n : String) : Option InstanceInfo :=
        hs.base.instances.find? (·.name == n)
      checkEq (some ("Probe.C", 1000)) ((inst "Probe.natC").map fun i => (i.cls, i.priority))
      checkEq (some ("Probe.C", 500)) ((inst "Probe.boolC").map fun i => (i.cls, i.priority))
      checkEq (some ("Probe.Pair", 1000)) ((inst "Probe.pairRev").map fun i => (i.cls, i.priority))
      checkEq (some ("Probe.C", 1000)) ((inst "Probe.listC").map fun i => (i.cls, i.priority))
      checkEq (some ("Probe.C", 1000)) ((inst "instProbeCUnit").map fun i => (i.cls, i.priority))
      checkEq (some ("Probe.Box", 1000)) ((inst "Probe.boxPoly").map fun i => (i.cls, i.priority))
      checkEq (some 1) ((hs.base.globals.find? "Probe.boxPoly").map (·.levelParams.length))
      checkEq (some ("Probe.C", 1000)) ((inst "Probe.byC").map fun i => (i.cls, i.priority))
    | _ => throw (IO.userError s!"wiz instance reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private instance` (marking the declaration private without renaming)
and `local instance` (recording the new instance index in `localInsts`). -/
def checkWizInstanceWrappers : IO Unit := do
  let src := "import Elab\n" ++
    "class Probe.C (A : Type) where\n  val : Nat\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz instance wrapper source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "private instance Probe.privC : Probe.C Nat where\n  val := 2",
    "local instance Probe.locC : Probe.C Bool := Probe.C.mk 3"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let e := st.toCommandEnv
  let base := { e with module := "InstWrap", globals := { e.globals with module := "InstWrap" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.globals.contains "Probe.privC") "private instance not declared"
      check (hs.base.globals.contains "Probe.locC") "local instance not declared"
      check (hs.base.globals.privates.get? "Probe.privC" == some "InstWrap")
        "private instance not marked private"
      match hs.base.globals.privates.get? "Probe.locC" with
      | none => pure ()
      | some _ => throw (IO.userError "local instance unexpectedly marked private")
      check (hs.base.instances.any fun i =>
        i.name == "Probe.privC" && i.cls == "Probe.C" && i.priority == 1000)
        "private instance not registered"
      check (hs.base.instances.any fun i =>
        i.name == "Probe.locC" && i.cls == "Probe.C" && i.priority == 1000)
        "local instance not registered"
      match hs.base.localInsts with
      | idx :: _ => checkEq (base.instances.size + 1) idx
      | [] => throw (IO.userError "local instance index not recorded")
    | _ => throw (IO.userError s!"wiz instance wrapper reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private extern` by renaming the declared extern private in a module. -/
def checkWizPrivateExtern : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private extern source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "private extern \"c_add\" Probe.ext : Nat → Nat"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  let e := st.toCommandEnv
  let base := { e with module := "PrivExt", globals := { e.globals with module := "PrivExt" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      let hidden := "_private.PrivExt._0.Probe.ext"
      check (hs.base.globals.contains hidden) "private extern not renamed"
      check (!hs.base.globals.contains "Probe.ext") "public private extern name leaked"
      checkEq (some "PrivExt") hs.base.globals.privates[hidden]?
      check (hs.base.globals.builtins.any fun (_, x) => x == hidden)
        "extern builtin not re-pointed to private name"
    | _ => throw (IO.userError s!"wiz private extern reader returned {v.tag?} (expected Nat 1)")

/-- Wiz rejects stray `import` commands and non-inductive `sealed` commands with the
host's messages. -/
def checkWizImportAndSealedErrors : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand (Elab.Stx.mkNode \"command.import\" [.atom 0 0 \"import\", .ident 0 0 \"Prelude\"]);\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz import/sealed source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "sealed structure Probe.Bad where\n  x : Nat"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "`import` is only allowed at the top level of a file, before every other command (a command macro cannot produce one)" m1
        checkEq "`sealed` applies to an `inductive` declaration" m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz import/sealed reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private sealed inductive` by marking every declaration produced by the
sealed command (seal axiom, type, constructors, recursors) private in the module. -/
def checkWizPrivateSealed : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private sealed source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "private sealed inductive Probe.Sealed where\n  | mk : Probe.Sealed"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  let e := st.toCommandEnv
  let base := { e with module := "PrivSeal", globals := { e.globals with module := "PrivSeal" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.globals.contains "Probe.Sealed") "sealed type missing"
      check (hs.base.globals.contains "Probe.Sealed.mk") "sealed constructor missing"
      let sealDecl := "Probe.Sealed.seal✝"
      check (hs.base.builtins.contains ("seal:Probe.Sealed", sealDecl)) "seal builtin missing"
      checkEq (some "PrivSeal") hs.base.globals.privates["Probe.Sealed"]?
      checkEq (some "PrivSeal") hs.base.globals.privates["Probe.Sealed.mk"]?
      checkEq (some "PrivSeal") hs.base.globals.privates[sealDecl]?
    | _ => throw (IO.userError s!"wiz private sealed reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private inductive`/`private structure` in a module by rewriting the
type names to their private kernel names before the legacy elaborator runs. -/
def checkWizPrivateTypeCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private type source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "private inductive Probe.Color where\n  | red\n  | blue",
    "private structure Probe.Pt where\n  x : Nat"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let e := st.toCommandEnv
  let base := { e with module := "PrivType", globals := { e.globals with module := "PrivType" } }
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      let color := "_private.PrivType._0.Probe.Color"
      let pt := "_private.PrivType._0.Probe.Pt"
      check (hs.base.globals.contains color) "private inductive type missing"
      check (hs.base.globals.contains pt) "private structure type missing"
      check (!hs.base.globals.contains "Probe.Color") "public private inductive name leaked"
      check (!hs.base.globals.contains "Probe.Pt") "public private structure name leaked"
      checkEq (some "PrivType") hs.base.globals.privates[color]?
      checkEq (some "PrivType") hs.base.globals.privates[pt]?
    | _ => throw (IO.userError s!"wiz private type reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private` wrappers around pattern definitions and partial definitions
by elaborating the legacy command and renaming the added declarations private. -/
def checkWizPrivateLegacyCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private legacy source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "private def Probe.id (n : Nat) : Nat\n  | n => n",
    "private partial def Probe.loop (n : Nat) : Nat := Probe.loop n",
    "private partial (default := fun (n : Nat) => 0) def Probe.pw (n : Nat) : Nat := n",
    "private def Probe.recNat (n : Nat) : Nat :=\n  match n with\n  | .zero => 0\n  | .succ k => Probe.recNat k"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let e := st.toCommandEnv
  let base := { e with module := "PrivLegacy", globals := { e.globals with module := "PrivLegacy" } }
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      let idName := "_private.PrivLegacy._0.Probe.id"
      let loopName := "_private.PrivLegacy._0.Probe.loop"
      let pwName := "_private.PrivLegacy._0.Probe.pw"
      let recName := "_private.PrivLegacy._0.Probe.recNat"
      check (hs.base.globals.contains idName) "private defEqns not renamed"
      check (hs.base.globals.contains loopName) "private partial def not renamed"
      check (hs.base.globals.contains pwName) "private explicit-witness partial not renamed"
      check (hs.base.globals.contains recName) "private recursive def not renamed"
      check (!hs.base.globals.contains "Probe.id") "public defEqns name leaked"
      check (!hs.base.globals.contains "Probe.loop") "public partial name leaked"
      check (!hs.base.globals.contains "Probe.pw") "public explicit-witness partial leaked"
      check (!hs.base.globals.contains "Probe.recNat") "public recursive def leaked"
      checkEq (some "PrivLegacy") hs.base.globals.privates[idName]?
      checkEq (some "PrivLegacy") hs.base.globals.privates[loopName]?
      checkEq (some "PrivLegacy") hs.base.globals.privates[pwName]?
      checkEq (some "PrivLegacy") hs.base.globals.privates[recName]?
      match hs.base.globals.find? pwName with
      | some d =>
        check d.witness.isSome "private partial declaration lost its witness"
        check d.impl.isSome "private partial declaration lost its implementation"
      | none => throw (IO.userError "private partial declaration missing")
    | _ => throw (IO.userError s!"wiz private legacy reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private inductive` inside a namespace by qualifying the type name and
rewriting recursive references to the private kernel name. -/
def checkWizNamespacedPrivateType : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz namespaced private type source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "private inductive Probe.Color where\n  | red\n  | blue\n  | wrap (c : Probe.Color)"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  let e := st.toCommandEnv
  let base := { e with module := "PrivNS", globals := { e.globals with module := "PrivNS", namespacePrefix := "NS" } }
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      let kernel := "_private.PrivNS._0.NS.Probe.Color"
      check (hs.base.globals.contains kernel) "namespaced private inductive missing"
      check (!hs.base.globals.contains "NS.Probe.Color") "public namespaced private name leaked"
      check (!hs.base.globals.contains "Probe.Color") "public short private name leaked"
      checkEq (some "PrivNS") hs.base.globals.privates[kernel]?
    | _ => throw (IO.userError s!"wiz namespaced private type reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private class`, `private coinductive`, and `private local instance`
(simultaneously marking the instance declaration private and recording its local slot). -/
def checkWizPrivateClassCoinductiveAndLocalInstance : IO Unit := do
  let src := "import Elab\n" ++
    "class Probe.C (A : Type) where\n  val : Nat\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private mix source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "private class Probe.D (A : Type) where\n  val : Nat",
    "private coinductive Probe.Sig where\n  head : Nat",
    "private local instance Probe.mixC : Probe.C Nat where\n  val := 1"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let e := st.toCommandEnv
  let base := { e with module := "PrivMix", globals := { e.globals with module := "PrivMix" } }
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      let clsName := "_private.PrivMix._0.Probe.D"
      let coindName := "_private.PrivMix._0.Probe.Sig"
      check (hs.base.globals.contains clsName) "private class missing"
      check (hs.base.globals.contains coindName) "private coinductive missing"
      check (!hs.base.globals.contains "Probe.D") "public private class name leaked"
      check (!hs.base.globals.contains "Probe.Sig") "public private coinductive name leaked"
      checkEq (some "PrivMix") hs.base.globals.privates[clsName]?
      checkEq (some "PrivMix") hs.base.globals.privates[coindName]?
      check (hs.base.globals.contains "Probe.mixC") "private local instance missing"
      checkEq (some "PrivMix") hs.base.globals.privates["Probe.mixC"]?
      check (hs.base.instances.any fun i =>
        i.name == "Probe.mixC" && i.cls == "Probe.C" && i.priority == 1000)
        "private local instance not registered"
      match hs.base.localInsts with
      | idx :: _ => checkEq base.instances.size idx
      | [] => throw (IO.userError "private local instance index not recorded")
    | _ => throw (IO.userError s!"wiz private mix reader returned {v.tag?} (expected Nat 1)")

/-- Wiz rejects imports nested inside `private`, `local`, and `sealed` wrappers with
the host's messages. -/
def checkWizWrapperImportRejection : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz wrapper import source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := ["private import Prelude", "local import Prelude", "sealed import Prelude"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "`import` is not allowed inside `private`: imports go to the top level of a file, before every other command" m1
        checkEq "`import` is not allowed inside `local`: imports go to the top level of a file, before every other command" m2
        checkEq "`import` is not allowed inside `sealed`: imports go to the top level of a file, before every other command" m3
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz wrapper import reader returned {v.tag?} (expected Nat 1)")

/-- Wiz rejects unsupported commands inside `local` with the host's message. -/
def checkWizLocalInvalidCommands : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz local invalid source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "local inductive Probe.X where\n  | x",
    "local def Probe.f : Nat := 1"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        let expected := "only `syntax`, `declare_syntax_cat`, `notation`, `infixl`/`infixr`/`infix`, `macro_rules`, `attribute [macro …]`/`[simp]`/`[hint]`/a no-op attribute, `register_attribute`/`register_option`, `set_option`, `instance` and unexpanders can be `local`"
        checkEq expected m1
        checkEq expected m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz local invalid reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private mutual` inductive blocks and namespaced `private sealed`
inductive declarations. -/
def checkWizPrivateMutualAndNamespacedSealed : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private advanced source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "private mutual\n  inductive Probe.A where\n    | a\n  inductive Probe.B where\n    | b\nend",
    "private sealed inductive Probe.W where\n  | mk : Probe.W"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let e := st.toCommandEnv
  let base := { e with module := "PrivAdv", globals := { e.globals with module := "PrivAdv", namespacePrefix := "NS" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      let aName := "_private.PrivAdv._0.NS.Probe.A"
      let bName := "_private.PrivAdv._0.NS.Probe.B"
      check (hs.base.globals.contains aName) "private mutual inductive A missing"
      check (hs.base.globals.contains bName) "private mutual inductive B missing"
      checkEq (some "PrivAdv") hs.base.globals.privates[aName]?
      checkEq (some "PrivAdv") hs.base.globals.privates[bName]?
      let wName := "NS.Probe.W"
      check (hs.base.globals.contains wName) "namespaced private sealed type missing"
      checkEq (some "PrivAdv") hs.base.globals.privates[wName]?
      checkEq (some "PrivAdv") hs.base.globals.privates["NS.Probe.W.seal✝"]?
    | _ => throw (IO.userError s!"wiz private advanced reader returned {v.tag?} (expected Nat 1)")

/-- Wiz reports `instance` elaboration errors (unknown/non-class types and malformed
`where` field lists) itself instead of falling back to the host. -/
def checkWizInstanceErrors : IO Unit := do
  let src := "import Elab\n" ++
    "class Probe.C (A : Type) where\n  val : Nat\n" ++
    "class Probe.Pair (A B : Type) where\n  first : A\n  second : B\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz instance error source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "instance : Probe.C Nat where\n  bogus := 1",
    "instance : Probe.C Nat where\n  val := 1\n  val := 2",
    "instance : Probe.Pair Nat Nat where\n  first := 1",
    "instance : Probe.Missing Nat where\n  val := 1",
    "instance : Nat := 0"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4), ("error", m5)] =>
        checkEq "Probe.C has no field bogus" m1
        checkEq "field 'val' was already given" m2
        checkEq "missing field second" m3
        checkEq "unknown class 'Probe.Missing'" m4
        checkEq "Nat is not a class" m5
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz instance error reader returned {v.tag?} (expected Nat 1)")

/-- Wiz reports duplicate-declaration errors for `extern`, `sealed inductive`, and
`instance` commands itself. -/
def checkWizDuplicateDeclarationErrors : IO Unit := do
  let src := "import Elab\n" ++
    "class Probe.C (A : Type) where\n  val : Nat\n" ++
    "def Probe.dup : Nat := 1\n" ++
    "inductive Probe.S where\n  | mk : Probe.S\n" ++
    "instance Probe.inst : Probe.C Nat := Probe.C.mk 1\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz duplicate source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := [
    "extern \"c_dup\" Probe.dup : Nat → Nat",
    "sealed inductive Probe.S where\n  | mk : Probe.S",
    "instance Probe.inst : Probe.C Nat := Probe.C.mk 2"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "'Probe.dup' has already been declared" m1
        checkEq "'Probe.S' has already been declared" m2
        checkEq "'Probe.inst' has already been declared" m3
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz duplicate reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `private attribute [implemented_by ...]` through the same handler as a
plain implemented_by attribute. -/
def checkWizPrivateImplementedBy : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.model (n : Nat) : Nat := n\n" ++
    "def Probe.impl (n : Nat) : Nat := n\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private implemented_by source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "private attribute [implemented_by Probe.impl] Probe.model"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f arg
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      match hs.base.globals.find? "Probe.model" with
      | some d =>
        check (match d.impl with
          | some (.const n []) => n == "Probe.impl"
          | _ => false) "private implemented_by missing or wrong"
      | none => throw (IO.userError "Probe.model missing")
    | _ => throw (IO.userError s!"wiz private implemented_by reader returned {v.tag?} (expected Nat 1)")

/-- Wiz simple definitions record `[match_pattern]` candidates, report invalid
`native_refl` commands, and fall back to the host for recursive pattern-match definitions
and accepted `native_refl` equations. -/
def checkWizSimpleDefCandidatesAndFallbacks : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n" ++
    "def readerNR (c : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz simple def fallback source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader", "readerNR"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  -- match_pattern candidate registration through the Wiz simple-def path
  let c1 ← parse "def Probe.some (n : Nat) : Option Nat := Option.some n"
  let c2 ← parse "attribute [match_pattern] Probe.some"
  let f1 := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f1 with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.matchPatDefs.any fun (n, ps, _) => n == "Probe.some" && ps == ["n"])
        "match_pattern candidate not recorded"
      check (hs.base.matchPats.any fun (n, _, _) => n == "Probe.some")
        "match_pattern not installed"
    | _ => throw (IO.userError s!"wiz match_pattern reader returned {v.tag?} (expected Nat 1)")
  -- recursive match definitions still fall back to the host elaborator
  let d1 ← parse "def Probe.fact (n : Nat) : Nat := match n with\n  | .zero => 1\n  | .succ k => Nat.mul (Nat.succ k) (Probe.fact k)"
  let d2 ← parse "attribute [match_pattern] Probe.some"
  let f2 := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) d1) d2
  match Wiz.HostM.runHostMIn (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f2 with
  | .error e => throw (IO.userError s!"runHostMIn: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      check (hs.base.globals.contains "Probe.fact") "recursive match definition fallback failed"
    | _ => throw (IO.userError s!"wiz recursive fallback reader returned {v.tag?} (expected Nat 1)")
  -- `native_refl` diagnostics are reported in Wiz without host command callbacks
  let nrUntrusted ← parse "def Probe.ref : 1 + 1 = 2 := native_refl"
  let nrShape ← parse "def Probe.nrBad (n : Nat) : n = n := native_refl"
  let nrNotEq ← parse "def Probe.nrNotEq : Nat := native_refl"
  let fNR := Wiz.run code [] (.global "readerNR")
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") (Wiz.apply code fNR nrUntrusted) with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq "native evaluation is not enabled: `native_refl` decides an equation by running compiled code, which the kernel does not check; run with --trust-native to allow it" m
      | _ => throw (IO.userError s!"unexpected native_refl messages: {repr hs.messages}")
      check (!hs.base.globals.contains "Probe.ref") "untrusted native_refl declared Probe.ref"
    | _ => throw (IO.userError s!"wiz native_refl reader returned {v.tag?} (expected Nat 1)")
  let trustedBase := { base with trustNative := true }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := trustedBase } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") (Wiz.apply code fNR nrShape) with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq "native_refl proves a closed equation: `def X : a = b := native_refl`, with a type and without parameters or universe parameters" m
      | _ => throw (IO.userError s!"unexpected native_refl shape messages: {repr hs.messages}")
      check (!hs.base.globals.contains "Probe.nrBad") "invalid native_refl declared Probe.nrBad"
    | _ => throw (IO.userError s!"wiz native_refl shape reader returned {v.tag?} (expected Nat 1)")
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := trustedBase } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") (Wiz.apply code fNR nrNotEq) with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq "native_refl proves an equation `a = b`; this type is not one" m
      | _ => throw (IO.userError s!"unexpected native_refl non-equation messages: {repr hs.messages}")
      check (!hs.base.globals.contains "Probe.nrNotEq") "non-equation native_refl declared Probe.nrNotEq"
    | _ => throw (IO.userError s!"wiz native_refl non-equation reader returned {v.tag?} (expected Nat 1)")

/-- Wiz simple `def`/`axiom` commands report duplicate declarations themselves. -/
def checkWizSimpleDuplicateErrors : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.existing : Nat := 1\n" ++
    "axiom Probe.ax : Nat\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz simple duplicate source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let texts := ["def Probe.existing : Nat := 2", "axiom Probe.ax : Nat"]
  let cs ← texts.mapM parse
  let mut f := Wiz.run code [] (.global "reader")
  for c in cs do
    f := Wiz.apply code f c
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "'Probe.existing' has already been declared" m1
        checkEq "'Probe.ax' has already been declared" m2
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz simple duplicate reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles simple defs with `by` tactic bodies that produce no side declarations,
including inferred types. -/
def checkWizSimpleDefBy : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz simple by source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.thm (n : Nat) : n = n := by rfl"
  let c2 ← parse "def Probe.thmInferred := by exact (1 + 1)"
  let c3 ← parse "def Probe.thmBound (n : Nat) := by exact n"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  let f := Wiz.apply code f c3
  let base := st.toCommandEnv
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) =>
    match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.globals.contains "Probe.thm") "by-tactic definition did not declare Probe.thm"
      check (hs.base.globals.contains "Probe.thmInferred") "inferred by-tactic definition did not declare Probe.thmInferred"
      check (hs.base.globals.contains "Probe.thmBound") "inferred bound by-tactic definition did not declare Probe.thmBound"
    | _ => throw (IO.userError s!"wiz simple by reader returned {v.tag?} (expected Nat 1)")

/-- Wiz expands syntax-rule command macros itself: with host command/expansion
callbacks unavailable, a custom command expands to a simple Wiz `def`. -/
def checkWizCommandMacroExpansion : IO Unit := do
  let src := "import Elab\n" ++
    "syntax (name := wizDefCmd) \"wizdef\" ident : command\n" ++
    "macro_rules\n" ++
    "  | `(command| wizdef $n) => `(command| def $n : Nat := 1)\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  v ← Elab.lookupOp \"Probe.macroDef\";\n" ++
    "  match v with\n" ++
    "  | .some _ => Elab.HostM.pure 1\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz command macro source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "wizdef Probe.macroDef : Nat := 1"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz command macro reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `c_struct`: it checks fields and FFI kinds, elaborates the underlying
structure, registers the cstruct builtin key and emits its C definition. -/
def checkWizCStructCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (ok bad extra use useH : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand ok;\n" ++
    "  Elab.elabCommand bad;\n" ++
    "  Elab.elabCommand extra;\n" ++
    "  Elab.elabCommand use;\n" ++
    "  Elab.elabCommand useH;\n" ++
    "  v ← Elab.lookupOp \"Probe.CS\";\n" ++
    "  p ← Elab.lookupOp \"Probe.CS.x\";\n" ++
    "  k ← Elab.lookupBuiltinOp \"cstruct:<wiz_s_Probe_2e_CS||x=n,y=b>\";\n" ++
    "  q ← Elab.lookupOp \"Probe.P\";\n" ++
    "  qp ← Elab.lookupOp \"Probe.P.x\";\n" ++
    "  g ← Elab.lookupOp \"Probe.getP\";\n" ++
    "  gh ← Elab.lookupOp \"Probe.getH\";\n" ++
    "  ph ← Elab.lookupOp \"Probe.P.h\";\n" ++
    "  match v with\n" ++
    "  | .some _ => match p with\n" ++
    "    | .some _ => match k with\n" ++
    "      | .some n => match q with\n" ++
    "        | .some _ => match qp with\n" ++
    "          | .some _ => match g with\n" ++
    "            | .some _ => match gh with\n" ++
    "              | .some _ => match ph with\n" ++
    "                | .some _ => if Text.String.eq n \"Probe.CS\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "                | .none => Elab.HostM.pure 0\n" ++
    "              | .none => Elab.HostM.pure 0\n" ++
    "            | .none => Elab.HostM.pure 0\n" ++
    "          | .none => Elab.HostM.pure 0\n" ++
    "        | .none => Elab.HostM.pure 0\n" ++
    "      | .none => Elab.HostM.pure 0\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz c_struct source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let ok ← parse "c_struct Probe.CS where\n  x : Nat\n  y : Bool"
  let bad ← parse "c_struct Probe.Bad where\n  x : List Nat"
  let extra ← parse "structure Probe.P (A : Type) where\n  x : A\n  h : x = x"
  let use ← parse "def Probe.getP (A : Type) (p : Probe.P A) : A := p.x"
  let useH ← parse "def Probe.getH (A : Type) (p : Probe.P A) : p.x = p.x := p.h"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code
    (Wiz.run code [] (.global "reader")) ok) bad) extra) use) useH
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.base.cCode.any fun s =>
          s == "typedef struct {\n  uint64_t x;\n  int y;\n} wiz_s_Probe_2e_CS;\n")
        s!"c_struct code missing: {repr hs.base.cCode}"
      match hs.messages with
      | [("error", msg)] =>
        checkEq "c_struct field x: a field must be Nat, UInt64, Float64, String, Bool, a foreign type, another c_struct or (with a header) Bytes" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz c_struct reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles the test DSL commands with `test.runner` off (`test … end` expands
to `_test_begin` and elaborates its body through the Wiz command loop; `#expect`
elaborates its inner command) and invalid test options with the runner on. -/
def checkWizTestCommands : IO Unit := do
  let src := "import Elab\n" ++
    "import Test\n" ++
    "set_option test.runner false\n" ++
    "def reader (t1 t2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand t1;\n" ++
    "  Elab.elabCommand t2;\n" ++
    "  a ← Elab.lookupOp \"Probe.testDef\";\n" ++
    "  b ← Elab.lookupOp \"Probe.expectDef\";\n" ++
    "  match a with\n" ++
    "  | .some _ => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 1\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n" ++
    "def one (c : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz test command source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader", "one"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let t1 ← parse "test \"desc\" expect (Test.expectSuccess)\n  def Probe.testDef : Nat := 1\nend"
  let t2 ← parse "#expect (Test.expectSuccess) def Probe.expectDef : Nat := 2"
  let base := st.toCommandEnv
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) t1) t2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz test command reader returned {v.tag?} (expected Nat 1)")
  let bad ← parse "test \"desc\" impl nope expect (Test.expectSuccess)\n  def Probe.badTestDef : Nat := 1\nend"
  let runnerBase := { base with optValues := base.optValues.insert "test.runner" (.bool true) }
  let fBad := Wiz.apply code (Wiz.run code [] (.global "one")) bad
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := runnerBase } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") fBad with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq "test: unknown implementation \"nope\" (use lean, wiz or both)" m
      | _ => throw (IO.userError s!"unexpected test-runner messages: {repr hs.messages}")
      check (!hs.base.globals.contains "Probe.badTestDef") "invalid test command elaborated its body"
    | _ => throw (IO.userError s!"wiz test command runner reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `glue`: it checks the C body, declares the axiom, registers the extern
key, records the C function signature and emits the wrapper. -/
def checkWizGlueCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (ok bad : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand ok;\n" ++
    "  Elab.elabCommand bad;\n" ++
    "  d ← Elab.lookupOp \"Probe.g\";\n" ++
    "  k ← Elab.lookupBuiltinOp \"extern:wiz_glue_Probe_2e_g:n:n:pure::\";\n" ++
    "  match d with\n" ++
    "  | .some _ => match k with\n" ++
    "    | .some n => if Text.String.eq n \"Probe.g\" then Elab.HostM.pure 1 else Elab.HostM.pure 0\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz glue source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let ok ← parse "glue Probe.g (x : Nat) : Nat := \"return x;\""
  let bad ← parse "glue Probe.bad (f : Nat → Nat) : Nat := \"return 0;\""
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) ok) bad
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.base.cCode.any fun s =>
          s == "static uint64_t wiz_glue_Probe_2e_g(uint64_t x) {\nreturn x;\n}")
        s!"glue code missing: {repr hs.base.cCode}"
      check (hs.base.cFuncs.any fun (n, _, _) => n == "wiz_glue_Probe_2e_g")
        s!"glue cFuncs missing: {repr hs.base.cFuncs}"
      match hs.messages with
      | [("error", msg)] =>
        checkEq "a glue function's arguments and result must be Nat, UInt64, Float64, String, Bool, Unit, a foreign type or a c_struct (the result may be in IO)" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz glue reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles `import_c`: parses a preprocessed header, auto-declares a C struct,
declares a supported C function, and records header FFI metadata. -/
def checkWizImportCCommand : IO Unit := do
  let src := "import Elab\n" ++
    "import IO\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  a ← Elab.lookupOp \"C.add\";\n" ++
    "  s ← Elab.lookupOp \"C.struct_pair\";\n" ++
    "  kf ← Elab.lookupBuiltinOp \"extern:add:nn:n:io:probe.h:\";\n" ++
    "  ks ← Elab.lookupBuiltinOp \"cstruct:<struct pair|probe.h|a=n,b=f>\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match s with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match kf with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some n => if Text.String.eq n \"C.add\" then\n" ++
    "          match ks with\n" ++
    "          | .none => Elab.HostM.pure 13\n" ++
    "          | .some m => if Text.String.eq m \"C.struct_pair\" then Elab.HostM.pure 1 else Elab.HostM.pure 14\n" ++
    "        else Elab.HostM.pure 15\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz import_c source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let header := "struct pair { int a; double b; };\nint add(int a, int b);\nint pair_sum(struct pair p);\n"
  let text := "import_c \"probe.h\""
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  let base := { st.toCommandEnv with
    cHeaders := fun h => if h == "probe.h" then some header else none }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.cCode.any fun s => s == "#include <probe.h>")
        s!"import_c code missing: {repr hs.base.cCode}"
      check (hs.base.cFuncs.any fun (n, _, _) => n == "add")
        s!"import_c cFuncs missing: {repr hs.base.cFuncs}"
      check (hs.base.cStructs.any fun (n, _) => n == "struct pair")
        s!"import_c cStructs missing: {repr hs.base.cStructs}"
    | _ => throw (IO.userError s!"wiz import_c reader returned {v.tag?} (expected Nat 1); messages={repr hs.messages}; globals={repr hs.base.globals.order}; cFuncs={repr hs.base.cFuncs}; cStructs={repr hs.base.cStructs}; cCode={repr hs.base.cCode}")

/-- Wiz handles `deriving instance`: resolves class/type names, runs the registered
Wiz deriver through the meta-function primitive, reports its traces and elaborates its
generated commands. -/
def checkWizDerivingCommand : IO Unit := do
  let src := "import Elab\n" ++
    "structure Probe.T where\n  x : Nat\n" ++
    "def Probe.d : Deriver := fun n => TacticM.bind (TacticM.trace \"derived\") (fun _ => MacroM.pure .nil)\n" ++
    "attribute [deriver Probe.My] Probe.d\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz deriving source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "deriving instance Probe.My for Probe.T"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", msg)] => checkEq "derived" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz deriving reader returned {v.tag?} (expected Nat 1)")

/-- Wiz expands a procedural command macro through `runMetaStx`, reporting its traces
and feeding its output command back through the Wiz command loop. -/
def checkWizProcMacroCommand : IO Unit := do
  let src := "import Elab\n" ++
    "syntax (name := pcmd) \"pcmd\" : command\n" ++
    "def pM : Macro := fun _ => MacroM.pure `(command| def Probe.p : Nat := 1)\n" ++
    "attribute [macro command.pcmd] pM\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  v ← Elab.lookupOp \"Probe.p\";\n" ++
    "  match v with\n" ++
    "  | .some _ => Elab.HostM.pure 1\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz proc macro source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "pcmd"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz proc macro reader returned {v.tag?} (expected Nat 1)")

/-- Wiz expands a `CommandMacro` through `runMetaStx`, reports traces, sets the next
scope, and elaborates its output commands without host command callbacks. -/
def checkWizCommandMacroHandler : IO Unit := do
  let src := "import Elab\n" ++
    "syntax (name := paircmd) \"paircmd\" : command\n" ++
    "def pairM : CommandMacro := fun _ =>\n" ++
    "  MacroM.pure (.cons (Syntax.sourceAt .nil \"def Probe.a : Nat := 1\\n#check Probe.a\\ndef Probe.b : Nat := 2\")\n" ++
    "    (.cons (Syntax.infoAt .nil \"macroInfo\") .nil))\n" ++
    "attribute [macro command.paircmd] pairM\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  a ← Elab.lookupOp \"Probe.a\";\n" ++
    "  b ← Elab.lookupOp \"Probe.b\";\n" ++
    "  match a with\n" ++
    "  | .some _ => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 1\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz command macro source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "paircmd"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", checkMsg), ("info", macroMsg)] =>
        checkEq "Probe.a : Nat" checkMsg
        checkEq "macroInfo" macroMsg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz command macro reader returned {v.tag?} (expected Nat 1)")

/-- A `private deriving instance` wrapper elaborates its inner deriving command
through the Wiz command loop. -/
def checkWizPrivateDerivingCommand : IO Unit := do
  let src := "import Elab\n" ++
    "structure Probe.T where\n  x : Nat\n" ++
    "def Probe.d : Deriver := fun n => TacticM.bind (TacticM.trace \"privateDerived\") (fun _ => MacroM.pure .nil)\n" ++
    "attribute [deriver Probe.My] Probe.d\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private deriving source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "private deriving instance Probe.My for Probe.T"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", msg)] => checkEq "privateDerived" msg
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz private deriving reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles a non-recursive `partial (default := w) def` with an explicit witness
through the `declarePartialDef` core primitive. -/
def checkWizPartialDefCommand : IO Unit := do
  let src := "import Elab\n" ++
    "structure Probe.S where\n  x : Nat\n" ++
    "structure Probe.B (A : Type) where\n  a : A\n" ++
    "inductive Probe.I where\n  | mk (x : Nat)\n" ++
    "def Probe.MyS : Type := Probe.I\n" ++
    "def Probe.MyStruct : Type := Probe.S\n" ++
    "def Probe.MyFn : Type := Nat -> Nat\n" ++
    "def Probe.MyB (A : Type) : Type := Probe.B A\n" ++
    "structure Probe.Dep where\n  n : Nat\n  h : n = n\n" ++
    "def Probe.MyNat : Type := Nat\n" ++
    "def Probe.idNat (n : Nat) : Nat := n\n" ++
    "axiom Probe.Opaque : Type\n" ++
    "axiom Probe.sample : Probe.Opaque\n" ++
    "axiom Probe.Plain : Type\n" ++
    "axiom Probe.plainVal : Probe.Plain\n" ++
    "instance : Text.Inhabited Probe.Opaque := Text.Inhabited.mk Probe.sample\n" ++
    "def reader (cmd cmd2 cmd3 cmd4 cmd5 cmd6 cmd7 cmd8 cmd9 cmd10 cmd11 cmd12 cmd13 cmd14 cmd15 cmd16 cmd17 cmd18 cmd19 cmd20 cmd21 cmd22 cmd23 cmd24 cmd25 cmd26 cmd27 cmd28 cmd29 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.elabCommand cmd2;\n" ++
    "  Elab.elabCommand cmd3;\n" ++
    "  Elab.elabCommand cmd4;\n" ++
    "  Elab.elabCommand cmd5;\n" ++
    "  Elab.elabCommand cmd6;\n" ++
    "  Elab.elabCommand cmd7;\n" ++
    "  Elab.elabCommand cmd8;\n" ++
    "  Elab.elabCommand cmd9;\n" ++
    "  Elab.elabCommand cmd10;\n" ++
    "  Elab.elabCommand cmd11;\n" ++
    "  Elab.elabCommand cmd12;\n" ++
    "  Elab.elabCommand cmd13;\n" ++
    "  Elab.elabCommand cmd14;\n" ++
    "  Elab.elabCommand cmd15;\n" ++
    "  Elab.elabCommand cmd16;\n" ++
    "  Elab.elabCommand cmd17;\n" ++
    "  Elab.elabCommand cmd18;\n" ++
    "  Elab.elabCommand cmd19;\n" ++
    "  Elab.elabCommand cmd20;\n" ++
    "  Elab.elabCommand cmd21;\n" ++
    "  Elab.elabCommand cmd22;\n" ++
    "  Elab.elabCommand cmd23;\n" ++
    "  Elab.elabCommand cmd24;\n" ++
    "  Elab.elabCommand cmd25;\n" ++
    "  Elab.elabCommand cmd26;\n" ++
    "  Elab.elabCommand cmd27;\n" ++
    "  Elab.elabCommand cmd28;\n" ++
    "  Elab.elabCommand cmd29;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial (default := fun (n : Nat) => 0) def Probe.part (n : Nat) : Nat := by exact n"
  let c2 ← parse "partial def Probe.auto (n : Nat) : Nat := n"
  let c3 ← parse "partial def Probe.autoFn (n : Nat) : Nat -> Nat := fun m => n"
  let c4 ← parse "partial def Probe.autoForall : (n : Nat) -> Nat := fun n => n"
  let c5 ← parse "partial def Probe.autoForallKw : forall (n : Nat), Nat := fun n => n"
  let c6 ← parse "partial def Probe.autoEq : 0 = 0 := rfl"
  let c7 ← parse "partial def Probe.autoPair : Nat × Bool := (0, Bool.false)"
  let c8 ← parse "partial def Probe.autoSigma : (x : Nat) × Bool := (0, Bool.false)"
  let c9 ← parse "partial def Probe.autoStruct : Probe.S := Probe.S.mk 0"
  let c10 ← parse "partial def Probe.autoHyp (A : Type) (x : A) : A := x"
  let c11 ← parse "partial def Probe.autoParam (X : Type) (x : X) : Probe.B X := Probe.B.mk x"
  let c12 ← parse "partial def Probe.autoDep : Probe.Dep := Probe.Dep.mk 0 rfl"
  let c13 ← parse "partial def Probe.autoDepSigma : (n : Nat) × (n = n) := (0, rfl)"
  let c14 ← parse "partial def Probe.autoAlias : Probe.MyNat := 0"
  let c15 ← parse "partial def Probe.autoAliasFun (n : Nat) : Probe.MyNat := n"
  let c16 ← parse "partial def Probe.autoUnit : Unit := ()"
  let c17 ← parse "partial def Probe.autoAliasStruct : Probe.MyS := Probe.I.mk 0"
  let c18 ← parse "partial def Probe.autoAliasFn : Probe.MyFn := fun n => n"
  let c19 ← parse "partial def Probe.autoAliasParam (X : Type) (x : X) : Probe.MyB X := Probe.B.mk x"
  let c20 ← parse "partial def Probe.autoAliasStructure : Probe.MyStruct := Probe.S.mk 0"
  let c21 ← parse "partial def Probe.autoType : Type := Unit"
  let c22 ← parse "partial def Probe.autoProp : Prop := True"
  let c23 ← parse "partial def Probe.autoInhabited : Probe.Opaque := Probe.sample"
  let c24 ← parse "partial def Probe.autoEqDef : Probe.idNat 0 = 0 := rfl"
  let c25 ← parse "partial def Probe.autoAxiom : Probe.Plain := Probe.plainVal"
  let c26 ← parse "partial def Probe.autoSigmaBeta : (fun (X : Type) => (x : Nat) × X) Bool := (0, Bool.false)"
  let c27 ← parse "partial def Probe.autoAxiomArrow : Nat -> Probe.Plain := fun n => Probe.plainVal"
  let c28 ← parse "partial def Probe.autoEqArrow : Nat -> (0 = 0) := fun n => rfl"
  let c29 ← parse "partial def Probe.autoSigmaAxiom : (x : Nat) × Probe.Plain := (0, Probe.plainVal)"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  let f := Wiz.apply code f c3
  let f := Wiz.apply code f c4
  let f := Wiz.apply code f c5
  let f := Wiz.apply code f c6
  let f := Wiz.apply code f c7
  let f := Wiz.apply code f c8
  let f := Wiz.apply code f c9
  let f := Wiz.apply code f c10
  let f := Wiz.apply code f c11
  let f := Wiz.apply code f c12
  let f := Wiz.apply code f c13
  let f := Wiz.apply code f c14
  let f := Wiz.apply code f c15
  let f := Wiz.apply code f c16
  let f := Wiz.apply code f c17
  let f := Wiz.apply code f c18
  let f := Wiz.apply code f c19
  let f := Wiz.apply code f c20
  let f := Wiz.apply code f c21
  let f := Wiz.apply code f c22
  let f := Wiz.apply code f c23
  let f := Wiz.apply code f c24
  let f := Wiz.apply code f c25
  let f := Wiz.apply code f c26
  let f := Wiz.apply code f c27
  let f := Wiz.apply code f c28
  let f := Wiz.apply code f c29
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      for n in ["Probe.part", "Probe.auto", "Probe.autoFn", "Probe.autoForall",
          "Probe.autoForallKw", "Probe.autoEq", "Probe.autoPair", "Probe.autoSigma",
          "Probe.autoStruct", "Probe.autoHyp", "Probe.autoParam", "Probe.autoDep",
          "Probe.autoDepSigma", "Probe.autoAlias", "Probe.autoAliasFun",
          "Probe.autoUnit", "Probe.autoAliasStruct", "Probe.autoAliasFn",
          "Probe.autoAliasParam", "Probe.autoAliasStructure", "Probe.autoType",
          "Probe.autoProp", "Probe.autoInhabited", "Probe.autoEqDef",
          "Probe.autoAxiom", "Probe.autoSigmaBeta", "Probe.autoAxiomArrow",
          "Probe.autoEqArrow", "Probe.autoSigmaAxiom"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial declaration {n} missing; messages={repr hs.messages}")
        | some d =>
          check d.witness.isSome s!"partial declaration {n} has no witness"
          check d.impl.isSome s!"partial declaration {n} has no implementation"
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial reader returned {v.tag?} (expected Nat 1)")

/-- A `macro.source` generated command that fails elaboration gets the host's
"generated source was rejected" diagnostic from Wiz. -/
def checkWizCommandMacroRejected : IO Unit := do
  let src := "import Elab\n" ++
    "syntax (name := badcmd) \"badcmd\" : command\n" ++
    "def badM : CommandMacro := fun _ =>\n" ++
    "  MacroM.pure (.cons (Syntax.sourceAt .nil \"def Probe.bad : Nat := zzz\") .nil)\n" ++
    "attribute [macro command.badcmd] badM\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz rejected macro source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "badcmd"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", first), ("error", rejected)] =>
        check (first.contains "zzz") s!"unexpected elaboration error: {first}"
        check (rejected.contains "the generated source was rejected")
          s!"missing rejection diagnostic: {rejected}"
      | _ => throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz rejected macro source reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles a non-recursive single-clause equation definition whose patterns are
variables matching the trailing binders, elaborating it as a plain definition. -/
def checkWizDefEqnsCommand : IO Unit := do
  let src := "import Elab\n" ++
    "inductive Probe.Box where\n  | none\n  | some (n : Nat)\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  Elab.elabCommand c10;\n" ++
    "  Elab.elabCommand c11;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz defEqns source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.eq (n : Nat) : Nat | n => n"
  let c2 ← parse "def Probe.id2 {A : Type} (x : A) : A | x => x"
  let c3 ← parse "def Probe.second (a b : Nat) : Nat | a, b => b"
  let c4 ← parse "def Probe.fn : Nat -> Nat | n => n"
  let c5 ← parse "def Probe.unbox (b : Probe.Box) : Nat | .none => 0 | .some n => n"
  let c6 ← parse "def Probe.unboxFn : Probe.Box -> Nat | .none => 0 | .some n => n"
  let c7 ← parse "def Probe.unboxFn2 : Probe.Box -> Nat -> Nat | .none => fun n => n | .some k => fun n => k"
  let c8 ← parse "def Probe.unboxForall : forall (b : Probe.Box), Nat | .none => 0 | .some n => n"
  let c9 ← parse "def Probe.mix (x : Nat) : Probe.Box -> Nat | y, .none => y | y, .some n => n"
  let c10 ← parse "def Probe.dep (x : Nat) : (b : Probe.Box) -> Nat | .none => x | .some n => n"
  let c11 ← parse "def Probe.byeq (n : Nat) : Nat | n => by exact n"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  let f := Wiz.apply code f c3
  let f := Wiz.apply code f c4
  let f := Wiz.apply code f c5
  let f := Wiz.apply code f c6
  let f := Wiz.apply code f c7
  let f := Wiz.apply code f c8
  let f := Wiz.apply code f c9
  let f := Wiz.apply code f c10
  let f := Wiz.apply code f c11
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      check (hs.base.globals.contains "Probe.eq") "defEqns Probe.eq missing"
      check (hs.base.globals.contains "Probe.id2") "defEqns Probe.id2 missing"
      check (hs.base.globals.contains "Probe.second") "defEqns Probe.second missing"
      check (hs.base.globals.contains "Probe.fn") "defEqns Probe.fn missing"
      check (hs.base.globals.contains "Probe.unbox") "defEqns Probe.unbox missing"
      check (hs.base.globals.contains "Probe.unboxFn") "defEqns Probe.unboxFn missing"
      check (hs.base.globals.contains "Probe.unboxFn2") "defEqns Probe.unboxFn2 missing"
      check (hs.base.globals.contains "Probe.unboxForall") "defEqns Probe.unboxForall missing"
      check (hs.base.globals.contains "Probe.mix") "defEqns Probe.mix missing"
      check (hs.base.globals.contains "Probe.dep") "defEqns Probe.dep missing"
      check (hs.base.globals.contains "Probe.byeq") "defEqns Probe.byeq missing"
    | _ => throw (IO.userError s!"wiz defEqns reader returned {v.tag?} (expected Nat 1)")

/-- Wiz handles universe-polymorphic structures with an explicit signature. -/
def checkWizStructureUniverses : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd use : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.elabCommand use;\n" ++
    "  b ← Elab.lookupOp \"Probe.Box\";\n" ++
    "  p ← Elab.lookupOp \"Probe.Box.val\";\n" ++
    "  g ← Elab.lookupOp \"Probe.getBox\";\n" ++
    "  match b with\n" ++
    "  | .some _ => match p with\n" ++
    "    | .some _ => match g with\n" ++
    "      | .some _ => Elab.HostM.pure 1\n" ++
    "      | .none => Elab.HostM.pure 0\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz universe structure source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let cmd ← parse "structure Probe.Box.{u} (A : Type u) where\n  val : A\n  fn : A → A\n  ty : Type u"
  let use ← parse "def Probe.getBox.{u} (A : Type u) (b : Probe.Box A) : A := b.val"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) cmd) use
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz universe structure reader returned {v.tag?} (expected Nat 1); messages={repr hs.messages}")

/-- Wiz elaborates a `class` as a structure with instance-implicit projections and
registers its out-param flags and fields. -/
def checkWizClassCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def rowOk (x : Elab.ClassView) : Bool :=\n" ++
    "  match x.outParams, x.fields with\n" ++
    "  | .cons a (.cons b (.cons c .nil)), .cons f .nil =>\n" ++
    "    Bool.and (Bool.not a) (Bool.and (Bool.not b) (Bool.and c (Text.String.eq f \"op\")))\n" ++
    "  | _, _ => Bool.false\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  c ← Elab.lookupOp \"Probe.Op\";\n" ++
    "  m ← Elab.lookupOp \"Probe.Op.op\";\n" ++
    "  k ← Elab.lookupOp \"Probe.Op.mk\";\n" ++
    "  cs ← Elab.lookupClassesOp;\n" ++
    "  let found := Text.List.any (fun x => Bool.and (Text.String.eq x.name \"Probe.Op\") (rowOk x)) cs;\n" ++
    "  match c with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match m with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match k with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => if found then Elab.HostM.pure 1 else Elab.HostM.pure 13\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz class source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "class Probe.Op (A B : Type) (C : outParam Type) where\n  op : A → B → C"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz class reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz class reader returned {v.tag?}; messages={repr hs.messages}")

/-- Wiz emits the phantom tail for a structure parameter not mentioned by its fields. -/
def checkWizStructurePhantom : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd use : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.elabCommand use;\n" ++
    "  p ← Elab.lookupOp \"Probe.Ph\";\n" ++
    "  x ← Elab.lookupOp \"Probe.Ph.x\";\n" ++
    "  g ← Elab.lookupOp \"Probe.phVal\";\n" ++
    "  match p with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match x with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match g with\n" ++
    "      | .some _ => Elab.HostM.pure 1\n" ++
    "      | .none => Elab.HostM.pure 12\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz phantom structure source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let cmd ← parse "structure Probe.Ph (A : Type) (n : Nat) where\n  x : Nat"
  let use ← parse "def Probe.phVal (A : Type) (n : Nat) : Probe.Ph A n := Probe.Ph.mk 0"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) cmd) use
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz phantom reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz phantom reader returned {v.tag?}; messages={repr hs.messages}")

/-- Wiz elaborates a `private` structure field: the projection stays declared but is
marked private and the structure is opaque outside the module. -/
def checkWizPrivateStructureFields : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  a ← Elab.lookupOp \"Probe.Priv\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Priv.x\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Priv.y\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private field source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "structure Probe.Priv where\n  private x : Nat\n  y : Nat"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  let e := st.toCommandEnv
  let base := { e with module := "PrivField", globals := { e.globals with module := "PrivField" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      checkEq (some "PrivField") hs.base.globals.privates["Probe.Priv.x"]?
      checkEq (some "PrivField") hs.base.globals.opaques["Probe.Priv"]?
      check (!hs.base.globals.privates.contains "Probe.Priv.y") "public field marked private"
    | .nat n => throw (IO.userError s!"wiz private field reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz private field reader returned {v.tag?}")

/-- Wiz elaborates single recursive partial definitions by staging the signature/witness,
elaborating the body with the partial constant in scope, and rolling back the signature
on body or implementation failure. -/
def checkWizRecursivePartial : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.loop\";\n" ++
    "  b ← Elab.lookupOp \"Probe.loopExplicit\";\n" ++
    "  c ← Elab.lookupOp \"Probe.bad\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .some _ => Elab.HostM.pure 12\n" ++
    "      | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive partial source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial def Probe.loop (n : Nat) : Nat := Probe.loop n"
  let c2 ← parse "partial (default := fun (n : Nat) => 0) def Probe.loopExplicit (n : Nat) : Nat := Probe.loopExplicit n"
  let c3 ← parse "partial def Probe.bad (n : Nat) : Nat := Probe.bad"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", _)] => pure ()
      | _ => throw (IO.userError s!"unexpected recursive partial messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz recursive partial reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive partial reader returned {v.tag?}")

/-- Wiz elaborates all-partial `mutual` blocks by staging every signature/witness,
elaborating bodies with all members in scope, and rolling back the whole block on error. -/
def checkWizMutualPartial : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.ev\";\n" ++
    "  b ← Elab.lookupOp \"Probe.od\";\n" ++
    "  c ← Elab.lookupOp \"Probe.bev\";\n" ++
    "  d ← Elab.lookupOp \"Probe.bod\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .some _ => Elab.HostM.pure 12\n" ++
    "      | .none => match d with\n" ++
    "        | .some _ => Elab.HostM.pure 13\n" ++
    "        | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual partial source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\npartial def Probe.ev (n : Nat) : Nat := Probe.od n\npartial def Probe.od (n : Nat) : Nat := Probe.ev n\nend"
  let c2 ← parse "mutual\npartial def Probe.bev (n : Nat) : Nat := Probe.bod\npartial def Probe.bod (n : Nat) : Nat := Probe.bev\nend"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", _)] => pure ()
      | _ => throw (IO.userError s!"unexpected mutual partial messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz mutual partial reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual partial reader returned {v.tag?}")

/-- Wiz elaborates a coinductive declaration with parameters/recursive observations
into desc/type/observations/mk, registers it for copatterns, and computes through the
generated definitions without host command callbacks. -/
def checkWizCoinductiveCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  a ← Elab.lookupOp \"Probe.S\";\n" ++
    "  b ← Elab.lookupOp \"Probe.S.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.S.hd\";\n" ++
    "  d ← Elab.lookupOp \"Probe.S.tl\";\n" ++
    "  e ← Elab.lookupOp \"Probe.S.mk\";\n" ++
    "  f ← Elab.lookupOp \"Probe.sample\";\n" ++
    "  g ← Elab.lookupOp \"Probe.getHd\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz coinductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.S (A : Type) where\n  hd : A\n  tl : Probe.S A"
  let c2 ← parse "axiom Probe.nilS : Probe.S Nat"
  let c3 ← parse "def Probe.sample : Probe.S Nat := Probe.S.mk 7 Probe.nilS"
  let c4 ← parse "def Probe.getHd (s : Probe.S Nat) : Nat := Probe.S.hd s"
  let c5 ← parse "#reduce Probe.getHd Probe.sample"
  let f := Wiz.run code [] (.global "reader")
  let f := Wiz.apply code f c1
  let f := Wiz.apply code f c2
  let f := Wiz.apply code f c3
  let f := Wiz.apply code f c4
  let f := Wiz.apply code f c5
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.base.coinductives.find? (·.1 == "Probe.S") with
      | some (_, obs) =>
        check (obs == [("hd", false), ("tl", true)])
          s!"unexpected coinductive observations: {repr obs}"
      | none => throw (IO.userError "coinductive registry entry missing")
      check (hs.messages.any fun m => m.2 == "7")
        s!"unexpected coinductive messages: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz coinductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz coinductive reader returned {v.tag?}; messages={repr hs.messages}")

/-- Wiz marks private coinductive observations, the constructor and description private,
and the type opaque, matching the host's private-observation semantics. -/
def checkWizPrivateCoinductiveFields : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  a ← Elab.lookupOp \"Probe.C\";\n" ++
    "  b ← Elab.lookupOp \"Probe.C.hd\";\n" ++
    "  c ← Elab.lookupOp \"Probe.C.tl\";\n" ++
    "  d ← Elab.lookupOp \"Probe.C.tag\";\n" ++
    "  e ← Elab.lookupOp \"Probe.C.mk\";\n" ++
    "  f ← Elab.lookupOp \"Probe.C.desc\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private coinductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "coinductive Probe.C (A : Type) where\n  private hd : A\n  tl : Probe.C A\n  tag : Nat"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  let e := st.toCommandEnv
  let base := { e with module := "PrivCoind", globals := { e.globals with module := "PrivCoind" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
      checkEq (some "PrivCoind") hs.base.globals.privates["Probe.C.hd"]?
      checkEq (some "PrivCoind") hs.base.globals.privates["Probe.C.mk"]?
      checkEq (some "PrivCoind") hs.base.globals.privates["Probe.C.desc"]?
      checkEq (some "PrivCoind") hs.base.globals.opaques["Probe.C"]?
      check (!hs.base.globals.privates.contains "Probe.C.tl") "public observation marked private"
      check (!hs.base.globals.privates.contains "Probe.C.tag") "public observation marked private"
      match hs.base.coinductives.find? (·.1 == "Probe.C") with
      | some (_, obs) =>
        check (obs == [("hd", false), ("tl", true), ("tag", false)])
          s!"unexpected coinductive observations: {repr obs}"
      | none => throw (IO.userError "private coinductive registry entry missing")
    | .nat n => throw (IO.userError s!"wiz private coinductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz private coinductive reader returned {v.tag?}")

/-- Wiz translates partial equation definitions into staged `match` bodies, including
recursive calls to the partial constant, and rolls back a bad equation body. -/
def checkWizPartialEquationCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.count\";\n" ++
    "  b ← Elab.lookupOp \"Probe.pick\";\n" ++
    "  c ← Elab.lookupOp \"Probe.bad\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .some _ => Elab.HostM.pure 12\n" ++
    "      | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial equation source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial def Probe.count (n : Nat) : Nat\n  | .zero => 0\n  | .succ k => Nat.succ (Probe.count k)"
  let c2 ← parse "partial def Probe.pick : Nat → Nat\n  | .zero => 7\n  | .succ k => Probe.pick k"
  let c3 ← parse "partial def Probe.bad (n : Nat) : Nat\n  | .zero => 0\n  | .succ k => Probe.bad"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", _)] => pure ()
      | _ => throw (IO.userError s!"unexpected partial equation messages: {repr hs.messages}")
      for n in ["Probe.count", "Probe.pick"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial equation {n} missing")
        | some d =>
          check d.witness.isSome s!"partial equation {n} has no witness"
          check d.impl.isSome s!"partial equation {n} has no implementation"
      check (!hs.base.globals.contains "Probe.bad") "bad partial equation left a declaration"
    | .nat n => throw (IO.userError s!"wiz partial equation reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial equation reader returned {v.tag?}")

/-- Wiz handles `mutual` blocks whose members are partial equation definitions,
translating each member to a match body and staging the whole block with rollback. -/
def checkWizMutualPartialEquations : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.ev\";\n" ++
    "  b ← Elab.lookupOp \"Probe.od\";\n" ++
    "  c ← Elab.lookupOp \"Probe.bev\";\n" ++
    "  d ← Elab.lookupOp \"Probe.bod\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .some _ => Elab.HostM.pure 12\n" ++
    "      | .none => match d with\n" ++
    "        | .some _ => Elab.HostM.pure 13\n" ++
    "        | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual partial equations source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\npartial def Probe.ev (n : Nat) : Nat\n  | .zero => 0\n  | .succ k => Nat.succ (Probe.od k)\npartial def Probe.od (n : Nat) : Nat\n  | .zero => 0\n  | .succ k => Nat.succ (Probe.ev k)\nend"
  let c2 ← parse "mutual\npartial def Probe.bev (n : Nat) : Nat\n  | .zero => 0\n  | .succ k => Probe.bod\npartial def Probe.bod (n : Nat) : Nat\n  | .zero => 0\n  | .succ k => Probe.bev k\nend"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", _)] => pure ()
      | _ => throw (IO.userError s!"unexpected mutual partial equation messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz mutual partial equation reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual partial equation reader returned {v.tag?}")

/-- Wiz elaborates a universe-polymorphic coinductive declaration and its observations
without host callbacks. -/
def checkWizUniverseCoinductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.U\";\n" ++
    "  b ← Elab.lookupOp \"Probe.U.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.U.hd\";\n" ++
    "  d ← Elab.lookupOp \"Probe.U.tl\";\n" ++
    "  e ← Elab.lookupOp \"Probe.U.mk\";\n" ++
    "  f ← Elab.lookupOp \"Probe.getU\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz universe coinductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.U.{u} (A : Type u) : Type u where\n  hd : A\n  tl : Probe.U A"
  let c2 ← parse "def Probe.getU.{u} {A : Type u} (s : Probe.U A) : A := Probe.U.hd s"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected coinductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz universe coinductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz universe coinductive reader returned {v.tag?}")

/-- Wiz stages a plain `mutual` block of `def` members with `:=` bodies using the
same signature/witness/implementation path as partial mutual blocks. -/
def checkWizMutualPlainDefs : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.ev\";\n" ++
    "  b ← Elab.lookupOp \"Probe.od\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual plain source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ndef Probe.ev (n : Nat) : Nat := match n with | .zero => 0 | .succ k => Probe.od k\ndef Probe.od (n : Nat) : Nat := match n with | .zero => 1 | .succ k => Probe.ev k\nend"
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) c1
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected mutual plain messages: {repr hs.messages}")
      for n in ["Probe.ev", "Probe.od"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"mutual plain {n} missing")
        | some d =>
          check d.witness.isSome s!"mutual plain {n} has no witness"
          check d.impl.isSome s!"mutual plain {n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz mutual plain reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual plain reader returned {v.tag?}")

/-- Wiz emits phantom tail domains for unused coinductive parameters and uses them in
`T.desc`, `T`, and `T.mk` (with `rfl` for the index equation) without host callbacks. -/
def checkWizCoinductivePhantom : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.Ph\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Ph.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Ph.x\";\n" ++
    "  d ← Elab.lookupOp \"Probe.Ph.mk\";\n" ++
    "  e ← Elab.lookupOp \"Probe.getPh\";\n" ++
    "  f ← Elab.lookupOp \"Probe.mkPh\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz phantom coinductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.Ph (A : Type) (n : Nat) where\n  x : Nat"
  let c2 ← parse "def Probe.getPh {A : Type} {n : Nat} (p : Probe.Ph A n) : Nat := Probe.Ph.x p"
  let c3 ← parse "def Probe.mkPh (A : Type) (n : Nat) : Probe.Ph A n := Probe.Ph.mk 5"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected phantom coinductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz phantom coinductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz phantom coinductive reader returned {v.tag?}")

/-- Wiz stages plain `mutual` blocks of equation definitions whose shape the host's
structural checker leaves to the partial path (explicit binders / non-arrow type). -/
def checkWizMutualPlainEquations : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.ev\";\n" ++
    "  b ← Elab.lookupOp \"Probe.od\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual plain equations source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ndef Probe.ev (n : Nat) : Nat\n  | .zero => 0\n  | .succ k => Probe.od k\ndef Probe.od (n : Nat) : Nat\n  | .zero => 1\n  | .succ k => Probe.ev k\nend"
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) c1
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected mutual plain equation messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz mutual plain equation reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual plain equation reader returned {v.tag?}")

/-- Wiz validates and stages arrow-style structurally recursive mutual equations
(`.zero`/`.succ k` on the first column) without host callbacks. -/
def checkWizMutualStructuralEquations : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.ev\";\n" ++
    "  b ← Elab.lookupOp \"Probe.od\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual structural source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ndef Probe.ev : Nat → Bool\n  | .zero => Bool.true\n  | .succ k => Probe.od k\ndef Probe.od : Nat → Bool\n  | .zero => Bool.false\n  | .succ k => Probe.ev k\nend"
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) c1
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected mutual structural messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz mutual structural reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual structural reader returned {v.tag?}")

/-- Wiz partial witness search uses parameters bound by arrow/forall types as
hypotheses, so `(A : Type) -> A -> A` is witnessed by the identity. -/
def checkWizPartialPiWitness : IO Unit := do
  let src := "import Elab\n" ++
    "axiom Probe.Tok : Type\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.autoPi\";\n" ++
    "  b ← Elab.lookupOp \"Probe.autoArrow\";\n" ++
    "  d ← Elab.lookupOp \"Probe.autoBeta\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match d with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial Pi source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial def Probe.autoPi : (A : Type) -> A -> A := fun A x => x"
  let c2 ← parse "partial def Probe.autoArrow (A : Type) : A -> A := fun x => x"
  let c3 ← parse "partial def Probe.autoBeta : (fun (X : Type) => X -> X) Probe.Tok := fun x => x"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial Pi messages: {repr hs.messages}")
      for n in ["Probe.autoPi", "Probe.autoArrow", "Probe.autoBeta"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial {n} missing")
        | some d =>
          check d.witness.isSome s!"partial {n} has no witness"
          check d.impl.isSome s!"partial {n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial Pi reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial Pi reader returned {v.tag?}")


/-- Wiz finds partial witnesses for sorts and type formers at arbitrary universe levels,
including the elaborated-type witness path, without host command callbacks. -/
def checkWizPartialSortWitness : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.autoSort0\";\n" ++
    "  b ← Elab.lookupOp \"Probe.autoSort2\";\n" ++
    "  c ← Elab.lookupOp \"Probe.autoSortU\";\n" ++
    "  d ← Elab.lookupOp \"Probe.autoType1\";\n" ++
    "  e ← Elab.lookupOp \"Probe.autoTypeU\";\n" ++
    "  f ← Elab.lookupOp \"Probe.autoCoreSort\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial sort source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial def Probe.autoSort0 : Sort 0 := True"
  let c2 ← parse "partial def Probe.autoSort2 : Sort 2 := Type"
  let c3 ← parse "partial def Probe.autoSortU.{u} : Sort u := Unit.{u}"
  let c4 ← parse "partial def Probe.autoType1 : Type 1 := Type"
  let c5 ← parse "partial def Probe.autoTypeU.{u} : Type u := Unit.{u + 1}"
  let c6 ← parse "partial def Probe.autoCoreSort : (fun (X : Type 2) => X) (Sort 2) := Type"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial sort messages: {repr hs.messages}")
      for n in ["Probe.autoSort0", "Probe.autoSort2", "Probe.autoSortU",
                "Probe.autoType1", "Probe.autoTypeU", "Probe.autoCoreSort"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial {n} missing")
        | some d =>
          check d.witness.isSome s!"partial {n} has no witness"
          check d.impl.isSome s!"partial {n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial sort reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial sort reader returned {v.tag?}")


/-- Wiz finds partial witnesses for Qty, Size, enum tags, lifted types through an
alias, and conversionally matching local hypotheses without host command callbacks. -/
def checkWizPartialPrimitiveWitness : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.Lift : Type 1 := ULift Nat\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  a ← Elab.lookupOp \"Probe.autoQty\";\n" ++
    "  b ← Elab.lookupOp \"Probe.autoSize\";\n" ++
    "  c ← Elab.lookupOp \"Probe.autoEnum\";\n" ++
    "  d ← Elab.lookupOp \"Probe.autoULift\";\n" ++
    "  e ← Elab.lookupOp \"Probe.autoHyp\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial primitive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial def Probe.autoQty : Qty := ω"
  let c2 ← parse "partial def Probe.autoSize : Size := ∞"
  let c3 ← parse "partial def Probe.autoEnum : Enum [red, green] := 'red"
  let c4 ← parse "partial def Probe.autoULift : Probe.Lift := up 0"
  let c5 ← parse "partial def Probe.autoHyp (A : Type) (x : (fun (X : Type) => X) A) : A := x"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial primitive messages: {repr hs.messages}")
      for n in ["Probe.autoQty", "Probe.autoSize", "Probe.autoEnum",
                "Probe.autoULift", "Probe.autoHyp"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial {n} missing")
        | some d =>
          check d.witness.isSome s!"partial {n} has no witness"
          check d.impl.isSome s!"partial {n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial primitive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial primitive reader returned {v.tag?}")


/-- Wiz handles structures and classes whose explicit signature is `Sort l` (a positive
level, e.g. `Sort 1` or `Sort (u + 1)`) instead of `Type l`, including field projections,
constructor tail units at the right level, and class registry registration. -/
def checkWizStructureSortSignature : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  a ← Elab.lookupOp \"Probe.S1\";\n" ++
    "  b ← Elab.lookupOp \"Probe.S1.x\";\n" ++
    "  c ← Elab.lookupOp \"Probe.s1\";\n" ++
    "  d ← Elab.lookupOp \"Probe.S2.mk\";\n" ++
    "  e ← Elab.lookupOp \"Probe.s2\";\n" ++
    "  f ← Elab.lookupOp \"Probe.SU.val\";\n" ++
    "  g ← Elab.lookupOp \"Probe.mkSU\";\n" ++
    "  h ← Elab.lookupOp \"Probe.CS\";\n" ++
    "  i ← Elab.lookupOp \"Probe.CS.op\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz structure sort signature source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.S1 : Sort 1 where\n  x : Nat"
  let c2 ← parse "def Probe.s1 : Probe.S1 := Probe.S1.mk 7"
  let c3 ← parse "structure Probe.S2 : Sort 2 where\n  x : Nat"
  let c4 ← parse "def Probe.s2 : Probe.S2 := Probe.S2.mk 3"
  let c5 ← parse "structure Probe.SU.{u} (X : Type u) : Sort (u + 1) where\n  val : X"
  let c6 ← parse "def Probe.mkSU.{u} (X : Type u) (x : X) : Probe.SU X := Probe.SU.mk x"
  let c7 ← parse "class Probe.CS : Sort 1 where\n  op : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected structure sort signature messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz structure sort signature reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz structure sort signature reader returned {v.tag?}")


/-- Wiz handles coinductive declarations whose explicit signature is `Sort l` (a
positive level, e.g. `Sort 1`, `Sort 2`, or `Sort (u + 1)`) instead of `Type l`,
including descriptions, observations, and the coconstructor. -/
def checkWizCoinductiveSortSignature : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.CS1\";\n" ++
    "  b ← Elab.lookupOp \"Probe.CS1.hd\";\n" ++
    "  c ← Elab.lookupOp \"Probe.CS1.tl\";\n" ++
    "  d ← Elab.lookupOp \"Probe.CS1.mk\";\n" ++
    "  e ← Elab.lookupOp \"Probe.getCS1\";\n" ++
    "  f ← Elab.lookupOp \"Probe.CSU.hd\";\n" ++
    "  g ← Elab.lookupOp \"Probe.getCSU\";\n" ++
    "  h ← Elab.lookupOp \"Probe.CS2\";\n" ++
    "  i ← Elab.lookupOp \"Probe.CS2.mk\";\n" ++
    "  j ← Elab.lookupOp \"Probe.getCS2\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => match j with\n" ++
    "                    | .none => Elab.HostM.pure 19\n" ++
    "                    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz coinductive sort signature source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.CS1 : Sort 1 where\n  hd : Nat\n  tl : Probe.CS1"
  let c2 ← parse "def Probe.getCS1 (s : Probe.CS1) : Nat := Probe.CS1.hd s"
  let c3 ← parse "coinductive Probe.CSU.{u} (A : Type u) : Sort (u + 1) where\n  hd : A\n  tl : Probe.CSU A"
  let c4 ← parse "def Probe.getCSU.{u} {A : Type u} (s : Probe.CSU A) : A := Probe.CSU.hd s"
  let c5 ← parse "coinductive Probe.CS2 : Sort 2 where\n  hd : Nat\n  tl : Probe.CS2"
  let c6 ← parse "def Probe.getCS2 (s : Probe.CS2) : Nat := Probe.CS2.hd s"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected coinductive sort signature messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz coinductive sort signature reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz coinductive sort signature reader returned {v.tag?}")


/-- Wiz handles inductive declarations whose explicit signature is `Sort l` (a positive
level, e.g. `Sort 1`, `Sort 2`, `Sort (u + 1)`) instead of `Type l`, including
indexed families and constructor values. -/
def checkWizInductiveSortSignature : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  a ← Elab.lookupOp \"Probe.IS1.mk\";\n" ++
    "  b ← Elab.lookupOp \"Probe.is1\";\n" ++
    "  c ← Elab.lookupOp \"Probe.ISU.mk\";\n" ++
    "  d ← Elab.lookupOp \"Probe.mkISU\";\n" ++
    "  e ← Elab.lookupOp \"Probe.IS2.desc\";\n" ++
    "  f ← Elab.lookupOp \"Probe.is2\";\n" ++
    "  g ← Elab.lookupOp \"Probe.ISyn.yes\";\n" ++
    "  h ← Elab.lookupOp \"Probe.isyn\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive sort signature source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.IS1 : Sort 1 where\n  | mk : Probe.IS1"
  let c2 ← parse "def Probe.is1 : Probe.IS1 := Probe.IS1.mk"
  let c3 ← parse "inductive Probe.ISU.{u} (A : Type u) : Sort (u + 1) where\n  | mk (a : A) : Probe.ISU A"
  let c4 ← parse "def Probe.mkISU.{u} (A : Type u) (a : A) : Probe.ISU A := Probe.ISU.mk a"
  let c5 ← parse "inductive Probe.IS2 : Sort 2 where\n  | mk : Probe.IS2"
  let c6 ← parse "def Probe.is2 : Probe.IS2 := Probe.IS2.mk"
  let c7 ← parse "inductive Probe.ISyn : Bool → Sort 1 where\n  | yes : Probe.ISyn .true\n  | no : Probe.ISyn .false"
  let c8 ← parse "def Probe.isyn : Probe.ISyn .true := Probe.ISyn.yes"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected inductive sort signature messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz inductive sort signature reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive sort signature reader returned {v.tag?}")


/-- Wiz treats an inductive signature written `Sort 0` (or a level expression that
normalizes to zero, e.g. `Sort (0 + 0)`) as an inductive proposition, without host
fallback. -/
def checkWizInductiveSortZero : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.P0\";\n" ++
    "  b ← Elab.lookupOp \"Probe.P0.mk\";\n" ++
    "  c ← Elab.lookupOp \"Probe.P0.rec\";\n" ++
    "  d ← Elab.lookupOp \"Probe.P00\";\n" ++
    "  e ← Elab.lookupOp \"Probe.P00.rec\";\n" ++
    "  f ← Elab.lookupOp \"Probe.p0\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive Sort 0 source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.P0 : Sort 0 where\n  | mk : Probe.P0"
  let c2 ← parse "inductive Probe.P00 : Sort (0 + 0) where\n  | mk : Probe.P00"
  let c3 ← parse "def Probe.p0 : Probe.P0 := Probe.P0.mk"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected inductive Sort 0 messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz inductive Sort 0 reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive Sort 0 reader returned {v.tag?}")


/-- Wiz handles a mutual block of opaque `axiom` declarations whose signatures mention
each other in reverse dependency order, without host callbacks. -/
def checkWizMutualAxioms : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.X\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Y\";\n" ++
    "  c ← Elab.lookupOp \"Probe.W\";\n" ++
    "  d ← Elab.lookupOp \"Probe.useW\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual axioms source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\naxiom Probe.W (x : Probe.X) : Probe.Y x\naxiom Probe.Y (x : Probe.X) : Type\naxiom Probe.X : Type\nend"
  let c2 ← parse "def Probe.useW (x : Probe.X) : Probe.Y x := Probe.W x"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected mutual axiom messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz mutual axioms reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual axioms reader returned {v.tag?}")


/-- Wiz handles a mutual block mixing an inductive with an opaque axiom member
(the axiom signature is staged first, then the inductive is elaborated), without host
callbacks. -/
def checkWizMutualMixedInductiveAxiom : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.A\";\n" ++
    "  b ← Elab.lookupOp \"Probe.B\";\n" ++
    "  c ← Elab.lookupOp \"Probe.A.a1\";\n" ++
    "  d ← Elab.lookupOp \"Probe.mkA\";\n" ++
    "  e ← Elab.lookupOp \"Probe.f\";\n" ++
    "  g ← Elab.lookupOp \"Probe.PA\";\n" ++
    "  h ← Elab.lookupOp \"Probe.PA.pa\";\n" ++
    "  i ← Elab.lookupOp \"Probe.PB\";\n" ++
    "  j ← Elab.lookupOp \"Probe.pa0\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match g with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match h with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match i with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match j with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mixed mutual source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.A where\n  | a0\n  | a1 (b : Probe.B)\naxiom Probe.B : Type\nend"
  let c2 ← parse "axiom Probe.bVal : Probe.B"
  let c3 ← parse "def Probe.mkA : Probe.A := Probe.A.a1 Probe.bVal"
  let c4 ← parse "def Probe.f (a : Probe.A) : Nat := match a with\n  | .a0 => 0\n  | .a1 _ => 1"
  let c5 ← parse "mutual\ninductive Probe.PA (X : Type) where\n  | pa (x : X)\naxiom Probe.PB : Type\nend"
  let c6 ← parse "def Probe.pa0 : Probe.PA Nat := Probe.PA.pa 7"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected mixed mutual messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz mixed mutual reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mixed mutual reader returned {v.tag?}")


/-- Wiz handles mutual inductive blocks whose explicit signatures are `Sort 1`
(equivalent to `Type`), without host callbacks. -/
def checkWizMutualInductiveSortSignature : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.A\";\n" ++
    "  b ← Elab.lookupOp \"Probe.B\";\n" ++
    "  c ← Elab.lookupOp \"Probe.A.a1\";\n" ++
    "  d ← Elab.lookupOp \"Probe.B.b0\";\n" ++
    "  e ← Elab.lookupOp \"Probe.a\";\n" ++
    "  f ← Elab.lookupOp \"Probe.b\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual Sort source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.A : Sort 1 where\n  | a0\n  | a1 (b : Probe.B)\ninductive Probe.B : Sort 1 where\n  | b0\nend"
  let c2 ← parse "def Probe.a : Probe.A := Probe.A.a1 Probe.B.b0"
  let c3 ← parse "def Probe.b : Probe.B := Probe.B.b0"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected mutual Sort messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz mutual Sort reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual Sort reader returned {v.tag?}")


/-- Wiz accepts parenthesized (`(Sort 1)`, `((Sort 1))`, `(Type)`) structure, class,
coinductive, and inductive signatures through the no-callback loop. -/
def checkWizParenthesizedSignatures : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  a ← Elab.lookupOp \"Probe.S\";\n" ++
    "  b ← Elab.lookupOp \"Probe.s\";\n" ++
    "  c ← Elab.lookupOp \"Probe.K.f\";\n" ++
    "  d ← Elab.lookupOp \"Probe.C.hd\";\n" ++
    "  e ← Elab.lookupOp \"Probe.c\";\n" ++
    "  f ← Elab.lookupOp \"Probe.I.mk\";\n" ++
    "  g ← Elab.lookupOp \"Probe.j\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz parenthesized signature source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.S : (Sort 1) where\n  x : Nat"
  let c2 ← parse "def Probe.s : Probe.S := Probe.S.mk 4"
  let c3 ← parse "class Probe.K : (Sort 1) where\n  f : Nat"
  let c4 ← parse "coinductive Probe.C : (Sort 1) where\n  hd : Nat"
  let c5 ← parse "def Probe.c : Probe.C := Probe.C.mk 6"
  let c6 ← parse "inductive Probe.I : ((Sort 1)) where\n  | mk"
  let c7 ← parse "inductive Probe.J : (Type) where\n  | mk"
  let c8 ← parse "def Probe.j : Probe.J := Probe.J.mk"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected parenthesized signature messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz parenthesized signature reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz parenthesized signature reader returned {v.tag?}")


/-- Wiz normalizes closed universe-level arithmetic in type signatures
(`Sort (max 1 1)`, `Sort (0 + 1)`) for structures, classes, coinductives, inductives,
and mutual inductives through the no-callback loop. -/
def checkWizNormalizedSignatureLevels : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  a ← Elab.lookupOp \"Probe.S\";\n" ++
    "  b ← Elab.lookupOp \"Probe.s\";\n" ++
    "  c ← Elab.lookupOp \"Probe.K.f\";\n" ++
    "  d ← Elab.lookupOp \"Probe.C.hd\";\n" ++
    "  e ← Elab.lookupOp \"Probe.c\";\n" ++
    "  f ← Elab.lookupOp \"Probe.I.mk\";\n" ++
    "  g ← Elab.lookupOp \"Probe.i\";\n" ++
    "  h ← Elab.lookupOp \"Probe.MA.ma1\";\n" ++
    "  j ← Elab.lookupOp \"Probe.ma\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match j with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz normalized signature level source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.S : Sort (max 1 1) where\n  x : Nat"
  let c2 ← parse "def Probe.s : Probe.S := Probe.S.mk 2"
  let c3 ← parse "class Probe.K : Sort (0 + 1) where\n  f : Nat"
  let c4 ← parse "coinductive Probe.C : Sort (max 1 1) where\n  hd : Nat"
  let c5 ← parse "def Probe.c : Probe.C := Probe.C.mk 3"
  let c6 ← parse "inductive Probe.I : Sort (0 + 1) where\n  | mk"
  let c7 ← parse "def Probe.i : Probe.I := Probe.I.mk"
  let c8 ← parse "mutual\ninductive Probe.MA : Sort (max 1 1) where\n  | ma0\n  | ma1 (b : Probe.MB)\ninductive Probe.MB : Sort (max 1 1) where\n  | mb0\nend"
  let c9 ← parse "def Probe.ma : Probe.MA := Probe.MA.ma1 Probe.MB.mb0"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8, c9] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected normalized signature level messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz normalized signature level reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz normalized signature level reader returned {v.tag?}")


/-- Wiz handles cyclic mixed inductive/axiom mutual blocks (mutually recursive
inductives plus an opaque axiom, and an axiom whose signature mentions an inductive
member) without host callbacks, using placeholder axioms and dropDecl replacement. -/
def checkWizCyclicMixedMutual : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  a ← Elab.lookupOp \"Probe.A\";\n" ++
    "  b ← Elab.lookupOp \"Probe.B\";\n" ++
    "  c ← Elab.lookupOp \"Probe.C\";\n" ++
    "  d ← Elab.lookupOp \"Probe.A.a1\";\n" ++
    "  e ← Elab.lookupOp \"Probe.B.b0\";\n" ++
    "  f ← Elab.lookupOp \"Probe.a\";\n" ++
    "  g ← Elab.lookupOp \"Probe.b\";\n" ++
    "  h ← Elab.lookupOp \"Probe.F\";\n" ++
    "  i ← Elab.lookupOp \"Probe.fVal\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz cyclic mixed mutual source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.A where\n  | a0\n  | a1 (b : Probe.B)\ninductive Probe.B where\n  | b0 (a : Probe.A)\naxiom Probe.C : Type\nend"
  let c2 ← parse "def Probe.a : Probe.A := Probe.A.a0"
  let c3 ← parse "def Probe.b : Probe.B := Probe.B.b0 Probe.a"
  let c4 ← parse "mutual\ninductive Probe.I where\n  | i0\naxiom Probe.F : Probe.I → Type\nend"
  let c5 ← parse "axiom Probe.fVal : Probe.F Probe.I.i0"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected cyclic mixed mutual messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz cyclic mixed mutual reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz cyclic mixed mutual reader returned {v.tag?}")

/-- The Wiz structural mutual checker recognizes as-patterns (and tuple/anonymous
patterns) when collecting smaller variables. -/
def checkWizMutualAsPattern : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.f\";\n" ++
    "  b ← Elab.lookupOp \"Probe.g\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual as-pattern source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ndef Probe.f : Nat → Nat\n  | .zero => 0\n  | .succ k => Probe.g k\ndef Probe.g : Nat → Nat\n  | .zero => 0\n  | n@(.succ k) => Probe.f k\nend"
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) c1
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected mutual as-pattern messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz mutual as-pattern reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual as-pattern reader returned {v.tag?}")

/-- Wiz elaborates a simple recursive inductive declaration (`Nat`-like), generates its
description, type, constructors, and all recursors without host command callbacks. -/
def checkWizInductiveCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.N\";\n" ++
    "  b ← Elab.lookupOp \"Probe.N.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.N.zero\";\n" ++
    "  d ← Elab.lookupOp \"Probe.N.succ\";\n" ++
    "  e ← Elab.lookupOp \"Probe.N.casesOn\";\n" ++
    "  f ← Elab.lookupOp \"Probe.N.rec\";\n" ++
    "  g ← Elab.lookupOp \"Probe.N.scasesOn\";\n" ++
    "  h ← Elab.lookupOp \"Probe.N.casesOnA\";\n" ++
    "  i ← Elab.lookupOp \"Probe.N.casesOn1\";\n" ++
    "  j ← Elab.lookupOp \"Probe.isZero\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => match j with\n" ++
    "                    | .none => Elab.HostM.pure 19\n" ++
    "                    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.N where\n  | zero\n  | succ (n : Probe.N)"
  let c2 ← parse "def Probe.isZero (n : Probe.N) : Nat :=\n  match n with\n  | .zero => 1\n  | .succ _ => 0"
  let c3 ← parse "#reduce Probe.isZero Probe.N.zero"
  let c4 ← parse "#reduce Probe.isZero (Probe.N.succ Probe.N.zero)"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.length == 2 do
        throw (IO.userError s!"unexpected inductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive reader returned {v.tag?}")

/-- Wiz elaborates a parameterized recursive inductive declaration and generates its
description, constructors, and recursors without host command callbacks. -/
def checkWizInductiveParamCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.L\";\n" ++
    "  b ← Elab.lookupOp \"Probe.L.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.L.nil\";\n" ++
    "  d ← Elab.lookupOp \"Probe.L.cons\";\n" ++
    "  e ← Elab.lookupOp \"Probe.isNil\";\n" ++
    "  f ← Elab.lookupOp \"Probe.L.rec\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz parameterized inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.L (A : Type) where\n  | nil\n  | cons (a : A) (as : Probe.L A)"
  let c2 ← parse "def Probe.isNil (A : Type) (xs : Probe.L A) : Nat :=\n  match xs with\n  | .nil => 1\n  | .cons _ _ => 0"
  let c3 ← parse "#reduce Probe.isNil Nat Probe.L.nil"
  let c4 ← parse "#reduce Probe.isNil Nat (Probe.L.cons 7 Probe.L.nil)"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.length == 2 do
        throw (IO.userError s!"unexpected parameterized inductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz parameterized inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz parameterized inductive reader returned {v.tag?}")

/-- Wiz elaborates an empty inductive declaration (no constructors) and still generates
its base recursors without additive/linear cases. -/
def checkWizEmptyInductiveCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.E\";\n" ++
    "  b ← Elab.lookupOp \"Probe.E.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.E.casesOn\";\n" ++
    "  d ← Elab.lookupOp \"Probe.E.rec\";\n" ++
    "  e ← Elab.lookupOp \"Probe.E.scasesOn\";\n" ++
    "  g ← Elab.lookupOp \"Probe.E.casesOnA\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match g with\n" ++
    "            | .some _ => Elab.HostM.pure 15\n" ++
    "            | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz empty inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.E where"
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) c1
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected empty inductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz empty inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz empty inductive reader returned {v.tag?}")

/-- Wiz marks private inductive constructors, all recursors and the description private,
and the type opaque, matching the host's private-constructor semantics. -/
def checkWizPrivateInductiveConstructors : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  a ← Elab.lookupOp \"Probe.P\";\n" ++
    "  b ← Elab.lookupOp \"Probe.P.pub\";\n" ++
    "  c ← Elab.lookupOp \"Probe.P.secret\";\n" ++
    "  d ← Elab.lookupOp \"Probe.P.casesOn\";\n" ++
    "  e ← Elab.lookupOp \"Probe.P.rec\";\n" ++
    "  f ← Elab.lookupOp \"Probe.P.scasesOn\";\n" ++
    "  g ← Elab.lookupOp \"Probe.P.casesOnA\";\n" ++
    "  h ← Elab.lookupOp \"Probe.P.casesOn1\";\n" ++
    "  i ← Elab.lookupOp \"Probe.P.desc\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "inductive Probe.P where\n  | pub\n  | private secret (n : Nat)"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  let e := st.toCommandEnv
  let base := { e with module := "PrivInd", globals := { e.globals with module := "PrivInd" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected private inductive messages: {repr hs.messages}")
      for n in ["Probe.P.secret", "Probe.P.casesOn", "Probe.P.rec", "Probe.P.scasesOn",
          "Probe.P.casesOnA", "Probe.P.casesOn1", "Probe.P.desc"] do
        checkEq (some "PrivInd") hs.base.globals.privates[n]?
      check (!hs.base.globals.privates.contains "Probe.P.pub") "public constructor marked private"
      checkEq (some "PrivInd") hs.base.globals.opaques["Probe.P"]?
    | .nat n => throw (IO.userError s!"wiz private inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz private inductive reader returned {v.tag?}")

/-- Wiz elaborates a simple indexed inductive declaration (`Bool → Type`), generating its
description, constructors with index equality proofs, and indexed recursors. -/
def checkWizIndexedInductiveCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.Syn\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Syn.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Syn.yes\";\n" ++
    "  d ← Elab.lookupOp \"Probe.Syn.no\";\n" ++
    "  e ← Elab.lookupOp \"Probe.Syn.casesOn\";\n" ++
    "  f ← Elab.lookupOp \"Probe.Syn.rec\";\n" ++
    "  g ← Elab.lookupOp \"Probe.Syn.scasesOn\";\n" ++
    "  h ← Elab.lookupOp \"Probe.Syn.casesOnN\";\n" ++
    "  i ← Elab.lookupOp \"Probe.Syn.recN\";\n" ++
    "  j ← Elab.lookupOp \"Probe.mkYes\";\n" ++
    "  k ← Elab.lookupOp \"Probe.mkNo\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => match j with\n" ++
    "                    | .none => Elab.HostM.pure 19\n" ++
    "                    | .some _ => match k with\n" ++
    "                      | .none => Elab.HostM.pure 20\n" ++
    "                      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz indexed inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.Syn : Bool → Type where\n  | yes : Probe.Syn .true\n  | no : Probe.Syn .false"
  let c2 ← parse "def Probe.mkYes : Probe.Syn .true := Probe.Syn.yes"
  let c3 ← parse "def Probe.mkNo : Probe.Syn .false := Probe.Syn.no"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected indexed inductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz indexed inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz indexed inductive reader returned {v.tag?}")

/-- Wiz elaborates an indexed inductive whose later fields and constructor targets depend
on earlier fields (`Vec A n` style). -/
def checkWizDependentFieldInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.Vec\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Vec.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Vec.nil\";\n" ++
    "  d ← Elab.lookupOp \"Probe.Vec.cons\";\n" ++
    "  e ← Elab.lookupOp \"Probe.Vec.casesOn\";\n" ++
    "  f ← Elab.lookupOp \"Probe.Vec.rec\";\n" ++
    "  g ← Elab.lookupOp \"Probe.Vec.casesOnN\";\n" ++
    "  h ← Elab.lookupOp \"Probe.Vec.recN\";\n" ++
    "  i ← Elab.lookupOp \"Probe.v0\";\n" ++
    "  j ← Elab.lookupOp \"Probe.v1\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => match j with\n" ++
    "                    | .none => Elab.HostM.pure 19\n" ++
    "                    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz dependent field inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.Vec (A : Type) : Nat → Type where\n  | nil : Probe.Vec A 0\n  | cons (n : Nat) (a : A) (xs : Probe.Vec A n) : Probe.Vec A (Nat.succ n)"
  let c2 ← parse "def Probe.v0 : Probe.Vec Nat 0 := Probe.Vec.nil"
  let c3 ← parse "def Probe.v1 : Probe.Vec Nat (Nat.succ 0) :=\n  Probe.Vec.cons 0 7 Probe.v0"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected dependent field messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz dependent field reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz dependent field reader returned {v.tag?}")

/-- Wiz elaborates an inductive with an implicit erased field binder (`{0 n : Nat}`),
preserving binder kind and quantity in the description and constructors. -/
def checkWizQuantityFieldInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.VecQ\";\n" ++
    "  b ← Elab.lookupOp \"Probe.VecQ.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.VecQ.nil\";\n" ++
    "  d ← Elab.lookupOp \"Probe.VecQ.cons\";\n" ++
    "  e ← Elab.lookupOp \"Probe.VecQ.casesOn\";\n" ++
    "  f ← Elab.lookupOp \"Probe.VecQ.rec\";\n" ++
    "  g ← Elab.lookupOp \"Probe.VecQ.casesOnN\";\n" ++
    "  h ← Elab.lookupOp \"Probe.VecQ.recN\";\n" ++
    "  i ← Elab.lookupOp \"Probe.q0\";\n" ++
    "  j ← Elab.lookupOp \"Probe.q1\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => match j with\n" ++
    "                    | .none => Elab.HostM.pure 19\n" ++
    "                    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz quantity field inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.VecQ (A : Type) : Nat → Type where\n  | nil : Probe.VecQ A 0\n  | cons {0 n : Nat} (x : A) (xs : Probe.VecQ A n) : Probe.VecQ A (Nat.succ n)"
  let c2 ← parse "def Probe.q0 : Probe.VecQ Nat 0 := Probe.VecQ.nil"
  let c3 ← parse "def Probe.q1 : Probe.VecQ Nat (Nat.succ 0) :=\n  @Probe.VecQ.cons Nat 0 7 Probe.q0"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected quantity field messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz quantity field reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz quantity field reader returned {v.tag?}")

/-- Wiz elaborates inductives with unused parameters by emitting phantom tail domains
(parameter itself for a type parameter, sigma equality for a value parameter), both
unindexed and indexed. -/
def checkWizPhantomParameterInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  a ← Elab.lookupOp \"Probe.Ph\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Ph.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Ph.mk\";\n" ++
    "  d ← Elab.lookupOp \"Probe.Tag\";\n" ++
    "  e ← Elab.lookupOp \"Probe.Tag.tag\";\n" ++
    "  f ← Elab.lookupOp \"Probe.PVec\";\n" ++
    "  g ← Elab.lookupOp \"Probe.PVec.desc\";\n" ++
    "  h ← Elab.lookupOp \"Probe.PVec.mkp\";\n" ++
    "  i ← Elab.lookupOp \"Probe.phNat\";\n" ++
    "  j ← Elab.lookupOp \"Probe.phBool\";\n" ++
    "  k ← Elab.lookupOp \"Probe.tag0\";\n" ++
    "  l ← Elab.lookupOp \"Probe.pv\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => match j with\n" ++
    "                    | .none => Elab.HostM.pure 19\n" ++
    "                    | .some _ => match k with\n" ++
    "                      | .none => Elab.HostM.pure 20\n" ++
    "                      | .some _ => match l with\n" ++
    "                        | .none => Elab.HostM.pure 21\n" ++
    "                        | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz phantom inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.Ph (A : Type) where\n  | mk"
  let c2 ← parse "inductive Probe.Tag (n : Nat) where\n  | tag"
  let c3 ← parse "inductive Probe.PVec (A : Type) (tag : Nat) : Bool → Type where\n  | mkp : Probe.PVec A tag .true"
  let c4 ← parse "def Probe.phNat : Probe.Ph Nat := Probe.Ph.mk"
  let c5 ← parse "def Probe.phBool : Probe.Ph Bool := Probe.Ph.mk"
  let c6 ← parse "def Probe.tag0 : Probe.Tag 0 := Probe.Tag.tag"
  let c7 ← parse "def Probe.pv : Probe.PVec Nat 0 .true := Probe.PVec.mkp"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4) c5) c6) c7
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected phantom inductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz phantom inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz phantom inductive reader returned {v.tag?}")

/-- A `deriving C` clause on an inductive handled by the Wiz loop runs the registered
Wiz deriver after the type, constructors and recursors are added. -/
def checkWizInductiveDeriving : IO Unit := do
  let src := "import Elab\n" ++
    "inductive Probe.I where\n  | mk\n" ++
    "def Probe.d : Deriver := fun n => TacticM.bind (TacticM.trace \"derivedInductive\") (fun _ => MacroM.pure .nil)\n" ++
    "attribute [deriver Probe.My] Probe.d\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  a ← Elab.lookupOp \"Probe.D\";\n" ++
    "  b ← Elab.lookupOp \"Probe.D.a\";\n" ++
    "  c ← Elab.lookupOp \"Probe.D.b\";\n" ++
    "  d ← Elab.lookupOp \"Probe.D.rec\";\n" ++
    "  e ← Elab.lookupOp \"Probe.D.desc\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive deriving source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "inductive Probe.D where\n  | a\n  | b\nderiving Probe.My"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", msg)] => checkEq "derivedInductive" msg
      | _ => throw (IO.userError s!"unexpected deriving inductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz deriving inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz deriving inductive reader returned {v.tag?}")

/-- A structure's `deriving A, B` clause filters separators and runs both registered
Wiz derivers in order. -/
def checkWizStructureMultipleDeriving : IO Unit := do
  let src := "import Elab\n" ++
    "structure Probe.T where\n  x : Nat\n" ++
    "def Probe.dA : Deriver := fun n => TacticM.bind (TacticM.trace \"derivedA\") (fun _ => MacroM.pure .nil)\n" ++
    "def Probe.dB : Deriver := fun n => TacticM.bind (TacticM.trace \"derivedB\") (fun _ => MacroM.pure .nil)\n" ++
    "attribute [deriver Probe.A] Probe.dA\n" ++
    "attribute [deriver Probe.B] Probe.dB\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz multiple deriving source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "structure Probe.S where\n  y : Nat\nderiving Probe.A, Probe.B"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("info", m1), ("info", m2)] =>
        checkEq "derivedA" m1
        checkEq "derivedB" m2
      | _ => throw (IO.userError s!"unexpected multiple deriving messages: {repr hs.messages}")
    | _ => throw (IO.userError s!"wiz multiple deriving reader returned {v.tag?}")

/-- Wiz elaborates an inductive with two Bool indices, generating and checking
constructors and indexed recursors. -/
def checkWizMultiIndexInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.Rel\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Rel.rr\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Rel.casesOn\";\n" ++
    "  d ← Elab.lookupOp \"Probe.Rel.rec\";\n" ++
    "  e ← Elab.lookupOp \"Probe.Rel.casesOnN\";\n" ++
    "  f ← Elab.lookupOp \"Probe.Rel.recN\";\n" ++
    "  g ← Elab.lookupOp \"Probe.rel\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz multi-index inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.Rel : Bool → Bool → Type where\n  | rr : Probe.Rel .true .false"
  let c2 ← parse "def Probe.rel : Probe.Rel .true .false := Probe.Rel.rr"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected multi-index messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz multi-index reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz multi-index reader returned {v.tag?}")

/-- Wiz accepts explicit `: Type 0` signatures and `forall` index binders on simple
inductives, generating their constructors and recursors. -/
def checkWizType0ForallInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.U0\";\n" ++
    "  b ← Elab.lookupOp \"Probe.U0.mk\";\n" ++
    "  c ← Elab.lookupOp \"Probe.U0.rec\";\n" ++
    "  d ← Elab.lookupOp \"Probe.F\";\n" ++
    "  e ← Elab.lookupOp \"Probe.F.ft\";\n" ++
    "  f ← Elab.lookupOp \"Probe.F.recN\";\n" ++
    "  g ← Elab.lookupOp \"Probe.u0\";\n" ++
    "  h ← Elab.lookupOp \"Probe.f0\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz Type 0/forall inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.U0 : Type 0 where\n  | mk (n : Nat)"
  let c2 ← parse "def Probe.u0 : Probe.U0 := Probe.U0.mk 7"
  let c3 ← parse "inductive Probe.F : forall (b : Bool), Type where\n  | ft : Probe.F .true"
  let c4 ← parse "def Probe.f0 : Probe.F .true := Probe.F.ft"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected Type 0/forall messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz Type 0/forall reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz Type 0/forall reader returned {v.tag?}")

/-- A namespaced `private inductive` (rewritten to its kernel private name by
`elabSimplePrivateType`) and an observation-less coinductive both elaborate through the
Wiz loop without host command callbacks. -/
def checkWizPrivateInductiveAndEmptyCoinductiveLoop : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz private/empty coinductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "private inductive Probe.Color where\n  | red\n  | blue\n  | wrap (c : Probe.Color)"
  let c2 ← parse "coinductive Probe.Empty where"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  let e := st.toCommandEnv
  let base := { e with module := "PrivLoop", globals := { e.globals with module := "PrivLoop", namespacePrefix := "NS" } }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected private/empty messages: {repr hs.messages}")
      let color := "_private.PrivLoop._0.NS.Probe.Color"
      check (hs.base.globals.contains color) "private inductive missing"
      check (hs.base.globals.contains (String.append color ".wrap"))
        "private inductive constructor missing"
      check (!hs.base.globals.contains "NS.Probe.Color") "public private inductive leaked"
      checkEq (some "PrivLoop") hs.base.globals.privates[color]?
      check (hs.base.globals.contains "NS.Probe.Empty") "empty coinductive type missing"
      check (hs.base.globals.contains "NS.Probe.Empty.mk") "empty coinductive constructor missing"
      check (hs.base.globals.contains "NS.Probe.Empty.desc") "empty coinductive description missing"
      match hs.base.coinductives.find? (·.1 == "NS.Probe.Empty") with
      | some (_, obs) => check obs.isEmpty s!"unexpected empty coinductive obs: {repr obs}"
      | none => throw (IO.userError "empty coinductive registry entry missing")
    | .nat n => throw (IO.userError s!"wiz private/empty reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz private/empty reader returned {v.tag?}")

/-- Wiz expands a mutual inductive block into a joint indexed family with member
wrappers, namable constructors (`Probe.A.a1`), and pattern matching. -/
def checkWizMutualInductiveCommand : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.A\";\n" ++
    "  b ← Elab.lookupOp \"Probe.A.a0\";\n" ++
    "  c ← Elab.lookupOp \"Probe.A.a1\";\n" ++
    "  d ← Elab.lookupOp \"Probe.B\";\n" ++
    "  e ← Elab.lookupOp \"Probe.B.b0\";\n" ++
    "  f ← Elab.lookupOp \"Probe.mkA\";\n" ++
    "  g ← Elab.lookupOp \"Probe.isA0\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.A where\n  | a0\n  | a1 (b : Probe.B)\ninductive Probe.B where\n  | b0\nend"
  let c2 ← parse "def Probe.mkA : Probe.A := Probe.A.a1 Probe.B.b0"
  let c3 ← parse "def Probe.isA0 (a : Probe.A) : Nat :=\n  match a with\n  | .a0 => 1\n  | .a1 _ => 0"
  let c4 ← parse "#reduce Probe.isA0 (Probe.A.a1 Probe.B.b0)"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.messages.length == 1) s!"unexpected mutual inductive messages: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "0") s!"mutual reduction message missing: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz mutual inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual inductive reader returned {v.tag?}")

/-- Wiz expands parameterized mutual inductives and runs a deriving clause declared on
mutual members against the joint family. -/
def checkWizMutualInductiveParamsDeriving : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.d : Deriver := fun n => TacticM.bind (TacticM.trace \"derivedMutual\") (fun _ => MacroM.pure .nil)\n" ++
    "attribute [deriver Probe.My] Probe.d\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  a ← Elab.lookupOp \"Probe.Tree\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Forest\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Tree.leaf\";\n" ++
    "  d ← Elab.lookupOp \"Probe.Forest.fcons\";\n" ++
    "  e ← Elab.lookupOp \"Probe.tree0\";\n" ++
    "  f ← Elab.lookupOp \"Probe.treeLeaf\";\n" ++
    "  g ← Elab.lookupOp \"Probe.DA\";\n" ++
    "  h ← Elab.lookupOp \"Probe.DB\";\n" ++
    "  i ← Elab.lookupOp \"Probe.Tree_Forest.rec\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz parameterized mutual source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.Tree (A : Type) where\n  | leaf (a : A)\n  | node (f : Probe.Forest A)\ninductive Probe.Forest (A : Type) where\n  | fnil\n  | fcons (t : Probe.Tree A) (f : Probe.Forest A)\nend"
  let c2 ← parse "def Probe.tree0 : Probe.Tree Nat :=\n  Probe.Tree.node (Probe.Forest.fcons (Probe.Tree.leaf 7) Probe.Forest.fnil)"
  let c3 ← parse "def Probe.treeLeaf (t : Probe.Tree Nat) : Nat :=\n  match t with\n  | .leaf a => a\n  | .node _ => 0"
  let c4 ← parse "mutual\ninductive Probe.DA where\n  | da\n  deriving Probe.My\ninductive Probe.DB where\n  | db\n  deriving Probe.My\nend"
  let c5 ← parse "#reduce Probe.treeLeaf Probe.tree0"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4) c5
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.messages.all fun m => m.1 != "error") s!"unexpected mutual inductive errors: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "derivedMutual") s!"mutual deriving trace missing: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "0") s!"mutual reduction missing: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz parameterized mutual reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz parameterized mutual reader returned {v.tag?}")

/-- Wiz handles a structurally recursive single arrow-style equation definition
without host callbacks. -/
def checkWizRecursiveDefEqns : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.step\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive defEqns source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let chars := "def Probe.step : Nat → Nat\n  | .zero => 0\n  | .succ k => Probe.step k".toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse recursive defEqns: {e.render "def Probe.step"}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected recursive defEqns messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz recursive defEqns reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive defEqns reader returned {v.tag?}")

/-- Wiz handles a recursive equation definition with an explicit binder. -/
def checkWizRecursiveDefEqnsBinder : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.stepE\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive binder defEqns source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let chars := "def Probe.stepE (n : Nat) : Nat\n  | .zero => 0\n  | .succ k => Probe.stepE k".toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse recursive binder defEqns: {e.render "def Probe.stepE"}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected recursive binder defEqns messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz recursive binder defEqns reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive binder defEqns reader returned {v.tag?}")

/-- Wiz handles a recursive plain `def` with a match body without host callbacks. -/
def checkWizRecursiveDefMatch : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.stepM\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive match def source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let chars := "def Probe.stepM (n : Nat) : Nat := match n with | .zero => 0 | .succ k => Probe.stepM k".toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse recursive match def: {e.render "def Probe.stepM"}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected recursive match def messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz recursive match def reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive match def reader returned {v.tag?}")

/-- Wiz elaborates Prop inductives with the propositional μ flag and Prop-only
recursor shapes without host command callbacks. -/
def checkWizPropInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.P\";\n" ++
    "  b ← Elab.lookupOp \"Probe.P.mk\";\n" ++
    "  c ← Elab.lookupOp \"Probe.P.rec\";\n" ++
    "  d ← Elab.lookupOp \"Probe.P0\";\n" ++
    "  e ← Elab.lookupOp \"Probe.P0.rec\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz Prop inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.P : Prop where\n  | mk (n : Nat)"
  let c2 ← parse "inductive Probe.P0 : Prop where"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected Prop inductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz Prop inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz Prop inductive reader returned {v.tag?}")

/-- Wiz expands a mutual block of inductive propositions into a Prop family. -/
def checkWizPropMutualInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.Even\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Even.zero\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Even.succ\";\n" ++
    "  d ← Elab.lookupOp \"Probe.Odd\";\n" ++
    "  e ← Elab.lookupOp \"Probe.Odd.succ\";\n" ++
    "  f ← Elab.lookupOp \"Probe.Even_Odd.rec\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz Prop mutual source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let chars := "mutual\ninductive Probe.Even : Prop where\n  | zero\n  | succ (n : Probe.Odd)\ninductive Probe.Odd : Prop where\n  | succ (n : Probe.Even)\nend".toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse Prop mutual inductive: {e.render "mutual"}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected Prop mutual inductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz Prop mutual reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz Prop mutual reader returned {v.tag?}")

/-- Wiz elaborates universe-polymorphic inductives whose fields live at the
result level without host callbacks. -/
def checkWizUniverseInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.Box\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Box.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Box.mk\";\n" ++
    "  d ← Elab.lookupOp \"Probe.Box.rec\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz universe inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let chars := "inductive Probe.Box.{u} (A : Type u) : Type u where\n  | mk (a : A)".toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse universe inductive: {e.render "inductive Probe.Box"}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected universe inductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz universe inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz universe inductive reader returned {v.tag?}")

/-- Wiz elaborates a universe-polymorphic inductive whose nonrecursive field lives in a
smaller universe by lifting the field to the descriptor level. -/
def checkWizUniverseInductiveLiftedField : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.Lift\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Lift.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Lift.mk\";\n" ++
    "  d ← Elab.lookupOp \"Probe.Lift.rec\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz universe lifted source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let chars := "inductive Probe.Lift.{u} : Type u where\n  | mk (n : Nat)".toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse universe lifted inductive: {e.render "inductive Probe.Lift"}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected universe lifted messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz universe lifted reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz universe lifted reader returned {v.tag?}")

/-- Wiz elaborates a recursive universe-polymorphic inductive with explicit
universe levels on generated references and a lifted smaller field. -/
def checkWizUniverseInductiveRecursive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.LList\";\n" ++
    "  b ← Elab.lookupOp \"Probe.LList.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.LList.nil\";\n" ++
    "  d ← Elab.lookupOp \"Probe.LList.cons\";\n" ++
    "  e ← Elab.lookupOp \"Probe.LList.rec\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive universe source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let chars := "inductive Probe.LList.{u} (A : Type u) : Type u where\n  | nil\n  | cons (a : A) (n : Nat) (as : Probe.LList A)".toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse recursive universe inductive: {e.render "inductive Probe.LList"}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected recursive universe messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz recursive universe reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive universe reader returned {v.tag?}")

/-- Wiz elaborates a universe-polymorphic indexed inductive (`Nat → Type u`). -/
def checkWizUniverseIndexedInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.UVec\";\n" ++
    "  b ← Elab.lookupOp \"Probe.UVec.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.UVec.nil\";\n" ++
    "  d ← Elab.lookupOp \"Probe.UVec.cons\";\n" ++
    "  e ← Elab.lookupOp \"Probe.UVec.rec\";\n" ++
    "  f ← Elab.lookupOp \"Probe.UVec.casesOnN\";\n" ++
    "  g ← Elab.lookupOp \"Probe.UVec.recN\";\n" ++
    "  h ← Elab.lookupOp \"Probe.uv0\";\n" ++
    "  i ← Elab.lookupOp \"Probe.uv1\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz universe indexed source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.UVec.{u} (A : Type u) : Nat → Type u where\n  | nil : Probe.UVec A 0\n  | cons (n : Nat) (a : A) (xs : Probe.UVec A n) : Probe.UVec A (Nat.succ n)"
  let c2 ← parse "def Probe.uv0 : Probe.UVec Nat 0 := Probe.UVec.nil"
  let c3 ← parse "def Probe.uv1 : Probe.UVec Nat (Nat.succ 0) :=\n  Probe.UVec.cons 0 7 Probe.uv0"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected universe indexed messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz universe indexed reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz universe indexed reader returned {v.tag?}")

/-- Wiz elaborates a parameterized Prop inductive with a proof field. -/
def checkWizParameterizedPropInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.All\";\n" ++
    "  b ← Elab.lookupOp \"Probe.All.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.All.intro\";\n" ++
    "  d ← Elab.lookupOp \"Probe.All.rec\";\n" ++
    "  e ← Elab.lookupOp \"Probe.allIntro\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz parameterized Prop source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.All (A : Type) (P : A → Prop) : Prop where\n  | intro (a : A) (h : P a)"
  let c2 ← parse "def Probe.allIntro (A : Type) (P : A → Prop) (a : A) (h : P a) : Probe.All A P :=\n  Probe.All.intro a h"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected parameterized Prop messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz parameterized Prop reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz parameterized Prop reader returned {v.tag?}")

/-- Wiz elaborates an indexed Prop inductive with a constructor index equation. -/
def checkWizIndexedPropInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.At\";\n" ++
    "  b ← Elab.lookupOp \"Probe.At.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.At.zero\";\n" ++
    "  d ← Elab.lookupOp \"Probe.At.rec\";\n" ++
    "  e ← Elab.lookupOp \"Probe.At.recN\";\n" ++
    "  f ← Elab.lookupOp \"Probe.at0\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz indexed Prop source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.At : Nat → Prop where\n  | zero : Probe.At 0"
  let c2 ← parse "def Probe.at0 : Probe.At 0 := Probe.At.zero"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected indexed Prop messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz indexed Prop reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz indexed Prop reader returned {v.tag?}")

/-- Wiz elaborates a universe-polymorphic coinductive with a lifted smaller observation. -/
def checkWizUniverseCoinductiveLiftedField : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.S\";\n" ++
    "  b ← Elab.lookupOp \"Probe.S.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.S.hd\";\n" ++
    "  d ← Elab.lookupOp \"Probe.S.tl\";\n" ++
    "  e ← Elab.lookupOp \"Probe.S.count\";\n" ++
    "  f ← Elab.lookupOp \"Probe.S.mk\";\n" ++
    "  g ← Elab.lookupOp \"Probe.getCount\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz coinductive lifted source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.S.{u} (A : Type u) : Type u where\n  hd : A\n  tl : Probe.S A\n  count : Nat"
  let c2 ← parse "def Probe.getCount.{u} {A : Type u} (s : Probe.S A) : Nat := Probe.S.count s"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected coinductive lifted messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz coinductive lifted reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz coinductive lifted reader returned {v.tag?}")

/-- Wiz elaborates universe-polymorphic mutual inductive blocks and constructor values. -/
def checkWizUniverseMutualInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.KEven\";\n" ++
    "  b ← Elab.lookupOp \"Probe.KOdd\";\n" ++
    "  c ← Elab.lookupOp \"Probe.KEven.evenZero\";\n" ++
    "  d ← Elab.lookupOp \"Probe.KEven.evenSucc\";\n" ++
    "  e ← Elab.lookupOp \"Probe.KOdd.oddSucc\";\n" ++
    "  f ← Elab.lookupOp \"Probe.e0\";\n" ++
    "  g ← Elab.lookupOp \"Probe.o0\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz universe mutual source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.KEven.{u} (A : Type u) : Type u where\n  | evenZero (n : Nat) : Probe.KEven A\n  | evenSucc (o : Probe.KOdd A) : Probe.KEven A\ninductive Probe.KOdd.{u} (A : Type u) : Type u where\n  | oddSucc (e : Probe.KEven A) : Probe.KOdd A\nend"
  let c2 ← parse "def Probe.e0.{u} {A : Type u} : Probe.KEven A :=\n  Probe.KEven.evenZero 7"
  let c3 ← parse "def Probe.o0.{u} {A : Type u} : Probe.KOdd A :=\n  Probe.KOdd.oddSucc Probe.e0"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected universe mutual messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz universe mutual reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz universe mutual reader returned {v.tag?}")

/-- Wiz elaborates a universe-polymorphic coinductive with an unused high-universe parameter. -/
def checkWizUniverseCoinductivePhantom : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.UPh\";\n" ++
    "  b ← Elab.lookupOp \"Probe.UPh.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.UPh.n\";\n" ++
    "  d ← Elab.lookupOp \"Probe.UPh.mk\";\n" ++
    "  e ← Elab.lookupOp \"Probe.uphCount\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz coinductive phantom source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.UPh.{u} (A : Type u) : Type where\n  n : Nat"
  let c2 ← parse "def Probe.uphCount.{u} (A : Type u) (s : Probe.UPh A) : Nat := Probe.UPh.n s"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected coinductive phantom messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz coinductive phantom reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz coinductive phantom reader returned {v.tag?}")

/-- Wiz elaborates a universe-polymorphic structure with an unused high-universe parameter. -/
def checkWizUniverseStructurePhantom : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.SPh\";\n" ++
    "  b ← Elab.lookupOp \"Probe.SPh.mk\";\n" ++
    "  c ← Elab.lookupOp \"Probe.SPh.n\";\n" ++
    "  d ← Elab.lookupOp \"Probe.sphVal\";\n" ++
    "  e ← Elab.lookupOp \"Probe.sphN\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz universe structure phantom source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.SPh.{u} (A : Type u) : Type where\n  n : Nat"
  let c2 ← parse "def Probe.sphVal.{u} (A : Type u) : Probe.SPh A :=\n  Probe.SPh.mk 7"
  let c3 ← parse "def Probe.sphN.{u} (A : Type u) (s : Probe.SPh A) : Nat :=\n  Probe.SPh.n s"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected universe structure phantom messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz universe structure phantom reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz universe structure phantom reader returned {v.tag?}")

/-- Wiz elaborates a mutually indexed inductive block and its constructor values. -/
def checkWizIndexedMutualInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.MEven\";\n" ++
    "  b ← Elab.lookupOp \"Probe.MOdd\";\n" ++
    "  c ← Elab.lookupOp \"Probe.MEven.mzero\";\n" ++
    "  d ← Elab.lookupOp \"Probe.MEven.mEvenSucc\";\n" ++
    "  e ← Elab.lookupOp \"Probe.MOdd.mOddSucc\";\n" ++
    "  f ← Elab.lookupOp \"Probe.me0\";\n" ++
    "  g ← Elab.lookupOp \"Probe.mo1\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz indexed mutual source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.MEven : Nat → Type where\n  | mzero : Probe.MEven 0\n  | mEvenSucc (n : Nat) (o : Probe.MOdd n) : Probe.MEven (Nat.succ n)\ninductive Probe.MOdd : Nat → Type where\n  | mOddSucc (n : Nat) (e : Probe.MEven n) : Probe.MOdd (Nat.succ n)\nend"
  let c2 ← parse "def Probe.me0 : Probe.MEven 0 := Probe.MEven.mzero"
  let c3 ← parse "def Probe.mo1 : Probe.MOdd (Nat.succ 0) :=\n  Probe.MOdd.mOddSucc 0 Probe.me0"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected indexed mutual messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz indexed mutual reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz indexed mutual reader returned {v.tag?}")

/-- Wiz elaborates a two-universe-parameter inductive at `max u v` with lifted fields. -/
def checkWizMaxUniverseInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.Prodm\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Prodm.desc\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Prodm.mk\";\n" ++
    "  d ← Elab.lookupOp \"Probe.Prodm.rec\";\n" ++
    "  e ← Elab.lookupOp \"Probe.prodm0\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz max universe source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.Prodm.{u, v} (A : Type u) (B : Type v) : Type (max u v) where\n  | mk (a : A) (b : B)"
  let c2 ← parse "def Probe.prodm0.{u} (A : Type u) (a : A) : Probe.Prodm A Nat :=\n  Probe.Prodm.mk a 7"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected max universe messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz max universe reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz max universe reader returned {v.tag?}")

/-- Wiz elaborates infinitary recursive fields, lifting smaller-domined branches. -/
def checkWizInfinitaryInductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.T3\";\n" ++
    "  b ← Elab.lookupOp \"Probe.T3.leaf\";\n" ++
    "  c ← Elab.lookupOp \"Probe.T3.node\";\n" ++
    "  d ← Elab.lookupOp \"Probe.T3.desc\";\n" ++
    "  e ← Elab.lookupOp \"Probe.T3.rec\";\n" ++
    "  f ← Elab.lookupOp \"Probe.Tr\";\n" ++
    "  g ← Elab.lookupOp \"Probe.Tr.node\";\n" ++
    "  h ← Elab.lookupOp \"Probe.tr0\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz infinitary source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.T3 : Type 1 where\n  | leaf\n  | node (f : Nat → Probe.T3)"
  let c2 ← parse "inductive Probe.Tr : Type 1 where\n  | leaf\n  | node (T : Type) (f : T → Probe.Tr)"
  let c3 ← parse "def Probe.tr0 : Probe.Tr :=\n  Probe.Tr.node Nat (fun _ => Probe.Tr.leaf)"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected infinitary messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz infinitary reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz infinitary reader returned {v.tag?}")

/-- Wiz elaborates non-recursive copattern definitions by ordering observations. -/
def checkWizCopatternCocon : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.Two\";\n" ++
    "  b ← Elab.lookupOp \"Probe.two0\";\n" ++
    "  c ← Elab.lookupOp \"Probe.twoA\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz copattern source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.Two where\n  a : Nat\n  b : True\n  c : Nat"
  let c2 ← parse "def Probe.two0 : Probe.Two\n  | .c => 7\n  | .b => ()\n  | .a => 4"
  let c3 ← parse "def Probe.twoA : Nat := Probe.Two.a Probe.two0"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected copattern messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz copattern reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz copattern reader returned {v.tag?}")

/-- Wiz elaborates parametric/binder copattern definitions through `T.mk`. -/
def checkWizCopatternParams : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.Stream\";\n" ++
    "  b ← Elab.lookupOp \"Probe.cons\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz copattern params source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.Stream (A : Type) where\n  head : A\n  tl : Probe.Stream A"
  let c2 ← parse "def Probe.cons (A : Type) (a : A) (s : Probe.Stream A) : Probe.Stream A\n  | .tl => s\n  | .head => a"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected copattern params messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz copattern params reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz copattern params reader returned {v.tag?}")

/-- Wiz elaborates a simple recursive copattern definition to `coit`. -/
def checkWizRecursiveCopattern : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.R\";\n" ++
    "  b ← Elab.lookupOp \"Probe.rs\";\n" ++
    "  c ← Elab.lookupOp \"Probe.rsHd\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive copattern source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.R where\n  hd : Nat\n  ok : True\n  tl : Probe.R"
  let c2 ← parse "def Probe.rs : Probe.R\n  | .tl => Probe.rs\n  | .ok => ()\n  | .hd => 3"
  let c3 ← parse "def Probe.rsHd : Nat := Probe.R.hd Probe.rs"
  let c4 ← parse "#reduce Probe.rsHd"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.messages.length == 1) s!"unexpected recursive copattern messages: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "3") s!"recursive copattern reduction missing: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz recursive copattern reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive copattern reader returned {v.tag?}")

/-- Wiz compiles recursive copattern definitions with explicit binders to `coit`. -/
def checkWizRecursiveCopatternBinders : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.Str\";\n" ++
    "  b ← Elab.lookupOp \"Probe.s0\";\n" ++
    "  c ← Elab.lookupOp \"Probe.add\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive copattern binders source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.Str where\n  hd : Nat\n  tl : Probe.Str"
  let c2 ← parse "def Probe.s0 : Probe.Str\n  | .hd => 1\n  | .tl => Probe.s0"
  let c3 ← parse "def Probe.add (k : Nat) (s : Probe.Str) : Probe.Str\n  | .hd => k\n  | .tl => Probe.add k s"
  let c4 ← parse "#reduce Probe.Str.hd (Probe.add 5 Probe.s0)"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.messages.length == 1) s!"unexpected recursive copattern binders messages: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "5") s!"recursive copattern binders reduction missing: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz recursive copattern binders reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive copattern binders reader returned {v.tag?}")

/-- Wiz compiles parameterized recursive copattern definitions to `coit`. -/
def checkWizRecursiveCopatternParams : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.PStr\";\n" ++
    "  b ← Elab.lookupOp \"Probe.rep\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive copattern params source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.PStr (A : Type) where\n  hd : A\n  tl : Probe.PStr A"
  let c2 ← parse "def Probe.rep {A : Type} (a : A) : Probe.PStr A\n  | .hd => a\n  | .tl => Probe.rep a"
  let c3 ← parse "#reduce Probe.PStr.hd (Probe.rep 7)"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.messages.length == 1) s!"unexpected recursive copattern params messages: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "7") s!"recursive copattern params reduction missing: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz recursive copattern params reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive copattern params reader returned {v.tag?}")

/-- Wiz compiles universe-polymorphic recursive copattern definitions to `coit`. -/
def checkWizRecursiveCopatternUniverse : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.US\";\n" ++
    "  b ← Elab.lookupOp \"Probe.urep\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive copattern universe source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.US.{u} (A : Type u) : Type u where\n  hd : A\n  ok : True\n  tl : Probe.US A"
  let c2 ← parse "def Probe.urep.{u} {A : Type u} (a : A) : Probe.US A\n  | .hd => a\n  | .ok => ()\n  | .tl => Probe.urep a"
  let c3 ← parse "#reduce Probe.US.hd (Probe.urep 8)"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.messages.length == 1) s!"unexpected recursive copattern universe messages: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "8") s!"recursive copattern universe reduction missing: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz recursive copattern universe reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive copattern universe reader returned {v.tag?}")

/-- Wiz compiles a multi-binder recursive copattern with observation projections. -/
def checkWizRecursiveCopatternMealy : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.CStr\";\n" ++
    "  b ← Elab.lookupOp \"Probe.seed\";\n" ++
    "  c ← Elab.lookupOp \"Probe.cmealy\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive copattern mealy source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.CStr (A : Type) where\n  hd : A\n  tl : Probe.CStr A"
  let c2 ← parse "def Probe.seed : Probe.CStr Nat\n  | .hd => 0\n  | .tl => Probe.seed"
  let c3 ← parse "def Probe.cmealy {S : Type} (f : S → S) (st : S) (s : Probe.CStr S) : Probe.CStr S\n  | .hd => f st\n  | .tl => Probe.cmealy f (f st) s.tl"
  let c4 ← parse "#reduce Probe.CStr.hd (Probe.cmealy (fun n => n) 5 Probe.seed)"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.messages.length == 1) s!"unexpected recursive copattern mealy messages: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "5") s!"recursive copattern mealy reduction missing: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz recursive copattern mealy reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive copattern mealy reader returned {v.tag?}")

/-- Wiz compiles a sized non-recursive copattern definition to `cocon`. -/
def checkWizSizedCopatternCocon : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.Sz\";\n" ++
    "  b ← Elab.lookupOp \"Probe.szSeed\";\n" ++
    "  c ← Elab.lookupOp \"Probe.szReg\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz sized copattern source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.Sz where\n  hd : Nat\n  tl : Probe.Sz"
  let c2 ← parse "def Probe.szSeed : Probe.Sz\n  | .hd => 0\n  | .tl => Probe.szSeed"
  let c3 ← parse "def Probe.szReg {i : Size} (a : Nat) (s : (Probe.Sz)^i) : (Probe.Sz)^(↑i)\n  | .hd => a\n  | .tl => s"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected sized copattern messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz sized copattern reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz sized copattern reader returned {v.tag?}")

/-- Wiz compiles a size-preserving recursive copattern definition to `scofix`
with observation projections and recursive state updates. -/
def checkWizSizedRecursiveCopattern : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  a ← Elab.lookupOp \"Probe.SR\";\n" ++
    "  b ← Elab.lookupOp \"Probe.srSeed\";\n" ++
    "  c ← Elab.lookupOp \"Probe.incr\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz sized recursive copattern source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.SR (A : Type) where\n  hd : A\n  tl : Probe.SR A"
  let c2 ← parse "def Probe.srSeed : Probe.SR Nat\n  | .hd => 4\n  | .tl => Probe.srSeed"
  let c3 ← parse "def Probe.incr {A : Type} {i : Size} (f : A → A) (a : A) (s : (Probe.SR A)^i) : (Probe.SR A)^i\n  | .hd => f a\n  | .tl => Probe.incr f (f a) s.tl"
  let c4 ← parse "#reduce Probe.SR.hd (Probe.incr (i := ∞) (fun n => Nat.succ n) 4 Probe.srSeed)"
  let c5 ← parse "#reduce Probe.SR.hd (Probe.SR.tl (Probe.incr (i := ∞) (fun n => Nat.succ n) 4 Probe.srSeed))"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4) c5
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.messages.length == 2) s!"unexpected sized recursive copattern messages: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "5") s!"sized recursive copattern head missing: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "6") s!"sized recursive copattern tail missing: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz sized recursive copattern reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz sized recursive copattern reader returned {v.tag?}")

/-- Wiz compiles sized recursive and non-recursive copattern definitions for a
coinductive with a phantom parameter (descriptor index arrows to Unit). -/
def checkWizSizedPhantomCopattern : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  a ← Elab.lookupOp \"Probe.PhS\";\n" ++
    "  b ← Elab.lookupOp \"Probe.phSeed\";\n" ++
    "  c ← Elab.lookupOp \"Probe.phS\";\n" ++
    "  d ← Elab.lookupOp \"Probe.phReg\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz sized phantom copattern source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.PhS (A : Type) where\n  hd : Nat\n  tl : Probe.PhS A"
  let c2 ← parse "def Probe.phSeed : Probe.PhS Nat\n  | .hd => 4\n  | .tl => Probe.phSeed"
  let c3 ← parse "def Probe.phS {A : Type} {i : Size} (k : Nat) (s : (Probe.PhS A)^i) : (Probe.PhS A)^i\n  | .hd => k\n  | .tl => Probe.phS (Nat.succ k) s.tl"
  let c4 ← parse "#reduce Probe.PhS.hd (Probe.phS (i := ∞) 5 Probe.phSeed)"
  let c5 ← parse "#reduce Probe.PhS.hd (Probe.PhS.tl (Probe.phS (i := ∞) 5 Probe.phSeed))"
  let c6 ← parse "def Probe.phReg {A : Type} {i : Size} (k : Nat) (s : (Probe.PhS A)^i) : (Probe.PhS A)^(↑i)\n  | .hd => k\n  | .tl => s"
  let c7 ← parse "#reduce Probe.PhS.hd (Probe.phReg (i := ∞) 7 Probe.phSeed)"
  let c8 ← parse "#reduce Probe.PhS.hd (Probe.PhS.tl (Probe.phReg (i := ∞) 7 Probe.phSeed))"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3) c4) c5) c6) c7) c8
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.messages.length == 4) s!"unexpected sized phantom copattern messages: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "5") s!"sized phantom copattern head missing: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "6") s!"sized phantom copattern tail missing: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "7") s!"sized phantom coconstructor head missing: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "4") s!"sized phantom coconstructor tail missing: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz sized phantom copattern reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz sized phantom copattern reader returned {v.tag?}")

/-- Wiz reports sized copattern errors itself: same-size recursive calls and
non-recursive variable-size constructions. -/
def checkWizSizedCopatternErrors : IO Unit := do
  let src := "import Elab\n" ++
    "coinductive Probe.ESz where\n  hd : Nat\n  tl : Probe.ESz\n" ++
    "coinductive Probe.EC where\n  hd : Nat\n  tl : Probe.EC\n" ++
    "coinductive Probe.ESz2 where\n  hd : Nat\n  tl : Probe.ESz2\n" ++
    "coinductive Probe.EC2 where\n  hd : Nat\n  tl : Probe.EC2\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz sized copattern error source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.badSame {i : Size} (s : (Probe.ESz)^i) : (Probe.ESz)^i\n  | .hd => 0\n  | .tl => Probe.badSame s"
  let c2 ← parse "def Probe.badReg {i : Size} (a : Nat) (s : (Probe.EC)^i) : (Probe.EC)^i\n  | .hd => a\n  | .tl => s"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "type mismatch: the recursive call must be at the predecessor size, not the body size (a combinational loop)" m1
        checkEq "a copattern definition builds a value of size ↑s or ∞, not i" m2
      | _ => throw (IO.userError s!"unexpected sized copattern error messages: {repr hs.messages}")
      check (!hs.base.globals.contains "Probe.badSame") "badSame was declared"
      check (!hs.base.globals.contains "Probe.badReg") "badReg was declared"
    | .nat n => throw (IO.userError s!"wiz sized copattern error reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz sized copattern error reader returned {v.tag?}")

/-- Wiz compiles an unsized recursive copattern definition on a phantom-parameter
coinductive, emitting the refl index equation in the coit payload. -/
def checkWizUnsizedPhantomCopattern : IO Unit := do
  let src := "import Elab\n" ++
    "coinductive Probe.PhU (A : Type) where\n  hd : Nat\n  tl : Probe.PhU A\n" ++
    "def Probe.phUSeed : Probe.PhU Nat\n  | .hd => 4\n  | .tl => Probe.phUSeed\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.phCo\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 12\n" ++
    "  | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz unsized phantom source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.phCo {A : Type} (k : Nat) (s : Probe.PhU A) : Probe.PhU A\n  | .hd => k\n  | .tl => Probe.phCo (Nat.succ k) s"
  let c2 ← parse "#reduce Probe.PhU.hd (Probe.phCo 5 Probe.phUSeed)"
  let c3 ← parse "#reduce Probe.PhU.hd (Probe.PhU.tl (Probe.phCo 5 Probe.phUSeed))"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.messages.length == 2) s!"unexpected unsized phantom messages: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "5") s!"unsized phantom head missing: {repr hs.messages}"
      check (hs.messages.any fun m => m.2 == "6") s!"unsized phantom tail missing: {repr hs.messages}"
    | .nat n => throw (IO.userError s!"wiz unsized phantom reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz unsized phantom reader returned {v.tag?}")

/-- Wiz infers the universe signature of an `inductive` written without `: Type l`,
matching the host: field types above `Type` raise the inferred level, including
dependent fields, recursive fields, and infinitary domains, and universe-polymorphic
declarations infer `Type (u + 1)`. -/
def checkWizInferredInductiveSignature : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  Elab.elabCommand c10;\n" ++
    "  a ← Elab.lookupOp \"Probe.Box\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Box.box\";\n" ++
    "  c ← Elab.lookupOp \"Probe.Box.desc\";\n" ++
    "  d ← Elab.lookupOp \"Probe.boxNat\";\n" ++
    "  e ← Elab.lookupOp \"Probe.Sigma\";\n" ++
    "  f ← Elab.lookupOp \"Probe.Sigma.mk\";\n" ++
    "  g ← Elab.lookupOp \"Probe.sigmaVal\";\n" ++
    "  h ← Elab.lookupOp \"Probe.Wrap\";\n" ++
    "  i ← Elab.lookupOp \"Probe.wrapVal\";\n" ++
    "  j ← Elab.lookupOp \"Probe.IH\";\n" ++
    "  k ← Elab.lookupOp \"Probe.ihVal\";\n" ++
    "  l ← Elab.lookupOp \"Probe.UPoly\";\n" ++
    "  m ← Elab.lookupOp \"Probe.upolyVal\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => match j with\n" ++
    "                    | .none => Elab.HostM.pure 19\n" ++
    "                    | .some _ => match k with\n" ++
    "                      | .none => Elab.HostM.pure 20\n" ++
    "                      | .some _ => match l with\n" ++
    "                        | .none => Elab.HostM.pure 21\n" ++
    "                        | .some _ => match m with\n" ++
    "                          | .none => Elab.HostM.pure 22\n" ++
    "                          | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inferred inductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.Box where\n  | box (A : Type)"
  let c2 ← parse "def Probe.boxNat : Probe.Box := Probe.Box.box Nat"
  let c3 ← parse "inductive Probe.Sigma where\n  | mk (A : Type) (a : A)"
  let c4 ← parse "def Probe.sigmaVal : Probe.Sigma := Probe.Sigma.mk Nat 7"
  let c5 ← parse "inductive Probe.Wrap where\n  | empty\n  | wrap (A : Type) (w : Probe.Wrap)"
  let c6 ← parse "def Probe.wrapVal : Probe.Wrap := Probe.Wrap.wrap Nat Probe.Wrap.empty"
  let c7 ← parse "inductive Probe.IH where\n  | leaf\n  | node (H : Type) (f : H → Probe.IH)"
  let c8 ← parse "def Probe.ihVal : Probe.IH := Probe.IH.node Bool (fun _ => Probe.IH.leaf)"
  let c9 ← parse "inductive Probe.UPoly.{u} where\n  | up (A : Type u)"
  let c10 ← parse "def Probe.upolyVal.{u} (A : Type u) : Probe.UPoly.{u} := Probe.UPoly.up.{u} A"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected inferred inductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz inferred inductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inferred inductive reader returned {v.tag?}")

/-- Wiz handles instance-implicit binders in type declaration parameters and
inductive constructor fields, including omitted instance-binder names. -/
def checkWizInstanceBinderDecls : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  a ← Elab.lookupOp \"Probe.SInst\";\n" ++
    "  b ← Elab.lookupOp \"Probe.SInst.mk\";\n" ++
    "  c ← Elab.lookupOp \"Probe.SInst.x\";\n" ++
    "  d ← Elab.lookupOp \"Probe.SAnon\";\n" ++
    "  e ← Elab.lookupOp \"Probe.CInst.val\";\n" ++
    "  f ← Elab.lookupOp \"Probe.CoInst.hd\";\n" ++
    "  g ← Elab.lookupOp \"Probe.IInst.mk\";\n" ++
    "  h ← Elab.lookupOp \"Probe.IField.mk\";\n" ++
    "  i ← Elab.lookupOp \"Probe.IField.desc\";\n" ++
    "  j ← Elab.lookupOp \"Probe.instFn\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => match j with\n" ++
    "                    | .none => Elab.HostM.pure 19\n" ++
    "                    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz instance binder source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.SInst [C : Type] where\n  x : C"
  let c2 ← parse "structure Probe.SAnon [Type] where\n  x : Nat"
  let c3 ← parse "class Probe.CInst [A : Type] where\n  val : A"
  let c4 ← parse "coinductive Probe.CoInst [A : Type] where\n  hd : A"
  let c5 ← parse "inductive Probe.IInst [A : Type] where\n  | mk (a : A)"
  let c6 ← parse "inductive Probe.IField where\n  | mk [C : Type] (x : C)"
  let c7 ← parse "def Probe.instFn [A : Type] (x : A) : A := x"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected instance binder messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz instance binder reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz instance binder reader returned {v.tag?}")

/-- Wiz handles instance-implicit binders in mutual inductive parameters and
mutual definition members, including instance-implicit mutual indices. -/
def checkWizMutualInstanceBinders : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.MA\";\n" ++
    "  b ← Elab.lookupOp \"Probe.MB\";\n" ++
    "  c ← Elab.lookupOp \"Probe.MA.ma\";\n" ++
    "  d ← Elab.lookupOp \"Probe.MB.mb\";\n" ++
    "  e ← Elab.lookupOp \"Probe.mid1\";\n" ++
    "  f ← Elab.lookupOp \"Probe.mid2\";\n" ++
    "  g ← Elab.lookupOp \"Probe.IA\";\n" ++
    "  h ← Elab.lookupOp \"Probe.IB\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual instance binder source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.MA [T : Type] where\n  | ma\ninductive Probe.MB [T : Type] where\n  | mb (a : Probe.MA T)\nend"
  let c2 ← parse "mutual\ndef Probe.mid1 [T : Type] (x : T) : T := x\ndef Probe.mid2 [T : Type] (x : T) : T := x\nend"
  let c3 ← parse "mutual\ninductive Probe.IA : [Nat] → Type where\n  | ia : Probe.IA 0\ninductive Probe.IB : [Nat] → Type where\n  | ib : Probe.IB 0\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected mutual instance binder messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz mutual instance binder reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual instance binder reader returned {v.tag?}")

/-- Wiz handles instance-implicit binders in a single inductive type's index
signature, including an explicit `@` constructor target and value. -/
def checkWizInductiveInstanceIndexBinder : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.SI\";\n" ++
    "  b ← Elab.lookupOp \"Probe.SI.si\";\n" ++
    "  c ← Elab.lookupOp \"Probe.SI.desc\";\n" ++
    "  d ← Elab.lookupOp \"Probe.siVal\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive instance index source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.SI : [Nat] → Type where\n  | si : @Probe.SI 0"
  let c2 ← parse "def Probe.siVal : @Probe.SI 0 := Probe.SI.si"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected inductive instance index messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz inductive instance index reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive instance index reader returned {v.tag?}")

/-- Wiz reports declaration signature and constructor-shape errors itself instead
of falling back to the host command path. -/
def checkWizTypeDeclarationDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz type diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.SP : Prop where"
  let c2 ← parse "structure Probe.SIx : Nat → Type where"
  let c3 ← parse "structure Probe.SBad where myctor ::"
  let c4 ← parse "class Probe.CPriv where\n  private m : Nat"
  let c5 ← parse "class Probe.CIx : Nat → Type where"
  let c6 ← parse "coinductive Probe.CProp : Prop where"
  let c7 ← parse "coinductive Probe.CIx : Nat → Type where"
  let c8 ← parse "structure Probe.S0 : Sort 0 where"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4),
         ("error", m5), ("error", m6), ("error", m7), ("error", m8)] =>
        checkEq "a structure must be in Type u, not Prop" m1
        checkEq "a structure has no indices" m2
        checkEq "a structure's constructor is `mk` (only `private mk ::` can be written)" m3
        checkEq "a class's methods can't be private (make the class private instead)" m4
        checkEq "a structure has no indices" m5
        checkEq "a coinductive type must be in Type u, not Prop" m6
        checkEq "a coinductive type has no indices (yet)" m7
        checkEq "a structure must be in Type u, not Prop" m8
      | msgs => throw (IO.userError s!"unexpected type diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz type diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz type diagnostics reader returned {v.tag?}")

/-- Wiz handles universe-polymorphic declarations with instance-implicit parameters,
including phantom universe levels on generated fully-applied type constructors. -/
def checkWizUniverseInstanceBinders : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.SU\";\n" ++
    "  b ← Elab.lookupOp \"Probe.SU.mk\";\n" ++
    "  c ← Elab.lookupOp \"Probe.IU\";\n" ++
    "  d ← Elab.lookupOp \"Probe.IU.mk\";\n" ++
    "  e ← Elab.lookupOp \"Probe.CU.hd\";\n" ++
    "  f ← Elab.lookupOp \"Probe.PhU\";\n" ++
    "  g ← Elab.lookupOp \"Probe.PhU.mk\";\n" ++
    "  h ← Elab.lookupOp \"Probe.IPh.mk\";\n" ++
    "  i ← Elab.lookupOp \"Probe.MUA\";\n" ++
    "  j ← Elab.lookupOp \"Probe.MUB.mub\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => match h with\n" ++
    "                | .none => Elab.HostM.pure 17\n" ++
    "                | .some _ => match i with\n" ++
    "                  | .none => Elab.HostM.pure 18\n" ++
    "                  | .some _ => match j with\n" ++
    "                    | .none => Elab.HostM.pure 19\n" ++
    "                    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz universe instance binder source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.SU.{u} [A : Type u] where\n  x : A"
  let c2 ← parse "inductive Probe.IU.{u} [A : Type u] where\n  | mk (a : A)"
  let c3 ← parse "coinductive Probe.CU.{u} [A : Type u] : Type u where\n  hd : A"
  let c4 ← parse "structure Probe.PhU.{u} [A : Type] : Type u where\n  n : Nat"
  let c5 ← parse "inductive Probe.IPh.{u} [A : Type] : Type u where\n  | mk"
  let c6 ← parse "mutual\ninductive Probe.MUA.{u} [A : Type u] where\n  | mua\ninductive Probe.MUB.{u} [A : Type u] where\n  | mub (a : Probe.MUA A)\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected universe instance binder messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz universe instance binder reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz universe instance binder reader returned {v.tag?}")

/-- Wiz reports mutual inductive block shape errors itself instead of falling
back to the host command path. -/
def checkWizMutualInductiveDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.PA : Prop where\n  | pa\ninductive Probe.TB : Type where\n  | tb\nend"
  let c2 ← parse "mutual\ninductive Probe.A (X : Type) where\n  | a\ninductive Probe.B (Y : Type) where\n  | b\nend"
  let c3 ← parse "mutual\ninductive Probe.C (_ : Type) where\n  | c\ninductive Probe.D (_ : Type) where\n  | d\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "mutual inductive types must be all Prop or all Type (they share one family)" m1
        checkEq "mutual inductive types must share the same parameters" m2
        checkEq "mutual inductive parameters must be named" m3
      | msgs => throw (IO.userError s!"unexpected mutual diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual diagnostics reader returned {v.tag?}")

/-- Wiz handles equation and partial-equation definitions with instance-implicit
binders, including pattern matches and explicit @ calls. -/
def checkWizDefEqnsInstanceBinders : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.eqInst\";\n" ++
    "  b ← Elab.lookupOp \"Probe.eqInstNat\";\n" ++
    "  c ← Elab.lookupOp \"Probe.partEqInst\";\n" ++
    "  d ← Elab.lookupOp \"Probe.eqInstVal\";\n" ++
    "  e ← Elab.lookupOp \"Probe.eqMatchVal\";\n" ++
    "  f ← Elab.lookupOp \"Probe.partEqVal\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz defEqns instance binder source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.eqInst [A : Type] (x : A) : A\n  | y => y"
  let c2 ← parse "def Probe.eqInstNat [n : Nat] (x : Nat) : Nat\n  | .zero => 0\n  | .succ k => k"
  let c3 ← parse "partial def Probe.partEqInst [A : Type] (n : Nat) : Nat\n  | .zero => 0\n  | .succ k => k"
  let c4 ← parse "def Probe.eqInstVal : Nat := @Probe.eqInst Nat 5"
  let c5 ← parse "def Probe.eqMatchVal : Nat := @Probe.eqInstNat 0 3"
  let c6 ← parse "def Probe.partEqVal : Nat := @Probe.partEqInst Nat 3"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected defEqns instance binder messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz defEqns instance binder reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz defEqns instance binder reader returned {v.tag?}")

/-- Wiz reports inductive constructor diagnostics itself instead of falling back
to the host command path. -/
def checkWizInductiveCtorDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.D where\n  | a\n  | a"
  let c2 ← parse "inductive Probe.T where\n  | a.b"
  let c3 ← parse "inductive Probe.N where\n  | mk : Nat"
  let c4 ← parse "inductive Probe.P (A : Type) : Type where\n  | mk : Probe.P Nat"
  let c5 ← parse "inductive Probe.V : Nat → Type where\n  | mk"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4), ("error", m5)] =>
        checkEq "the constructor a is declared twice in Probe.D" m1
        checkEq "a constructor's name is a single identifier, not a.b" m2
        checkEq "constructor mk must return Probe.N applied to its parameters and 0 indices" m3
        checkEq "constructor mk must return Probe.P applied to its parameters and 0 indices" m4
        checkEq "constructor mk must return Probe.V applied to its parameters and 1 indices" m5
      | msgs => throw (IO.userError s!"unexpected inductive diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inductive diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive diagnostics reader returned {v.tag?}")

/-- Wiz partial-definition witness search fills implicit constructor fields, using
explicit @ constructor applications when needed. -/
def checkWizPartialImplicitCtorFields : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.impVal\";\n" ++
    "  b ← Elab.lookupOp \"Probe.imp2Val\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial implicit ctor source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.Imp where\n  | mk {n : Nat} (x : Nat)"
  let c2 ← parse "inductive Probe.Imp2 where\n  | mk {n : Nat} {m : Nat} (x : Nat) (h : x = x)"
  let c3 ← parse "partial def Probe.impVal : Probe.Imp := @Probe.Imp.mk 0 0"
  let c4 ← parse "partial def Probe.imp2Val : Probe.Imp2 := @Probe.Imp2.mk 0 0 0 rfl"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code
    (Wiz.run code [] (.global "reader")) c1) c2) c3) c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial implicit ctor messages: {repr hs.messages}")
      for n in ["Probe.impVal", "Probe.imp2Val"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial definition {n} missing")
        | some d =>
          check d.witness.isSome s!"{n} has no witness"
          check d.impl.isSome s!"{n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial implicit ctor reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial implicit ctor reader returned {v.tag?}")

/-- Wiz reports duplicate structure/class fields and coinductive observation
dependency diagnostics itself. -/
def checkWizFieldDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz field diagnostic source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.C where\n  x : Nat\n  x : Nat"
  let c2 ← parse "coinductive Probe.C2 where\n  x : Nat\n  y : x = x"
  let c3 ← parse "structure Probe.S where\n  x : Nat\n  x : Nat"
  let c4 ← parse "class Probe.K where\n  m : Nat\n  m : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "'Probe.C.x' has already been declared" m1
        checkEq "the observation y may not depend on earlier observations" m2
        checkEq "'Probe.S.x' has already been declared" m3
        checkEq "'Probe.K.m' has already been declared" m4
      | msgs => throw (IO.userError s!"unexpected field diagnostic messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz field diagnostic reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz field diagnostic reader returned {v.tag?}")

/-- Wiz partial witnesses for parameterized constructors with implicit fields pass
the type parameters in explicit @ applications. -/
def checkWizPartialParamImplicitCtorFields : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.pboxVal\";\n" ++
    "  b ← Elab.lookupOp \"Probe.pbox2Val\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial param ctor source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.PBox (A : Type) where\n  | mk {n : Nat} (x : A)"
  let c2 ← parse "partial def Probe.pboxVal : Probe.PBox Nat := @Probe.PBox.mk Nat 0 0"
  let c3 ← parse "inductive Probe.PBox2 (A : Type) (B : Type) where\n  | mk {n : Nat} (a : A) (b : B)"
  let c4 ← parse "partial def Probe.pbox2Val : Probe.PBox2 Nat Bool := @Probe.PBox2.mk Nat Bool 0 0 Bool.false"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code
    (Wiz.run code [] (.global "reader")) c1) c2) c3) c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial param ctor messages: {repr hs.messages}")
      for n in ["Probe.pboxVal", "Probe.pbox2Val"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial definition {n} missing")
        | some d =>
          check d.witness.isSome s!"{n} has no witness"
          check d.impl.isSome s!"{n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial param ctor reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial param ctor reader returned {v.tag?}")

/-- Wiz reports inductive signature shape errors itself and accepts `Sort (imax u 0)`
as `Prop`/`Sort 0`. -/
def checkWizInductiveSignatureDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive signature source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.ImaxProp.{u} : Sort (imax u 0) where\n  | mk"
  let c2 ← parse "inductive Probe.BadNat : Nat where\n  | mk"
  let c3 ← parse "inductive Probe.BadSort.{u} : Sort u where\n  | mk"
  let c4 ← parse "inductive Probe.BadArrow : Type → Nat where\n  | mk"
  let c5 ← parse "inductive Probe.BadMax.{u} : Sort (max u 0) where\n  | mk"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (hs.base.globals.contains "Probe.ImaxProp") "Sort (imax u 0) inductive missing"
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "the type of an inductive must be a sequence of arrows ending in Type u or Prop" m1
        checkEq "the type of an inductive must end in Type u or Prop, not Sort u" m2
        checkEq "the type of an inductive must be a sequence of arrows ending in Type u or Prop" m3
        checkEq "the type of an inductive must end in Type u or Prop, not Sort max u 0" m4
      | msgs => throw (IO.userError s!"unexpected inductive signature messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inductive signature reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive signature reader returned {v.tag?}")

/-- Wiz partial witnesses fill instance-implicit constructor fields by instance
resolution (through explicit `@` constructor applications with holes). -/
def checkWizPartialInstanceCtorFields : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.iboxVal\";\n" ++
    "  b ← Elab.lookupOp \"Probe.pboxVal\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial instance ctor source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "class Probe.Has (A : Type) where\n  get : A"
  let c2 ← parse "instance Probe.hasNat : Probe.Has Nat := Probe.Has.mk 3"
  let c3 ← parse "inductive Probe.IBox where\n  | mk [Probe.Has Nat] (x : Nat)"
  let c4 ← parse "partial def Probe.iboxVal : Probe.IBox := @Probe.IBox.mk _ 0"
  let c5 ← parse "inductive Probe.PBox (A : Type) where\n  | mk [Probe.Has A] (x : A)"
  let c6 ← parse "partial def Probe.pboxVal : Probe.PBox Nat := @Probe.PBox.mk Nat _ 0"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial instance ctor messages: {repr hs.messages}")
      for n in ["Probe.iboxVal", "Probe.pboxVal"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial definition {n} missing")
        | some d =>
          check d.witness.isSome s!"{n} has no witness"
          check d.impl.isSome s!"{n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial instance ctor reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial instance ctor reader returned {v.tag?}")

/-- Wiz partial witnesses accept indexed constructors when their result indices match
the target type's indices, with parameters substituted. -/
def checkWizPartialIndexedCtorWitness : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  Elab.elabCommand c10;\n" ++
    "  a ← Elab.lookupOp \"Probe.izVal\";\n" ++
    "  b ← Elab.lookupOp \"Probe.izfVal\";\n" ++
    "  c ← Elab.lookupOp \"Probe.iz2Val\";\n" ++
    "  d ← Elab.lookupOp \"Probe.pizVal\";\n" ++
    "  e ← Elab.lookupOp \"Probe.pnatVal\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial indexed ctor source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.IZ : Nat → Type where\n  | mk : Probe.IZ 0"
  let c2 ← parse "partial def Probe.izVal : Probe.IZ 0 := Probe.IZ.mk"
  let c3 ← parse "inductive Probe.IZF : Nat → Type where\n  | mk (n : Nat) : Probe.IZF 1"
  let c4 ← parse "partial def Probe.izfVal : Probe.IZF 1 := Probe.IZF.mk 0"
  let c5 ← parse "inductive Probe.IZ2 : Nat → Type where\n  | z : Probe.IZ2 0\n  | s : Probe.IZ2 1"
  let c6 ← parse "partial def Probe.iz2Val : Probe.IZ2 1 := Probe.IZ2.s"
  let c7 ← parse "inductive Probe.PIZ (A : Type) : Nat → Type where\n  | mk (x : A) : Probe.PIZ A 2"
  let c8 ← parse "partial def Probe.pizVal : Probe.PIZ Nat 2 := Probe.PIZ.mk 0"
  let c9 ← parse "inductive Probe.PNat (A : Type) (n : Nat) : Nat → Type where\n  | mk (x : A) : Probe.PNat A n n"
  let c10 ← parse "partial def Probe.pnatVal : Probe.PNat Nat 5 5 := Probe.PNat.mk 0"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial indexed ctor messages: {repr hs.messages}")
      for n in ["Probe.izVal", "Probe.izfVal", "Probe.iz2Val", "Probe.pizVal", "Probe.pnatVal"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial definition {n} missing")
        | some d =>
          check d.witness.isSome s!"{n} has no witness"
          check d.impl.isSome s!"{n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial indexed ctor reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial indexed ctor reader returned {v.tag?}")

/-- Wiz reports recursive-field declaration diagnostics itself for inductive and
coinductive fields: dependency on recursive fields, wrong recursive parameters,
self occurrence in a field's domain, and non-recursive self occurrences. -/
def checkWizRecursiveFieldDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive field source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.IDep : Type where\n  | mk (x : Probe.IDep) (y : x = x) : Probe.IDep"
  let c2 ← parse "inductive Probe.IParam (A : Type) : Type where\n  | mk (x : Probe.IParam Nat) : Probe.IParam A"
  let c3 ← parse "inductive Probe.INest : Type where\n  | mk (x : List Probe.INest) : Probe.INest"
  let c4 ← parse "inductive Probe.IDom : Type where\n  | mk (x : Probe.IDom → Probe.IDom) : Probe.IDom"
  let c5 ← parse "coinductive Probe.CParam (A : Type) where\n  x : Probe.CParam Nat"
  let c6 ← parse "coinductive Probe.CNest where\n  x : List Probe.CNest"
  let c7 ← parse "coinductive Probe.CDom where\n  x : Probe.CDom → Probe.CDom"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4),
         ("error", m5), ("error", m6), ("error", m7)] =>
        checkEq "constructor mk: a field may not depend on the recursive field x" m1
        checkEq "constructor mk: the recursive field x must use the same parameters" m2
        checkEq "constructor mk: the type being defined may only occur as the type of a field or the result" m3
        checkEq "constructor mk: the type being defined may not occur in the domain of x" m4
        checkEq "the recursive field x must use the same parameters" m5
        checkEq "the type being defined may only occur as the type of a field or the result" m6
        checkEq "the type being defined may not occur in the domain of x" m7
      | msgs => throw (IO.userError s!"unexpected recursive field diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz recursive field reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive field reader returned {v.tag?}")

/-- Wiz elaborates coinductive types with infinitary recursive fields (arrow fields
whose codomain is the type being defined), including parameterized and lifted-domain
cases. -/
def checkWizInfinitaryCoinductive : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.CInf\";\n" ++
    "  b ← Elab.lookupOp \"Probe.CInf.out\";\n" ++
    "  c ← Elab.lookupOp \"Probe.CInf.mk\";\n" ++
    "  d ← Elab.lookupOp \"Probe.CInfP.out\";\n" ++
    "  e ← Elab.lookupOp \"Probe.CInfLift.out\";\n" ++
    "  f ← Elab.lookupOp \"Probe.CInfLift.mk\";\n" ++
    "  g ← Elab.lookupOp \"Probe.CLift2.mk\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => match e with\n" ++
    "          | .none => Elab.HostM.pure 14\n" ++
    "          | .some _ => match f with\n" ++
    "            | .none => Elab.HostM.pure 15\n" ++
    "            | .some _ => match g with\n" ++
    "              | .none => Elab.HostM.pure 16\n" ++
    "              | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz infinitary coinductive source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.CInf : Type where\n  out : Nat → Probe.CInf"
  let c2 ← parse "coinductive Probe.CInfP (A : Type) : Type where\n  out : A → Probe.CInfP A"
  let c3 ← parse "coinductive Probe.CInfLift : Type 1 where\n  out : Type → Probe.CInfLift"
  let c4 ← parse "coinductive Probe.CLift2 : Type 2 where\n  out : Type → Probe.CLift2"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code (Wiz.apply code
    (Wiz.run code [] (.global "reader")) c1) c2) c3) c4
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected infinitary coinductive messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz infinitary coinductive reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz infinitary coinductive reader returned {v.tag?}")

/-- Wiz partial witnesses solve constructor index constraints that bind field
values, including local binders and multiple indexed fields. -/
def checkWizPartialIndexConstraints : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  a ← Elab.lookupOp \"Probe.ifam3\";\n" ++
    "  b ← Elab.lookupOp \"Probe.ifamLocal\";\n" ++
    "  c ← Elab.lookupOp \"Probe.pairIdx\";\n" ++
    "  d ← Elab.lookupOp \"Probe.gvec2\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial index constraints source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.IFam : Nat → Type where\n  | mk (n : Nat) : Probe.IFam n\n  | other : Probe.IFam 99"
  let c2 ← parse "partial def Probe.ifam3 : Probe.IFam 3 := Probe.IFam.mk 3"
  let c3 ← parse "partial def Probe.ifamLocal (k : Nat) : Probe.IFam k := Probe.IFam.mk k"
  let c4 ← parse "inductive Probe.PairIdx : Nat → Nat → Type where\n  | mk (n m : Nat) : Probe.PairIdx n m"
  let c5 ← parse "partial def Probe.pairIdx : Probe.PairIdx 2 5 := Probe.PairIdx.mk 2 5"
  let c6 ← parse "inductive Probe.GVec (A : Type) : Nat → Type where\n  | mk (a : A) (n : Nat) : Probe.GVec A n"
  let c7 ← parse "partial def Probe.gvec2 : Probe.GVec Bool 2 := Probe.GVec.mk Bool.false 2"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial index constraint messages: {repr hs.messages}")
      for n in ["Probe.ifam3", "Probe.ifamLocal", "Probe.pairIdx", "Probe.gvec2"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial definition {n} missing")
        | some d =>
          check d.witness.isSome s!"{n} has no witness"
          check d.impl.isSome s!"{n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial index constraint reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial index constraint reader returned {v.tag?}")

/-- Wiz reports copattern diagnostics itself: missing observations (non-recursive and
recursive definitions), guardedness errors, and wrong explicit argument counts. -/
def checkWizCopatternDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "coinductive Probe.CTwo where\n  a : Nat\n  b : True\n  c : Nat\n" ++
    "coinductive Probe.CRec where\n  hd : Nat\n  tl : Probe.CRec\n" ++
    "coinductive Probe.CTwoR where\n  hd : Nat\n  r1 : Probe.CTwoR\n  r2 : Probe.CTwoR\n" ++
    "axiom Probe.ecR : Probe.CTwoR\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz copattern diagnostic source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.missCp : Probe.CTwo\n  | .a => 1\n  | .b => ()"
  let c2 ← parse "def Probe.badTwo : Probe.CTwo\n  | .a => Probe.badTwo\n  | .b => ()\n  | .c => 2"
  let c3 ← parse "def Probe.badRec : Probe.CRec\n  | .hd => 0\n  | .tl => Probe.badRec 1"
  let c4 ← parse "def Probe.badR2 : Probe.CTwoR\n  | .hd => 0\n  | .r1 => Probe.badR2\n  | .r2 => Probe.ecR"
  let c5 ← parse "def Probe.missRec : Probe.CRec\n  | .hd => Probe.missRec"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4), ("error", m5)] =>
        checkEq "missing copattern .c" m1
        checkEq "the observation .a must be a corecursive call of Probe.badTwo (guardedness)" m2
        checkEq "Probe.badRec takes 0 explicit arguments, but is given 1" m3
        checkEq "the observation .r2 must be a corecursive call of Probe.badR2 (guardedness)" m4
        checkEq "missing copattern .tl" m5
      | msgs => throw (IO.userError s!"unexpected copattern diagnostic messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz copattern diagnostic reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz copattern diagnostic reader returned {v.tag?}")

/-- Wiz partial witnesses match structured constructor result indices (such as
`Nat.succ n`) against target indices structurally, including parenthesized indices. -/
def checkWizPartialStructuralIndexConstraints : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.svec1\";\n" ++
    "  b ← Elab.lookupOp \"Probe.svec2\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial structural index source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.SVec (A : Type) : Nat → Type where\n  | snil : Probe.SVec A 0\n  | scons (n : Nat) (a : A) (xs : Probe.SVec A n) : Probe.SVec A (Nat.succ n)"
  let c2 ← parse "partial def Probe.svec1 : Probe.SVec Nat (Nat.succ 0) :=\n  Probe.SVec.scons 0 7 Probe.SVec.snil"
  let c3 ← parse "partial def Probe.svec2 : Probe.SVec Nat (Nat.succ (Nat.succ 0)) :=\n  Probe.SVec.scons 1 8 (Probe.SVec.scons 0 7 Probe.SVec.snil)"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code
    (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial structural index messages: {repr hs.messages}")
      for n in ["Probe.svec1", "Probe.svec2"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial definition {n} missing")
        | some d =>
          check d.witness.isSome s!"{n} has no witness"
          check d.impl.isSome s!"{n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial structural index reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial structural index reader returned {v.tag?}")

/-- Wiz partial witnesses solve `Nat.succ` constructor index expressions against
numeric literal target indices by counting down. -/
def checkWizPartialNumericIndexConstraints : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.nvec2\";\n" ++
    "  b ← Elab.lookupOp \"Probe.nvec3\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial numeric index source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.NVec (A : Type) : Nat → Type where\n  | nnil : Probe.NVec A 0\n  | ncons (n : Nat) (a : A) (xs : Probe.NVec A n) : Probe.NVec A (Nat.succ n)"
  let c2 ← parse "partial def Probe.nvec2 : Probe.NVec Nat 2 :=\n  Probe.NVec.ncons 1 7 (Probe.NVec.ncons 0 8 Probe.NVec.nnil)"
  let c3 ← parse "partial def Probe.nvec3 : Probe.NVec Nat 3 :=\n  Probe.NVec.ncons 2 7 (Probe.NVec.ncons 1 8 (Probe.NVec.ncons 0 9 Probe.NVec.nnil))"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code
    (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial numeric index messages: {repr hs.messages}")
      for n in ["Probe.nvec2", "Probe.nvec3"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial definition {n} missing")
        | some d =>
          check d.witness.isSome s!"{n} has no witness"
          check d.impl.isSome s!"{n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial numeric index reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial numeric index reader returned {v.tag?}")

/-- Wiz reports the universe-parameter restriction for mutual blocks of opaque
axioms and mixed axiom/inductive blocks itself. -/
def checkWizMutualOpaqueUniverseDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual opaque universe source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\naxiom Probe.A.{u} : Type u\naxiom Probe.B : Type\nend"
  let c2 ← parse "mutual\naxiom Probe.C.{u} : Type u\ninductive Probe.I : Type where\n  | mk\nend"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "mutual opaque/inductive declarations may not have universe parameters (yet)" m1
        checkEq "mutual opaque/inductive declarations may not have universe parameters (yet)" m2
        check (!hs.base.globals.contains "Probe.A") "mutual axiom A was declared"
        check (!hs.base.globals.contains "Probe.I") "mixed inductive I was declared"
      | msgs => throw (IO.userError s!"unexpected mutual opaque universe messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual opaque universe reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual opaque universe reader returned {v.tag?}")

/-- Wiz handles inductive index binders whose types are propositions, functions, or
products (levels zero through successor). -/
def checkWizInductiveIndexShapes : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.piVal\";\n" ++
    "  b ← Elab.lookupOp \"Probe.fiVal\";\n" ++
    "  c ← Elab.lookupOp \"Probe.siVal\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive index shapes source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.PI : (x : Prop) → Type where\n  | mk : Probe.PI True"
  let c2 ← parse "def Probe.piVal : Probe.PI True := Probe.PI.mk"
  let c3 ← parse "inductive Probe.FI : (f : Nat → Nat) → Type where\n  | mk : Probe.FI (fun n => n)"
  let c4 ← parse "def Probe.fiVal : Probe.FI (fun n => n) := Probe.FI.mk"
  let c5 ← parse "inductive Probe.SI : (x : Nat) × Nat → Type where\n  | mk : Probe.SI (0, 0)"
  let c6 ← parse "def Probe.siVal : Probe.SI (0, 0) := Probe.SI.mk"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected inductive index shape messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz inductive index shape reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive index shape reader returned {v.tag?}")

/-- Wiz reports inductive constructor field type elaboration errors itself. -/
def checkWizInductiveFieldTypeDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive field type source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.IF : Type where\n  | mk (x : Unknown)"
  let c2 ← parse "inductive Probe.IF2 : Type where\n  | mk (a : Nat) (h : a = Missing)"
  let c3 ← parse "inductive Probe.IF3 : Type where\n  | mk (f : MissingF → Probe.IF3)"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code
    (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "unknown identifier 'Unknown'" m1
        checkEq "unknown identifier 'Missing'" m2
        checkEq "unknown identifier 'MissingF'" m3
      | msgs => throw (IO.userError s!"unexpected inductive field type messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inductive field type reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive field type reader returned {v.tag?}")

/-- Wiz reports field type elaboration errors for inferred-signature inductives
and for coinductives, including infinitary domains. -/
def checkWizInferredAndCoindFieldDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inferred/coind field source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.IA where\n  | mk (x : UnknownA)"
  let c2 ← parse "coinductive Probe.CA where\n  x : UnknownC"
  let c3 ← parse "coinductive Probe.CB where\n  x : Nat\n  y : UnknownD"
  let c4 ← parse "coinductive Probe.CC : Type where\n  x : MissingC → Probe.CC"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "unknown identifier 'UnknownA'" m1
        checkEq "unknown identifier 'UnknownC'" m2
        checkEq "unknown identifier 'UnknownD'" m3
        checkEq "unknown identifier 'MissingC'" m4
      | msgs => throw (IO.userError s!"unexpected inferred/coind field messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inferred/coind field reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inferred/coind field reader returned {v.tag?}")

/-- Wiz partial witnesses unfold type aliases whose bodies return partial applications
of indexed families, applying the remaining type arguments. -/
def checkWizPartialAliasFieldWitness : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  a ← Elab.lookupOp \"Probe.boxVal\";\n" ++
    "  b ← Elab.lookupOp \"Probe.box2Val\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial alias field source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.AVec (A : Type) : Nat → Type where\n  | anil : Probe.AVec A 0\n  | asuc (n : Nat) (a : A) (xs : Probe.AVec A n) : Probe.AVec A (Nat.succ n)"
  let c2 ← parse "def Probe.MyVec (A : Type) : Nat → Type := Probe.AVec A"
  let c3 ← parse "inductive Probe.Box where\n  | mk (v : Probe.MyVec Nat 1)"
  let c4 ← parse "partial def Probe.boxVal : Probe.Box :=\n  Probe.Box.mk (Probe.AVec.asuc 0 0 Probe.AVec.anil)"
  let c5 ← parse "def Probe.MyVec2 (A : Type) (B : Type) : Nat → Type := Probe.AVec A"
  let c6 ← parse "inductive Probe.Box2 where\n  | mk (v : Probe.MyVec2 Nat Bool 0)"
  let c7 ← parse "partial def Probe.box2Val : Probe.Box2 :=\n  Probe.Box2.mk (Probe.AVec.anil)"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected partial alias field messages: {repr hs.messages}")
      for n in ["Probe.boxVal", "Probe.box2Val"] do
        match hs.base.globals.find? n with
        | none => throw (IO.userError s!"partial definition {n} missing")
        | some d =>
          check d.witness.isSome s!"{n} has no witness"
          check d.impl.isSome s!"{n} has no implementation"
    | .nat n => throw (IO.userError s!"wiz partial alias field reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial alias field reader returned {v.tag?}")

/-- Wiz names anonymous inductive constructor fields with fresh `x`/`x'` names,
avoiding parameter and earlier field names. -/
def checkWizInductiveAnonymousFields : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.aiVal\";\n" ++
    "  b ← Elab.lookupOp \"Probe.ai3Val\";\n" ++
    "  c ← Elab.lookupOp \"Probe.AI3.rec\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz anonymous inductive field source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.AI : Type where\n  | mk (_ : Nat) (_ : Bool)"
  let c2 ← parse "def Probe.aiVal : Probe.AI := Probe.AI.mk 0 Bool.false"
  let c3 ← parse "inductive Probe.AI3 (a : Nat) (b : Nat) where\n  | mk (x : Nat) (_ : Nat) (_ : Nat)"
  let c4 ← parse "def Probe.ai3Val : Probe.AI3 1 2 := Probe.AI3.mk 3 4 5"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected anonymous inductive field messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz anonymous inductive field reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz anonymous inductive field reader returned {v.tag?}")

/-- Wiz gives duplicate or parameter-colliding inductive constructor field names
fresh names, matching the host's distinct naming. -/
def checkWizInductiveFieldNameCollisions : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.diVal\";\n" ++
    "  b ← Elab.lookupOp \"Probe.piVal\";\n" ++
    "  c ← Elab.lookupOp \"Probe.miVal\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive field collision source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.DI : Type where\n  | mk (x : Nat) (x : Nat)"
  let c2 ← parse "inductive Probe.PI (x : Nat) where\n  | mk (x : Nat)"
  let c3 ← parse "inductive Probe.MI (x : Nat) where\n  | mk (_ : Nat) (_ : Nat) (x : Nat)"
  let c4 ← parse "def Probe.diVal : Probe.DI := Probe.DI.mk 1 2"
  let c5 ← parse "def Probe.miVal : Probe.MI 1 := Probe.MI.mk 2 3 4"
  let c6 ← parse "def Probe.piVal : Probe.PI 3 := Probe.PI.mk 4"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected inductive field collision messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz inductive field collision reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive field collision reader returned {v.tag?}")

/-- Wiz handles structure and class parameter/field name overlap by using distinct
internal field binder names while preserving the parameter's scope for field types. -/
def checkWizStructureParamFieldOverlap : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.osv\";\n" ++
    "  b ← Elab.lookupOp \"Probe.dsv\";\n" ++
    "  c ← Elab.lookupOp \"Probe.kc\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz structure overlap source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.OS (x : Nat) where\n  x : Nat"
  let c2 ← parse "def Probe.osv : Probe.OS 3 := Probe.OS.mk 4"
  let c3 ← parse "structure Probe.DS (x : Type) where\n  x : x"
  let c4 ← parse "def Probe.dsv : Probe.DS Nat := Probe.DS.mk 7"
  let c5 ← parse "class Probe.KC (x : Nat) where\n  x : Nat"
  let c6 ← parse "instance Probe.kc : Probe.KC 3 := Probe.KC.mk 5"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected structure overlap messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz structure overlap reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz structure overlap reader returned {v.tag?}")

/-- Wiz handles coinductive field names colliding with parameters by using distinct
internal binders while keeping observation names public. -/
def checkWizCoinductiveParamFieldOverlap : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.ccv\";\n" ++
    "  b ← Elab.lookupOp \"Probe.dcv\";\n" ++
    "  c ← Elab.lookupOp \"Probe.mcv\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz coinductive overlap source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.CC (x : Nat) where\n  x : Nat"
  let c2 ← parse "def Probe.ccv : Probe.CC 3 := Probe.CC.mk 4"
  let c3 ← parse "coinductive Probe.DC (x : Type) where\n  x : x"
  let c4 ← parse "def Probe.dcv : Probe.DC Nat := Probe.DC.mk 7"
  let c5 ← parse "coinductive Probe.MC (x : Nat) where\n  x : Nat\n  y : Nat"
  let c6 ← parse "def Probe.mcv : Probe.MC 1 := Probe.MC.mk 2 3"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected coinductive overlap messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz coinductive overlap reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz coinductive overlap reader returned {v.tag?}")

/-- Wiz reports coinductive field types referencing self, later or unknown names
as the host's unknown-identifier diagnostics. -/
def checkWizCoinductiveFieldUnknownDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz coind unknown field source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.C1 where\n  x : x = x"
  let c2 ← parse "coinductive Probe.C2 where\n  x : y = y\n  y : Nat"
  let c3 ← parse "coinductive Probe.C3 where\n  x : z = z"
  let f := Wiz.apply code (Wiz.apply code (Wiz.apply code
    (Wiz.run code [] (.global "reader")) c1) c2) c3
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "unknown identifier 'x'" m1
        checkEq "unknown identifier 'y'" m2
        checkEq "unknown identifier 'z'" m3
      | msgs => throw (IO.userError s!"unexpected coind unknown field messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz coind unknown field reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz coind unknown field reader returned {v.tag?}")

/-- Wiz handles duplicate declaration parameter names by giving duplicate binders
distinct internal names across structures, inductives and coinductives. -/
def checkWizDuplicateDeclarationParams : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  a ← Elab.lookupOp \"Probe.sdv\";\n" ++
    "  b ← Elab.lookupOp \"Probe.idv\";\n" ++
    "  c ← Elab.lookupOp \"Probe.cdv\";\n" ++
    "  d ← Elab.lookupOp \"Probe.kdv\";\n" ++
    "  match a with\n" ++
    "  | .none => Elab.HostM.pure 10\n" ++
    "  | .some _ => match b with\n" ++
    "    | .none => Elab.HostM.pure 11\n" ++
    "    | .some _ => match c with\n" ++
    "      | .none => Elab.HostM.pure 12\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 13\n" ++
    "        | .some _ => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz duplicate params source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.SD (x : Nat) (x : Nat) where\n  y : Nat"
  let c2 ← parse "def Probe.sdv : Probe.SD 1 2 := Probe.SD.mk 3"
  let c3 ← parse "inductive Probe.ID (x : Nat) (x : Nat) where\n  | mk"
  let c4 ← parse "def Probe.idv : Probe.ID 1 2 := Probe.ID.mk"
  let c5 ← parse "coinductive Probe.CD (x : Nat) (x : Nat) where\n  y : Nat"
  let c6 ← parse "def Probe.cdv : Probe.CD 1 2 := Probe.CD.mk 3"
  let c7 ← parse "class Probe.KD (x : Nat) (x : Nat) where\n  y : Nat"
  let c8 ← parse "def Probe.kdv : Probe.KD 1 2 := Probe.KD.mk 3"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected duplicate params messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz duplicate params reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz duplicate params reader returned {v.tag?}")

/-- Wiz reports invalid structure/coinductive signature elaboration and shape errors,
and duplicate inductive/coinductive declarations, itself instead of falling back. -/
def checkWizTypeSignatureAndDuplicateDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  Elab.elabCommand c10;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz type signature diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.SF : Foo where\n  x : Nat"
  let c2 ← parse "structure Probe.SN : Nat where\n  x : Nat"
  let c3 ← parse "structure Probe.SU.{u} : Sort u where\n  x : Nat"
  let c4 ← parse "coinductive Probe.CF : Foo where\n  x : Nat"
  let c5 ← parse "coinductive Probe.CN : Nat where\n  x : Nat"
  let c6 ← parse "coinductive Probe.CU.{u} : Sort u where\n  x : Nat"
  let c7 ← parse "inductive Probe.ID : Type where\n  | mk"
  let c8 ← parse "inductive Probe.ID : Type where\n  | mk"
  let c9 ← parse "coinductive Probe.CD : Type where\n  y : Nat"
  let c10 ← parse "coinductive Probe.CD : Type where\n  y : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4),
         ("error", m5), ("error", m6), ("error", m7), ("error", m8)] =>
        checkEq "unknown identifier 'Foo'" m1
        checkEq "the type of an inductive must be a sequence of arrows ending in Type u or Prop" m2
        checkEq "the type of an inductive must end in Type u or Prop, not Sort u" m3
        checkEq "unknown identifier 'Foo'" m4
        checkEq "the type of an inductive must be a sequence of arrows ending in Type u or Prop" m5
        checkEq "the type of an inductive must end in Type u or Prop, not Sort u" m6
        checkEq "'Probe.ID' has already been declared" m7
        checkEq "'Probe.CD' has already been declared" m8
      | msgs => throw (IO.userError s!"unexpected type signature diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz type signature diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz type signature diagnostics reader returned {v.tag?}")

/-- Wiz reports declaration parameter and inductive index binder type errors in
structures, inductives and coinductives itself instead of falling back. -/
def checkWizDeclarationBinderTypeDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz binder type diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.I1 (x : Foo) : Type where\n  | mk"
  let c2 ← parse "coinductive Probe.C1 (x : Foo) : Type where\n  y : Nat"
  let c3 ← parse "structure Probe.S1 (x : Foo) where\n  y : Nat"
  let c4 ← parse "inductive Probe.I2 (x : Nat) (y : Foo) : Type where\n  | mk"
  let c5 ← parse "coinductive Probe.C2 (x : Nat) (y : Foo) : Type where\n  y : Nat"
  let c6 ← parse "inductive Probe.I3 : (x : Foo) → Type where\n  | mk : Probe.I3 x"
  let c7 ← parse "structure Probe.S2 (x : Foo) : Type where\n  y : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4),
         ("error", m5), ("error", m6), ("error", m7)] =>
        checkEq "unknown identifier 'Foo'" m1
        checkEq "unknown identifier 'Foo'" m2
        checkEq "unknown identifier 'Foo'" m3
        checkEq "unknown identifier 'Foo'" m4
        checkEq "unknown identifier 'Foo'" m5
        checkEq "unknown identifier 'Foo'" m6
        checkEq "unknown identifier 'Foo'" m7
      | msgs => throw (IO.userError s!"unexpected binder diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz binder diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz binder diagnostics reader returned {v.tag?}")

/-- Wiz reports mutual structural recursion failures itself, including host-style
syntax reprinting of the offending constructor/constant argument. -/
def checkWizMutualStructuralRecursionDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual structural diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ndef f : Nat → Nat\n  | .zero => .zero\n  | .succ n => g (.succ n)\ndef g : Nat → Nat\n  | .zero => .zero\n  | .succ n => f n\nend"
  let c2 ← parse "mutual\ndef f : Nat → Nat\n  | .zero => .zero\n  | .succ n => g n\ndef g : Nat → Nat\n  | .zero => .zero\n  | .succ n => f .zero\nend"
  let c3 ← parse "mutual\ndef f : Nat → Nat\n  | .zero => .zero\n  | .succ m => match m with\n    | .zero => .zero\n    | .succ k => g (.succ m)\ndef g : Nat → Nat\n  | .zero => .zero\n  | .succ k => f k\nend"
  let c4 ← parse "mutual\ndef f (p : Nat) : Nat → Nat\n  | .zero => .zero\n  | .succ n => g p\ndef g (q : Nat) : Nat → Nat\n  | .zero => .zero\n  | .succ n => f q n\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  let tail := "\n  (a mutual block is checked like a `def`: a recursive call must be on a field of the matched constructor; for any other recursion, mark the member `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq ("mutual structural recursion: the call to g in f passes (. succ) n, which is a constructor applied to a field, not a smaller field" ++ tail) m1
        checkEq ("mutual structural recursion: the call to f in g passes . zero, which is not a field of the matched argument" ++ tail) m2
        checkEq ("mutual structural recursion: the call to g in f passes (. succ) m, which is a constructor applied to a field, not a smaller field" ++ tail) m3
        checkEq "mutual structural recursion: the call to g in f does not pass its first argument" m4
      | msgs => throw (IO.userError s!"unexpected mutual structural diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual structural diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual structural diagnostics reader returned {v.tag?}")

/-- Wiz reports single recursive definition structural-recursion diagnostics with the
host's `recursive call of ...` wording instead of the mutual-block wording. -/
def checkWizSingleRecursiveDefDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz single recursive diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.f1 : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.f1 (.succ n)"
  let c2 ← parse "def Probe.f2 : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.f2 .zero"
  let c3 ← parse "def Probe.f3 : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.f3"
  let c4 ← parse "def Probe.ok : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.ok n"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  let tail := "\n  (structural recursion: a recursive call must be on a field of the matched constructor, like n in `| .succ n => … f n …`; for any other recursion, use `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq ("recursive call of Probe.f1 must be on a variable, not (. succ) n" ++ tail) m1
        checkEq ("recursive call of Probe.f2 must be on a variable, not . zero" ++ tail) m2
        checkEq "Probe.f3 may only be used in structurally recursive calls (inside its equations, Probe.f3 is the definition: rename a local variable called Probe.f3)" m3
      | msgs => throw (IO.userError s!"unexpected single recursive diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz single recursive diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz single recursive diagnostics reader returned {v.tag?}")

/-- Wiz classifies non-smaller variable arguments of single recursive definitions
as `not a recursive field` or `not structurally smaller`, matching the host. -/
def checkWizSingleRecursiveVariableDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz single variable diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.g1 : Nat → Nat\n  | .zero => .zero\n  | .succ m => match m with\n    | .zero => .zero\n    | .succ k => Probe.g1 k"
  let c2 ← parse "def Probe.g2 : Nat → Nat → Nat\n  | .zero, m => .zero\n  | .succ n, m => Probe.g2 m n"
  let c3 ← parse "def Probe.g3 : Nat → Nat\n  | .zero => .zero\n  | x@(.succ n) => Probe.g3 x"
  let c4 ← parse "def Probe.ok2 : Nat → Nat → Nat\n  | .zero, m => .zero\n  | .succ n, m => Probe.ok2 n m"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  let tail := "\n  (structural recursion: a recursive call must be on a field of the matched constructor, like n in `| .succ n => … f n …`; for any other recursion, use `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq ("recursive call of Probe.g1 on k, which is not a recursive field" ++ tail) m1
        checkEq ("recursive call of Probe.g2 on m, which is not structurally smaller" ++ tail) m2
        checkEq ("recursive call of Probe.g3 on x, which is not a recursive field" ++ tail) m3
      | msgs => throw (IO.userError s!"unexpected single variable diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz single variable diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz single variable diagnostics reader returned {v.tag?}")

/-- Wiz reports duplicate and existing-declaration conflicts inside mutual plain,
partial and axiom blocks itself. -/
def checkWizMutualDuplicateDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual duplicate diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ndef Probe.f : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.f n\ndef Probe.f : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.f n\nend"
  let c2 ← parse "mutual\npartial def Probe.p : Nat := Probe.p\npartial def Probe.p : Nat := Probe.p\nend"
  let c3 ← parse "def Probe.e : Nat := 1"
  let c4 ← parse "mutual\ndef Probe.e : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.e n\ndef Probe.g : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.g n\nend"
  let c5 ← parse "axiom Probe.A : Type"
  let c6 ← parse "mutual\naxiom Probe.A : Type\naxiom Probe.B : Type\nend"
  let c7 ← parse "mutual\naxiom Probe.X : Type\naxiom Probe.X : Type\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4), ("error", m5)] =>
        checkEq "'Probe.f' has already been declared" m1
        checkEq "'Probe.p' has already been declared" m2
        checkEq "'Probe.e' has already been declared" m3
        checkEq "'Probe.A' has already been declared" m4
        checkEq "'Probe.X' has already been declared" m5
      | msgs => throw (IO.userError s!"unexpected mutual duplicate diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual duplicate diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual duplicate diagnostics reader returned {v.tag?}")

/-- Wiz reports structure and class field type elaboration errors during signature
inference and explicit-signature lowering itself. -/
def checkWizStructureFieldTypeDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz structure field diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.SF where\n  x : Foo"
  let c2 ← parse "structure Probe.SG : Type where\n  x : Foo"
  let c3 ← parse "class Probe.KF where\n  m : Foo"
  let c4 ← parse "structure Probe.SD where\n  x : Bool\n  y : Foo"
  let c5 ← parse "structure Probe.Multi where\n  x : Foo\n  y : Bar"
  let c6 ← parse "structure Probe.SP (A : Type) where\n  x : A"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4), ("error", m5)] =>
        checkEq "unknown identifier 'Foo'" m1
        checkEq "unknown identifier 'Foo'" m2
        checkEq "unknown identifier 'Foo'" m3
        checkEq "unknown identifier 'Foo'" m4
        checkEq "unknown identifier 'Foo'" m5
      | msgs => throw (IO.userError s!"unexpected structure field diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz structure field diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz structure field diagnostics reader returned {v.tag?}")

/-- Wiz reports duplicate and existing-declaration conflicts inside mixed mutual
axiom/inductive blocks itself. -/
def checkWizMixedMutualDuplicateDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mixed mutual duplicate source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "axiom Probe.A : Type"
  let c2 ← parse "mutual\naxiom Probe.B : Type\ninductive Probe.I : Type where\n  | mk\naxiom Probe.A : Type\nend"
  let c3 ← parse "mutual\naxiom Probe.C : Type\ninductive Probe.C : Type where\n  | mk\nend"
  let c4 ← parse "inductive Probe.J : Type where\n  | mk"
  let c5 ← parse "mutual\naxiom Probe.K : Type\ninductive Probe.J : Type where\n  | mk\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "'Probe.A' has already been declared" m1
        checkEq "'Probe.C' has already been declared" m2
        checkEq "'Probe.J' has already been declared" m3
      | msgs => throw (IO.userError s!"unexpected mixed mutual duplicate diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mixed mutual duplicate reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mixed mutual duplicate reader returned {v.tag?}")

/-- Wiz handles anonymous declaration parameters on structures, inductives,
coinductives and classes, including duplicate anonymous binders. -/
def checkWizAnonymousDeclarationParams : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  Elab.elabCommand c10;\n" ++
    "  Elab.elabCommand c11;\n" ++
    "  Elab.elabCommand c12;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz anonymous parameter source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.SA (_ : Nat) where\n  x : Nat"
  let c2 ← parse "def Probe.sv : Probe.SA 1 := Probe.SA.mk 2"
  let c3 ← parse "inductive Probe.IA (_ : Nat) where\n  | mk"
  let c4 ← parse "def Probe.iv : Probe.IA 1 := Probe.IA.mk"
  let c5 ← parse "coinductive Probe.CA (_ : Nat) where\n  x : Nat"
  let c6 ← parse "def Probe.cv : Probe.CA 1 := Probe.CA.mk 2"
  let c7 ← parse "class Probe.KA (_ : Nat) where\n  m : Nat"
  let c8 ← parse "def Probe.kv : Probe.KA 1 := Probe.KA.mk 2"
  let c9 ← parse "structure Probe.SA2 (_ : Nat) (_ : Nat) where\n  y : Nat"
  let c10 ← parse "def Probe.sv2 : Probe.SA2 1 2 := Probe.SA2.mk 3"
  let c11 ← parse "structure Probe.SM (A : Type) (_ : Nat) where\n  x : A"
  let c12 ← parse "def Probe.smv : Probe.SM Nat 1 := Probe.SM.mk 2"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected anonymous parameter messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz anonymous parameter reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz anonymous parameter reader returned {v.tag?}")

/-- Wiz reports explicit-recursive-call (`@f`) parameter diagnostics for single
recursive definitions with implicit parameters. -/
def checkWizSingleRecursiveAtParameterDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz @-call parameter diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.a1 {n : Nat} : Nat → Nat\n  | .zero => .zero\n  | .succ k => @Probe.a1 k"
  let c2 ← parse "def Probe.a2 {a b : Nat} : Nat → Nat\n  | .zero => .zero\n  | .succ k => @Probe.a2 a"
  let c3 ← parse "def Probe.a3 {n : Nat} : Nat → Nat\n  | .zero => .zero\n  | .succ k => @Probe.a3"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "recursive call of Probe.a1 must pass the parameter n unchanged" m1
        checkEq "recursive call of @Probe.a2 without its parameter b" m2
        checkEq "Probe.a3 may only be used in structurally recursive calls (inside its equations, Probe.a3 is the definition: rename a local variable called Probe.a3)" m3
      | msgs => throw (IO.userError s!"unexpected @-call parameter diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz @-call parameter reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz @-call parameter reader returned {v.tag?}")

/-- Wiz rejects non-definition declarations wrapped in `partial` with the host's
`only definitions can be partial` diagnostic. -/
def checkWizPartialNonDefinitionDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial non-definition source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial axiom Probe.A : Type"
  let c2 ← parse "partial structure Probe.S where\n  x : Nat"
  let c3 ← parse "partial inductive Probe.I where\n  | mk"
  let c4 ← parse "partial coinductive Probe.C where\n  x : Nat"
  let c5 ← parse "partial class Probe.K where\n  m : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4), ("error", m5)] =>
        checkEq "only definitions can be partial" m1
        checkEq "only definitions can be partial" m2
        checkEq "only definitions can be partial" m3
        checkEq "only definitions can be partial" m4
        checkEq "only definitions can be partial" m5
      | msgs => throw (IO.userError s!"unexpected partial non-definition messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz partial non-definition reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial non-definition reader returned {v.tag?}")

/-- Wiz rejects structure/class/coinductive declarations in `mutual` blocks with the
host's `only definitions can be partial` diagnostic. -/
def checkWizMutualNonDefinitionDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual non-definition source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\nstructure Probe.S where\n  x : Nat\nend"
  let c2 ← parse "mutual\nclass Probe.K where\n  m : Nat\nend"
  let c3 ← parse "mutual\ncoinductive Probe.C where\n  x : Nat\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "only definitions can be partial" m1
        checkEq "only definitions can be partial" m2
        checkEq "only definitions can be partial" m3
      | msgs => throw (IO.userError s!"unexpected mutual non-definition messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual non-definition reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual non-definition reader returned {v.tag?}")

/-- Wiz handles explicit quantity annotations on coinductive observations. -/
def checkWizCoinductiveFieldQuantities : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz coinductive quantity source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.CQ1 where\n  1 x : Nat"
  let c2 ← parse "def Probe.vq1 : Probe.CQ1 := Probe.CQ1.mk 3"
  let c3 ← parse "coinductive Probe.CQ2 where\n  ω y : Nat"
  let c4 ← parse "def Probe.vq2 : Probe.CQ2 := Probe.CQ2.mk 4"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected coinductive quantity messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz coinductive quantity reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz coinductive quantity reader returned {v.tag?}")

/-- Wiz reports signature elaboration errors (unknown universe levels) for
coinductives, inductives, structures and classes itself. -/
def checkWizSignatureUniverseLevelDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz signature level diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.CU : Type u where\n  x : Nat"
  let c2 ← parse "inductive Probe.IU : Type u where\n  | mk"
  let c3 ← parse "structure Probe.SU : Type u where\n  x : Nat"
  let c4 ← parse "class Probe.KU : Type u where\n  m : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "unknown universe level 'u'" m1
        checkEq "unknown universe level 'u'" m2
        checkEq "unknown universe level 'u'" m3
        checkEq "unknown universe level 'u'" m4
      | msgs => throw (IO.userError s!"unexpected signature level diagnostic messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz signature level diagnostic reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz signature level diagnostic reader returned {v.tag?}")

/-- Wiz reports invalid quantity literals on declaration parameters and fields for
structures, classes, inductives and coinductives itself. -/
def checkWizDeclarationQuantityDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz declaration quantity source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.SQ where\n  2 x : Nat"
  let c2 ← parse "class Probe.KQ where\n  2 x : Nat"
  let c3 ← parse "inductive Probe.IQ where\n  | mk (2 x : Nat)"
  let c4 ← parse "coinductive Probe.CQ where\n  2 x : Nat"
  let c5 ← parse "structure Probe.SP (2 x : Nat) where\n  y : Nat"
  let c6 ← parse "inductive Probe.IP (2 x : Nat) where\n  | mk"
  let c7 ← parse "coinductive Probe.CP (2 x : Nat) where\n  y : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4),
         ("error", m5), ("error", m6), ("error", m7)] =>
        checkEq "'2' is not a quantity of this rig" m1
        checkEq "'2' is not a quantity of this rig" m2
        checkEq "'2' is not a quantity of this rig" m3
        checkEq "'2' is not a quantity of this rig" m4
        checkEq "'2' is not a quantity of this rig" m5
        checkEq "'2' is not a quantity of this rig" m6
        checkEq "'2' is not a quantity of this rig" m7
      | msgs => throw (IO.userError s!"unexpected declaration quantity messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz declaration quantity reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz declaration quantity reader returned {v.tag?}")

/-- Wiz rejects zero-quantity coinductive observations with the host projection
diagnostic instead of falling back. -/
def checkWizCoinductiveZeroQuantityDiagnostic : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz coinductive zero quantity source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.C0 where\n  0 y : Nat"
  let c2 ← parse "coinductive Probe.C1 where\n  a : Nat\n  0 y : Nat"
  let c3 ← parse "coinductive Probe.C2 where\n  0 y : Nat\n  a : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        let msg := "cannot project the field s, which has quantity 0; use let (x, y) := ... instead"
        checkEq msg m1
        checkEq msg m2
        checkEq msg m3
      | msgs => throw (IO.userError s!"unexpected coinductive zero quantity messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz coinductive zero quantity reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz coinductive zero quantity reader returned {v.tag?}")

/-- Wiz reports binder type diagnostics for omitted-signature inductives and
coinductives as well as classes. -/
def checkWizOmittedSignatureBinderDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz omitted signature binder source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.I1 (x : Foo) where\n  | mk"
  let c2 ← parse "inductive Probe.I2 {A : Type} (x : Foo) where\n  | mk"
  let c3 ← parse "class Probe.K1 (x : Foo) where\n  m : Nat"
  let c4 ← parse "coinductive Probe.C1 (x : Foo) where\n  y : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "unknown identifier 'Foo'" m1
        checkEq "unknown identifier 'Foo'" m2
        checkEq "unknown identifier 'Foo'" m3
        checkEq "unknown identifier 'Foo'" m4
      | msgs => throw (IO.userError s!"unexpected omitted signature binder messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz omitted signature binder reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz omitted signature binder reader returned {v.tag?}")

/-- Wiz reports structural-recursion diagnostics for single recursive definitions
with explicit parameters before the colon. -/
def checkWizSingleRecursiveParameterDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz single parameter diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.p1 (p : Nat) : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.p1 p (.succ n)"
  let c2 ← parse "def Probe.p2 (p : Nat) : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.p2 p .zero"
  let c3 ← parse "def Probe.p4 (p : Nat) : Nat → Nat → Nat\n  | .zero, m => .zero\n  | .succ n, m => Probe.p4 p m n"
  let c4 ← parse "def Probe.okp (p : Nat) : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.okp p n"
  let c5 ← parse "def Probe.okq (p : Nat) : Nat → Nat\n  | .zero => p\n  | .succ n => p"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  let tail := "\n  (structural recursion: a recursive call must be on a field of the matched constructor, like n in `| .succ n => … f n …`; for any other recursion, use `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq ("recursive call of Probe.p1 must be on a variable, not (. succ) n" ++ tail) m1
        checkEq ("recursive call of Probe.p2 must be on a variable, not . zero" ++ tail) m2
        checkEq ("recursive call of Probe.p4 on m, which is not structurally smaller" ++ tail) m3
      | msgs => throw (IO.userError s!"unexpected single parameter diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz single parameter diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz single parameter diagnostics reader returned {v.tag?}")

/-- Wiz rejects mutual blocks mixing definitions with axioms or inductives with the
host's `only definitions can be partial` diagnostic. -/
def checkWizMutualDefinitionMixDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual definition mix source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ndef Probe.f : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.f n\ninductive Probe.I : Type where\n  | mk\nend"
  let c2 ← parse "mutual\ndef Probe.f : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.f n\naxiom Probe.A : Type\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "only definitions can be partial" m1
        checkEq "only definitions can be partial" m2
      | msgs => throw (IO.userError s!"unexpected mutual definition mix messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual definition mix reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual definition mix reader returned {v.tag?}")

/-- Wiz reads single recursive calls with explicit parameters in the host's old
form when the call has at most one argument per matched column. -/
def checkWizSingleRecursiveOldFormDiagnostic : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz single old-form source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.p3 (p : Nat) : Nat → Nat\n  | .zero => .zero\n  | .succ n => Probe.p3 p"
  let c2 ← parse "def Probe.p6 (p : Nat) : Nat → Nat → Nat\n  | .zero, m => .zero\n  | .succ n, m => Probe.p6 p n m"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2] do
    f := Wiz.apply code f c
  let tail := "\n  (structural recursion: a recursive call must be on a field of the matched constructor, like n in `| .succ n => … f n …`; for any other recursion, use `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1)] =>
        checkEq ("recursive call of Probe.p3 on p, which is not a recursive field" ++ tail) m1
      | msgs => throw (IO.userError s!"unexpected single old-form diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz single old-form reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz single old-form reader returned {v.tag?}")

/-- Wiz checks structural arguments of explicit-recursive calls (@f) in single
recursive definitions with implicit parameters. -/
def checkWizSingleRecursiveAtStructuralDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz @-structural diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.a1 {n : Nat} : Nat → Nat\n  | .zero => .zero\n  | .succ k => @Probe.a1 n"
  let c2 ← parse "def Probe.a2 {n : Nat} : Nat → Nat\n  | .zero => .zero\n  | .succ k => @Probe.a2 n (.succ k)"
  let c3 ← parse "def Probe.ok {n : Nat} : Nat → Nat\n  | .zero => .zero\n  | .succ k => @Probe.ok n k"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  let tail := "\n  (structural recursion: a recursive call must be on a field of the matched constructor, like n in `| .succ n => … f n …`; for any other recursion, use `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "recursive call of Probe.a1 without its structural argument" m1
        checkEq ("recursive call of Probe.a2 must be on a variable, not (. succ) k" ++ tail) m2
      | msgs => throw (IO.userError s!"unexpected @-structural diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz @-structural diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz @-structural diagnostics reader returned {v.tag?}")

/-- Wiz keeps generated projection self binders distinct from declaration
parameters and fields named `self`, and handles self-named parameters across all
declaration kinds. -/
def checkWizSelfNamedDeclarationBinders : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.elabCommand c9;\n" ++
    "  Elab.elabCommand c10;\n" ++
    "  Elab.elabCommand c11;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz self-named binders source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.S (self : Nat) where\n  y : self = self"
  let c2 ← parse "def Probe.v : Probe.S 1 := Probe.S.mk rfl"
  let c3 ← parse "structure Probe.F where\n  self : Nat"
  let c4 ← parse "def Probe.fv : Probe.F := Probe.F.mk 2"
  let c5 ← parse "def Probe.fw : Nat := Probe.F.self Probe.fv"
  let c6 ← parse "class Probe.K (self : Nat) where\n  m : Nat"
  let c7 ← parse "def Probe.kv : Probe.K 1 := Probe.K.mk 2"
  let c8 ← parse "inductive Probe.I (self : Nat) where\n  | mk"
  let c9 ← parse "def Probe.iv : Probe.I 1 := Probe.I.mk"
  let c10 ← parse "coinductive Probe.C (self : Nat) where\n  y : Nat"
  let c11 ← parse "def Probe.cv : Probe.C 1 := Probe.C.mk 2"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected self-named binder messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz self-named binder reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz self-named binder reader returned {v.tag?}")

/-- Wiz reports class projection name collisions (constructor `mk` or existing
projection names) with the host duplicate-declaration diagnostic. -/
def checkWizClassProjectionConflictDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz class projection conflict source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "class Probe.K where\n  mk : Nat"
  let c2 ← parse "def Probe.K2.y : Nat := 1"
  let c3 ← parse "class Probe.K2 where\n  y : Nat"
  let c4 ← parse "def Probe.K3.y : Nat := 1"
  let c5 ← parse "class Probe.K3 where\n  x : Nat\n  y : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "'Probe.K.mk' has already been declared" m1
        checkEq "'Probe.K2.y' has already been declared" m2
        checkEq "'Probe.K3.y' has already been declared" m3
      | msgs => throw (IO.userError s!"unexpected class projection conflict messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz class projection conflict reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz class projection conflict reader returned {v.tag?}")

/-- Wiz rejects imports inside `partial` and `mutual` wrappers with the host's
dedicated diagnostics. -/
def checkWizImportWrapperDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz import wrapper source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial import Prelude"
  let c2 ← parse "mutual\nimport Prelude\ndef Probe.x : Nat := 1\nend"
  let c3 ← parse "mutual\nimport Prelude\nstructure Probe.S where\n  x : Nat\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  let partialMsg := "`import` is not allowed inside `partial`: imports go at the top level of a file, before every other command"
  let mutualMsg := "`import` is not allowed inside a `mutual` block: imports go at the top level of a file, before every other command"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq partialMsg m1
        checkEq mutualMsg m2
        checkEq mutualMsg m3
      | msgs => throw (IO.userError s!"unexpected import wrapper messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz import wrapper reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz import wrapper reader returned {v.tag?}")

/-- Wiz reports conflicts between coinductive generated declarations
(descriptions, observations, constructors) and existing names. -/
def checkWizCoinductiveGeneratedNameConflicts : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz coinductive generated conflict source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.C.x : Nat := 1"
  let c2 ← parse "coinductive Probe.C where\n  x : Nat"
  let c3 ← parse "def Probe.D.desc : Nat := 1"
  let c4 ← parse "coinductive Probe.D where\n  x : Nat"
  let c5 ← parse "def Probe.E.mk : Nat := 1"
  let c6 ← parse "coinductive Probe.E where\n  x : Nat"
  let c7 ← parse "def Probe.F.mk : Nat := 1"
  let c8 ← parse "coinductive Probe.F where\n  mk : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "'Probe.C.x' has already been declared" m1
        checkEq "'Probe.D.desc' has already been declared" m2
        checkEq "'Probe.E.mk' has already been declared" m3
        checkEq "'Probe.F.mk' has already been declared" m4
      | msgs => throw (IO.userError s!"unexpected coinductive generated conflict messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz coinductive generated conflict reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz coinductive generated conflict reader returned {v.tag?}")

/-- Wiz reports conflicts between inductive generated declarations
(descriptions and constructors) and existing names. -/
def checkWizInductiveGeneratedNameConflicts : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive generated conflict source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.I.desc : Nat := 1"
  let c2 ← parse "inductive Probe.I where\n  | mk"
  let c3 ← parse "def Probe.J.mk : Nat := 1"
  let c4 ← parse "inductive Probe.J where\n  | mk"
  let c5 ← parse "def Probe.L.foo : Nat := 1"
  let c6 ← parse "inductive Probe.L where\n  | foo"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "'Probe.I.desc' has already been declared" m1
        checkEq "'Probe.J.mk' has already been declared" m2
        checkEq "'Probe.L.foo' has already been declared" m3
      | msgs => throw (IO.userError s!"unexpected inductive generated conflict messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inductive generated conflict reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive generated conflict reader returned {v.tag?}")

/-- Wiz reports conflicts between generated structure/class constructors and
existing declarations, while keeping the host skip behavior for existing projections. -/
def checkWizStructureGeneratedNameConflicts : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz structure generated conflict source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.S.mk : Nat := 1"
  let c2 ← parse "structure Probe.S where\n  x : Nat"
  let c3 ← parse "def Probe.K.mk : Nat := 1"
  let c4 ← parse "class Probe.K where\n  x : Nat"
  let c5 ← parse "def Probe.M.x : Nat := 1"
  let c6 ← parse "structure Probe.M where\n  x : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "'Probe.S.mk' has already been declared" m1
        checkEq "'Probe.K.mk' has already been declared" m2
      | msgs => throw (IO.userError s!"unexpected structure generated conflict messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz structure generated conflict reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz structure generated conflict reader returned {v.tag?}")

/-- Wiz reports elaboration errors in infinitary recursive coinductive field
domains itself. -/
def checkWizCoinductiveRecursiveDomainDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz coinductive domain diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "coinductive Probe.C1 where\n  x : Foo → Probe.C1"
  let c2 ← parse "coinductive Probe.C2 (A : Type) where\n  x : Foo → Probe.C2 A"
  let c3 ← parse "coinductive Probe.C3 where\n  x : Unit → Probe.C3"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "unknown identifier 'Foo'" m1
        checkEq "unknown identifier 'Foo'" m2
      | msgs => throw (IO.userError s!"unexpected coinductive domain diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz coinductive domain diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz coinductive domain diagnostics reader returned {v.tag?}")

/-- Wiz elaborates unrecognized inductive signatures in the parameter context so
elaboration errors report before signature shape errors. -/
def checkWizInductiveSignatureElaborationDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive signature elaboration source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.I1 : Foo where\n  | mk"
  let c2 ← parse "inductive Probe.I2 : (x : Nat) → Foo where\n  | mk"
  let c3 ← parse "inductive Probe.I3 : Nat where\n  | mk"
  let c4 ← parse "inductive Probe.I4.{u} : Sort u where\n  | mk"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "unknown identifier 'Foo'" m1
        checkEq "unknown identifier 'Foo'" m2
        checkEq "the type of an inductive must be a sequence of arrows ending in Type u or Prop" m3
        checkEq "the type of an inductive must end in Type u or Prop, not Sort u" m4
      | msgs => throw (IO.userError s!"unexpected inductive signature elaboration messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inductive signature elaboration reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive signature elaboration reader returned {v.tag?}")

/-- Wiz reports partial definitions with no found witness using the host message
including the pretty-printed type. -/
def checkWizPartialNoWitnessDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial no witness source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial def Probe.f1 : Empty := Probe.f1"
  let c2 ← parse "partial def Probe.f2 : Empty × Nat := (Probe.f2.1, 0)"
  let c3 ← parse "partial def Probe.ok : Nat := 0"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "partial definition Probe.f1: no witness found for its type Empty; give one with `partial (default := w) def Probe.f1 …` (the kernel takes Probe.f1 only if its type is inhabited)" m1
        checkEq "partial definition Probe.f2: no witness found for its type Empty × Nat; give one with `partial (default := w) def Probe.f2 …` (the kernel takes Probe.f2 only if its type is inhabited)" m2
      | msgs => throw (IO.userError s!"unexpected partial no witness messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz partial no witness reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial no witness reader returned {v.tag?}")

/-- Wiz reports single recursive call parameter and implicit structural diagnostics
through the non-`@` call form, including changed-parameter calls. -/
def checkWizSingleRecursiveCallShapeDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz single call-shape diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.h : {n : Nat} → Nat\n  | .zero => .zero\n  | .succ k => Probe.h k"
  let c2 ← parse "def Probe.w (p : Nat) : Nat → Nat\n  | .zero => p\n  | .succ n => Probe.w n .zero"
  let c3 ← parse "def Probe.l (p : Nat) : Nat → Nat → Nat\n  | .zero, m => m\n  | .succ n, m => Probe.l (p + 1) n"
  let c4 ← parse "def Probe.len {A : Type} : List A → Nat\n  | .nil => 0\n  | .cons _ xs => Probe.len xs"
  let c5 ← parse "def Probe.count (acc : Nat) : List Nat → Nat\n  | .nil => acc\n  | .cons _ xs => Probe.count (acc + 1) xs"
  let c6 ← parse "def Probe.h2 : {n : Nat} → Nat\n  | .zero => .zero\n  | .succ k => @Probe.h2 k"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "recursive call of Probe.h: its structural argument is implicit; use @Probe.h" m1
        checkEq "recursive call of Probe.w must pass the parameter p unchanged" m2
        checkEq "recursive call of Probe.l leaves out matched arguments, so it cannot change a parameter before the colon" m3
      | msgs => throw (IO.userError s!"unexpected single call-shape diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz single call-shape diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz single call-shape diagnostics reader returned {v.tag?}")

/-- Wiz applies the host call-shape rules to explicit `@` recursive calls,
including fixed-parameter checks, old-form calls, changed parameters and omitted
matched arguments. -/
def checkWizSingleRecursiveAtCallShapeDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz @ call-shape diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.at1 (p : Nat) : Nat → Nat\n  | .zero => p\n  | .succ n => @Probe.at1 .zero (.succ n)"
  let c2 ← parse "def Probe.at2 (p : Nat) : Nat → Nat\n  | .zero => p\n  | .succ n => @Probe.at2 .zero"
  let c3 ← parse "def Probe.at3 (p : Nat) : Nat → Nat → Nat\n  | .zero, m => p\n  | .succ n, m => @Probe.at3 (p + 1) n"
  let c4 ← parse "def Probe.at4 (p : Nat) : Nat → Nat\n  | .zero => p\n  | .succ n => @Probe.at4 .zero n"
  let c5 ← parse "def Probe.at5 (p : Nat) : Nat → Nat\n  | .zero => p\n  | .succ n => @Probe.at5 p n"
  let c6 ← parse "def Probe.at6 {A : Type} (p : Nat) : List A → Nat\n  | .nil => p\n  | .cons _ xs => @Probe.at6 A p xs"
  let c7 ← parse "def Probe.at7 {A : Type} (p : Nat) : List A → Nat\n  | .nil => p\n  | .cons _ xs => @Probe.at7 A p xs"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7] do
    f := Wiz.apply code f c
  let tail := "\n  (structural recursion: a recursive call must be on a field of the matched constructor, like n in `| .succ n => … f n …`; for any other recursion, use `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "recursive call of Probe.at1 must pass the parameter p unchanged" m1
        checkEq ("recursive call of Probe.at2 must be on a variable, not . zero" ++ tail) m2
        checkEq "recursive call of Probe.at3 leaves out matched arguments, so it cannot change a parameter before the colon" m3
      | msgs => throw (IO.userError s!"unexpected @ call-shape diagnostics messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz @ call-shape diagnostics reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz @ call-shape diagnostics reader returned {v.tag?}")

/-- Wiz normalizes old-form single recursive definitions (omitted fixed
parameters in non-`@` and `@` calls) before elaborating the equations body. -/
def checkWizSingleRecursiveOldFormNormalization : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz old-form normalization source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.of1 (p : Nat) : Nat → Nat\n  | .zero => p\n  | .succ n => Probe.of1 n"
  let c2 ← parse "def Probe.of2 (p : Nat) : Nat → Nat\n  | .zero => p\n  | .succ n => @Probe.of2 n"
  let c3 ← parse "def Probe.of3 {A : Type} (p : Nat) : List A → Nat\n  | .nil => p\n  | .cons _ xs => Probe.of3 xs"
  let c4 ← parse "def Probe.of4 {A : Type} (p : Nat) : List A → Nat\n  | .nil => p\n  | .cons _ xs => @Probe.of4 A xs"
  let c5 ← parse "def Probe.of5 (p : Nat) : Nat → Nat → Nat\n  | .zero, m => p\n  | .succ n, m => Probe.of5 n m"
  let c6 ← parse "def Probe.of6 (p : Nat) : Nat → Nat\n  | .zero => p\n  | .succ n => Probe.of6 .zero n"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected old-form normalization messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz old-form normalization reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz old-form normalization reader returned {v.tag?}")

/-- Wiz elaborates inductive constructor fields in declaration order, so references
to later or self fields report the host's unknown-identifier diagnostics. -/
def checkWizInductiveFieldOrderDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive field-order source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.IO1 where\n  | mk (a : b = b) (b : Nat)"
  let c2 ← parse "inductive Probe.IO2 where\n  | mk (f : (h : b) → Probe.IO2) (b : Nat)"
  let c3 ← parse "inductive Probe.IO3 : Nat → Type where\n  | mk (f : Probe.IO3 b) (b : Nat) : Probe.IO3 0"
  let c4 ← parse "inductive Probe.IO4 where\n  | mk (b : Nat) (a : b = b)"
  let c5 ← parse "inductive Probe.IO5 : Nat → Type where\n  | mk (b : Nat) (f : Probe.IO5 b) : Probe.IO5 0"
  let c6 ← parse "inductive Probe.IO6 : Nat → Type where\n  | mk (f : (h : Nat) → Probe.IO6 h) : Probe.IO6 0"
  let c7 ← parse "inductive Probe.IO7 where\n  | mk (a : a = a)"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "unknown identifier 'b'" m1
        checkEq "unknown identifier 'b'" m2
        checkEq "unknown identifier 'b'" m3
        checkEq "unknown identifier 'a'" m4
      | msgs => throw (IO.userError s!"unexpected inductive field-order messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inductive field-order reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive field-order reader returned {v.tag?}")

/-- Wiz finds a single recursive definition's structural column even when it is
not the first pattern, normalizing and diagnosing recursive calls there. -/
def checkWizSingleRecursiveLaterStructuralColumn : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz later structural column source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.p1 : Nat → Nat → Nat\n  | m, .zero => m\n  | m, .succ n => Probe.p1 m n"
  let c2 ← parse "def Probe.p2 (p : Nat) : Nat → Nat → Nat\n  | m, .zero => p\n  | m, .succ n => Probe.p2 p m n"
  let c3 ← parse "def Probe.p3 (p : Nat) : Nat → Nat → Nat\n  | m, .zero => p\n  | m, .succ n => Probe.p3 m n"
  let c4 ← parse "def Probe.e1 : Nat → Nat → Nat\n  | m, .zero => m\n  | m, .succ n => Probe.e1 n m"
  let c5 ← parse "def Probe.e2 : Nat → Nat → Nat\n  | m, .zero => m\n  | m, .succ n => Probe.e2 m (.succ n)"
  let c6 ← parse "def Probe.p4 (acc : Nat) : Nat → Nat → Nat\n  | m, .zero => acc\n  | m, .succ n => Probe.p4 (acc + 1) m n"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  let tail := "\n  (structural recursion: a recursive call must be on a field of the matched constructor, like n in `| .succ n => … f n …`; for any other recursion, use `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq ("recursive call of Probe.e1 on m, which is not structurally smaller" ++ tail) m1
        checkEq ("recursive call of Probe.e2 must be on a variable, not (. succ) n" ++ tail) m2
      | msgs => throw (IO.userError s!"unexpected later structural column messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz later structural column reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz later structural column reader returned {v.tag?}")

/-- Wiz reports single recursive calls through all-variable and catch-all clauses
using the host's variable-field classification. -/
def checkWizSingleRecursiveAllVariableClauses : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz all-variable clause source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.nc : Nat → Nat\n  | n => Probe.nc n"
  let c2 ← parse "def Probe.av2 : Nat → Nat → Nat\n  | n, m => Probe.av2 n m"
  let c3 ← parse "def Probe.ca : Nat → Nat\n  | .zero => 0\n  | n => Probe.ca n"
  let c4 ← parse "def Probe.av : Nat → Nat\n  | n => n"
  let c5 ← parse "def Probe.cv : Nat → Nat\n  | .zero => 0\n  | n => n"
  let c6 ← parse "def Probe.cw : Nat → Nat\n  | .zero => 0\n  | _ => 1"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  let tail := "\n  (structural recursion: a recursive call must be on a field of the matched constructor, like n in `| .succ n => … f n …`; for any other recursion, use `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq ("recursive call of Probe.nc on n, which is not structurally smaller" ++ tail) m1
        checkEq ("recursive call of Probe.av2 on n, which is not structurally smaller" ++ tail) m2
        checkEq ("recursive call of Probe.ca on n, which is not a recursive field" ++ tail) m3
      | msgs => throw (IO.userError s!"unexpected all-variable clause messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz all-variable clause reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz all-variable clause reader returned {v.tag?}")

/-- Wiz handles `n + k` patterns in single recursive definitions, reporting
host diagnostics for non-variable recursive arguments. -/
def checkWizSingleRecursivePlusKPatterns : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz plus-k pattern source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.pk : Nat → Nat\n  | 0 => 0\n  | n + 1 => Probe.pk n"
  let c2 ← parse "def Probe.pk1 (p : Nat) : Nat → Nat\n  | 0 => p\n  | n + 1 => Probe.pk1 p n"
  let c3 ← parse "def Probe.pk2 : Nat → Nat\n  | 0 => 0\n  | n + 1 => Probe.pk2 (n + 1)"
  let c4 ← parse "def Probe.pk3 : Nat → Nat\n  | 0 => 0\n  | 1 => 0\n  | n + 2 => Probe.pk3 (n + 1)"
  let c5 ← parse "def Probe.pk5 (p : Nat) : Nat → Nat\n  | 0 => p\n  | n + 1 => Probe.pk5 n"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  let tail := "\n  (structural recursion: a recursive call must be on a field of the matched constructor, like n in `| .succ n => … f n …`; for any other recursion, use `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq ("recursive call of Probe.pk2 must be on a variable, not n + 1" ++ tail) m1
        checkEq ("recursive call of Probe.pk3 must be on a variable, not n + 1" ++ tail) m2
      | msgs => throw (IO.userError s!"unexpected plus-k pattern messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz plus-k pattern reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz plus-k pattern reader returned {v.tag?}")

/-- Wiz converts recursive match definitions to equations and handles them through
the no-callback structural recursion path. -/
def checkWizRecursiveMatchDefinitionsNoFallback : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive match definition source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.dm1 (n : Nat) : Nat := match n with\n  | .zero => 0\n  | .succ k => Probe.dm1 k"
  let c2 ← parse "def Probe.dm2 (p : Nat) (n : Nat) : Nat := match n with\n  | .zero => p\n  | .succ k => Probe.dm2 p k"
  let c3 ← parse "def Probe.dm3 (p : Nat) : Nat → Nat := fun n => match n with\n  | .zero => p\n  | .succ k => Probe.dm3 k"
  let c4 ← parse "def Probe.dm4 (p : Nat) : Nat → Nat := fun n => match n with\n  | .zero => p\n  | .succ k => Probe.dm4 p k"
  let c5 ← parse "def Probe.dm5 (n : Nat) : Nat := match n with\n  | .zero => 0\n  | .succ k => Nat.add n (Probe.dm5 k)"
  let c6 ← parse "def Probe.dm6 (n : Nat) : Nat := match n with\n  | .zero => 0\n  | .succ k => Probe.dm6 (.succ k)"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  let tail := "\n  (structural recursion: a recursive call must be on a field of the matched constructor, like n in `| .succ n => … f n …`; for any other recursion, use `partial def`)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq ("recursive call of Probe.dm6 must be on a variable, not (. succ) k" ++ tail) m
      | msgs => throw (IO.userError s!"unexpected recursive match definition messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz recursive match definition reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive match definition reader returned {v.tag?}")

/-- Wiz stops generating an inductive's commands after the first generated
target-index error, avoiding cascading generated-command diagnostics. -/
def checkWizInductiveGeneratedCommandErrors : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive generated-command diagnostics source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.T1 : Nat → Type where\n  | mk (n : Bool) : Probe.T1 n"
  let c2 ← parse "inductive Probe.T2 : Nat → Type where\n  | mk (n : Nat) : Probe.T2 n"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq "type mismatch\n  expected: Nat\n  inferred: Bool" m
      | msgs => throw (IO.userError s!"unexpected inductive generated-command messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inductive generated-command reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive generated-command reader returned {v.tag?}")

/-- Wiz reports inductive generated-recursor conflicts with the host's detailed
type message for normal, indexed and additive/linear recursors. -/
def checkWizInductiveRecursorConflicts : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 c7 c8 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  Elab.elabCommand c7;\n" ++
    "  Elab.elabCommand c8;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive recursor conflict source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.I.rec : Nat := 1"
  let c2 ← parse "inductive Probe.I where\n  | mk"
  let c3 ← parse "def Probe.J.casesOn : Nat := 1"
  let c4 ← parse "inductive Probe.J where\n  | mk"
  let c5 ← parse "def Probe.L.casesOnA : Nat := 1"
  let c6 ← parse "inductive Probe.L where\n  | mk"
  let c7 ← parse "def Probe.K.recN : Nat := 1"
  let c8 ← parse "inductive Probe.K : Nat → Type where\n  | mk : Probe.K 0"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6, c7, c8] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "'Probe.I.rec' has already been declared\n  (0 motive : Probe.I → Sort v) → motive Probe.I.mk → (x : Probe.I) → motive x" m1
        checkEq "'Probe.J.casesOn' has already been declared\n  (0 motive : Probe.J → Sort v) → motive Probe.J.mk → (x : Probe.J) → motive x" m2
        checkEq "kernel rejected Probe.L.casesOnA: 'Probe.L.casesOnA' has already been declared\n  (0 motive : Probe.L → Sort v) → (1 m : (t : Enum [mk]) → ecase t [ULift (motive Probe.L.mk)]) → (x : Probe.L) → motive x" m3
        checkEq "'Probe.K.recN' has already been declared\n  (0 motive : Sort v) → motive → {0 x : Nat} → Probe.K x → motive" m4
      | msgs => throw (IO.userError s!"unexpected inductive recursor conflict messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inductive recursor conflict reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive recursor conflict reader returned {v.tag?}")

/-- Wiz type-checks inductive constructor target indices with a temporary type
placeholder, reporting host type-mismatch diagnostics for recursive field targets. -/
def checkWizInductiveRecursiveTargetDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inductive recursive target source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.T1 : Nat → Type where\n  | mk (f : Probe.T1 0) : Probe.T1 f"
  let c2 ← parse "inductive Probe.T2 : Nat → Type where\n  | mk (f : Probe.T2 0) : Probe.T2 0"
  let c3 ← parse "inductive Probe.T3 : Nat → Type where\n  | mk (n : Nat) : Probe.T3 n"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq "type mismatch\n  expected: Nat\n  inferred: Probe.T1 0" m
      | msgs => throw (IO.userError s!"unexpected inductive recursive target messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inductive recursive target reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inductive recursive target reader returned {v.tag?}")

/-- Wiz stops mutual inductive generated commands at the first member-result
type mismatch and reports it like the host. -/
def checkWizMutualInductiveResultMismatch : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual inductive result mismatch source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.A : Type where\n  | a\ninductive Probe.B : Type 1 where\n  | b\nend"
  let c2 ← parse "mutual\ninductive Probe.C : Type where\n  | c\ninductive Probe.D : Type where\n  | d\nend"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq "type mismatch\n  expected: Type 1\n  inferred: Type" m
      | msgs => throw (IO.userError s!"unexpected mutual inductive result mismatch messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual inductive result mismatch reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual inductive result mismatch reader returned {v.tag?}")

/-- Wiz reports mutual definitions without a type using the host's partial
definition diagnostic instead of falling back. -/
def checkWizMutualMissingTypeDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual missing type source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\npartial def Probe.q := 1\nend"
  let c2 ← parse "mutual\ndef Probe.f := 1\nend"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "a partial definition needs a type" m1
        checkEq "a partial definition needs a type" m2
      | msgs => throw (IO.userError s!"unexpected mutual missing type messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual missing type reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual missing type reader returned {v.tag?}")

/-- Wiz reports a non-string `#plot` widget result with the host diagnostic. -/
def checkWizPlotNonStringDiagnostic : IO Unit := do
  let src := "import Elab\n" ++
    "def Plot.widget (x : Nat) : Nat := 1\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz plot non-string source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let text := "#plot 1"
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", msg)] =>
        checkEq "#plot: the value is not a string (expected a Plot.Chart)" msg
      | msgs => throw (IO.userError s!"unexpected plot non-string messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz plot non-string reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz plot non-string reader returned {v.tag?}")

/-- Wiz reports the host literal-pattern equality-test diagnostic for structural
recursion on a non-Nat first argument. -/
def checkWizSingleRecursiveLiteralPatternDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz literal pattern source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.fs : String → Nat\n  | \"a\" => 0\n  | _ => Probe.fs \"b\""
  let c2 ← parse "def Probe.fs2 : String → Nat\n  | \"a\" => 0\n  | s => Probe.fs2 s"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        let expected := "structural recursion: the first argument must be matched by its constructors, and a literal pattern on String is an equality test"
        checkEq expected m1
        checkEq expected m2
      | msgs => throw (IO.userError s!"unexpected literal pattern messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz literal pattern reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz literal pattern reader returned {v.tag?}")

/-- Wiz reports the host `n + k`-pattern diagnostic on a non-Nat structural
type. -/
def checkWizSingleRecursivePlusKNonNatDiagnostic : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz plus-k non-Nat source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.f : String → Nat\n  | s + 1 => 0\n  | _ => Probe.f \"a\""
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) c1
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq "a pattern `n + k` needs a Nat, not String" m
      | msgs => throw (IO.userError s!"unexpected plus-k non-Nat messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz plus-k non-Nat reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz plus-k non-Nat reader returned {v.tag?}")

/-- Wiz elaborates structure and class fields in order and reports field type
errors directly without falling back. -/
def checkWizStructureFieldOrderAndTypeDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz structure field order/type source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "structure Probe.S1 where\n  a : b = b\n  b : Nat"
  let c2 ← parse "structure Probe.S2 where\n  x : 1"
  let c3 ← parse "class Probe.K where\n  m : q = q\n  q : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "unknown identifier 'b'" m1
        checkEq "type expected, got a term of type Nat" m2
        checkEq "unknown identifier 'q'" m3
      | msgs => throw (IO.userError s!"unexpected structure field order/type messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz structure field order/type reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz structure field order/type reader returned {v.tag?}")

/-- Wiz handles inferred recursive definitions: it reports the host
recursive-without-equations diagnostic for an unshadowed self-call, while
local shadowing still declares an inferred definition and duplicate names are
reported before body inference. -/
def checkWizInferredRecursiveDefDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.dup (n : Nat) : Nat := n\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  a ← Elab.lookupOp \"Probe.shadow\";\n" ++
    "  b ← Elab.lookupOp \"Probe.shadowLet\";\n" ++
    "  match a with\n" ++
    "  | .some _ => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 1\n" ++
    "    | .none => Elab.HostM.pure 0\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz inferred recursive def source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.rec (n : Nat) := Probe.rec n"
  let c2 ← parse "def Probe.mrec (n : Nat) := match n with\n  | .zero => Probe.mrec n\n  | .succ k => k"
  let c3 ← parse "def Probe.shadow (n : Nat) := (fun (Probe.shadow : Nat) => Probe.shadow) n"
  let c4 ← parse "def Probe.shadowLet (n : Nat) := let Probe.shadowLet := n; Probe.shadowLet"
  let c5 ← parse "def Probe.dup (n : Nat) := Probe.dup n"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (!hs.base.globals.contains "Probe.rec") "invalid inferred recursive Probe.rec was declared"
      check (!hs.base.globals.contains "Probe.mrec") "invalid inferred recursive Probe.mrec was declared"
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        let tail := " in a definition without equations; write it as equations (`def X … : T | p => …`), or as `:= match y with | p => …` on its own parameters, or make it `partial`"
        checkEq (String.append "recursive call to Probe.rec" (String.replace tail "X" "Probe.rec")) m1
        checkEq (String.append "recursive call to Probe.mrec" (String.replace tail "X" "Probe.mrec")) m2
        checkEq "'Probe.dup' has already been declared" m3
      | msgs => throw (IO.userError s!"unexpected inferred recursive def messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz inferred recursive def reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz inferred recursive def reader returned {v.tag?}")

/-- Wiz elaborates every generated command of a mutual inductive block and its
deriving clauses even after an earlier generated recursor conflict, matching the
host's cascade of unknown-identifier diagnostics for the member aliases. -/
def checkWizMutualGeneratedCommandCascades : IO Unit := do
  let src := "import Elab\n" ++
    "import Deriving\n" ++
    "def Probe.A_B.rec : Nat := 1\n" ++
    "def Probe.E_F.casesOn : Nat := 1\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual command cascades source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\ninductive Probe.A where\n  | a\ninductive Probe.B where\n  | b\nend"
  let c2 ← parse "mutual\ninductive Probe.E where\n  | e\ninductive Probe.F where\n  | f\nderiving Text.Repr\nend"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      check (!hs.base.globals.contains "Probe.A_B") "failed mutual family Probe.A_B was declared"
      check (!hs.base.globals.contains "Probe.E_F") "failed mutual family Probe.E_F was declared"
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3),
         ("error", m4), ("error", m5), ("error", m6), ("error", m7)] =>
        checkEq "'Probe.A_B.rec' has already been declared\n  (0 motive : (x : Probe.A_B.Index) → Probe.A_B x → Sort v) → motive Probe.A_B.Index.Probe_A Probe.A.a → motive Probe.A_B.Index.Probe_B Probe.B.b → {0 x : Probe.A_B.Index} → (x' : Probe.A_B x) → motive x x'" m1
        checkEq "unknown identifier 'Probe.A_B'" m2
        checkEq "unknown identifier 'Probe.A_B'" m3
        checkEq "'Probe.E_F.casesOn' has already been declared\n  (0 motive : (x : Probe.E_F.Index) → Probe.E_F x → Sort v) → motive Probe.E_F.Index.Probe_E Probe.E.e → motive Probe.E_F.Index.Probe_F Probe.F.f → {0 x : Probe.E_F.Index} → (x' : Probe.E_F x) → motive x x'" m4
        checkEq "unknown identifier 'Probe.E_F'" m5
        checkEq "unknown identifier 'Probe.E_F'" m6
        checkEq "deriving Text.Repr for Probe.E_F: not an inductive type or structure: Probe.E_F" m7
      | msgs => throw (IO.userError s!"unexpected mutual cascade messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual cascade reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual cascade reader returned {v.tag?}")

/-- Wiz matches the host's mixed mutual inductive/axiom failure state: a failure
on the first inductive member rolls staged placeholders back, while a failure
after an earlier inductive member leaves the host's staged placeholder state. -/
def checkWizMutualMixedFailureState : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.I.rec : Nat := 1\n" ++
    "def Probe.J.rec : Nat := 1\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  a ← Elab.lookupOp \"Probe.ax\";\n" ++
    "  b ← Elab.lookupOp \"Probe.I\";\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  d ← Elab.lookupOp \"Probe.ax2\";\n" ++
    "  e ← Elab.lookupOp \"Probe.I2\";\n" ++
    "  g ← Elab.lookupOp \"Probe.J\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 0\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 0\n" ++
    "    | .none => match d with\n" ++
    "      | .some _ => match e with\n" ++
    "        | .some _ => match g with\n" ++
    "          | .some _ => Elab.HostM.pure 1\n" ++
    "          | .none => Elab.HostM.pure 0\n" ++
    "        | .none => Elab.HostM.pure 0\n" ++
    "      | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mixed mutual failure source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\naxiom Probe.ax : Nat\ninductive Probe.I where\n  | mk : Probe.I\nend"
  let c2 ← parse "mutual\ninductive Probe.I2 where\n  | mk : Probe.I2\naxiom Probe.ax2 : Nat\ninductive Probe.J where\n  | mk : Probe.J\nend"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "'Probe.I.rec' has already been declared\n  (0 motive : Probe.I → Sort v) → motive Probe.I.mk → (x : Probe.I) → motive x" m1
        checkEq "'Probe.J.rec' has already been declared\n  (0 motive : Probe.J → Sort v) → motive Probe.J.mk → (x : Probe.J) → motive x" m2
      | msgs => throw (IO.userError s!"unexpected mixed mutual failure messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mixed mutual failure reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mixed mutual failure reader returned {v.tag?}")

/-- Wiz reports partial-definition duplicate and missing-type diagnostics with
the host's precedence, including bodies/default witnesses that otherwise fall back. -/
def checkWizPartialDefDiagnosticPrecedence : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.p : Nat := 1\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.q\";\n" ++
    "  b ← Elab.lookupOp \"Probe.r\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 0\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 0\n" ++
    "    | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial diagnostic source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial def Probe.p := 1"
  let c2 ← parse "partial def Probe.q := native_refl"
  let c3 ← parse "partial def Probe.r := 1"
  let c4 ← parse "partial (default := Probe.p) def Probe.p : Nat := 1"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "'Probe.p' has already been declared" m1
        checkEq "a partial definition needs a type" m2
        checkEq "a partial definition needs a type" m3
        checkEq "'Probe.p' has already been declared" m4
      | msgs => throw (IO.userError s!"unexpected partial diagnostic messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz partial diagnostic reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial diagnostic reader returned {v.tag?}")

/-- Equation definitions check duplicate declaration names before shape/native/by
fallback paths, matching the host diagnostic precedence without host callbacks. -/
def checkWizDefEqnsDuplicatePrecedence : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.df : Nat := 1\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.df\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 1\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz defEqns duplicate source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.df (n : Nat) : Nat\n  | n => Probe.df n"
  let c2 ← parse "def Probe.df (n : Nat) : Nat\n  | _ => native_refl"
  let c3 ← parse "def Probe.df (n : Nat) : Nat\n  | .zero => 1\n  | .succ k => Probe.df k"
  let c4 ← parse "def Probe.df (n : Nat) : (by exact Nat)\n  | n => n"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "'Probe.df' has already been declared" m1
        checkEq "'Probe.df' has already been declared" m2
        checkEq "'Probe.df' has already been declared" m3
        checkEq "'Probe.df' has already been declared" m4
      | msgs => throw (IO.userError s!"unexpected defEqns duplicate messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz defEqns duplicate reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz defEqns duplicate reader returned {v.tag?}")

/-- Inductive, coinductive, structure and class declarations check duplicate
names before their shape/field/quantity validation, matching the host order. -/
def checkWizTypeCommandDuplicatePrecedence : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.I : Type := Nat\n" ++
    "def Probe.C : Type := Nat\n" ++
    "def Probe.S : Type := Nat\n" ++
    "def Probe.K : Type := Nat\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz type duplicate source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "inductive Probe.I where\n  | bad.name"
  let c2 ← parse "coinductive Probe.C where\n  x : Nat\n  x : Bool"
  let c3 ← parse "structure Probe.S where myctor ::"
  let c4 ← parse "class Probe.K where\n  private x : Nat"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "'Probe.I' has already been declared" m1
        checkEq "'Probe.C' has already been declared" m2
        checkEq "'Probe.S' has already been declared" m3
        checkEq "'Probe.K' has already been declared" m4
      | msgs => throw (IO.userError s!"unexpected type duplicate messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz type duplicate reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz type duplicate reader returned {v.tag?}")

/-- Partial definitions elaborate explicit witnesses and bodies containing
`native_refl`, self-references or shadowed names in Wiz, reporting witness/body errors
like the host without falling back. -/
def checkWizPartialNativeAndWitnessErrors : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.b\";\n" ++
    "  b ← Elab.lookupOp \"Probe.d\";\n" ++
    "  c ← Elab.lookupOp \"Probe.e\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 0\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 0\n" ++
    "    | .none => match c with\n" ++
    "      | .some _ => Elab.HostM.pure 1\n" ++
    "      | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial native/witness source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial (default := native_refl) def Probe.a : Nat := 1"
  let c2 ← parse "partial (default := Probe.b) def Probe.b : Nat := 1"
  let c3 ← parse "partial def Probe.d : Nat := native_refl"
  let c4 ← parse "partial (default := (fun (Probe.e : Nat) => Probe.e) 0) def Probe.e : Nat := Probe.e"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      let nativeMsg := "native_refl can only be the whole body of a definition, `def X : a = b := native_refl` (with --trust-native)"
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq nativeMsg m1
        checkEq "unknown identifier 'Probe.b'" m2
        checkEq nativeMsg m3
      | msgs => throw (IO.userError s!"unexpected partial native/witness messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz partial native/witness reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial native/witness reader returned {v.tag?}")

/-- Mutual partial definitions elaborate native_refl witnesses/bodies, self or
cross-member witnesses and shadowed witnesses in Wiz, matching host diagnostics and
accepting witnesses that reference earlier staged members. -/
def checkWizMutualPartialWitnessAndNativeErrors : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  a ← Elab.lookupOp \"Probe.a\";\n" ++
    "  b ← Elab.lookupOp \"Probe.b\";\n" ++
    "  c ← Elab.lookupOp \"Probe.c\";\n" ++
    "  d ← Elab.lookupOp \"Probe.d\";\n" ++
    "  e ← Elab.lookupOp \"Probe.e\";\n" ++
    "  f ← Elab.lookupOp \"Probe.f\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 0\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 0\n" ++
    "    | .none => match c with\n" ++
    "      | .some _ => Elab.HostM.pure 0\n" ++
    "      | .none => match d with\n" ++
    "        | .some _ => match e with\n" ++
    "          | .some _ => match f with\n" ++
    "            | .some _ => Elab.HostM.pure 1\n" ++
    "            | .none => Elab.HostM.pure 0\n" ++
    "          | .none => Elab.HostM.pure 0\n" ++
    "        | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual partial witness source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\npartial (default := native_refl) def Probe.a : Nat := 1\nend"
  let c2 ← parse "mutual\npartial def Probe.b : Nat := native_refl\nend"
  let c3 ← parse "mutual\npartial (default := Probe.c) def Probe.c : Nat := 1\nend"
  let c4 ← parse "mutual\npartial def Probe.d : Nat := 1\npartial (default := Probe.d) def Probe.e : Nat := Probe.e\nend"
  let c5 ← parse "mutual\npartial (default := (fun (Probe.f : Nat) => Probe.f) 0) def Probe.f : Nat := Probe.f\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      let nativeMsg := "native_refl can only be the whole body of a definition, `def X : a = b := native_refl` (with --trust-native)"
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq nativeMsg m1
        checkEq nativeMsg m2
        checkEq "unknown identifier 'Probe.c'" m3
      | msgs => throw (IO.userError s!"unexpected mutual partial witness messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual partial witness reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual partial witness reader returned {v.tag?}")

/-- Partial equation definitions with `native_refl` branches translate through
the Wiz partial-definition path and report the host native_refl diagnostic without
host callbacks. -/
def checkWizPartialEquationsNativeRefl : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.f\";\n" ++
    "  b ← Elab.lookupOp \"Probe.g\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 0\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 0\n" ++
    "    | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial equations native source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial def Probe.f (n : Nat) : Nat\n  | _ => native_refl"
  let c2 ← parse "mutual\npartial def Probe.g (n : Nat) : Nat\n  | _ => native_refl\nend"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      let nativeMsg := "native_refl can only be the whole body of a definition, `def X : a = b := native_refl` (with --trust-native)"
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq nativeMsg m1
        checkEq nativeMsg m2
      | msgs => throw (IO.userError s!"unexpected partial equations native messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz partial equations native reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial equations native reader returned {v.tag?}")

/-- `import_c` silently skips an auto-declared C struct whose generated
`c_struct`/structure command would fail (duplicate fields), matching the host's
error suppression while still declaring usable functions. -/
def checkWizImportCDuplicateStructSuppressed : IO Unit := do
  let src := "import Elab\n" ++
    "import IO\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  a ← Elab.lookupOp \"C.add\";\n" ++
    "  u ← Elab.lookupOp \"C.use_dup\";\n" ++
    "  d ← Elab.lookupOp \"C.dup\";\n" ++
    "  match a with\n" ++
    "  | .some _ => match u with\n" ++
    "    | .some _ => Elab.HostM.pure 0\n" ++
    "    | .none => match d with\n" ++
    "      | .some _ => Elab.HostM.pure 0\n" ++
    "      | .none => Elab.HostM.pure 1\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz import_c duplicate struct source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let header := "struct dup { int x; int x; };\nint use_dup(struct dup p);\nint add(int a, int b);\n"
  let text := "import_c \"dup.h\""
  let chars := text.toList.toArray
  let cmd ← match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) => pure cmd
  let arg := Wiz.HostMFfi.encodeStx cmd
  match Wiz.HostMFfi.checkStx arg with
  | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
  | .ok () => pure ()
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) arg
  let base := { st.toCommandEnv with
    cHeaders := fun h => if h == "dup.h" then some header else none }
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := base } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      unless hs.messages.isEmpty do
        throw (IO.userError s!"unexpected messages: {repr hs.messages}")
    | .nat n => throw (IO.userError s!"wiz import_c duplicate struct reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz import_c duplicate struct reader returned {v.tag?}")

/-- A `c_struct` whose underlying structure command reports an error (such as a
failing deriving clause) still reports the error but does not register its `cstruct:`
builtin key or C definition, matching the host. -/
def checkWizCStructErrorSkipsRegistration : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  a ← Elab.lookupOp \"Probe.CS\";\n" ++
    "  k ← Elab.lookupBuiltinOp \"cstruct:<wiz_s_Probe_2e_CS||x=n>\";\n" ++
    "  match a with\n" ++
    "  | .some _ => match k with\n" ++
    "    | .some _ => Elab.HostM.pure 0\n" ++
    "    | .none => Elab.HostM.pure 1\n" ++
    "  | .none => Elab.HostM.pure 0\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz c_struct error source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "c_struct Probe.CS where\n  x : Nat\nderiving Bogus"
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) c1
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq "no deriver for Bogus (register one with `attribute [deriver Bogus] f`)" m
      | msgs => throw (IO.userError s!"unexpected c_struct error messages: {repr msgs}")
      check (!hs.base.cCode.any fun code => code.contains "wiz_s_Probe_2e_CS")
        s!"failed c_struct emitted code: {repr hs.base.cCode}"
    | .nat n => throw (IO.userError s!"wiz c_struct error reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz c_struct error reader returned {v.tag?}")

/-- Wiz `#check` preserves unsolved metavariables in inferred terms and types,
printing the `?mN` placeholders like the host instead of rejecting open terms. -/
def checkWizCheckMetavariables : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz check metavariables source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let runOne (text want : String) : IO Unit := do
    let cmd ← parse text
    let f := Wiz.apply code (Wiz.run code [] (.global "reader")) cmd
    match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
        (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
    | .error e => throw (IO.userError s!"runHostMInForTest ({text}): {e}")
    | .ok (v, hs) => match v with
      | .nat 1 =>
        match hs.messages with
        | [("info", msg)] => checkEq want msg
        | msgs => throw (IO.userError s!"unexpected #check metas messages: {repr msgs}")
      | .nat n => throw (IO.userError s!"wiz #check metas reader returned {n}; messages={repr hs.messages}")
      | _ => throw (IO.userError s!"wiz #check metas reader returned {v.tag?}")
  runOne "#check Nat.succ _" "Nat.succ ?m0 : Nat"
  runOne "#check (fun (x : Nat) => _)" "fun x => ?m1 x : (x : Nat) → ?m0 x"

/-- Wiz rejects `__root__` anywhere but the leading segment of a declaration name,
matching the host diagnostic for regular, wrapped and valid root-escaped declarations. -/
def checkWizRootDeclNameDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.bad.__root__.x\";\n" ++
    "  b ← Elab.lookupOp \"__root__\";\n" ++
    "  c ← Elab.lookupOp \"Probe.good\";\n" ++
    "  d ← Elab.lookupOp \"Probe.priv.__root__.y\";\n" ++
    "  match a with\n" ++
    "  | .none => match b with\n" ++
    "    | .none => match c with\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 1\n" ++
    "        | .some _ => Elab.HostM.pure 14\n" ++
    "      | .none => Elab.HostM.pure 13\n" ++
    "    | .some _ => Elab.HostM.pure 12\n" ++
    "  | .some _ => Elab.HostM.pure 11\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz root-name source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.bad.__root__.x : Nat := 1"
  let c2 ← parse "def __root__ : Nat := 2"
  let c3 ← parse "private def Probe.priv.__root__.y : Nat := 3"
  let c4 ← parse "def __root__.Probe.good : Nat := 4"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "`__root__` is only meaningful as the first segment of a name ('Probe.bad.__root__.x')" m1
        checkEq "`__root__` is only meaningful as the first segment of a name ('__root__')" m2
        checkEq "`__root__` is only meaningful as the first segment of a name ('Probe.priv.__root__.y')" m3
      | msgs => throw (IO.userError s!"unexpected root-name messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz root-name reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz root-name reader returned {v.tag?}")

/-- Wiz equation definitions with a `by` tactic in their result type report the
host's `term.by` diagnostic directly instead of falling back to the host elaborator. -/
def checkWizDefEqnsByTypeDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.badDirect\";\n" ++
    "  b ← Elab.lookupOp \"Probe.badMatch\";\n" ++
    "  c ← Elab.lookupOp \"Probe.badPartial\";\n" ++
    "  match a with\n" ++
    "  | .none => match b with\n" ++
    "    | .none => match c with\n" ++
    "      | .none => Elab.HostM.pure 1\n" ++
    "      | .some _ => Elab.HostM.pure 13\n" ++
    "    | .some _ => Elab.HostM.pure 12\n" ++
    "  | .some _ => Elab.HostM.pure 11\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz defEqns by-type source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.badDirect (n : Nat) : (by exact Nat) | n => n"
  let c2 ← parse "def Probe.badMatch (n : Nat) : (by exact Nat)\n  | 0 => 0\n  | Nat.succ k => k"
  let c3 ← parse "partial def Probe.badPartial (n : Nat) : (by exact Nat)\n  | n => n"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  let want := "the syntax term.by has no meaning: no `macro_rules` (or `attribute [macro term.by] f`) for it is in scope (if one is defined above, it was rejected: see its error)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq want m1
        checkEq want m2
        checkEq want m3
      | msgs => throw (IO.userError s!"unexpected defEqns by-type messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz defEqns by-type reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz defEqns by-type reader returned {v.tag?}")

/-- Wiz reports unknown generic attributes itself with the host's registered-attribute
list, including inside `local` and `private` wrappers, instead of falling back. -/
def checkWizUnknownAttributeDiagnostic : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.f : Nat := 1\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz unknown attribute source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "attribute [bogus] Probe.f"
  let c2 ← parse "local attribute [bogus] Probe.f"
  let c3 ← parse "private attribute [bogus] Probe.f"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      let names := hs.base.attrDecls.map (·.name)
      let want := s!"unknown attribute 'bogus' (registered: {", ".intercalate names})"
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq want m1
        checkEq want m2
        checkEq want m3
      | msgs => throw (IO.userError s!"unexpected unknown attribute messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz unknown attribute reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz unknown attribute reader returned {v.tag?}")

/-- Wiz explicit-type recursive definitions report the recursive-call diagnostic
without falling back, honor shadowing of the defining name, and check duplicates first. -/
def checkWizExplicitRecursiveDefDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.dupT (n : Nat) : Nat := n\n" ++
    "def reader (c1 c2 c3 c4 c5 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  a ← Elab.lookupOp \"Probe.recT\";\n" ++
    "  b ← Elab.lookupOp \"Probe.recT2\";\n" ++
    "  c ← Elab.lookupOp \"Probe.shadowT\";\n" ++
    "  d ← Elab.lookupOp \"Probe.shadowTLet\";\n" ++
    "  e ← Elab.lookupOp \"Probe.dupT\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 11\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 12\n" ++
    "    | .none => match c with\n" ++
    "      | .none => Elab.HostM.pure 13\n" ++
    "      | .some _ => match d with\n" ++
    "        | .none => Elab.HostM.pure 14\n" ++
    "        | .some _ => match e with\n" ++
    "          | .some _ => Elab.HostM.pure 1\n" ++
    "          | .none => Elab.HostM.pure 15\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz explicit recursive def source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.recT (n : Nat) : Nat := Probe.recT n"
  let c2 ← parse "def Probe.recT2 : Nat := Probe.recT2"
  let c3 ← parse "def Probe.shadowT (n : Nat) : Nat := (fun (Probe.shadowT : Nat) => Probe.shadowT) n"
  let c4 ← parse "def Probe.shadowTLet (n : Nat) : Nat := let Probe.shadowTLet := n; Probe.shadowTLet"
  let c5 ← parse "def Probe.dupT (n : Nat) : Nat := Probe.dupT n"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      let tail := " in a definition without equations; write it as equations (`def X … : T | p => …`), or as `:= match y with | p => …` on its own parameters, or make it `partial`"
      let recMsg (n : String) := String.append "recursive call to " (String.append n (String.replace tail "X" n))
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq (recMsg "Probe.recT") m1
        checkEq (recMsg "Probe.recT2") m2
        checkEq "'Probe.dupT' has already been declared" m3
      | msgs => throw (IO.userError s!"unexpected explicit recursive def messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz explicit recursive def reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz explicit recursive def reader returned {v.tag?}")

/-- Wiz reports missing witnesses for mutual partial definitions itself and rolls
back every member's staged declarations, matching the host diagnostic. -/
def checkWizMutualPartialNoWitness : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.nw1\";\n" ++
    "  b ← Elab.lookupOp \"Probe.nw2\";\n" ++
    "  c ← Elab.lookupOp \"Probe.nwOk\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 10\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 11\n" ++
    "    | .none => match c with\n" ++
    "      | .some _ => Elab.HostM.pure 12\n" ++
    "      | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual no witness source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\npartial def Probe.nw1 (A : Type) : A := Probe.nw1 A\nend"
  let c2 ← parse "mutual\npartial def Probe.nw2 : Empty := Probe.nw2\npartial def Probe.nwOk : Nat := 0\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "partial definition Probe.nw1: no witness found for its type (A : Type) → A; give one with `partial (default := w) def Probe.nw1 …` (the kernel takes Probe.nw1 only if its type is inhabited)" m1
        checkEq "partial definition Probe.nw2: no witness found for its type Empty; give one with `partial (default := w) def Probe.nw2 …` (the kernel takes Probe.nw2 only if its type is inhabited)" m2
      | msgs => throw (IO.userError s!"unexpected mutual no witness messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual no witness reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual no witness reader returned {v.tag?}")

/-- Wiz reports non-definition members of `mutual` blocks (private wrappers and mixed
axiom/inductive/definition blocks) as `only definitions can be partial` without falling
back to the host. -/
def checkWizMutualNonDefinitionMembers : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.pm\";\n" ++
    "  b ← Elab.lookupOp \"Probe.ma\";\n" ++
    "  c ← Elab.lookupOp \"Probe.md\";\n" ++
    "  d ← Elab.lookupOp \"Probe.mi\";\n" ++
    "  e ← Elab.lookupOp \"Probe.md2\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 10\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 11\n" ++
    "    | .none => match c with\n" ++
    "      | .some _ => Elab.HostM.pure 12\n" ++
    "      | .none => match d with\n" ++
    "        | .some _ => Elab.HostM.pure 13\n" ++
    "        | .none => match e with\n" ++
    "          | .some _ => Elab.HostM.pure 14\n" ++
    "          | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual non-definition source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\nprivate def Probe.pm : Nat := 1\nend"
  let c2 ← parse "mutual\naxiom Probe.ma : Nat\ndef Probe.md : Nat := 1\nend"
  let c3 ← parse "mutual\ninductive Probe.mi where\n  | mk\ndef Probe.md2 : Nat := 1\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "only definitions can be partial" m1
        checkEq "only definitions can be partial" m2
        checkEq "only definitions can be partial" m3
      | msgs => throw (IO.userError s!"unexpected mutual non-definition messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual non-definition reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual non-definition reader returned {v.tag?}")

/-- Wiz reports kernel quantity rejections from simple definitions (written and
inferred types) as elaborator diagnostics instead of aborting the HostM run. -/
def checkWizSimpleDefKernelRejection : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.bad1\";\n" ++
    "  b ← Elab.lookupOp \"Probe.bad2\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 10\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 11\n" ++
    "    | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz simple def kernel rejection source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.bad1 {1 n : Nat} : Nat := Nat.add n n"
  let c2 ← parse "def Probe.bad2 {1 n : Nat} := Nat.add n n"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  let want := "variable n declared with quantity 1 but used ω\n  (a linear variable, of quantity 1, must be used exactly once, and n is used more than once)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq want m1
        checkEq want m2
      | msgs => throw (IO.userError s!"unexpected simple def kernel rejection messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz simple def kernel rejection reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz simple def kernel rejection reader returned {v.tag?}")

/-- A namespaced explicit recursive definition reports the host unknown-identifier
diagnostic for its unqualified self-name, and the recursive-call diagnostic only when
the body names the resolved declaration. -/
def checkWizNamespacedRecursiveDefDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 c4 c5 c6 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  Elab.elabCommand c5;\n" ++
    "  Elab.elabCommand c6;\n" ++
    "  a ← Elab.lookupOp \"Probe.recU\";\n" ++
    "  b ← Elab.lookupOp \"Probe2.recV\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 10\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 11\n" ++
    "    | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz namespaced recursive def source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "namespace Probe"
  let c2 ← parse "def recU (n : Nat) : Nat := recU n"
  let c3 ← parse "end"
  let c4 ← parse "namespace Probe2"
  let c5 ← parse "def recV (n : Nat) : Nat := Probe2.recV n"
  let c6 ← parse "end"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4, c5, c6] do
    f := Wiz.apply code f c
  let tail := " in a definition without equations; write it as equations (`def X … : T | p => …`), or as `:= match y with | p => …` on its own parameters, or make it `partial`"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "unknown identifier 'recU'" m1
        checkEq (String.append "recursive call to Probe2.recV"
          (String.replace tail "X" "Probe2.recV")) m2
      | msgs => throw (IO.userError s!"unexpected namespaced recursive def messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz namespaced recursive def reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz namespaced recursive def reader returned {v.tag?}")

/-- A mutual inductive member with a misplaced `__root__` name now runs through the
Wiz-generated commands and reports the same root-name cascade as the host. -/
def checkWizMutualInductiveRootNameCascade : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual root-name source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let cmd ← parse "mutual\n  inductive Probe.bad.__root__.A where\n    | a\n  inductive Probe.B where\n    | b\nend"
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      let msg (n : String) := String.append "`__root__` is only meaningful as the first segment of a name ('"
        (String.append n "')")
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq (msg "Probe.bad.__root__.A_B.Index") m1
        checkEq (msg "Probe.bad.__root__.A_B") m2
        checkEq (msg "Probe.bad.__root__.A") m3
        checkEq "'__root__' is only meaningful as the first segment of a name ('Probe.bad.__root__.A_B')" m4
      | msgs => throw (IO.userError s!"unexpected mutual root-name messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual root-name reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual root-name reader returned {v.tag?}")

/-- Duplicate member names in a mutual inductive block run Wiz's generated commands
and reproduce the host duplicate-constructor / unknown-identifier cascade. -/
def checkWizMutualInductiveDuplicateNameCascade : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual duplicate-name source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let cmd ← parse "mutual\n  inductive Probe.A where\n    | a\n  inductive Probe.A where\n    | b\nend"
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "the constructor Probe_A is declared twice in Probe.A_A.Index" m1
        checkEq "unknown identifier 'Probe.A_A.Index'" m2
        checkEq "unknown identifier 'Probe.A_A'" m3
        checkEq "unknown identifier 'Probe.A_A'" m4
      | msgs => throw (IO.userError s!"unexpected mutual duplicate-name messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual duplicate-name reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual duplicate-name reader returned {v.tag?}")

/-- Duplicate parameter names in a mutual inductive block run Wiz's generated commands
and reproduce the host constructor-target / unknown-family cascade. -/
def checkWizMutualInductiveDuplicateParamCascade : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual duplicate-param source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let cmd ← parse "mutual\n  inductive Probe.B (x : Nat) (x : Nat) where\n    | b\n  inductive Probe.C (x : Nat) (x : Nat) where\n    | c\nend"
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "constructor Probe.B.b must return Probe.B_C applied to its parameters and 1 indices" m1
        checkEq "unknown identifier 'Probe.B_C'" m2
        checkEq "unknown identifier 'Probe.B_C'" m3
      | msgs => throw (IO.userError s!"unexpected mutual duplicate-param messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual duplicate-param reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual duplicate-param reader returned {v.tag?}")

/-- Wiz elaboration errors include the host's did-you-mean hint for unknown
identifiers, using both globals and local binders. -/
def checkWizUnknownIdentifierHints : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.Missing : Nat := 1\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz did-you-mean source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "#check Natt"
  let c2 ← parse "#check Probe.MissingF"
  let c3 ← parse "def Probe.localHint (myValue : Nat) : Nat := myValu"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "unknown identifier 'Natt'; did you mean 'Nat'?" m1
        checkEq "unknown identifier 'Probe.MissingF'; did you mean 'Probe.Missing'?" m2
        checkEq "unknown identifier 'myValu'; did you mean 'myValue'?" m3
      | msgs => throw (IO.userError s!"unexpected did-you-mean messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz did-you-mean reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz did-you-mean reader returned {v.tag?}")

/-- Unsorted mutual inductive result types (`Nat`, `Sort 2`) generate commands in
Wiz and report the host type-mismatch diagnostics instead of falling back. -/
def checkWizMutualInvalidResultTypes : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual result type source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\n  inductive Probe.A : Nat where\n    | a\n  inductive Probe.B : Type where\n    | b\nend"
  let c2 ← parse "mutual\n  inductive Probe.C : Sort 2 where\n    | c\n  inductive Probe.D : Sort 2 where\n    | d\nend"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "type mismatch\n  expected: Nat\n  inferred: Type" m1
        checkEq "type mismatch\n  expected: Type 1\n  inferred: Type" m2
        checkEq "type mismatch\n  expected: Type 1\n  inferred: Type" m3
      | msgs => throw (IO.userError s!"unexpected mutual result type messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual result type reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual result type reader returned {v.tag?}")

/-- Recursive-definition diagnostics still win when the self-name has a did-you-mean
candidate among existing globals (written and inferred definitions). -/
def checkWizRecursiveDefWithDidYouMeanSibling : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.Clash : Nat := 1\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.Clashh\";\n" ++
    "  b ← Elab.lookupOp \"Probe.Clash2\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 10\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 11\n" ++
    "    | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz recursive did-you-mean source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.Clashh (n : Nat) : Nat := Probe.Clashh n"
  let c2 ← parse "def Probe.Clash2 (n : Nat) := Probe.Clash2 n"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  let tail := " in a definition without equations; write it as equations (`def X … : T | p => …`), or as `:= match y with | p => …` on its own parameters, or make it `partial`"
  let recMsg (n : String) := String.append "recursive call to " (String.append n (String.replace tail "X" n))
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq (recMsg "Probe.Clashh") m1
        checkEq (recMsg "Probe.Clash2") m2
      | msgs => throw (IO.userError s!"unexpected recursive did-you-mean messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz recursive did-you-mean reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz recursive did-you-mean reader returned {v.tag?}")

/-- Mismatched universe parameters in a mutual inductive block report the host
universe-parameter diagnostic directly instead of falling back. -/
def checkWizMutualUniverseMismatch : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.U\";\n" ++
    "  b ← Elab.lookupOp \"Probe.W\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 10\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 11\n" ++
    "    | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual universe mismatch source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\n  inductive Probe.U.{u} where\n    | u\n  inductive Probe.V.{v} where\n    | v\nend"
  let c2 ← parse "mutual\n  inductive Probe.W.{u} where\n    | w\n  inductive Probe.X where\n    | x\nend"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "mutual inductive types may not have universe parameters (yet)" m1
        checkEq "mutual inductive types may not have universe parameters (yet)" m2
      | msgs => throw (IO.userError s!"unexpected mutual universe mismatch messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual universe mismatch reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual universe mismatch reader returned {v.tag?}")

/-- Partial-definition body unknown identifiers get the host's partial
forward-reference note, while explicit witness errors do not. -/
def checkWizPartialForwardReferenceNote : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial forward-reference source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial def Probe.pf : Nat := Probe.missingF"
  let c2 ← parse "mutual\n  partial def Probe.pm : Nat := Probe.missingM\nend"
  let c3 ← parse "partial (default := Probe.wmissing) def Probe.pw : Nat := 1"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  let note := "\n  (a `partial` definition has no forward references: if it calls another `partial` below, put both in a `mutual … end` block)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq (String.append "unknown identifier 'Probe.missingF'" note) m1
        checkEq (String.append "unknown identifier 'Probe.missingM'" note) m2
        checkEq "unknown identifier 'Probe.wmissing'" m3
      | msgs => throw (IO.userError s!"unexpected partial forward-reference messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz partial forward-reference reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial forward-reference reader returned {v.tag?}")

/-- Partial body errors strip did-you-mean hints before the host forward-reference
note, while explicit partial witness errors keep the did-you-mean hint. -/
def checkWizPartialBodyHintInteraction : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.Missing : Nat := 1\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz partial hint source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "partial def Probe.pf : Nat := Probe.MissingF"
  let c2 ← parse "mutual\n  partial def Probe.pm : Nat := Probe.MissingG\nend"
  let c3 ← parse "partial (default := Probe.MissingW) def Probe.pw : Nat := 1"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  let note := "\n  (a `partial` definition has no forward references: if it calls another `partial` below, put both in a `mutual … end` block)"
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq (String.append "unknown identifier 'Probe.MissingF'" note) m1
        checkEq (String.append "unknown identifier 'Probe.MissingG'" note) m2
        checkEq "unknown identifier 'Probe.MissingW'; did you mean 'Probe.Missing'?" m3
      | msgs => throw (IO.userError s!"unexpected partial hint messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz partial hint reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz partial hint reader returned {v.tag?}")

/-- `c_struct` field type errors use the host's raw elaboration message (without a
did-you-mean hint) inside its field-specific wrapper. -/
def checkWizCStructFieldHintStrip : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.Missing : Nat := 1\n" ++
    "def reader (cmd : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand cmd;\n" ++
    "  Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz c_struct hint source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let cmd ← parse "c_struct Probe.CS where\n  x : Probe.MissingF"
  let f := Wiz.apply code (Wiz.run code [] (.global "reader")) cmd
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m)] =>
        checkEq "c_struct field x: unknown identifier 'Probe.MissingF' (fields may not depend on other fields)" m
      | msgs => throw (IO.userError s!"unexpected c_struct hint messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz c_struct hint reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz c_struct hint reader returned {v.tag?}")

/-- Mutual partial blocks report duplicate-name and missing-type diagnostics in the
host's per-member order. -/
def checkWizMutualPartialDiagnosticOrder : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.dupA : Nat := 1\n" ++
    "def Probe.dupB : Nat := 1\n" ++
    "def reader (c1 c2 c3 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  a ← Elab.lookupOp \"Probe.ok\";\n" ++
    "  b ← Elab.lookupOp \"Probe.mt1\";\n" ++
    "  c ← Elab.lookupOp \"Probe.mt2\";\n" ++
    "  d ← Elab.lookupOp \"Probe.mt3\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 0\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 0\n" ++
    "    | .none => match c with\n" ++
    "      | .some _ => Elab.HostM.pure 0\n" ++
    "      | .none => match d with\n" ++
    "        | .some _ => Elab.HostM.pure 0\n" ++
    "        | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual partial order source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\n  partial def Probe.mt1 := 1\n  partial def Probe.dupA : Nat := 2\nend"
  let c2 ← parse "mutual\n  partial def Probe.dupB : Nat := 2\n  partial def Probe.mt2 := 1\nend"
  let c3 ← parse "mutual\n  partial def Probe.ok : Nat := 1\n  partial def Probe.mt3 := 1\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3)] =>
        checkEq "a partial definition needs a type" m1
        checkEq "'Probe.dupB' has already been declared" m2
        checkEq "a partial definition needs a type" m3
      | msgs => throw (IO.userError s!"unexpected mutual partial order messages: {repr msgs}")
    | .nat n => throw (IO.userError s!"wiz mutual partial order reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual partial order reader returned {v.tag?}")

/-- Mutual opaque/inductive blocks report the host's last staged-signature error
without falling back, stripping did-you-mean hints and rolling back staged axioms. -/
def checkWizMutualAxiomStageDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def Probe.Similar : Nat := 1\n" ++
    "def reader (c1 c2 c3 c4 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  Elab.elabCommand c3;\n" ++
    "  Elab.elabCommand c4;\n" ++
    "  a ← Elab.lookupOp \"Probe.ok\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 2\n" ++
    "  | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz mutual axiom stage source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "mutual\n  axiom Probe.a : Simila\n  axiom Probe.b : Nat\nend"
  let c2 ← parse "mutual\n  axiom Probe.x (y : Probe.y) : Type\n  axiom Probe.y (x : Probe.x) : Type\nend"
  let c3 ← parse "mutual\n  axiom Probe.c : MissingC\n  inductive Probe.I where\n  | mk\nend"
  let c4 ← parse "mutual\n  axiom Probe.ok : Type\n  axiom Probe.bad : MissingX\nend"
  let mut f := Wiz.run code [] (.global "reader")
  for c in [c1, c2, c3, c4] do
    f := Wiz.apply code f c
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2), ("error", m3), ("error", m4)] =>
        checkEq "unknown identifier 'Simila'" m1
        checkEq "unknown identifier 'Probe.x'" m2
        checkEq "unknown identifier 'MissingC'" m3
        checkEq "unknown identifier 'MissingX'" m4
      | msgs => throw (IO.userError s!"unexpected mutual axiom stage messages: {repr msgs}")
    | .nat 2 => throw (IO.userError "failed mutual axiom staging left Probe.ok declared")
    | .nat n => throw (IO.userError s!"wiz mutual axiom stage reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz mutual axiom stage reader returned {v.tag?}")

/-- Equation definitions with more patterns than available arguments report the
host's `takes fewer than N arguments` diagnostic itself. -/
def checkWizDefEqnsArgumentCountDiagnostics : IO Unit := do
  let src := "import Elab\n" ++
    "def reader (c1 c2 : Elab.Stx) : Elab.HostM Nat := do\n" ++
    "  Elab.elabCommand c1;\n" ++
    "  Elab.elabCommand c2;\n" ++
    "  a ← Elab.lookupOp \"Probe.bad1\";\n" ++
    "  b ← Elab.lookupOp \"Probe.bad2\";\n" ++
    "  match a with\n" ++
    "  | .some _ => Elab.HostM.pure 2\n" ++
    "  | .none => match b with\n" ++
    "    | .some _ => Elab.HostM.pure 3\n" ++
    "    | .none => Elab.HostM.pure 1\n"
  let mods ← Module.loadClosure ["lib"] src
  let st := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (st.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"wiz defEqns argument count source errors:\n{"\n".intercalate errs.toList}")
  let code ← match Wiz.compileReachableE st.globals st.builtins ["reader"] (externImpls := false) with
    | .error e => throw (IO.userError s!"cannot compile reader: {e}")
    | .ok (code, failed) =>
      unless failed.isEmpty do
        throw (IO.userError s!"reader has unerasable declarations: {failed}")
      pure code
  let parse (text : String) : IO Wiz.RVal := do
    let chars := text.toList.toArray
    match parseCommand chars st.tables 0 with
    | .error e => throw (IO.userError s!"cannot parse `{text}`: {e.render text}")
    | .ok (cmd, _) =>
      let arg := Wiz.HostMFfi.encodeStx cmd
      match Wiz.HostMFfi.checkStx arg with
      | .error e => throw (IO.userError s!"the Stx FFI value is malformed: {e}")
      | .ok () => pure arg
  let c1 ← parse "def Probe.bad1 : Nat\n  | .foo => 1"
  let c2 ← parse "def Probe.bad2 : Nat\n  | .zero => 0\n  | .succ n => n"
  let f := Wiz.apply code (Wiz.apply code (Wiz.run code [] (.global "reader")) c1) c2
  match Wiz.HostM.runHostMInForTest (R := ZeroOneMany) { base := st.toCommandEnv } code
      (Wiz.Elab.mkCon 0 []) (Wiz.HostMFfi.encodeSource "") f with
  | .error e => throw (IO.userError s!"runHostMInForTest: {e}")
  | .ok (v, hs) => match v with
    | .nat 1 =>
      match hs.messages with
      | [("error", m1), ("error", m2)] =>
        checkEq "Probe.bad1 takes fewer than 1 arguments" m1
        checkEq "Probe.bad2 takes fewer than 1 arguments" m2
      | msgs => throw (IO.userError s!"unexpected defEqns argument count messages: {repr msgs}")
    | .nat 2 => throw (IO.userError "failed defEqns argument check left Probe.bad1 declared")
    | .nat 3 => throw (IO.userError "failed defEqns argument check left Probe.bad2 declared")
    | .nat n => throw (IO.userError s!"wiz defEqns argument count reader returned {n}; messages={repr hs.messages}")
    | _ => throw (IO.userError s!"wiz defEqns argument count reader returned {v.tag?}")

def tacticGroup : Group where
  name := "tactics"
  exercise := "Exercises 6.4–6.6"
  cases := [
    { name := "intro and exact", run := fun _ =>
        okLib "import Prelude\ndef id' : (A : Type) → A → A := by\n  intro A\n  intro x\n  exact x\n#check id'"
          ["id' : (A : Type) → A → A"] },
    { name := "tactics separated by ;", run := fun _ =>
        okLib "import Prelude\ndef k : Nat → Bool → Nat := by intro n; intro b; exact n" },
    { name := "assumption (Exercise 6.6)", run := fun _ =>
        okLib "import Prelude\ndef k : Nat → Bool → Nat := by intro n; intro b; assumption" },
    { name := "rfl is a tactic macro", run := fun _ =>
        okLib "import Prelude\ndef two : 1 + 1 = 2 := by rfl" },
    { name := "apply makes goals for the arguments", run := fun _ =>
        okLib "import Prelude\ndef ap : (A B : Type) → (A → B) → A → B := by\n  intro A; intro B; intro f; intro a\n  apply f\n  assumption" },
    -- (D6) `constructor`: the host wrapper for the self-hosted `tactic.constructor`
    -- (`STacOp.constructor`): the first constructor of the goal's type that applies.
    { name := "(D6) constructor: a single-constructor structure and enum solve it, leaving the fields as goals in order", run := fun _ => do
        okLib ("import Prelude\nstructure Named where\n  name : Nat\n" ++
          "def n : Named := by constructor; exact 7\n" ++
          "inductive Box where\n  | mk (n : Nat)\n" ++
          "def b : Box := by constructor; exact 7\n" ++
          "def whichB : Box → Nat\n  | .mk n => n\n" ++
          "def whichN : Named → Nat\n  | .mk n => n\n" ++
          "#term whichB b\n#term whichN n")
          ["7", "7"]
        -- fields of a structure are the new goals, in the constructor's order
        failsLib ("import Prelude\nstructure Point where\n  x : Nat\n  y : Bool\n" ++
          "def p : Point := by constructor")
          "unsolved goals:\n⊢ Nat\n\n⊢ Bool" },
    { name := "(D6) constructor: several constructors, the first that applies wins (as the self-hosted op)", run := fun _ =>
        okLib ("import Prelude\ninductive Two where\n  | a\n  | b\n" ++
          "def which : Two → Nat\n  | .a => 1\n  | .b => 2\n" ++
          "def t : Two := by constructor\n#term which t")
          ["1"] },
    { name := "(D6) constructor: an indexed family's index is solved by unification; a constructor that does not fit is skipped", run := fun _ => do
        okLib ("import Prelude\ninductive Head (A : Type) : Nat → Type where\n" ++
          "  | atZero : Head A 0\n  | atOne (x : A) : Head A 1\n" ++
          "def h : Head Nat 1 := by constructor; exact 7\n" ++
          "def hv : Head Nat 1 → Nat\n  | .atOne x => x\n" ++
          "#term hv h")
          ["7"]
        -- `atOne` solves the index (1) and leaves its field; a `Vec` cons leaves both
        -- fields, with the index solved in the recursive one
        failsLib ("import Prelude\ninductive Vec (A : Type) : Nat → Type where\n" ++
          "  | nil : Vec A 0\n  | cons {n : Nat} (x : A) (xs : Vec A n) : Vec A (Nat.succ n)\n" ++
          "def w : Vec Nat 1 := by constructor")
          "unsolved goals:\n⊢ Nat\n\n⊢ Vec Nat 0" },
    { name := "(D6) constructor: a non-inductive goal, an empty type, and a rigid index fail with the self-hosted messages", run := fun _ => do
        failsLib "import Prelude\ndef bad : Nat → Nat := by constructor"
          "constructor: the goal is not an inductive type (or it has no constructors)"
        failsLib "import Prelude\ninductive Empty where\ndef bad : Empty := by constructor"
          "constructor: the goal is not an inductive type (or it has no constructors)"
        failsLib ("import Prelude\ninductive Vec (A : Type) : Nat → Type where\n" ++
          "  | nil : Vec A 0\n  | cons {n : Nat} (x : A) (xs : Vec A n) : Vec A (Nat.succ n)\n" ++
          "def bad {n : Nat} : Vec Nat n := by constructor")
          "constructor: no constructor applies" },
    { name := "first and try", run := fun _ =>
        okLib "import Prelude\ndef t : Nat := by try exact Bool.true; first | exact Bool.true | exact 3" },
    { name := "unsolved goals are reported with their context", run := fun _ =>
        failsLib "import Prelude\ndef bad : Nat → Bool := by intro n" "unsolved goals:\nn : Nat\n⊢ Bool" },
    { name := "a failing tactic is an error at the tactic", run := fun _ =>
        failsLib "import Prelude\ndef bad : Nat := by assumption" "assumption: no hypothesis matches the goal" },
    { name := "the proof term is checked by the kernel", run := fun _ =>
        okLib "import Prelude\ndef k : Nat → Nat := by intro n; exact (n + 1)\n#term k 41" ["42"] },
    { name := "a user-defined tactic, written in Wiz", run := fun _ =>
        okLib ("import Prelude\nsyntax (name := intros2) \"intros2\" : tactic\n" ++
          "def myIntros : Tactic := fun _ => do\n  g ← TacticM.mainGoal;\n  g1 ← TacticM.intro g \"a\";\n  g2 ← TacticM.intro g1 \"b\";\n" ++
          "  TacticM.replaceMainGoal (.cons g2 .nil)\nattribute [tactic tactic.intros2] myIntros\n" ++
          "def k : Nat → Nat → Nat := by intros2; exact b") },
    -- trace (docs/stages/06-macros.md, 6d)
    { name := "trace is an info message at the tactic; trace_state shows the goals", run := fun _ => do
        let src := "import Prelude\ndef k : Nat → Bool → Nat := by\n  intro n\n  trace \"hello\"\n  trace_state\n  intro b\n  exact n"
        okLib src ["hello", "n : Nat\n⊢ Bool → Nat"]
        let loader ← preludeLoader
        let s := runFrontend (R := ZeroOneMany) src { loader, trustedModule := Tests.libModule }
        checkEq ["4:3: info: hello"] ((s.messages.toList.take 1).map (·.render src)) },
    { name := "trace_state: several goals, and none", run := fun _ =>
        okLib ("import Prelude\ndef ap : (A B : Type) → (A → B) → A → B := by\n  intro A; intro B; intro f; intro a\n" ++
          "  apply f\n  trace_state\n  assumption\n  trace_state")
          ["A : Type\nB : Type\nf : A → B\na : A\n⊢ A", "no goals"] },
    { name := "a trace in a branch that fails is dropped with it", run := fun _ =>
        okLib "import Prelude\ndef t : Nat := by\n  try (trace \"dropped\"; exact Bool.true)\n  first | (trace \"dropped too\"; assumption) | (trace \"kept\"; exact 3)"
          ["kept"] },
    { name := "the traces before an error are still shown", run := fun _ => do
        checkEq ["info: one", "error: assumption: no hypothesis matches the goal"]
          (← msgsLib "import Prelude\ndef bad : Nat := by\n  trace \"one\"\n  assumption\n  trace \"never\"")
        let ms ← msgsLib "import Prelude\ndef bad : Nat := by\n  trace \"one\"\n  exact Bool.true"
        checkEq "info: one" (ms.headD "")
        checkEq 2 ms.length },
    { name := "TacticM.trace from a user tactic and from a macro; #check keeps traces", run := fun _ =>
        okLib ("import Prelude\nsyntax (name := say) \"say\" : tactic\n" ++
          "def sayTac : Tactic := fun _ => do\n  g ← TacticM.mainGoal;\n  s ← TacticM.ppGoal g;\n  t ← TacticM.goalType g;\n  u ← TacticM.ppExpr g t;\n" ++
          "  TacticM.trace (String.append \"goal: \" (String.append s (String.append \" / \" u)))\nattribute [tactic tactic.say] sayTac\n" ++
          "def k : Nat → Nat := by intro n; say; exact n\n" ++
          "syntax (name := tw) \"tw!\" term : term\ndef twMacro : Macro := fun stx => do\n  u ← TacticM.trace \"expanding\";\n  MacroM.pure (Syntax.getArg stx 1)\n" ++
          "attribute [macro term.tw] twMacro\ndef z : Nat := tw! 3\n#check (by trace \"checking\"; exact 1 : Nat)")
          ["goal: n : Nat\n⊢ Nat / Nat", "expanding", "checking", "1 : Nat"] },
    -- names (docs/stages/06-macros.md, 6e)
    { name := "intros takes the binders' names, inaccessible; rename_i names them", run := fun _ => do
        okLib ("import Prelude\ndef k : (n : Nat) → (b : Bool) → Nat → Nat := by\n  intros\n  trace_state\n  rename_i c, m\n  trace_state\n  exact m")
          ["n✝ : Nat\nb✝ : Bool\nx✝ : Nat\n⊢ Nat", "n✝ : Nat\nc : Bool\nm : Nat\n⊢ Nat"]
        okLib "import Prelude\ndef k : (n : Nat) → (n : Nat) → Nat := by\n  intros\n  trace_state\n  rename_i a\n  exact a"
          ["n✝ : Nat\nn✝1 : Nat\n⊢ Nat"]
        failsLib "import Prelude\ndef k : Nat → Nat := by\n  intros\n  rename_i a, b\n  exact a" "rename_i: more names than inaccessible hypotheses" },
    { name := "an inaccessible name cannot be written", run := fun _ => do
        let ms ← msgsLib "import Prelude\ndef bad : (n : Nat) → Nat := by\n  intros\n  exact n"
        checkEq ["error: unknown identifier 'n'; the hypothesis n✝ is inaccessible: name it with `intro n` or `rename_i n`"] ms },
    { name := "TacticM.introFresh: the binder's name, made fresh, and returned", run := fun _ =>
        okLib ("import Prelude\nsyntax (name := in3) \"in3\" : tactic\n" ++
          "def in3Tac : Tactic := fun _ => do\n  g ← TacticM.mainGoal;\n  p ← TacticM.introFresh g \"\";\n  q ← TacticM.introFresh p.2 \"\";\n  r ← TacticM.introFresh q.2 \"\";\n  s ← TacticM.introFresh r.2 \"n\";\n" ++
          "  u ← TacticM.trace (String.append p.1 (String.append \" \" (String.append q.1 (String.append \" \" (String.append r.1 (String.append \" \" s.1))))));\n" ++
          "  TacticM.replaceMainGoal (.cons s.2 .nil)\nattribute [tactic tactic.in3] in3Tac\n" ++
          "def k : (n : Nat) → (n : Nat) → (1 = 1) → Bool → Nat := by\n  in3\n  trace_state\n  exact n1")
          ["n n1 h n2", "n : Nat\nn1 : Nat\nh : True\nn2 : Bool\n⊢ Nat"] },
    { name := "a hole solved under a binder keeps the binder's name (not x0)", run := fun _ =>
        okLib ("import Prelude\ndef ap0 {B : Nat → Type} (f : (k : Nat) → B k) : B 0 := f 0\ndef g0 (n : Nat) : List Nat := .nil\n#check ap0 g0\n" ++
          "def Ex {A : Type} (P : A → Prop) : Prop := (R : Prop) → ((a : A) → P a → R) → R\n" ++
          "def Ex.elim {A : Type} {P : A → Prop} (R : Prop) (e : Ex P) (k : (a : A) → P a → R) : R := e R k\n" ++
          "def t (e : Ex (fun (n : Nat) => n = 0)) : Ex (fun (m : Nat) => m = 0) := by\n  apply Ex.elim _ e\n  intros\n  trace_state\n" ++
          "  rename_i w, h\n  exact (fun R k => k w h)")
          ["ap0 (fun k => List Nat) g0 : List Nat", "e : Ex Nat (fun n => n = 0)\na✝ : Nat\nh✝ : a✝ = 0\n⊢ Ex Nat (fun m => m = 0)"] },
    -- unfolding and rewriting (docs/stages/06-macros.md, 6f)
    { name := "unfold: a definition once, its match computed, the recursive call folded back", run := fun _ =>
        okLib (unfoldPrelude ++
          "def t2 (x : Nat) (L : List Nat) (p : Nat) : Ent (MList (.cons x L) p) (MList (.cons x L) p) := by\n  unfold MList\n  trace_state\n  unfold Ent\n  intros\n  assumption\n" ++
          "def t (x : Nat) (xs : List Nat) : Wrap (len (.cons x xs)) := by\n  unfold len\n  trace_state\n  unfold Wrap\n  rfl")
          ["x : Nat\nL : List Nat\np : Nat\n⊢ Ent (ex (fun n => star (cell p x n) (MList L n))) (ex (fun n => star (cell p x n) (MList L n)))",
           "x : Nat\nxs : List Nat\n⊢ Wrap (.succ (len xs))"] },
    { name := "unfold: several names; it fails when nothing changes (stuck, or absent); not a definition", run := fun _ => do
        okLib (unfoldPrelude ++
          "def t3 (L : List Nat) (p : Nat) : Ent (star (MList L p) (MList L p)) (MList L p) := by\n  unfold Ent, star\n  trace_state\n  intros\n  rename_i h, a\n  exact (a _ (fun x y => x))")
          ["L : List Nat\np : Nat\n⊢ (h : Nat) → And' (MList L p h) (MList L p h) → MList L p h"]
        failsLib (unfoldPrelude ++ "def t3 (L : List Nat) (p : Nat) : Ent (MList L p) (MList L p) := by\n  unfold MList\n  unfold Ent\n  intros\n  assumption")
          "unfold: nothing to unfold: the goal has no application of MList that computes"
        failsLib (unfoldPrelude ++ "def t3 (L : List Nat) (p : Nat) : Ent (MList L p) (MList L p) := by\n  unfold Ent, star\n  intros\n  assumption")
          "unfold: nothing to unfold: the goal has no application of star that computes"
        okLib (unfoldPrelude ++ "syntax (name := tryUnfold) \"try_unfold\" : tactic\n" ++
          "def tryUnfoldTac : Tactic := fun _ => do\n  g ← TacticM.mainGoal;\n  ty ← TacticM.goalType g;\n  ty' ← TacticM.unfold g \"MList\" ty;\n" ++
          "  s ← TacticM.ppExpr g ty';\n  TacticM.trace s\nattribute [tactic tactic.tryUnfold] tryUnfoldTac\n" ++
          "def t3 (L : List Nat) (p : Nat) : Ent (MList L p) (MList L p) := by\n  try_unfold\n  unfold Ent\n  intros\n  assumption")
          ["Ent (MList L p) (MList L p)"]
        failsLib "import Prelude\ndef t : Nat := by\n  unfold List.cons\n  exact 0" "unfold: List.cons is not a definition"
        failsLib "import Prelude\ndef t : Nat := by\n  unfold nope\n  exact 0" "unfold: unknown constant nope" },
    { name := "unfold: a definition by cases applied to a numeral computes its match (a lazy eliminator is forced)", run := fun _ =>
        okLib ("import Prelude\ndef w2 (a0 a1 : Bool) (i : Nat) : Bool := match i with\n  | .zero => a0\n  | _ => a1\n" ++
          "def t (a b : Bool) (h : b = .true) : w2 a b 1 = .true := by\n  unfold w2\n  trace_state\n  exact h")
          ["a : Bool\nb : Bool\nh : b = .true\n⊢ b = .true"] },
    { name := "whnf computes the goal's head; change restates it (checked by conversion)", run := fun _ => do
        okLib (unfoldPrelude ++
          "def t4 (x : Nat) (L : List Nat) (p : Nat) : Ent (MList (.cons x L) p) (MList (.cons x L) p) := by\n  whnf\n  trace_state\n" ++
          "  change Ent (MList (.cons x L) p) (ex (fun n => star (cell p x n) (MList L n)))\n  trace_state\n  unfold Ent\n  intros\n  assumption")
          ["x : Nat\nL : List Nat\np : Nat\n⊢ (h : Nat) → MList (.cons x L) p h → MList (.cons x L) p h",
           "x : Nat\nL : List Nat\np : Nat\n⊢ Ent (MList (.cons x L) p) (ex (fun n => star (cell p x n) (MList L n)))"]
        failsLib "import Prelude\ndef t : Nat := by\n  change Bool\n  exact 0" "change: the new goal is not convertible with the old one" },
    { name := "rw: rewrite with an equation, left to right and back; the kernel checks the cast", run := fun _ => do
        okLib ("import Prelude\ndef r (a b : Nat) (h : a = b) (P : Nat → Prop) (pb : P b) : P a := by\n  rw h\n  trace_state\n  exact pb\n" ++
          "def r2 (a b : Nat) (h : a = b) (P : Nat → Type) (pa : P a) : P b := by\n  rw ← h\n  exact pa\n" ++
          "def r3 (f : Nat → Nat) (a b : Nat) (h : f a = b) (Q : Nat → Nat → Prop) (q : Q b b) : Q (f a) (f a) := by\n  rw h\n  exact q\n" ++
          "#check r2")
          ["a : Nat\nb : Nat\nh : a = b\nP : Nat → Prop\npb : P b\n⊢ P b",
           "r2 : (a : Nat) → (b : Nat) → a = b → (P : Nat → Type) → P a → P b"]
        failsLib "import Prelude\ndef r (a b c : Nat) (h : a = b) (P : Nat → Prop) (pc : P c) : P c := by\n  rw h\n  exact pc" "rewrite: the goal does not mention a"
        failsLib "import Prelude\ndef r (a : Nat) (P : Nat → Prop) (pa : P a) : P a := by\n  rw pa\n  exact pa" "rewrite: not an equation" },
    -- simp (stage 6h, docs/stages/06-macros/simp.md: the first stage's acceptance tests)
    { name := "simp: a local equation rewrites under a context; a quantified lemma is matched", run := fun _ =>
        okLib ("import Prelude\n" ++
          "def s1a (a b : Nat) (h : a = b) (P : Nat → Prop) (pb : P b) : P a := by\n  simp [h]\n  trace_state\n  exact pb\n" ++
          "def s1b (a : Nat) (h : (n : Nat) → n + 0 = n) : a + 0 = a := by\n  simp [h]\n  trace_state\n  rfl\n" ++
          "def s1nat (a b : Nat) (h : a = b) : a + 0 = b + 0 := by\n  simp [h]\n  rfl\n" ++
          "def s1bool (a b : Bool) (h : a = b) : (a && Bool.true) = (b && Bool.true) := by\n  simp [h]\n  rfl")
          ["a : Nat\nb : Nat\nh : a = b\nP : Nat → Prop\npb : P b\n⊢ P b",
           "a : Nat\nh : (n : Nat) → n + 0 = n\n⊢ a = a"] },
    { name := "simp: an unsolved goal is reported after it", run := fun _ =>
        failsLib "import Prelude\ndef s1bad2 (a b : Nat) (h : a = a) : b = b := by\n  simp [h]"
          "unsolved goals" },
    { name := "simp only: list order, chaining, and restricting the set", run := fun _ =>
        okLib ("import Prelude\n" ++
          "def s1c (a b c : Nat) (h1 : a = b) (h2 : b = c) (P : Nat → Prop) (pc : P c) : P a := by\n  simp only [h1, h2]\n  trace_state\n  exact pc\n" ++
          "def s1c' (a b c : Nat) (h1 : a = b) (h2 : b = c) (P : Nat → Prop) (pb : P b) : P a := by\n  simp only [h1]\n  trace_state\n  exact pb")
          ["a : Nat\nb : Nat\nc : Nat\nh1 : a = b\nh2 : b = c\nP : Nat → Prop\npc : P c\n⊢ P c",
           "a : Nat\nb : Nat\nc : Nat\nh1 : a = b\nh2 : b = c\nP : Nat → Prop\npb : P b\n⊢ P b"] },
    { name := "simp: no match is not an error; simp only [] is the identity", run := fun _ =>
        okLib ("import Prelude\n" ++
          "def s1d (a b : Nat) (h : a = a) : b = b := by\n  simp [h]\n  trace_state\n  rfl\n" ++
          "def s1g (a : Nat) (P : Nat → Prop) (p : P a) : P a := by\n  simp only []\n  trace_state\n  exact p")
          ["a : Nat\nb : Nat\nh : a = a\n⊢ b = b", "a : Nat\nP : Nat → Prop\np : P a\n⊢ P a"] },
    { name := "simp: a growing rule hits the step bound (it never hangs)", run := fun _ =>
        failsLib ("import Prelude\ndef s1f (n : Nat) : Nat := n\ndef s1_loop (n : Nat) : s1f n = s1f (s1f n) := rfl\n" ++
          "def s1e (a : Nat) : s1f a = a := by\n  simp [s1_loop]")
          "simp: maximum steps" },
    { name := "simp: a non-equation argument is an error", run := fun _ =>
        failsLib "import Prelude\ndef s1bad (P : Prop) (h : P) : P := by\n  simp [h]"
          "simp: expected an equation" },
    { name := "simp: no axioms in the proof", run := fun _ =>
        okLib ("import Prelude\ndef s1h (a b : Nat) (h : a = b) (P : Nat → Prop) (pb : P b) : P a := by\n  simp [h]\n  exact pb\n#print axioms s1h")
          ["'s1h' does not depend on any axioms"] },
    { name := "simp composes with rw and with a computed-away lemma set", run := fun _ => do
        okLib ("import Prelude\n" ++
          "def s1rw (a b c : Nat) (h1 : a = b) (h2 : b = c) (P : Nat → Prop) (pc : P c) : P a := by\n  rw h1\n  simp only [h2]\n  trace_state\n  exact pc\n" ++
          "def s1back (a b : Nat) (h : a = b) (P : Nat → Prop) (pa : P a) : P b := by\n  simp [← h]\n  trace_state\n  exact pa")
          ["a : Nat\nb : Nat\nc : Nat\nh1 : a = b\nh2 : b = c\nP : Nat → Prop\npc : P c\n⊢ P c",
           "a : Nat\nb : Nat\nh : a = b\nP : Nat → Prop\npa : P a\n⊢ P a"]
        okLibs ("import SimpLemmas\n" ++
          "def sl1 (b : Bool) : (b && Bool.true) = b := by\n  simp [Logic.Bool.and_true]\n  rfl\n" ++
          "def sl2 {A : Type} (xs : List A) : List.append xs List.nil = xs := by\n  simp [Data.ListLemmas.List.append_nil]\n  rfl")
          [] },
    -- simp S2: the default set, `[simp]`, priorities and diagnostics
    { name := "simp: the default set from [simp] lemmas; simp only [] does not use it", run := fun _ => do
        okLibs ("import SimpLemmas\n" ++
          "def d1 (a : Nat) : a + 0 = a := by\n  simp\n  trace_state\n  rfl\n" ++
          "def d2 (a : Nat) : a + 0 = a := by\n  simp only []\n  trace_state\n  exact (Nat.add_zero a)")
          ["a : Nat\n⊢ a = a", "a : Nat\n⊢ a + 0 = a"]
        okLibs ("import SimpLemmas\n" ++
          "def d3 (a b : Nat) (h : a = b) : a + 0 = b := by\n  simp [h]\n  trace_state\n  rfl\n" ++
          "def d4 (a b : Nat) (h : a = b) : a + 0 = b := by\n  simp only [h]\n  trace_state\n  exact (Nat.add_zero b)")
          ["a : Nat\nb : Nat\nh : a = b\n⊢ b = b", "a : Nat\nb : Nat\nh : a = b\n⊢ b + 0 = b"] },
    { name := "simp: the default set is priority first, then registration order", run := fun _ => do
        let namesTac := "def simpNames : List (String × Expr) → String\n" ++
          "  | .nil => \"\"\n  | .cons p .nil => p.1\n  | .cons p ps => String.append p.1 (String.append \", \" (simpNames ps))\n" ++
          "syntax (name := showSimps) \"show_simps\" : tactic\n" ++
          "def showSimpsTac : Tactic := fun _ => do\n  g ← TacticM.mainGoal;\n" ++
          "  ls ← TacticM.getSimpLemmas g;\n  TacticM.trace (simpNames ls)\n" ++
          "attribute [tactic tactic.showSimps] showSimpsTac\n"
        let defs := "def f (n : Nat) : Nat := n\ndef g (n : Nat) : Nat := n\n" ++
          "def r1 (n : Nat) : f n = g n := rfl\ndef r2 (n : Nat) : f n = g n := rfl\n"
        okLib (("import Prelude\n" ++ defs ++ "attribute [simp] r1\nattribute [simp] r2\n" ++ namesTac ++
          "def t : Nat := by\n  show_simps\n  exact 0") ++
          "\ndef t2 : Nat := by\n  show_simps\n  exact 0") ["r1, r2", "r1, r2"]
        okLib ("import Prelude\n" ++ defs ++ "attribute [simp] r1\nattribute [simp 2000] r2\n" ++ namesTac ++
          "def t : Nat := by\n  show_simps\n  exact 0") ["r2, r1"] },
    { name := "simp: [simp] attribute errors and warnings", run := fun _ => do
        failsLibs "import Prelude\nattribute [simp] Nat.succ" "not an equation"
        failsLibs "import Prelude\nattribute [simp] nope" "unknown declaration"
        failsLibs ("import Prelude\ndef f (n : Nat) : Nat := n\n" ++
          "def cond (n : Nat) : n = 0 → f n = f n := fun _ => rfl\nattribute [simp] cond")
          "conditional simp lemma"
        warnsLibs ("import Prelude\ndef f (n : Nat) : Nat := n\ndef g (n : Nat) : Nat := n\n" ++
          "def r (n : Nat) : f n = g n := rfl\nattribute [simp] r\nattribute [simp] r") "duplicate"
        warnsLibs ("import Prelude\ndef f (n : Nat) : Nat := n\n" ++
          "def loop (n : Nat) : f n = f (f n) := rfl\nattribute [simp] loop") "possibly looping" },
    { name := "simp: local [simp] is dropped at the end of its module", run := fun _ => do
        let loc := "import Nat\ndef locNil {A : Type} : (xs : List A) → List.append xs List.nil = xs\n" ++
          "  | .nil => rfl\n  | .cons x xs => Logic.Eq.congrArg (List.cons x) (locNil xs)\n" ++
          "local attribute [simp] locNil\n" ++
          "def inside {A : Type} (xs : List A) : List.append xs List.nil = xs := by\n  simp\n  rfl\n"
        okSimpLoc loc ("import SimpLoc\ndef outside {A : Type} (xs : List A) : " ++
          "List.append xs List.nil = xs := by\n  simp\n  trace_state\n  exact (SimpLoc.locNil xs)")
          ["A : Type\nxs : List A\n⊢ List.append A xs .nil = xs"] },
    { name := "simp: the annotated ListLemmas and Logic sets normalise real goals", run := fun _ => do
        -- No explicit rule list: append_nil, reverse_reverse and length_append_eq carry
        -- the goal to a reflexive equation, and the two append_nil occurrences are
        -- rewritten in separate passes (a rewrite restarts the pass).
        okLibs ("import Data.ListLemmas\n" ++
          "def l1 {A : Type} (xs ys : List A) :\n" ++
          "    List.length (Text.List.reverse (Text.List.reverse (List.append xs (List.append ys List.nil)))) =\n" ++
          "      Nat.add (List.length xs) (List.length ys) := by\n" ++
          "  simp\n" ++
          "  rfl\n" ++
          "def l2 {A : Type} (xs : List A) : (xs ++ []) ++ [] = xs := by\n" ++
          "  simp\n" ++
          "  rfl\n" ++
          "def l3 {A : Type} (xs : List A) : (xs ++ []) ++ [] = xs := by\n" ++
          "  simp only [Data.ListLemmas.List.append_nil]\n" ++
          "  rfl") []
        -- The Logic rules are stated with `Bool.and`/`Bool.or`/`Bool.not`; they fire on a
        -- goal that contains those functions (`!` *is* `Bool.not`).
        okLibs ("import Logic\n" ++
          "def b1 (a : Bool) : Bool.or a .true = .true := by\n" ++
          "  simp\n" ++
          "  rfl\n" ++
          "def b2 (a : Bool) : !(!a) = a := by\n" ++
          "  simp\n" ++
          "  rfl\n" ++
          "def b3 (a : Bool) : Bool.and (Bool.or a a) (Bool.not (Bool.not a)) = a := by\n" ++
          "  simp\n" ++
          "  rfl") []
        -- The `&&`/`||` macros make a different stuck term, so their identities are
        -- stated with the notation and registered by Logic.
        okLibs ("import SimpLemmas\n" ++
          "def n1 (a : Bool) : (a && Bool.true) = a := by\n" ++
          "  simp\n" ++
          "  rfl\n" ++
          "def n2 (a : Bool) : (a && Bool.false) = Bool.false := by\n" ++
          "  simp\n" ++
          "  rfl\n" ++
          "def n3 (a : Bool) : (a || Bool.false) = a := by\n" ++
          "  simp\n" ++
          "  rfl\n" ++
          "def n4 (a : Bool) : !(!a) = a := by\n" ++
          "  simp\n" ++
          "  rfl") [] },
    -- typed reflection (docs/stages/06-macros.md, 6g)
    { name := "constructor applications are reflected by name, with the type's parameters", run := fun _ =>
        okLib (reflectPrelude ++
          "def t1 (x : Nat) (L : List Nat) : P (.cons x (.cons (Nat.succ x) L)) := by\n  dump\n  exact ()\n" ++
          "def t2 : P (.cons 3 .nil) := by\n  dump\n  exact ()\n" ++
          "def t3 (b : Bool) : V (Vec.cons b (Vec.cons .true Vec.nil)) := by\n  dump\n  exact ()\n" ++
          "def t4 (p : Nat) : Q (Prog.get p (fun v => Prog.ret (Nat.succ v))) := by\n  dump\n  exact ()")
          [" (P (List.cons Nat # (List.cons Nat (Nat.succ #) #)))",
           " (P (List.cons Nat lit (List.nil Nat)))",
           " (V (Nat.succ (Nat.succ lit)) (Vec.cons Bool (Nat.succ lit) # (Vec.cons Bool lit Bool.true (Vec.nil Bool))))",
           " (Q (Prog.get # (λv. (Prog.ret (Nat.succ #)))))"] },
    { name := "a reflected goal reifies to the same goal; two reflections are syntactically equal", run := fun _ =>
        okLib (reflectPrelude ++ "syntax (name := again) \"again\" : tactic\n" ++
          "def againTac : Tactic := fun _ => do\n  g ← TacticM.mainGoal;\n  ty ← TacticM.goalType g;\n  ty2 ← TacticM.goalType g;\n" ++
          "  u ← TacticM.trace (match Expr.beq ty ty2 with\n    | .true => \"equal\"\n    | .false => \"different\");\n" ++
          "  g' ← TacticM.change g ty;\n  TacticM.replaceMainGoal (.cons g' .nil)\nattribute [tactic tactic.again] againTac\n" ++
          "def t (b : Bool) (x : Nat) : (V (Vec.cons b Vec.nil) → P (.cons x .nil)) := by\n  again\n  trace_state\n  intros\n  exact ()")
          ["equal", "b : Bool\nx : Nat\n⊢ V 1 (.cons 0 b .nil) → P (.cons x .nil)"] },
    { name := "whnf, then the constructor: a program is read off by its head (no unification)", run := fun _ =>
        okLib (reflectPrelude ++ "syntax (name := shape) \"shape\" : tactic\n" ++
          "def shapeArg : List Expr → TacticM Unit\n  | .cons c _ => do\n    g ← TacticM.mainGoal;\n    c' ← TacticM.whnf g c;\n    r ← TacticM.ctorApp c';\n" ++
          "    (match r with\n    | .some p => do\n      i ← TacticM.ctorInfo p.1;\n      TacticM.trace (String.append p.1 (String.append \" with fields\" (Expr.dumpL 100 p.2)))\n    | .none => TacticM.trace \"not a constructor\")\n" ++
          "  | .nil => TacticM.fail \"no argument\"\n" ++
          "def shapeTac : Tactic := fun _ => do\n  g ← TacticM.mainGoal;\n  ty ← TacticM.goalType g;\n  match Expr.appOf \"Q\" ty with\n  | .some args => shapeArg args\n  | .none => TacticM.fail \"not Q\"\n" ++
          "attribute [tactic tactic.shape] shapeTac\n" ++
          "def t (p : Nat) : Q (swap p) := by\n  shape\n  exact ()\n" ++
          "def t' (c : Prog) : Q c := by\n  shape\n  exact ()")
          ["Prog.get with fields # (λv. (Prog.ret #))", "not a constructor"] },
    -- P0 simp congruence and simp?
    { name := "simp congruence: rewrites under a lambda and an application", run := fun _ =>
        okLibs ("import SimpLemmas\n" ++
          "def underBinder (a b : Nat) (h : a = b) :\n" ++
          "    (fun (n : Nat) => n + a) = (fun (n : Nat) => n + b) := by\n" ++
          "  simp [h]\n  rfl\n" ++
          "def underApp (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by\n" ++
          "  simp [h]\n  rfl\n" ++
          "#print axioms underBinder")
          ["'underBinder' does not depend on any axioms"] },
    { name := "simp? reports the used rules and the replay closes", run := fun _ =>
        okLibs ("import SimpLemmas\n" ++
          "def addZero (n : Nat) : n + 0 = n := by\n" ++
          "  simp?\n  rfl\n" ++
          "def addZero' (n : Nat) : n + 0 = n := by\n" ++
          "  simp only [Nat.add_zero]\n  rfl")
          ["Try this: simp only [Nat.add_zero]; rfl", "simp?: rulesUsed: [Nat.add_zero]"] },
    -- P0 auto and [hint]
    { name := "auto closes a hypothesis chain and a conjunction", run := fun _ =>
        okLib ("import Logic\n" ++
          "def chain (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (hp : P) : R := by auto\n" ++
          "attribute [hint intro] Logic.And.intro\n" ++
          "def both (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by auto\n" ++
          "#print axioms chain\n#print axioms both")
          ["'chain' does not depend on any axioms", "'both' does not depend on any axioms"] },
    { name := "auto closes two open goals, the second after a hint's subgoal", run := fun _ =>
        okLib ("import Prelude\n" ++
          "structure Pair (P Q : Prop) where\n  fst : P\n  snd : Q\n" ++
          "def twoGoals (P Q R : Prop) (h : P → Q) (p : P) (r : R) : Pair Q R := by\n" ++
          "  constructor\n  auto\n")
          [] },
    { name := "auto does not affirm the consequent", run := fun _ =>
        failsLibs ("import Logic\n" ++
          "def bad (P Q : Prop) (h : P → Q) (q : Q) : P := by\n  auto")
          "auto: no proof" },
    { name := "a hint of an axiom is refused", run := fun _ =>
        failsLib "import Prelude\naxiom ax : True\nattribute [hint] ax"
          "has no definition: a hint must be a theorem" },
    -- P0 omega
    { name := "omega closes linear Nat order and equality goals", run := fun _ =>
        okLibs ("import Nat\n" ++
          "def leTrans (a b c : Nat) (h₁ : Nat.Le a b) (h₂ : Nat.Le b c) : Nat.Le a c := by\n  omega\n" ++
          "def ltSucc (n : Nat) : Nat.Lt n (Nat.succ n) := by\n  omega\n" ++
          "#print axioms leTrans")
          ["'leTrans' does not depend on any axioms"] },
    { name := "omega P1: sum = constant bounds", run := fun _ =>
        skip "P1: h : a + b = 3 ⊢ a ≤ 3 needs equality-hypothesis transport built from the hypothesis' own term; raw omega proof terms hit instance-argument conversion" },
    { name := "omega refuses false and non-linear goals", run := fun _ =>
        failsLibs "import Nat\ndef bad (n : Nat) : Nat.Lt n n := by\n  omega"
          "omega:" },
    { name := "omega refuses multiplication", run := fun _ =>
        failsLibs "import Nat\ndef bad (a b : Nat) : a * b = b * a := by\n  omega"
          "omega: non-linear" },
    -- P0 certificate-producing `omega_cert` (`wiz-notes/omega-certificate.md`, S0):
    -- the search builds a step list, the checker replays it, the kernel checks the term.
    { name := "omega_cert: two independent chains close by adding the inequalities", run := fun _ =>
        okLibs ("import Omega\n" ++
          "def omegaSum (a b c d : Nat) (h₁ : Nat.Le a b) (h₂ : Nat.Le c d) :\n" ++
          "    Nat.Le (a + c) (b + d) := by\n  omega_cert\n" ++
          "#print axioms omegaSum")
          ["'omegaSum' does not depend on any axioms"] },
    { name := "omega_cert: an equality with a sum side gives a bound (the P1 goal)", run := fun _ =>
        okLibs ("import Omega\n" ++
          "def omegaSumConst (a b : Nat) (h : Nat.add a b = 3) : Nat.Le a 3 := by\n  omega_cert\n" ++
          "#print axioms omegaSumConst")
          ["'omegaSumConst' does not depend on any axioms"] },
    { name := "omega_cert: cancelling a common summand", run := fun _ =>
        okLibs ("import Omega\n" ++
          "def omegaCancel (a b k : Nat) (h : Nat.Le (Nat.add a k) (Nat.add b k)) : Nat.Le a b := by\n  omega_cert\n" ++
          "#print axioms omegaCancel")
          ["'omegaCancel' does not depend on any axioms"] },
    { name := "omega_cert refuses a non-linear goal at the tactic's position", run := fun _ =>
        failsLibs "import Omega\ndef bad (a b : Nat) : a * b = b * a := by\n  omega_cert"
          "3:3: error: omega: non-linear" },
    { name := "omega_cert refuses a false linear goal", run := fun _ =>
        failsLibs "import Omega\ndef bad (n : Nat) : Nat.Lt n n := by\n  omega_cert"
          "omega: no proof" },
    { name := "omega_cert: the real-shadow lemma is proved, not assumed", run := fun _ =>
        okLibs "import Omega\n#print axioms Omega.Nat.omegaFM"
          ["'Omega.Nat.omegaFM' does not depend on any axioms"] },
    { name := "omega_cert does not reverse a hypothesis", run := fun _ =>
        failsLibs "import Omega\ndef bad (a b : Nat) (h : Nat.Le a b) : Nat.Le b a := by\n  omega_cert"
          "omega: no proof" },
    { name := "omega_cert refuses a non-linear hypothesis", run := fun _ =>
        failsLibs "import Omega\ndef bad (a b : Nat) (h : Nat.mul a b = 3) : Nat.Le a 3 := by\n  omega_cert"
          "omega: non-linear" },
    { name := "two subgoals: the second survives the first exact", run := fun _ =>
        okLib ("import Prelude\nstructure Pairish where\n  a : Nat\n  b : Nat\n" ++
          "def p : Pairish := by\n  constructor\n  exact 1\n  exact 2\n" ++
          "#term p.a\n#term p.b")
          ["1", "2"] },
    -- case analysis (docs/stages/06-macros.md, 6j)
    { name := "by_cases splits a Bool expression into its two equations", run := fun _ =>
        okLib ("import Logic\n" ++
          "def bC (p : Nat → Bool) (n : Nat) (R : Prop) (ht : p n = .true → R)\n" ++
          "    (hf : p n = .false → R) : R := by\n" ++
          "  by_cases p n\n  exact ht h\n  exact hf h\n" ++
          "def bEq (p : Nat → Bool) (n : Nat) : p n = .true ∨ p n = .false := by\n" ++
          "  by_cases p n\n  exact Logic.Or.inl h\n  exact Logic.Or.inr h\n" ++
          "#check bC\n#print axioms bC")
          ["bC : (p : Nat → Bool) → (n : Nat) → (R : Prop) → (p n = .true → R) → (p n = .false → R) → R",
           "'bC' does not depend on any axioms"] },
    { name := "by_cases: a named hypothesis, and a goal that is a function type", run := fun _ =>
        okLib ("import Logic\n" ++
          "def bName (p : Nat → Bool) (n : Nat) (R : Prop) (ht : p n = .true → R)\n" ++
          "    (hf : p n = .false → R) : R := by\n" ++
          "  by_cases hp : p n\n  exact ht hp\n  exact hf hp\n" ++
          "def bFun (p : Nat → Bool) (n : Nat) : (m : Nat) → p n = .true ∨ p n = .false := by\n" ++
          "  by_cases p n\n  intro m\n  exact Logic.Or.inl h\n  intro m\n  exact Logic.Or.inr h\n" ++
          "#check bFun")
          ["bFun : (p : Nat → Bool) → (n : Nat) → (m : Nat) → p n = .true ∨ p n = .false"] },
    -- (the fix must keep the names of *every* Π written in the goal's type, not only the
    -- last arrow of a single binder)
    { name := "by_cases: two leading binders of the goal's function type keep their names", run := fun _ =>
        okLib ("import Logic\n" ++
          "def bFun2 (p : Nat → Bool) (n : Nat) :\n" ++
          "    (m : Nat) → (k : Nat) → p n = .true ∨ p n = .false := by\n" ++
          "  by_cases p n\n  intro m\n  intro k\n  exact Logic.Or.inl h\n" ++
          "  intro m\n  intro k\n  exact Logic.Or.inr h\n" ++
          "#check bFun2")
          ["bFun2 : (p : Nat → Bool) → (n : Nat) → (m : Nat) → (k : Nat) → p n = .true ∨ p n = .false"] },
    { name := "by_cases rejects a non-Bool expression", run := fun _ =>
        failsLib "import Prelude\ndef bad (n : Nat) : Nat := by\n  by_cases n"
          "by_cases: expected a Bool expression" },
    { name := "traces reach the language server (a diagnostic) and the infoview (wiz/plainGoal)", run := fun _ => do
        let src := "import Prelude\ndef k : Nat → Nat := by\n  intro n\n  trace_state\n  exact n\n"
        let (srv, out) ← tacticLsp src
        let ds := match LSP.get? out[0]! ["params", "diagnostics"] with
          | some (.arr ds) => ds.toList
          | _ => []
        checkEq ["3: n : Nat\n⊢ Nat"] (ds.map fun d => s!"{LSP.getNat d ["severity"]}: {LSP.getStr d ["message"]}")
        checkEq [3] (ds.map fun d => LSP.getNat d ["range", "start", "line"])
        let (_, r) ← LSP.handle srv ((Lean.Json.parse "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"wiz/plainGoal\",\"params\":{\"textDocument\":{\"uri\":\"file:///t.wiz\"},\"position\":{\"line\":3,\"character\":5}}}").toOption.get!)
        checkEq "```wiz\nn : Nat\n⊢ Nat\n```\n\nn : Nat\n⊢ Nat" (LSP.getStr r[0]! ["result", "rendered"])
        checkEq "[\"n : Nat\\n⊢ Nat\"]" (((LSP.get? r[0]! ["result", "messages"]).map (·.compress)).getD "") },
    { name := "(typed witness) elabTm/evalTm: nat, bool and string literals cross the HostM boundary", run := fun _ => checkTypedWitness },
    { name := "(trampoline) call: a HostM caller and nested HostMRes callees change the result code", run := fun _ => checkTrampoline },
    { name := "(typed witness) checkTm: inference returns the dependent pair and evalTm consumes it", run := fun _ => checkInference },
    { name := "(typed witness) host refs: tmType re-elaborates, freshLevel/sortAt answer", run := fun _ => checkHostRefs },
    { name := "(command state) spans, freshMeta, report and option cross the HostM boundary", run := fun _ => checkCommands },
    { name := "(command state) lookup, elabCommand and unify use the HostM env", run := fun _ => checkQueries },
    { name := "(contexts) opaque contexts support open terms", run := fun _ => checkOpenTerm },
    { name := "(contexts) weakening rejects a non-extension target", run := fun _ => checkWeakenRejects },
    { name := "(contexts) binder quantities and de Bruijn quantity variables", run := fun _ => checkQty },
    { name := "(core decls) inductive, coinductive, mutual and command-macro expansion submit declarations", run := fun _ => checkCoreDecls },
    { name := "(core decls) the core declaration stream yields and commits one declaration at a time", run := fun _ => checkLazyCoreDecls },
    { name := "(command state) a declaration-free command still updates the persistent HostM env", run := fun _ => checkCommandEnv },
    { name := "(typed witness) checkType elaborates a type syntax into a Ty ctx", run := fun _ => checkTypeElab },
    { name := "(contexts) a closed context rejects a type with a rigid universe variable", run := fun _ => checkLevelScope },
    { name := "(core decls) Wiz-built declareDef/declareAxiom become visible declarations", run := fun _ => checkCoreBuilders },
    { name := "(typed witness) tmExpr reflects an elaborated term without evaluating it", run := fun _ => checkTmExpr },
    { name := "(structured view) lookupInductive exposes an inductive's name and constructors", run := fun _ => checkLookupInductive },
    { name := "(typed witness) tyExpr reflects an elaborated type", run := fun _ => checkTyExpr },
    { name := "(structured view) lookupTypeSyntax returns a declaration's type syntax", run := fun _ => checkLookupTypeSyntax },
    { name := "(contexts) namedLevel puts a named universe level in scope for checkType", run := fun _ => checkNamedLevel },
    { name := "(structured view) lookupValueSyntax returns a definition body and none for an axiom", run := fun _ => checkLookupValueSyntax },
    { name := "(contexts) ctxBinders exposes binder names, quantities and type syntax", run := fun _ => checkCtxBinders },
    { name := "(structured view) lookup Decl reports universe level parameters", run := fun _ => checkDeclLevelParams },
    { name := "(command state) lookupBuiltin exposes the builtin registry", run := fun _ => checkLookupBuiltin },
    { name := "(core decls) Wiz elaborates simple def and axiom commands without host callbacks", run := fun _ => checkWizSimpleCommand },
    { name := "(core decls) Wiz simple def commands handle universe parameters", run := fun _ => checkWizUniverseCommand },
    { name := "(core decls) Wiz simple def and axiom commands handle term binders", run := fun _ => checkWizBinderCommand },
    { name := "(command state) Wiz handles set_option commands without host callbacks", run := fun _ => checkWizSetOption },
    { name := "(typed witness) elabTmOpt returns none and rolls back on failure", run := fun _ => checkElabTmOpt },
    { name := "(typed witness) tyLevel returns the concrete universe level of a type", run := fun _ => checkTyLevel },
    { name := "(typed witness) checkTypeOpt and checkTmOpt return none transactionally on failure", run := fun _ => checkTypeTmOpt },
    { name := "(structured view) lookupMacroRules exposes syntax-rule macros for a kind", run := fun _ => checkLookupMacroRules },
    { name := "(typed witness) unifyTy compares types for definitional equality", run := fun _ => checkUnifyTy },
    { name := "(contexts) ctxLevels reports rigid universe level variables", run := fun _ => checkCtxLevels },
    { name := "(structured view) lookupHandlers exposes registered Wiz-function handlers", run := fun _ => checkLookupHandlers },
    { name := "(command state) namespacePrefix and resolveName expose name resolution", run := fun _ => checkNamespaceResolve },
    { name := "(core decls) Wiz handles namespace, end and open commands without host callbacks", run := fun _ => checkWizNamespaceCommands },
    { name := "(structured view) lookupClasses and lookupInstances expose the class registries", run := fun _ => checkLookupClassesInstances },
    { name := "(typed witness) tmWhnf reduces an elaborated term to weak head normal form", run := fun _ => checkTmWhnf },
    { name := "(structured view) lookupSimpLemmas exposes registered simp lemmas", run := fun _ => checkLookupSimpLemmas },
    { name := "(typed witness) typed holes can be created, solved and instantiated", run := fun _ => checkTypedHoles },
    { name := "(typed witness) prettyTy and prettyTm render elaborated types and terms", run := fun _ => checkPretty },
    { name := "(typed witness) tmNf normalizes under binders and Wiz handles #reduce", run := fun _ => checkTmNfAndReduce },
    { name := "(typed witness) Wiz handles #check with pretty keepFrom metadata", run := fun _ => checkWizCheckCommand },
    { name := "(structured view) Wiz handles #print axioms via lookupAxioms", run := fun _ => checkWizPrintAxiomsCommand },
    { name := "(core decls) Wiz-declared definitions keep typeWritten for #check keepFrom", run := fun _ => checkWizDeclareDefMetadata },
    { name := "(command state) Wiz handles register_attribute and register_option", run := fun _ => checkWizRegisterCommands },
    { name := "(core decls) Wiz simple defs without a written type infer the type", run := fun _ => checkWizInferredDefs },
    { name := "(structured view) lookupDeclTerms exposes declaration type and value refs", run := fun _ => checkLookupDeclTerms },
    { name := "(command state) Wiz handles builtin registration via registerBuiltin", run := fun _ => checkWizBuiltinCommand },
    { name := "(command state) Wiz handles #erase via eraseDeclText", run := fun _ => checkWizEraseCommand },
    { name := "(typed witness) Wiz simple commands report elaboration errors themselves", run := fun _ => checkWizElabResult },
    { name := "(command state) Wiz reports unknown names via resolveNameResult", run := fun _ => checkWizResolveResult },
    { name := "(command state) Wiz handles local register/option/set_option commands", run := fun _ => checkWizLocalCommands },
    { name := "(command state) Wiz handles no-op attribute applications", run := fun _ => checkWizAttributeCommand },
    { name := "(typed witness) Wiz handles #term via runTermText", run := fun _ => checkWizTermCommand },
    { name := "(typed witness) Wiz handles #eval via runTermString", run := fun _ => checkWizEvalCommand },
    { name := "(command state) Wiz reports set_option errors via setOptionResult", run := fun _ => checkWizSetOptionErrors },
    { name := "(command state) Wiz handles local attribute applications", run := fun _ => checkWizLocalAttribute },
    { name := "(typed witness) Wiz handles #run via runTermIrText", run := fun _ => checkWizRunCommand },
    { name := "(typed witness) Wiz handles #ir via declIrText", run := fun _ => checkWizIrCommand },
    { name := "(typed witness) Wiz handles #plot via Plot.widget runTermString", run := fun _ => checkWizPlotCommand },
    { name := "(command state) Wiz handles link_c and link_lib", run := fun _ => checkWizLinkCommands },
    { name := "(command state) Wiz handles [macro]/[tactic]/[deriver] handler attributes", run := fun _ => checkWizHandlerAttributes },
    { name := "(command state) Wiz handles generic [inline] and [term_elab] attributes", run := fun _ => checkWizGenericAttributes },
    { name := "(command state) Wiz handles match_pattern/default_instance/binop attributes", run := fun _ => checkWizRegistryAttributes },
    { name := "(command state) Wiz handles [hint] and [hint kind] attributes", run := fun _ => checkWizHintAttributes },
    { name := "(command state) Wiz handles export commands", run := fun _ => checkWizExportCommand },
    { name := "(command state) Wiz handles app_unexpander commands", run := fun _ => checkWizUnexpanders },
    { name := "(command state) Wiz handles foreign_type commands", run := fun _ => checkWizForeignType },
    { name := "(command state) Wiz handles simp attributes", run := fun _ => checkWizSimpAttributes },
    { name := "(command state) Wiz handles lint-set and lint commands", run := fun _ => checkWizLintCommands },
    { name := "(command state) Wiz handles implemented_by attributes", run := fun _ => checkWizImplementedBy },
    { name := "(command state) Wiz handles private simple declarations", run := fun _ => checkWizPrivateCommand },
    { name := "(command state) Wiz handles extern commands", run := fun _ => checkWizExternCommand },
    { name := "(command state) Wiz handles macro_rules commands", run := fun _ => checkWizMacroRules },
    { name := "(command state) Wiz handles declare_syntax_cat and syntax commands", run := fun _ => checkWizSyntaxCommands },
    { name := "(command state) Wiz handles notation and infix commands", run := fun _ => checkWizNotationCommands },
    { name := "(command state) Wiz handles local syntax/notation commands", run := fun _ => checkWizLocalSyntaxCommands },
    { name := "(command state) Wiz handles sealed inductive commands", run := fun _ => checkWizSealedCommand },
    { name := "(command state) Wiz handles private foreign_type and namespace qualification", run := fun _ => checkWizPrivateForeignType },
    { name := "(command state) Wiz handles private side commands", run := fun _ => checkWizPrivateSideCommands },
    { name := "(command state) Wiz handles native implemented_by representations", run := fun _ => checkWizNativeImplementedBy },
    { name := "(command state) Wiz handles instance commands", run := fun _ => checkWizInstanceCommands },
    { name := "(command state) Wiz handles private and local instance wrappers", run := fun _ => checkWizInstanceWrappers },
    { name := "(command state) Wiz handles private extern declarations", run := fun _ => checkWizPrivateExtern },
    { name := "(command state) Wiz rejects stray imports and non-inductive sealed", run := fun _ => checkWizImportAndSealedErrors },
    { name := "(command state) Wiz handles private sealed inductive", run := fun _ => checkWizPrivateSealed },
    { name := "(command state) Wiz handles private inductive and structure", run := fun _ => checkWizPrivateTypeCommands },
    { name := "(command state) Wiz handles private pattern and partial definitions", run := fun _ => checkWizPrivateLegacyCommands },
    { name := "(command state) Wiz handles namespaced private inductive", run := fun _ => checkWizNamespacedPrivateType },
    { name := "(command state) Wiz handles private class, coinductive and local instance", run := fun _ => checkWizPrivateClassCoinductiveAndLocalInstance },
    { name := "(command state) Wiz rejects imports inside private/local/sealed", run := fun _ => checkWizWrapperImportRejection },
    { name := "(command state) Wiz rejects unsupported commands inside local", run := fun _ => checkWizLocalInvalidCommands },
    { name := "(command state) Wiz handles private mutual and namespaced sealed", run := fun _ => checkWizPrivateMutualAndNamespacedSealed },
    { name := "(command state) Wiz reports instance errors itself", run := fun _ => checkWizInstanceErrors },
    { name := "(command state) Wiz reports duplicate declaration errors", run := fun _ => checkWizDuplicateDeclarationErrors },
    { name := "(command state) Wiz handles private implemented_by attributes", run := fun _ => checkWizPrivateImplementedBy },
    { name := "(command state) Wiz simple defs record match_pattern candidates and fall back", run := fun _ => checkWizSimpleDefCandidatesAndFallbacks },
    { name := "(command state) Wiz reports simple def/axiom duplicates", run := fun _ => checkWizSimpleDuplicateErrors },
    { name := "(command state) Wiz handles simple defs with by tactics", run := fun _ => checkWizSimpleDefBy },
    { name := "(command state) Wiz expands syntax-rule command macros", run := fun _ => checkWizCommandMacroExpansion },
    { name := "(command state) Wiz handles c_struct commands", run := fun _ => checkWizCStructCommand },
    { name := "(command state) Wiz handles test DSL commands with runner off", run := fun _ => checkWizTestCommands },
    { name := "(command state) Wiz handles glue commands", run := fun _ => checkWizGlueCommand },
    { name := "(command state) Wiz handles import_c commands", run := fun _ => checkWizImportCCommand },
    { name := "(command state) Wiz handles deriving instance commands", run := fun _ => checkWizDerivingCommand },
    { name := "(command state) Wiz expands procedural command macros", run := fun _ => checkWizProcMacroCommand },
    { name := "(command state) Wiz expands CommandMacro handlers", run := fun _ => checkWizCommandMacroHandler },
    { name := "(command state) Wiz handles private deriving through the Wiz loop", run := fun _ => checkWizPrivateDerivingCommand },
    { name := "(command state) Wiz handles partial definitions with explicit witnesses", run := fun _ => checkWizPartialDefCommand },
    { name := "(command state) Wiz reports rejected generated macro source", run := fun _ => checkWizCommandMacroRejected },
    { name := "(command state) Wiz handles simple equation definitions", run := fun _ => checkWizDefEqnsCommand },
    { name := "(command state) Wiz handles universe-polymorphic structures", run := fun _ => checkWizStructureUniverses },
    { name := "(command state) Wiz handles type class declarations and registry", run := fun _ => checkWizClassCommand },
    { name := "(command state) Wiz handles phantom parameters in structures", run := fun _ => checkWizStructurePhantom },
    { name := "(command state) Wiz handles private structure fields", run := fun _ => checkWizPrivateStructureFields },
    { name := "(command state) Wiz handles recursive partial definitions with rollback", run := fun _ => checkWizRecursivePartial },
    { name := "(command state) Wiz handles mutual partial definitions with rollback", run := fun _ => checkWizMutualPartial },
    { name := "(command state) Wiz handles coinductive declarations", run := fun _ => checkWizCoinductiveCommand },
    { name := "(command state) Wiz handles private coinductive fields", run := fun _ => checkWizPrivateCoinductiveFields },
    { name := "(command state) Wiz handles partial equation definitions", run := fun _ => checkWizPartialEquationCommand },
    { name := "(command state) Wiz handles mutual partial equation definitions", run := fun _ => checkWizMutualPartialEquations },
    { name := "(command state) Wiz handles universe-polymorphic coinductive declarations", run := fun _ => checkWizUniverseCoinductive },
    { name := "(command state) Wiz handles mutual plain definitions", run := fun _ => checkWizMutualPlainDefs },
    { name := "(command state) Wiz handles phantom coinductive parameters", run := fun _ => checkWizCoinductivePhantom },
    { name := "(command state) Wiz handles plain mutual equation definitions", run := fun _ => checkWizMutualPlainEquations },
    { name := "(command state) Wiz handles structurally recursive mutual equations", run := fun _ => checkWizMutualStructuralEquations },
    { name := "(command state) Wiz finds partial witnesses from arrow-bound parameters", run := fun _ => checkWizPartialPiWitness },
    { name := "(command state) Wiz handles structural mutual equations with as-patterns", run := fun _ => checkWizMutualAsPattern },
    { name := "(command state) Wiz handles simple inductive declarations", run := fun _ => checkWizInductiveCommand },
    { name := "(command state) Wiz handles parameterized inductive declarations", run := fun _ => checkWizInductiveParamCommand },
    { name := "(command state) Wiz handles empty inductive declarations", run := fun _ => checkWizEmptyInductiveCommand },
    { name := "(command state) Wiz handles private inductive constructors", run := fun _ => checkWizPrivateInductiveConstructors },
    { name := "(command state) Wiz handles indexed inductive declarations", run := fun _ => checkWizIndexedInductiveCommand },
    { name := "(command state) Wiz handles dependent fields in indexed inductives", run := fun _ => checkWizDependentFieldInductive },
    { name := "(command state) Wiz handles implicit and quantity field binders in inductives", run := fun _ => checkWizQuantityFieldInductive },
    { name := "(command state) Wiz handles phantom parameters in inductives", run := fun _ => checkWizPhantomParameterInductive },
    { name := "(command state) Wiz runs deriving classes on Wiz-side inductives", run := fun _ => checkWizInductiveDeriving },
    { name := "(command state) Wiz runs multiple deriving classes on Wiz-side structures", run := fun _ => checkWizStructureMultipleDeriving },
    { name := "(command state) Wiz handles multi-index inductive declarations", run := fun _ => checkWizMultiIndexInductive },
    { name := "(command state) Wiz handles Type 0 and forall-index inductive signatures", run := fun _ => checkWizType0ForallInductive },
    { name := "(command state) Wiz handles namespaced private inductive and empty coinductive through the Wiz loop", run := fun _ => checkWizPrivateInductiveAndEmptyCoinductiveLoop },
    { name := "(command state) Wiz handles mutual inductive blocks", run := fun _ => checkWizMutualInductiveCommand },
    { name := "(command state) Wiz handles parameterized and deriving mutual inductives", run := fun _ => checkWizMutualInductiveParamsDeriving },
    { name := "(command state) Wiz handles recursive arrow equation definitions", run := fun _ => checkWizRecursiveDefEqns },
    { name := "(command state) Wiz handles recursive explicit-binder equation definitions", run := fun _ => checkWizRecursiveDefEqnsBinder },
    { name := "(command state) Wiz handles recursive match definitions", run := fun _ => checkWizRecursiveDefMatch },
    { name := "(command state) Wiz handles Prop inductive declarations", run := fun _ => checkWizPropInductive },
    { name := "(command state) Wiz handles mutual Prop inductive blocks", run := fun _ => checkWizPropMutualInductive },
    { name := "(command state) Wiz handles universe-polymorphic inductive declarations", run := fun _ => checkWizUniverseInductive },
    { name := "(command state) Wiz handles lifted fields in universe-polymorphic inductives", run := fun _ => checkWizUniverseInductiveLiftedField },
    { name := "(command state) Wiz handles recursive universe-polymorphic inductives", run := fun _ => checkWizUniverseInductiveRecursive },
    { name := "(command state) Wiz handles universe-polymorphic indexed inductives", run := fun _ => checkWizUniverseIndexedInductive },
    { name := "(command state) Wiz handles parameterized Prop inductives", run := fun _ => checkWizParameterizedPropInductive },
    { name := "(command state) Wiz handles indexed Prop inductives", run := fun _ => checkWizIndexedPropInductive },
    { name := "(command state) Wiz handles lifted fields in universe-polymorphic coinductives", run := fun _ => checkWizUniverseCoinductiveLiftedField },
    { name := "(command state) Wiz handles universe-polymorphic mutual inductive blocks", run := fun _ => checkWizUniverseMutualInductive },
    { name := "(command state) Wiz handles universe-polymorphic coinductives with phantom parameters", run := fun _ => checkWizUniverseCoinductivePhantom },
    { name := "(command state) Wiz handles universe-polymorphic structures with phantom parameters", run := fun _ => checkWizUniverseStructurePhantom },
    { name := "(command state) Wiz handles indexed mutual inductive blocks", run := fun _ => checkWizIndexedMutualInductive },
    { name := "(command state) Wiz handles two-universe max inductive declarations", run := fun _ => checkWizMaxUniverseInductive },
    { name := "(command state) Wiz handles infinitary inductive fields with lifted domains", run := fun _ => checkWizInfinitaryInductive },
    { name := "(command state) Wiz handles non-recursive copattern definitions", run := fun _ => checkWizCopatternCocon },
    { name := "(command state) Wiz handles parameterized and binder copattern definitions", run := fun _ => checkWizCopatternParams },
    { name := "(command state) Wiz handles simple recursive copattern definitions", run := fun _ => checkWizRecursiveCopattern },
    { name := "(command state) Wiz handles recursive copattern definitions with binders", run := fun _ => checkWizRecursiveCopatternBinders },
    { name := "(command state) Wiz handles parameterized recursive copattern definitions", run := fun _ => checkWizRecursiveCopatternParams },
    { name := "(command state) Wiz handles universe-polymorphic recursive copattern definitions", run := fun _ => checkWizRecursiveCopatternUniverse },
    { name := "(command state) Wiz handles multi-binder recursive copattern definitions with projections", run := fun _ => checkWizRecursiveCopatternMealy },
    { name := "(command state) Wiz handles sized non-recursive copattern definitions", run := fun _ => checkWizSizedCopatternCocon },
    { name := "(command state) Wiz handles sized recursive copattern definitions", run := fun _ => checkWizSizedRecursiveCopattern },
    { name := "(command state) Wiz handles phantom-index sized copattern definitions", run := fun _ => checkWizSizedPhantomCopattern },
    { name := "(command state) Wiz reports sized copattern errors itself", run := fun _ => checkWizSizedCopatternErrors },
    { name := "(command state) Wiz handles unsized recursive copatterns on phantom coinductives", run := fun _ => checkWizUnsizedPhantomCopattern },
    { name := "(command state) Wiz finds partial witnesses for sorts at arbitrary levels", run := fun _ => checkWizPartialSortWitness },
    { name := "(command state) Wiz finds partial witnesses for primitive formers and convertible hypotheses", run := fun _ => checkWizPartialPrimitiveWitness },
    { name := "(command state) Wiz handles Sort-signature structures and classes", run := fun _ => checkWizStructureSortSignature },
    { name := "(command state) Wiz handles Sort-signature coinductives", run := fun _ => checkWizCoinductiveSortSignature },
    { name := "(command state) Wiz handles Sort-signature inductives", run := fun _ => checkWizInductiveSortSignature },
    { name := "(command state) Wiz handles Sort 0 inductive signatures", run := fun _ => checkWizInductiveSortZero },
    { name := "(command state) Wiz handles mutual axiom blocks", run := fun _ => checkWizMutualAxioms },
    { name := "(command state) Wiz handles mixed inductive/axiom mutual blocks", run := fun _ => checkWizMutualMixedInductiveAxiom },
    { name := "(command state) Wiz handles Sort 1 mutual inductive signatures", run := fun _ => checkWizMutualInductiveSortSignature },
    { name := "(command state) Wiz handles parenthesized type signatures", run := fun _ => checkWizParenthesizedSignatures },
    { name := "(command state) Wiz normalizes closed level arithmetic in type signatures", run := fun _ => checkWizNormalizedSignatureLevels },
    { name := "(command state) Wiz handles cyclic mixed inductive/axiom mutual blocks", run := fun _ => checkWizCyclicMixedMutual },
    { name := "(command state) Wiz infers omitted inductive universe signatures", run := fun _ => checkWizInferredInductiveSignature },
    { name := "(command state) Wiz handles instance binders in type declarations", run := fun _ => checkWizInstanceBinderDecls },
    { name := "(command state) Wiz handles instance binders in mutual declarations", run := fun _ => checkWizMutualInstanceBinders },
    { name := "(command state) Wiz handles instance binders in inductive indices", run := fun _ => checkWizInductiveInstanceIndexBinder },
    { name := "(command state) Wiz reports type declaration diagnostics itself", run := fun _ => checkWizTypeDeclarationDiagnostics },
    { name := "(command state) Wiz handles universe-polymorphic instance binders", run := fun _ => checkWizUniverseInstanceBinders },
    { name := "(command state) Wiz reports mutual inductive diagnostics itself", run := fun _ => checkWizMutualInductiveDiagnostics },
    { name := "(command state) Wiz handles instance binders in equation definitions", run := fun _ => checkWizDefEqnsInstanceBinders },
    { name := "(command state) Wiz reports inductive constructor diagnostics itself", run := fun _ => checkWizInductiveCtorDiagnostics },
    { name := "(command state) Wiz partial witnesses fill implicit constructor fields", run := fun _ => checkWizPartialImplicitCtorFields },
    { name := "(command state) Wiz reports field declaration diagnostics itself", run := fun _ => checkWizFieldDiagnostics },
    { name := "(command state) Wiz partial witnesses handle parameterized implicit fields", run := fun _ => checkWizPartialParamImplicitCtorFields },
    { name := "(command state) Wiz reports inductive signature diagnostics itself", run := fun _ => checkWizInductiveSignatureDiagnostics },
    { name := "(command state) Wiz partial witnesses fill instance-implicit constructor fields", run := fun _ => checkWizPartialInstanceCtorFields },
    { name := "(command state) Wiz partial witnesses match indexed constructors", run := fun _ => checkWizPartialIndexedCtorWitness },
    { name := "(command state) Wiz reports recursive-field declaration diagnostics itself", run := fun _ => checkWizRecursiveFieldDiagnostics },
    { name := "(command state) Wiz handles infinitary recursive coinductive fields", run := fun _ => checkWizInfinitaryCoinductive },
    { name := "(command state) Wiz partial witnesses solve constructor index constraints", run := fun _ => checkWizPartialIndexConstraints },
    { name := "(command state) Wiz reports copattern diagnostics itself", run := fun _ => checkWizCopatternDiagnostics },
    { name := "(command state) Wiz partial witnesses solve structural index constraints", run := fun _ => checkWizPartialStructuralIndexConstraints },
    { name := "(command state) Wiz partial witnesses solve numeric index constraints", run := fun _ => checkWizPartialNumericIndexConstraints },
    { name := "(command state) Wiz reports mutual opaque universe diagnostics itself", run := fun _ => checkWizMutualOpaqueUniverseDiagnostics },
    { name := "(command state) Wiz handles Prop, function and product inductive index binders", run := fun _ => checkWizInductiveIndexShapes },
    { name := "(command state) Wiz reports inductive field type diagnostics itself", run := fun _ => checkWizInductiveFieldTypeDiagnostics },
    { name := "(command state) Wiz reports inferred inductive and coinductive field diagnostics", run := fun _ => checkWizInferredAndCoindFieldDiagnostics },
    { name := "(command state) Wiz partial witnesses unfold aliased indexed family fields", run := fun _ => checkWizPartialAliasFieldWitness },
    { name := "(command state) Wiz names anonymous inductive constructor fields", run := fun _ => checkWizInductiveAnonymousFields },
    { name := "(command state) Wiz renames colliding inductive constructor fields", run := fun _ => checkWizInductiveFieldNameCollisions },
    { name := "(command state) Wiz handles parameter-field name overlap in structures and classes", run := fun _ => checkWizStructureParamFieldOverlap },
    { name := "(command state) Wiz handles parameter-field name overlap in coinductives", run := fun _ => checkWizCoinductiveParamFieldOverlap },
    { name := "(command state) Wiz reports coinductive field unknown identifier diagnostics", run := fun _ => checkWizCoinductiveFieldUnknownDiagnostics },
    { name := "(command state) Wiz handles duplicate declaration parameter names", run := fun _ => checkWizDuplicateDeclarationParams },
    { name := "(command state) Wiz reports type signature and duplicate declaration diagnostics", run := fun _ => checkWizTypeSignatureAndDuplicateDiagnostics },
    { name := "(command state) Wiz reports declaration binder type diagnostics", run := fun _ => checkWizDeclarationBinderTypeDiagnostics },
    { name := "(command state) Wiz reports mutual structural recursion diagnostics", run := fun _ => checkWizMutualStructuralRecursionDiagnostics },
    { name := "(command state) Wiz reports single recursive definition diagnostics", run := fun _ => checkWizSingleRecursiveDefDiagnostics },
    { name := "(command state) Wiz classifies non-smaller recursive variables", run := fun _ => checkWizSingleRecursiveVariableDiagnostics },
    { name := "(command state) Wiz reports mutual duplicate declaration diagnostics", run := fun _ => checkWizMutualDuplicateDiagnostics },
    { name := "(command state) Wiz reports structure field type diagnostics", run := fun _ => checkWizStructureFieldTypeDiagnostics },
    { name := "(command state) Wiz reports mixed mutual duplicate declaration diagnostics", run := fun _ => checkWizMixedMutualDuplicateDiagnostics },
    { name := "(command state) Wiz handles anonymous declaration parameters", run := fun _ => checkWizAnonymousDeclarationParams },
    { name := "(command state) Wiz reports @-call parameter diagnostics in single recursive definitions", run := fun _ => checkWizSingleRecursiveAtParameterDiagnostics },
    { name := "(command state) Wiz reports partial non-definition diagnostics", run := fun _ => checkWizPartialNonDefinitionDiagnostics },
    { name := "(command state) Wiz reports mutual non-definition diagnostics", run := fun _ => checkWizMutualNonDefinitionDiagnostics },
    { name := "(command state) Wiz handles coinductive field quantities", run := fun _ => checkWizCoinductiveFieldQuantities },
    { name := "(command state) Wiz reports signature universe level diagnostics", run := fun _ => checkWizSignatureUniverseLevelDiagnostics },
    { name := "(command state) Wiz reports declaration quantity diagnostics", run := fun _ => checkWizDeclarationQuantityDiagnostics },
    { name := "(command state) Wiz reports coinductive zero-quantity diagnostics", run := fun _ => checkWizCoinductiveZeroQuantityDiagnostic },
    { name := "(command state) Wiz reports omitted-signature binder diagnostics", run := fun _ => checkWizOmittedSignatureBinderDiagnostics },
    { name := "(command state) Wiz reports single recursive parameter diagnostics", run := fun _ => checkWizSingleRecursiveParameterDiagnostics },
    { name := "(command state) Wiz reports mutual definition mix diagnostics", run := fun _ => checkWizMutualDefinitionMixDiagnostics },
    { name := "(command state) Wiz reports single recursive old-form diagnostics", run := fun _ => checkWizSingleRecursiveOldFormDiagnostic },
    { name := "(command state) Wiz reports @-structural diagnostics in single recursive definitions", run := fun _ => checkWizSingleRecursiveAtStructuralDiagnostics },
    { name := "(command state) Wiz handles self-named declaration binders", run := fun _ => checkWizSelfNamedDeclarationBinders },
    { name := "(command state) Wiz reports class projection conflict diagnostics", run := fun _ => checkWizClassProjectionConflictDiagnostics },
    { name := "(command state) Wiz reports import wrapper diagnostics", run := fun _ => checkWizImportWrapperDiagnostics },
    { name := "(command state) Wiz reports coinductive generated name conflicts", run := fun _ => checkWizCoinductiveGeneratedNameConflicts },
    { name := "(command state) Wiz reports inductive generated name conflicts", run := fun _ => checkWizInductiveGeneratedNameConflicts },
    { name := "(command state) Wiz reports structure generated name conflicts", run := fun _ => checkWizStructureGeneratedNameConflicts },
    { name := "(command state) Wiz reports coinductive recursive domain diagnostics", run := fun _ => checkWizCoinductiveRecursiveDomainDiagnostics },
    { name := "(command state) Wiz reports inductive signature elaboration diagnostics", run := fun _ => checkWizInductiveSignatureElaborationDiagnostics },
    { name := "(command state) Wiz reports partial no-witness diagnostics", run := fun _ => checkWizPartialNoWitnessDiagnostics },
    { name := "(command state) Wiz reports single recursive call shape diagnostics", run := fun _ => checkWizSingleRecursiveCallShapeDiagnostics },
    { name := "(command state) Wiz reports @-call shape diagnostics in single recursive definitions", run := fun _ => checkWizSingleRecursiveAtCallShapeDiagnostics },
    { name := "(command state) Wiz normalizes old-form single recursive calls", run := fun _ => checkWizSingleRecursiveOldFormNormalization },
    { name := "(command state) Wiz reports inductive field-order diagnostics", run := fun _ => checkWizInductiveFieldOrderDiagnostics },
    { name := "(command state) Wiz handles later structural columns in single recursive definitions", run := fun _ => checkWizSingleRecursiveLaterStructuralColumn },
    { name := "(command state) Wiz reports single recursive all-variable clause diagnostics", run := fun _ => checkWizSingleRecursiveAllVariableClauses },
    { name := "(command state) Wiz handles n + k patterns in single recursive definitions", run := fun _ => checkWizSingleRecursivePlusKPatterns },
    { name := "(command state) Wiz handles recursive match definitions without fallback", run := fun _ => checkWizRecursiveMatchDefinitionsNoFallback },
    { name := "(command state) Wiz stops inductive generated commands after errors", run := fun _ => checkWizInductiveGeneratedCommandErrors },
    { name := "(command state) Wiz reports inductive generated recursor conflicts", run := fun _ => checkWizInductiveRecursorConflicts },
    { name := "(command state) Wiz reports inductive recursive target diagnostics", run := fun _ => checkWizInductiveRecursiveTargetDiagnostics },
    { name := "(command state) Wiz reports mutual inductive result mismatch diagnostics", run := fun _ => checkWizMutualInductiveResultMismatch },
    { name := "(command state) Wiz reports mutual missing-type diagnostics", run := fun _ => checkWizMutualMissingTypeDiagnostics },
    { name := "(command state) Wiz reports #plot non-string diagnostics", run := fun _ => checkWizPlotNonStringDiagnostic },
    { name := "(command state) Wiz reports single recursive literal pattern diagnostics", run := fun _ => checkWizSingleRecursiveLiteralPatternDiagnostics },
    { name := "(command state) Wiz reports single recursive plus-k non-Nat diagnostics", run := fun _ => checkWizSingleRecursivePlusKNonNatDiagnostic },
    { name := "(command state) Wiz reports structure field order and type diagnostics", run := fun _ => checkWizStructureFieldOrderAndTypeDiagnostics },
    { name := "(command state) Wiz reports inferred recursive definition diagnostics", run := fun _ => checkWizInferredRecursiveDefDiagnostics },
    { name := "(command state) Wiz matches mutual inductive generated-command cascades", run := fun _ => checkWizMutualGeneratedCommandCascades },
    { name := "(command state) Wiz matches mixed mutual failure rollback state", run := fun _ => checkWizMutualMixedFailureState },
    { name := "(command state) Wiz reports partial definition diagnostic precedence", run := fun _ => checkWizPartialDefDiagnosticPrecedence },
    { name := "(command state) Wiz reports equation definition duplicate precedence", run := fun _ => checkWizDefEqnsDuplicatePrecedence },
    { name := "(command state) Wiz reports type declaration duplicate precedence", run := fun _ => checkWizTypeCommandDuplicatePrecedence },
    { name := "(command state) Wiz reports partial native_refl and witness errors", run := fun _ => checkWizPartialNativeAndWitnessErrors },
    { name := "(command state) Wiz reports mutual partial native_refl and witness errors", run := fun _ => checkWizMutualPartialWitnessAndNativeErrors },
    { name := "(command state) Wiz reports partial equation native_refl errors", run := fun _ => checkWizPartialEquationsNativeRefl },
    { name := "(command state) Wiz suppresses failed auto C struct diagnostics", run := fun _ => checkWizImportCDuplicateStructSuppressed },
    { name := "(command state) Wiz skips c_struct registration after command errors", run := fun _ => checkWizCStructErrorSkipsRegistration },
    { name := "(command state) Wiz #check preserves unresolved metavariables", run := fun _ => checkWizCheckMetavariables },
    { name := "(command state) Wiz rejects misplaced __root__ declaration names", run := fun _ => checkWizRootDeclNameDiagnostics },
    { name := "(command state) Wiz reports equation by-type diagnostics itself", run := fun _ => checkWizDefEqnsByTypeDiagnostics },
    { name := "(command state) Wiz reports unknown attribute diagnostics itself", run := fun _ => checkWizUnknownAttributeDiagnostic },
    { name := "(command state) Wiz reports explicit recursive definition diagnostics", run := fun _ => checkWizExplicitRecursiveDefDiagnostics },
    { name := "(command state) Wiz reports mutual partial missing-witness diagnostics", run := fun _ => checkWizMutualPartialNoWitness },
    { name := "(command state) Wiz reports non-definition mutual member diagnostics", run := fun _ => checkWizMutualNonDefinitionMembers },
    { name := "(command state) Wiz reports simple def kernel rejections as diagnostics", run := fun _ => checkWizSimpleDefKernelRejection },
    { name := "(command state) Wiz distinguishes namespaced recursive definition diagnostics", run := fun _ => checkWizNamespacedRecursiveDefDiagnostics },
    { name := "(command state) Wiz matches mutual inductive root-name cascades", run := fun _ => checkWizMutualInductiveRootNameCascade },
    { name := "(command state) Wiz matches mutual inductive duplicate-name cascades", run := fun _ => checkWizMutualInductiveDuplicateNameCascade },
    { name := "(command state) Wiz matches mutual inductive duplicate-parameter cascades", run := fun _ => checkWizMutualInductiveDuplicateParamCascade },
    { name := "(command state) Wiz reports unknown-identifier did-you-mean hints", run := fun _ => checkWizUnknownIdentifierHints },
    { name := "(command state) Wiz matches mutual inductive invalid result-type diagnostics", run := fun _ => checkWizMutualInvalidResultTypes },
    { name := "(command state) Wiz keeps recursive diagnostics over did-you-mean siblings", run := fun _ => checkWizRecursiveDefWithDidYouMeanSibling },
    { name := "(command state) Wiz reports mutual inductive universe mismatches", run := fun _ => checkWizMutualUniverseMismatch },
    { name := "(command state) Wiz adds the partial forward-reference note", run := fun _ => checkWizPartialForwardReferenceNote },
    { name := "(command state) Wiz strips hints from partial body forward-reference errors", run := fun _ => checkWizPartialBodyHintInteraction },
    { name := "(command state) Wiz strips hints from c_struct field errors", run := fun _ => checkWizCStructFieldHintStrip },
    { name := "(command state) Wiz orders mutual partial diagnostics per member", run := fun _ => checkWizMutualPartialDiagnosticOrder },
    { name := "(command state) Wiz reports mutual axiom staging errors", run := fun _ => checkWizMutualAxiomStageDiagnostics },
    { name := "(command state) Wiz reports equation definitions with too few arguments", run := fun _ => checkWizDefEqnsArgumentCountDiagnostics }
  ]

builtin_initialize registerGroup tacticGroup

end Tests.Elab
