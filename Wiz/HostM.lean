import Wiz.HostMFfi
import Wiz.Elab.Command
import Wiz.Rig.Instances

/-!
# The Lean host's implementation of `lib/Elab.wiz`

`lib/Elab.wiz` declares the request chain `Elab.HostM` and the data an upper layer
(formatter, command loop) needs. `Wiz/HostMFfi.lean` owns the *values*: the checked
encoders/decoders for `Elab.PD`/`Elab.Format`/`Elab.Stx`/`Elab.Ty` and the validators
that make a malformed runtime value a named error at the boundary. This module owns the
*interpreter*: `runHostM` answers `formats` and `source` (the formatter's requests);
`runHostMIn` also answers the typed witness (`elabTm`/`evalTm`) from a `CommandState`,
and names every other request as unanswered. Each request's tag **and field count** is
checked before its continuation is applied.

Tags (`lib/Elab.wiz`, declaration order):

    Elab.HostM:    0 pure | 1 formats | 2 source | 3 spans | 4 lookup | 5 declare
                   6 freshMeta | 7 unify | 8 option | 9 report | 10 elabTm | 11 evalTm
                   12 checkTm | 13 call
    Elab.HostMRes: the same tags, with the result as the small `Elab.Res` index
    Elab.Ty:       0 nat | 1 bool | 2 string | 3 unit | 4 pi | 5 host

The `call`/trampoline: `HostM`'s `call` carries a `HostMRes` callee (the small-index
chain) and a continuation back into `HostM`; the host's `runGo` keeps a frame stack and a
chain mode (0 `HostM`, 1 `HostMRes`), pushes the caller's continuation on a `call`, runs
the callee chain through the same handlers, and pops/applies on `pure`. The two inductives
share the tag/field table; the codes are erased at the FFI.

The typed witness is the first kernel-wiring slice: `elabTm` elaborates a term `Stx` at a
base code (nat/bool/string), checks the inferred type's head against the code, and returns
the term reflected as the Wiz `Expr` (`reflect`, the tactic boundary's encoding); `evalTm`
reifies it, checks the type index, whnf-normalises it and reflects the normal form. The
host keeps the handle array (`reflect`'s opaque terms) across the run, so the `Tm`/`Val`
values it hands back are valid within the same `runHostMIn`; a `Tm` does not carry the
handles, so carrying it to another host run is not wired (a named error, not a wrong
term). `checkTm` (inference) and the command-level requests stay unanswered until their
consumer exists.
-/

namespace Wiz.HostM

/-- The number of fields each `HostM` request constructor carries. -/
def requestArity : Nat → Nat
  | 0 => 1 -- pure a
  | 1 => 1 -- formats k
  | 2 => 1 -- source k
  | 3 => 2 -- spans stx k
  | 4 => 2 -- lookup n k
  | 5 => 2 -- declare d k
  | 6 => 2 -- freshMeta hint k
  | 7 => 3 -- unify a b k
  | 8 => 2 -- option key k
  | 9 => 3 -- report sev msg k
  | 10 => 3 -- elabTm stx ty k
  | 11 => 3 -- evalTm ty t k
  | 12 => 2 -- checkTm stx k
  | 13 => 5 -- call: r1 r2 f a k (the HostMRes form adds the result index: 6)
  | _ => 0

def requestName : Nat → String
  | 0 => "pure"
  | 1 => "formats"
  | 2 => "source"
  | 3 => "spans"
  | 4 => "lookup"
  | 5 => "declare"
  | 6 => "freshMeta"
  | 7 => "unify"
  | 8 => "option"
  | 9 => "report"
  | 10 => "elabTm"
  | 11 => "evalTm"
  | 12 => "checkTm"
  | 13 => "call"
  | t => s!"request {t}"

/-- The host's state across one `runHostMIn`: the elaborator state the typed witness
answers from, and the opaque-term handles `reflect`/`reify` share (so a `Tm`/`Val` the
host built can be read back by the same run). -/
structure HostCtx where
  st : CommandState ZeroOneMany := {}
  handles : Array (Term ZeroOneMany × Nat) := #[]
  /-- the `freshMeta` counter -/
  next : Nat := 0
  /-- the messages `report` produced, in order (`severity`, text) -/
  messages : List (String × String) := []
  /-- the declarations `declare` staged (`name`, `kind`, `type`), newest first; a
  `lookup` sees these before the kernel's -/
  declared : List (String × String × Option String) := []

/-- The head name of a type, when it has one (`Nat`, `Bool`, `String`, …): the same
inspection `#eval` uses for `Bool`'s constructor readback. -/
def hintOf (ty : VTy ZeroOneMany) : Option Name :=
  match whnf ty with
  | .mu _ _ _ _ _ (some (T, _, _)) _ => some T
  | .nu _ _ _ _ _ (some (T, _, _)) => some T
  | _ => none

/-- The three base codes the first typed-witness slice wires, and the kernel type name
`Elab.El` denotes for each. -/
def baseHint (tag : Nat) : Except String Name :=
  match tag with
  | 0 => .ok "Nat"
  | 1 => .ok "Bool"
  | 2 => .ok "String"
  | _ => .error "the typed witness wires nat, bool and string (the decoder refused this code)"

/-- Run an `ElabM` action with the state's registrations, as the `#eval` command does. -/
def runSt (st : CommandState ZeroOneMany) (x : ElabM ZeroOneMany α) :
    Except (ElabError ZeroOneMany) α :=
  (runElabH (macros := st.macros) (builtins := st.builtins) (procMacros := st.procMacros)
    (tactics := st.tactics) (termElabs := st.termElabs) (simpLemmas := st.simpLemmas)
    (matchPats := st.matchPats) (metaCode := st.metaCode) (classes := st.classes)
    (instances := st.instances) (termInfo := st.termInfo) st.globals x).1

/-- The code of a base type name, the inverse of `baseHint`. -/
def baseCode (h : Name) : Except String Nat :=
  if h == "Nat" then .ok 0 else if h == "Bool" then .ok 1 else if h == "String" then .ok 2
  else .error s!"the typed witness wires nat, bool and string, not {h}"

/-- Infer `stx`, take the inferred type's head as the base code, and reflect the term.
This is the shared core of `elabTm` (check the code) and `checkTm` (return the code). -/
def inferBase (st : CommandState ZeroOneMany) (stx : Syntax) :
    Except String (Nat × RVal × Array (Term ZeroOneMany × Nat)) := do
  let (h, t) ← match runSt st do
    let (t, vty) ← Elab.infer {} stx
    solveSortConstraints
    let t ← zonk 0 t
    ensureNoMVars t stx.info
    match hintOf vty with
    | some h => pure (h, t)
    | none => throwAt stx.info "the term's type has no head name"
  with
  | .error e => throw s!"inferTm: {e.msg}"
  | .ok p => pure p
  let tag ← baseCode h
  let (expr, hs) := (Elab.reflect t 0).run #[]
  pure (tag, expr, hs)

/-- Elaborate `stx` at a base code: infer, check the inferred type's head against the
code, and reflect the term as the Wiz `Expr` (returning the updated handles). -/
def elaborateBase (st : CommandState ZeroOneMany) (tag : Nat) (stx : Syntax) :
    Except String (RVal × Array (Term ZeroOneMany × Nat)) := do
  let want ← baseHint tag
  let (got, expr, hs) ← inferBase st stx
  if got == tag then pure (expr, hs)
  else do
    let gotName ← baseHint got
    throw s!"elabTm: expected {want}, the term has type head {gotName}"

/-- Evaluate a `Tm` reflected at a base code: reify it, check the type index, whnf it
and reflect the normal form. The handles are the run's (the `Tm` was built by it). -/
def evalBase (ctx : HostCtx) (tag : Nat) (exprR : RVal) :
    Except String (RVal × Array (Term ZeroOneMany × Nat)) := do
  let want ← baseHint tag
  let (expr, hs) ← match runSt ctx.st do
    let t ← Elab.reify ctx.handles exprR 0
    match Wiz.infer { globals := ctx.st.globals, proof := true } t with
    | .error e => throwAt {} s!"evalTm: the kernel type check failed: {e}"
    | .ok (vty, _) =>
      match hintOf vty with
      | some h => if h == want then pure () else throwAt {} s!"evalTm: the term has type head {h}, not {want} (code {tag})"
      | none => throwAt {} s!"evalTm: the term's type has no head name, not {want}"
      -- the type-directed reflect: constructor values are encoded by name (the plain
      -- `reflect` marks data opaque), so a Bool reads back as `Expr.const "Bool.true"`
      let t ← Elab.whnfTerm {} t
      let (r, hs) ← (Elab.reflectT (Elab.RCtx.ofLocal {}) t (some vty)).run ctx.handles
      pure (r, hs)
  with
  | .error e => throw s!"evalTm: {e.msg}"
  | .ok p => pure p
  pure (expr, hs)

/-- One continuation frame: the caller's continuation and the chain kind it returns to
(0 = `HostM`, 1 = `HostMRes`). The `call` request pushes a frame and switches to the
callee's `HostMRes` chain; `pure` pops a frame and applies the continuation. -/
structure Frame where
  k : RVal
  mode : Nat

/-- A kernel declaration's kind, as the upper layer sees it: a value is a `def` (or a
`partial def`, which has a witness instead), and a constant with neither is an axiom at
the kernel level (the inductive types' constants are among these). -/
def declKind (d : Decl ZeroOneMany) : String :=
  if d.value.isSome then "def" else if d.witness.isSome then "partial" else "axiom"

/-- One `Elab.Decl` (a structure: `mkStruct`) as the `lookup` answer's payload. -/
def encodeDecl (name kind : String) (ty : Option String) : RVal :=
  let tyR := match ty with
    | some s => .obj 1 #[Wiz.Elab.encodeString s]
    | none => .obj 0 #[]
  Wiz.Elab.mkCon 1
    [HostMFfi.mkStruct [Wiz.Elab.encodeString name, Wiz.Elab.encodeString kind, tyR]]

/-- The `spans` answer: every leaf and node range of the syntax tree, pre-order. -/
partial def spansOf : Syntax → List SourceInfo
  | .missing => []
  | .atom i _ => [i]
  | .ident i _ => [i]
  | .node i _ args =>
    i :: args.toList.foldr (fun c acc => List.append (spansOf c) acc) []

/-- A `Elab.Severity`'s name, as the `report` message's severity. -/
def severityName : RVal → Except String String
  | .obj 0 fs => if fs.isEmpty then .ok "info" else .error "Elab.Severity.info: malformed"
  | .obj 1 fs => if fs.isEmpty then .ok "warning" else .error "Elab.Severity.warning: malformed"
  | .obj 2 fs => if fs.isEmpty then .ok "error" else .error "Elab.Severity.error: malformed"
  | _ => .error "Elab.Severity: malformed"

/-- The work loop. `mode` is the current chain's kind (0 = `HostM`, 1 = `HostMRes`); the
requests are the same tags in both, and a `call` always switches to the callee's
`HostMRes` (mode 1). `formats`/`source`, the typed witness and the command-level state
requests are shared. -/
partial def runGo (ctx : HostCtx) (code : Code) (formats source : RVal) (mode : Nat)
    (frames : List Frame) (v : RVal) : Except String (RVal × HostCtx) :=
  match v with
  | .obj t fs =>
    let base := requestArity t
    -- a `HostMRes` constructor carries the result index as field 0 (the `HostM`
    -- parameter is erased); its `call` carries `r1 r2 r` before `f a k`.
    let modeOff := if mode == 1 then 1 else 0
    let callOff := if mode == 1 then 3 else 2
    let arity := base + modeOff
    if base == 0 then .error s!"Elab.HostM: unknown request tag {t}"
    else if fs.size != arity then
      .error s!"Elab.HostM.{requestName t}: {fs.size} fields, expected {arity}"
    else match t with
      | 0 =>
        -- the chain returned: pop the caller's continuation (or finish)
        match frames with
        | [] => .ok (fs[modeOff]!, ctx)
        | fr :: rest => runGo ctx code formats source fr.mode rest (apply code fr.k fs[modeOff]!)
      | 1 => runGo ctx code formats source mode frames (apply code fs[modeOff]! formats)
      | 2 => runGo ctx code formats source mode frames (apply code fs[modeOff]! source)
      | 4 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let found := match ctx.declared.find? (fun (m, _, _) => m == n) with
          | some (m, k, ty) => some (m, k, ty)
          | none => match ctx.st.globals.find? n with
            | some d => some (d.name, declKind d, none)
            | none => none
        let answer := match found with
          | some (m, k, ty) => encodeDecl m k ty
          | none => .obj 0 #[]
        runGo ctx code formats source mode frames (apply code fs[modeOff + 1]! answer)
      | 5 => do
        let d ← HostMFfi.decodeDecl fs[modeOff]!
        runGo { ctx with declared := .cons d ctx.declared } code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 7 => do
        let a ← HostMFfi.checkNat fs[modeOff]!
        let b ← HostMFfi.checkNat fs[modeOff + 1]!
        let eq ← match runSt ctx.st do
          let ta ← Elab.reify ctx.handles (.obj 7 #[.nat a]) 0
          let tb ← Elab.reify ctx.handles (.obj 7 #[.nat b]) 0
          Wiz.unify 0 (← Wiz.evalIn {} ta) (← Wiz.evalIn {} tb)
          pure true
        with
        | .error _ => pure false
        | .ok r => pure r
        runGo ctx code formats source mode frames (apply code fs[modeOff + 2]! (HostMFfi.encBool eq))
      | 3 => do
        let stx ← HostMFfi.decodeStx fs[modeOff]!
        let sps := HostMFfi.encodeSpans (spansOf stx)
        runGo ctx code formats source mode frames (apply code fs[modeOff + 1]! sps)
      | 6 => do
        let n := ctx.next
        runGo { ctx with next := Nat.succ n } code formats source mode frames
          (apply code fs[modeOff + 1]! (.nat n))
      | 8 => do
        let key ← HostMFfi.decodeString fs[modeOff]!
        let val := match key with
          | "pp.notation" =>
            if ctx.st.globals.pp.useNotation then .obj 1 #[Wiz.Elab.encodeString "true"]
            else .obj 1 #[Wiz.Elab.encodeString "false"]
          | "pp.all" =>
            if ctx.st.globals.pp.useNotation then .obj 1 #[Wiz.Elab.encodeString "false"]
            else .obj 1 #[Wiz.Elab.encodeString "true"]
          | _ => .obj 0 #[]
        runGo ctx code formats source mode frames (apply code fs[modeOff + 1]! val)
      | 9 => do
        let sev ← severityName fs[modeOff]!
        let msg ← HostMFfi.decodeString fs[modeOff + 1]!
        runGo { ctx with messages := List.append ctx.messages (.cons (sev, msg) .nil) }
          code formats source mode frames (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
      | 10 => do
        let stx ← HostMFfi.decodeStx fs[modeOff]!
        let tag ← HostMFfi.decodeTy fs[modeOff + 1]!
        let (expr, hs) ← elaborateBase ctx.st tag stx
        let tm := Wiz.Elab.mkCon 0 [expr]
        runGo { ctx with handles := hs } code formats source mode frames
          (apply code fs[modeOff + 2]! tm)
      | 11 => do
        let tag ← HostMFfi.decodeTy fs[modeOff]!
        let exprR ← HostMFfi.decodeTmExpr fs[modeOff + 1]!
        let (expr, hs) ← evalBase ctx tag exprR
        let val := Wiz.Elab.mkCon 0 [expr]
        runGo { ctx with handles := hs } code formats source mode frames
          (apply code fs[modeOff + 2]! val)
      | 12 => do
        let stx ← HostMFfi.decodeStx fs[modeOff]!
        let (tag, expr, hs) ← inferBase ctx.st stx
        -- the dependent pair `(ty : Ty) × Tm ty`: the `Ty` code, then the `Tm`
        let pair := Wiz.Elab.mkCon 0
          [HostMFfi.encodeBaseTy tag, Wiz.Elab.mkCon 0 [expr]]
        runGo { ctx with handles := hs } code formats source mode frames
          (apply code fs[modeOff + 1]! pair)
      | 13 =>
        -- the trampoline: run the callee `HostMRes` chain, then the caller's continuation
        let callee := apply code fs[callOff]! fs[callOff + 1]!
        runGo ctx code formats source 1 (Frame.mk fs[callOff + 2]! mode :: frames) callee
      | _ => .error s!"Elab.HostM: unknown request tag {t}"
  | .stuck m => .error s!"Elab.HostM: {m}"
  | _ => .error "Elab.HostM: malformed request chain (not a constructor value)"

/-- Interpret a `HostM` value from `ctx` on the work loop (mode 0). -/
def runHostMIn (ctx : HostCtx) (code : Code) (formats source : RVal) (v : RVal) :
    Except String (RVal × HostCtx) :=
  runGo ctx code formats source 0 [] v

/-- Interpret a `HostMRes` value on the work loop (mode 1); the callee entry. -/
def runHostMRes (ctx : HostCtx) (code : Code) (formats source : RVal) (v : RVal) :
    Except String (RVal × HostCtx) :=
  runGo ctx code formats source 1 [] v

/-- Interpret a `HostM` value with no elaborator state: the formatter's requests
(`formats`/`source`) and `pure`. A typed request in this mode says it needs the host
state rather than inventing one. -/
def runHostM (code : Code) (formats source : RVal) (v : RVal) : Except String RVal :=
  match runHostMIn {} code formats source v with
  | .error e => .error e
  | .ok (r, _) => .ok r

/-- The checked `Option String` a formatter returns. -/
def decodeOptionString (v : RVal) : Except String (Option String) :=
  match v with
  | .obj 0 fs =>
    if fs.isEmpty then .ok none
    else .error s!"Elab.HostM result: Option.none has {fs.size} fields"
  | .obj 1 fs =>
    if fs.size != 1 then .error s!"Elab.HostM result: Option.some has {fs.size} fields"
    else do
      Wiz.HostMFfi.checkString fs[0]!
      match fs[0]!.toString? with
      | some s => .ok (some s)
      | none => .error "Elab.HostM result: Option.some does not hold a String"
  | _ => .error "Elab.HostM result: not an Option"

end Wiz.HostM
