import Wiz.HostMFfi

/-!
# The Lean host's implementation of `lib/Elab.wiz`

`lib/Elab.wiz` declares the request chain `Elab.HostM` and the data an upper layer
(formatter, command loop) needs. `Wiz/HostMFfi.lean` owns the *values*: the checked
encoders for `Elab.PD`/`Elab.Format`/`Elab.Stx` and the validators that make a malformed
runtime value a named error at the boundary. This module owns the *interpreter*:
`runHostM` answers `formats` and `source` and names every other request as unanswered,
and checks each request's tag **and field count** before applying a continuation.

Tags (`lib/Elab.wiz`, declaration order):

    Elab.HostM: 0 pure | 1 formats | 2 source | 3 spans | 4 lookup | 5 declare
                6 freshMeta | 7 unify | 8 option | 9 report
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
  | t => s!"request {t}"

/-- Interpret a `HostM` value: `formats` and `source` from the driver, `pure` returns;
any other request says so by name (it has no consumer yet). Every request is checked
against `requestArity` before its continuation is applied. -/
partial def runHostM (code : Code) (formats source : RVal) (v : RVal) : Except String RVal :=
  match v with
  | .obj t fs =>
    let arity := requestArity t
    if arity == 0 then .error s!"Elab.HostM: unknown request tag {t}"
    else if fs.size != arity then
      .error s!"Elab.HostM.{requestName t}: {fs.size} fields, expected {arity}"
    else match t with
      | 0 => .ok fs[0]!
      | 1 => runHostM code formats source (apply code fs[0]! formats)
      | 2 => runHostM code formats source (apply code fs[0]! source)
      | 3 => .error "Elab.HostM.spans: the host has no consumer for this request yet"
      | 4 => .error "Elab.HostM.lookup: the host has no consumer for this request yet"
      | 5 => .error "Elab.HostM.declare: the host has no consumer for this request yet"
      | 6 => .error "Elab.HostM.freshMeta: the host has no consumer for this request yet"
      | 7 => .error "Elab.HostM.unify: the host has no consumer for this request yet"
      | 8 => .error "Elab.HostM.option: the host has no consumer for this request yet"
      | 9 => .error "Elab.HostM.report: the host has no consumer for this request yet"
      | 10 => .error "Elab.HostM.elabTm: the typed witness is not wired to the kernel yet"
      | 11 => .error "Elab.HostM.evalTm: the typed witness is not wired to the kernel yet"
      | 12 => .error "Elab.HostM.checkTm: the typed witness is not wired to the kernel yet"
      | _ => .error s!"Elab.HostM: unknown request tag {t}"
  | .stuck m => .error s!"Elab.HostM: {m}"
  | _ => .error "Elab.HostM: malformed request chain (not a constructor value)"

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
