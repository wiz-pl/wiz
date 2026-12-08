import Wiz.Elab.ProcMacro
import Wiz.Syntax.PPTable

/-!
# The Lean host's implementation of `lib/Elab.wiz`

`lib/Elab.wiz` declares the request type `Elab.HostM` and the data an upper layer
(formatter, command loop) needs: `Elab.Format` (a printing rule), `Elab.Stx` (syntax
with source ranges), spans, declarations, options and messages. This module is the
Lean host's side:

* the **encoders** turn the host's `PPFormat`/`Syntax` into the Wiz values the layer
  reads (constructor tags below are the declaration order in `lib/Elab.wiz` — keep the
  two in step, a mismatch is a decode failure, not a silent wrong answer);
* **`runHostM`** interprets a `HostM` request chain: `formats` and `source` are answered
  from the values the driver passed; the command-level requests (`spans`, `lookup`,
  `declare`, `freshMeta`, `unify`, `option`, `report`) name themselves as unanswered
  until their consumer lands. A formatter never asks them.

The tags (both sides must agree):

    Elab.PD:      0 atom | 1 nonReserved | 2 ident | 3 num | 4 str | 5 cat
                  6 seq | 7 many | 8 many1 | 9 optional | 10 sepBy | 11 sepBy1
                  12 orelse | 13 node | 14 withPosition | 15 withoutPosition
                  16 colGt | 17 colGe | 18 noWs | 19 checkPrec | 20 empty
    Elab.Format:  0 kind | 1 cat | 2 leading | 3 prec | 4 lhsPrec | 5 descr | 6 raw
    Elab.Stx:     0 missing | 1 atom | 2 ident | 3 node   (0..3: start, stop, …)
    Elab.StxList: 0 nil | 1 cons
    Elab.HostM:   0 pure | 1 formats | 2 source | 3 spans | 4 lookup | 5 declare
                  6 freshMeta | 7 unify | 8 option | 9 report
-/

namespace Wiz.HostM

private def encBool (b : Bool) : RVal := Elab.mkCon (if b then 1 else 0) []

private def encList (xs : List RVal) : RVal := xs.foldr (fun x t => Elab.mkCon 1 [x, t]) (Elab.mkCon 0 [])

/-- The `Elab.PD` encoding (tag 20, `empty`, is the host's `seq #[]`). -/
partial def encodePD : ParserDescr → RVal
  | .atom t => Elab.mkCon 0 [Elab.encodeString t]
  | .nonReserved t => Elab.mkCon 1 [Elab.encodeString t]
  | .ident => Elab.mkCon 2 []
  | .num => Elab.mkCon 3 []
  | .str => Elab.mkCon 4 []
  | .cat n p => Elab.mkCon 5 [Elab.encodeString n, .nat p]
  | .seq ps =>
    match ps.toList with
    | [] => Elab.mkCon 20 []
    | [p] => encodePD p
    | p :: rest => Elab.mkCon 6 [encodePD p, encodePD (.seq rest.toArray)]
  | .many p => Elab.mkCon 7 [encodePD p]
  | .many1 p => Elab.mkCon 8 [encodePD p]
  | .optional p => Elab.mkCon 9 [encodePD p]
  | .sepBy p s tr => Elab.mkCon 10 [encodePD p, Elab.encodeString s, encBool tr]
  | .sepBy1 p s tr => Elab.mkCon 11 [encodePD p, Elab.encodeString s, encBool tr]
  | .orelse p q => Elab.mkCon 12 [encodePD p, encodePD q]
  | .node k p => Elab.mkCon 13 [Elab.encodeString k, encodePD p]
  | .withPosition p => Elab.mkCon 14 [encodePD p]
  | .withoutPosition p => Elab.mkCon 15 [encodePD p]
  | .colGt => Elab.mkCon 16 []
  | .colGe => Elab.mkCon 17 []
  | .noWs => Elab.mkCon 18 []
  | .checkPrec p => Elab.mkCon 19 [.nat p]

/-- One printing rule as `Elab.Format`. -/
def encodeFormat (kind : Name) (f : PPFormat) : RVal :=
  Elab.mkCon 0
    [ Elab.encodeString kind
    , Elab.encodeString f.cat
    , encBool f.leading
    , .nat f.prec
    , .nat f.lhsPrec
    , encodePD f.p
    , encList (f.raw.toList.map Elab.encodeString) ]

/-- The printing rules in effect, as the `formats` answer. -/
def encodeFormats (m : Std.HashMap Name PPFormat) : RVal :=
  encList (m.toList.map fun (k, f) => encodeFormat k f)

-- Syntax with its source ranges, as `Elab.Stx`. `num`/`str` are leaves: the formatter
-- reads their text from the node's own range, as the Lean `leafSpans` does.
mutual
partial def encodeStx : Syntax → RVal
  | .missing => Elab.mkCon 0 []
  | .atom i v => Elab.mkCon 1 [.nat i.start, .nat i.stop, Elab.encodeString v]
  | .ident i n => Elab.mkCon 2 [.nat i.start, .nat i.stop, Elab.encodeString n]
  | .node i k as => Elab.mkCon 3 [.nat i.start, .nat i.stop, Elab.encodeString k, encStxList as.toList]

/-- The children of a node as `Elab.StxList`. -/
partial def encStxList : List Syntax → RVal
  | [] => Elab.mkCon 0 []
  | a :: as => Elab.mkCon 1 [encodeStx a, encStxList as]
end

/-- The `source` answer: the text as a Wiz `String`. -/
def encodeSource (s : String) : RVal := Elab.encodeString s

/-- Interpret a `HostM` value: `formats` and `source` from the driver, `pure` returns;
any other request says so by name (it has no consumer yet). -/
partial def runHostM (code : Code) (formats source : RVal) (v : RVal) : Except String RVal :=
  match v.tag? with
  | some 0 => .ok (v.conField 0)
  | some 1 => runHostM code formats source (apply code (v.conField 0) formats)
  | some 2 => runHostM code formats source (apply code (v.conField 0) source)
  | some 3 => .error "Elab.HostM.spans: the host has no consumer for this request yet"
  | some 4 => .error "Elab.HostM.lookup: the host has no consumer for this request yet"
  | some 5 => .error "Elab.HostM.declare: the host has no consumer for this request yet"
  | some 6 => .error "Elab.HostM.freshMeta: the host has no consumer for this request yet"
  | some 7 => .error "Elab.HostM.unify: the host has no consumer for this request yet"
  | some 8 => .error "Elab.HostM.option: the host has no consumer for this request yet"
  | some 9 => .error "Elab.HostM.report: the host has no consumer for this request yet"
  | some t => .error s!"Elab.HostM: unknown request {t}"
  | none => match v with
    | .stuck m => .error s!"Elab.HostM: {m}"
    | _ => .error "Elab.HostM: malformed request chain"

/-- The `Option String` a formatter returns: `none` (refused) or `some text`. -/
def decodeOptionString (v : RVal) : Option (Option String) :=
  match v.tag? with
  | some 0 => some none
  | some 1 => (v.conField 0).toString?.map some
  | _ => none

end Wiz.HostM
