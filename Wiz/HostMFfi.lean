import Wiz.Elab.ProcMacro
import Wiz.Syntax.PPTable

/-!
# The Lean side of the Wiz FFI: checked encoders

`lib/Elab.wiz` reads values the Lean host builds: `Elab.PD`, `Elab.Format`, `Elab.Stx`
and `Elab.StxList`. The runtime representation is a constructor value `⟨tag f₁ … fₙ⟩`
(`RVal.obj`), and the Wiz interpreter pattern-matches on the tag and the field count.
A hand-written encoder is an unchecked ABI: one wrong tag, field order or list spine and
the Wiz side matches a constructor that is not there — which is an `unreachable`, not a
useful error.

So the FFI lives here, and every encoder is paired with a **validator** that walks the
value as the Wiz type is declared. `check*` is called on the encoded value before it
crosses the boundary (`Wiz/FmtWiz*` / `Wiz/Format.lean`), and `Wiz/HostM.lean` checks the
request arity too. The tags are the declaration order in `lib/Elab.wiz`; both files say
so, and a drift is a named failure at the boundary.

**Inductives are flat** constructor values (`⟨tag f₁ … fₙ⟩`, `mkCon`), but a Wiz
**`structure` is a Σ type** (`Wiz/Elab/Inductive.lean`, `elabStructure`): a chain of
pairs ending in the erased phantom/marker tail, `⟨f₀, ⟨f₁, … ⟨fₙ₋₁, ⟨◾, ◾⟩⟩…⟩⟩`. A
flat object for a structure reads field 0 right and every later field shifted, so
`mkStruct`/`structFields` own the structure shape (`Elab.Format`; `Elab.Decl`/`Elab.Span`
when their requests get a consumer).

    Elab.PD:      0 atom | 1 nonReserved | 2 ident | 3 num | 4 str | 5 cat
                  6 seq | 7 many | 8 many1 | 9 optional | 10 sepBy | 11 sepBy1
                  12 orelse | 13 node | 14 withPosition | 15 withoutPosition
                  16 colGt | 17 colGe | 18 noWs | 19 checkPrec | 20 empty
    Elab.Format:  structure: kind | cat | leading | prec | lhsPrec | descr | raw
    Elab.StxF:   0 missing | 1 atom | 2 ident | 3 node | 4 nil | 5 cons
      (`Stx := StxF true`, `StxList := StxF false`; one indexed family, flat tags)
    Elab.HostM:   0 pure | 1 formats | 2 source | 3 lookup | 4 declareCore
                  5 freshMeta | 6 unify | 7 option | 8 report
                  9 elabTm | 10 evalTm | 11 checkTm | 12 call
                  13 freshLevel | 14 sortAt | 15 tmType | 16 valExpr
                  17 elabCommandStx | 18 expandCommandStx
                  19 emptyCtx | 20 bindCtx | 21 defineCtx
                  22 weakenTy | 23 weakenTm | 24 weakenVal
                  25 nextCoreDecl | 26 checkType | 27 declareAxiom | 28 declareDef
                  29 tmExpr | 30 lookupInductive | 31 tyExpr | 32 lookupTypeSyntax
                  33 namedLevel | 34 lookupValueSyntax | 35 ctxBinders
                  36 lookupBuiltin | 37 setOption | 38 elabTmOpt | 39 tyLevel
                  40 checkTypeOpt | 41 checkTmOpt | 42 lookupMacroRules
                  43 unifyTy | 44 ctxLevels | 45 lookupHandlers
                  46 namespacePrefix | 47 resolveName | 48 namespaceEnter
                  49 namespaceExit | 50 openNamespace
                  51 lookupClasses | 52 lookupInstances | 53 tmWhnf
                  54 lookupSimpLemmas | 55 freshHole | 56 solveHole
                  57 instantiateHole | 58 prettyTy | 59 prettyTm | 60 tmNf
                  61 lookupAxioms | 62 registerAttribute | 63 registerOption
                  64 lookupDeclTerms | 65 registerBuiltin | 66 eraseDeclText
                  67 checkTypeResult | 68 elabTmResult | 69 checkTmResult
                  70 resolveNameResult | 71 lookupAttribute | 72 applyNoopAttribute
                  73 runTermText | 74 runTermString | 75 setOptionResult
                  76 runTermIrText | 77 declIrText | 78 linkCFile | 79 linkLibrary
                  80 checkHasType | 81 registerHandler
                  82 builtinKeysOf | 83 installInline | 84 hasSyntaxKind
                  85 lookupMatchPattern | 86 installMatchPattern
                  87 markDefaultInstance | 88 markBinop
                  89 isConstructor | 90 registerSimpLemma
                  91 ffiCallSig | 92 builtinKeys | 93 addBuiltinEntry
                  94 installUnexpanderRule | 95 installUnexpanderFn
                  96 sortLit | 97 declareAxiomResult | 98 installForeignType
                  99 typeEqShape
                  100 lintKeyValid | 101 installLintSetHeader | 102 installLintRule
                  103 lookupDeclTyAtLevels | 104 typeShape | 105 installImplementation
                  106 markPrivateDecls
                  107 tyPiView | 108 tyHead | 109 tyTypeArg | 110 lookupForeignType
                  111 installMacroRule
                  112 lookupSyntaxCat | 113 installSyntaxCat | 114 installSyntaxRule
                  115 syntaxProtected | 116 syntaxPrecedence | 117 installMacroRuleVars
                  118 installLocalSyntaxCat | 119 installLocalSyntaxRule
                  120 installLocalMacroRule | 121 installLocalMacroRuleVars
                  122 sealNames | 123 markPrivateOnly
                  124 tyWhnf | 125 ctorErasedShape | 126 privateOwner | 127 moduleName
                  128 installInstance | 129 recordLocalInstance | 130 declNames
                  131 addMatchPatCandidate | 132 freshScope
                  133 ffiCName | 134 ffiKindCType | 135 addCCode
                  136 ffiCheckGlue | 137 addCFunc
                  138 lookupCHeader | 139 parseCHeader | 140 addCFuncG
                  141 addCStructHeader
                  142 tySortLevel | 143 runMetaString | 144 runMetaStx
                  145 setNextScope | 146 parseCommandsText
                  147 declarePartialDef | 148 errorCount
    Elab.Qty:     0 zero | 1 one | 2 many | 3 var (ix : Nat)
    Elab.FreshLevel: structure: ctx (Elab.Ctx) | level (Elab.Level ctx)
    Host refs: opaque `RVal.host` values (no constructor/value tags): `Elab.Level`
               (scoped to its context), `Elab.Ctx`, `Elab.Ty`, `Elab.Tm`, `Elab.Val`,
               `Elab.CoreDecl`, `Elab.CoreDeclStream`
-/

namespace Wiz.HostMFfi

open Wiz.Elab (mkCon encodeString)

def tagOf (what : String) (v : RVal) : Except String (Nat × Array RVal) :=
  match v with
  | .obj t fs => .ok (t, fs)
  | .stuck m => .error s!"{what}: stuck value: {m}"
  | _ => .error s!"{what}: expected a constructor value"

def fieldsOf (what : String) (v : RVal) (n : Nat) : Except String (Array RVal) := do
  let (t, fs) ← tagOf what v
  if fs.size == n then pure fs
  else .error s!"{what}: constructor {t} has {fs.size} fields, expected {n}"

/-- The fields of a Wiz `structure` value: a chain of pairs ending in the erased
phantom tail (`mkStruct`). The last field's pair's second component is the tail pair
`⟨◾, ◾⟩`, which no consumer reads; only its shape is checked. -/
def structFields (what : String) (v : RVal) (n : Nat) : Except String (Array RVal) := do
  let mut fs : Array RVal := #[]
  let mut cur := v
  for _ in List.range n do
    match cur with
    | .obj 0 f =>
      if f.size != 2 then .error s!"{what}: a structure pair has {f.size} fields, expected 2"
      else
        fs := fs.push f[0]!
        cur := f[1]!
    | _ => .error s!"{what}: expected a structure pair"
  match cur with
  | .obj 0 f =>
    if f.size == 2 then pure fs
    else .error s!"{what}: the structure tail has {f.size} fields, expected 2"
  | _ => .error s!"{what}: expected the structure tail"

def field (fs : Array RVal) (i : Nat) : RVal := fs[i]!

def checkNat (v : RVal) : Except String Nat :=
  match v with
  | .nat n => .ok n
  | _ => .error "expected a Nat"

def checkBool (v : RVal) : Except String Bool :=
  match v with
  | .obj 0 fs => if fs.isEmpty then .ok false else .error s!"Bool: false has {fs.size} fields"
  | .obj 1 fs => if fs.isEmpty then .ok true else .error s!"Bool: true has {fs.size} fields"
  | _ => .error "Bool: not a constructor"

partial def checkChars : RVal → Except String Unit
  | .obj 0 fs => if fs.isEmpty then .ok () else .error "String: malformed List.nil"
  | .obj 1 fs =>
    if fs.size != 2 then .error s!"String: List.cons has {fs.size} fields"
    else
      match fs[0]! with
      | .obj 0 cs =>
        if cs.size == 1 then
          match cs[0]! with
          | .nat _ => checkChars fs[1]!
          | _ => .error "String: a character is not Char.mk"
        else .error s!"String: Char.mk has {cs.size} fields"
      | _ => .error "String: a character is not Char.mk"
  | _ => .error "String: malformed character list"

def checkString (v : RVal) : Except String Unit := do
  let fs ← fieldsOf "String" v 1
  checkChars fs[0]!

partial def checkList (what : String) (elem : RVal → Except String Unit) : RVal → Except String Unit
  | .obj 0 fs => if fs.isEmpty then .ok () else .error s!"{what}: malformed List.nil"
  | .obj 1 fs =>
    if fs.size != 2 then .error s!"{what}: List.cons has {fs.size} fields"
    else do elem fs[0]!; checkList what elem fs[1]!
  | _ => .error s!"{what}: malformed list"

def checkOption (what : String) (elem : RVal → Except String Unit) : RVal → Except String Unit
  | .obj 0 fs => if fs.isEmpty then .ok () else .error s!"{what}: malformed Option.none"
  | .obj 1 fs =>
    if fs.size != 1 then .error s!"{what}: Option.some has {fs.size} fields"
    else elem fs[0]!
  | _ => .error s!"{what}: malformed option"

/-! ## Encoding (with validators) -/

def encBool (b : Bool) : RVal := mkCon (if b then 1 else 0) []

private def encList (xs : List RVal) : RVal := xs.foldr (fun x t => mkCon 1 [x, t]) (mkCon 0 [])

/-- The `Elab.PD` encoding. `seq #[]` is tag 20 (`empty`). -/
partial def encodePD : ParserDescr → RVal
  | .atom t => mkCon 0 [encodeString t]
  | .nonReserved t => mkCon 1 [encodeString t]
  | .ident => mkCon 2 []
  | .num => mkCon 3 []
  | .str => mkCon 4 []
  | .cat n p => mkCon 5 [encodeString n, .nat p]
  | .seq ps =>
    match ps.toList with
    | [] => mkCon 20 []
    | [p] => encodePD p
    | p :: rest => mkCon 6 [encodePD p, encodePD (.seq rest.toArray)]
  | .many p => mkCon 7 [encodePD p]
  | .many1 p => mkCon 8 [encodePD p]
  | .optional p => mkCon 9 [encodePD p]
  | .sepBy p s tr => mkCon 10 [encodePD p, encodeString s, encBool tr]
  | .sepBy1 p s tr => mkCon 11 [encodePD p, encodeString s, encBool tr]
  | .orelse p q => mkCon 12 [encodePD p, encodePD q]
  | .node k p => mkCon 13 [encodeString k, encodePD p]
  | .withPosition p => mkCon 14 [encodePD p]
  | .withoutPosition p => mkCon 15 [encodePD p]
  | .colGt => mkCon 16 []
  | .colGe => mkCon 17 []
  | .noWs => mkCon 18 []
  | .checkPrec p => mkCon 19 [.nat p]

/-- A Wiz `structure` is a Σ type (`Elab/Inductive.lean`, `elabStructure`): its value
is a chain of pairs ending in the (erased) phantom/marker tail, not a flat constructor.
`⟨f₀, ⟨f₁, … ⟨fₙ₋₁, ⟨◾, ◾⟩⟩…⟩⟩`; field `k` is `k` projections of `.2` then `.1`. -/
def mkStruct (fields : List RVal) : RVal :=
  fields.foldr (fun f rest => mkCon 0 [f, rest]) (mkCon 0 [.erased, .erased])

/-- One printing rule as `Elab.Format` (a structure, so a pair chain: `mkStruct`). -/
def encodeFormat (kind : Name) (f : PPFormat) : RVal :=
  mkStruct
    [ encodeString kind, encodeString f.cat, encBool f.leading, .nat f.prec
    , .nat f.lhsPrec, encodePD f.p, encList (f.raw.toList.map encodeString) ]

/-- The printing rules in effect, as the `formats` answer. -/
def encodeFormats (m : Std.HashMap Name PPFormat) : RVal :=
  encList (m.toList.map fun (k, f) => encodeFormat k f)

-- Syntax with its source ranges, as `Elab.Stx`.
mutual
partial def encodeStx : Syntax → RVal
  | .missing => mkCon 0 []
  | .atom i v => mkCon 1 [.nat i.start, .nat i.stop, encodeString v]
  | .ident i n => mkCon 2 [.nat i.start, .nat i.stop, encodeString n]
  | .node i k as => mkCon 3 [.nat i.start, .nat i.stop, encodeString k, encStxList as.toList]

partial def encStxList : List Syntax → RVal
  | [] => mkCon 4 []
  | a :: as => mkCon 5 [encodeStx a, encStxList as]
end

/-- The `source` answer. -/
def encodeSource (s : String) : RVal := encodeString s

/-! ## Decoders (the Wiz → host direction)

`Elab.Stx` is decoded from the deep syntax encoding; the typed-witness values are opaque
host references (`RVal.host`) and need no tag decoder. The syntax decoder is the inverse
of the encoder above, checked field by field (the same tags and field counts); a malformed
value is a named error, not a wrong term.
-/

def decodeString (v : RVal) : Except String String :=
  match v.toString? with
  | some s => .ok s
  | none => .error "expected a String"

def decodeOptString (v : RVal) : Except String (Option String) :=
  match v with
  | .obj 0 fs =>
    if fs.isEmpty then .ok none
    else .error s!"Option.none has {fs.size} fields, expected 0"
  | .obj 1 fs =>
    if fs.size != 1 then .error s!"Option.some has {fs.size} fields, expected 1"
    else match decodeString fs[0]! with
      | .ok s => .ok (some s)
      | .error e => .error s!"Option.some: {e}"
  | _ => .error "expected an Option String"

mutual
partial def decodeStx (v : RVal) : Except String Syntax := do
  let (t, fs) ← tagOf "Elab.Stx" v
  match t with
  | 0 => if fs.isEmpty then pure .missing else .error s!"Elab.Stx.missing: {fs.size} fields, expected 0"
  | 1 =>
    if fs.size != 3 then .error s!"Elab.Stx.atom: {fs.size} fields, expected 3"
    else do
      let start ← checkNat fs[0]!
      let stop ← checkNat fs[1]!
      let val ← decodeString fs[2]!
      pure (.atom { start, stop } val)
  | 2 =>
    if fs.size != 3 then .error s!"Elab.Stx.ident: {fs.size} fields, expected 3"
    else do
      let start ← checkNat fs[0]!
      let stop ← checkNat fs[1]!
      let val ← decodeString fs[2]!
      pure (.ident { start, stop } val)
  | 3 =>
    if fs.size != 4 then .error s!"Elab.Stx.node: {fs.size} fields, expected 4"
    else do
      let start ← checkNat fs[0]!
      let stop ← checkNat fs[1]!
      let kind ← decodeString fs[2]!
      let args ← decodeStxListGo fs[3]! #[]
      pure (.node { start, stop } kind args)
  | _ => .error s!"Elab.Stx: unknown constructor tag {t}"

partial def decodeStxListGo : RVal → Array Syntax → Except String (Array Syntax)
  | .obj 4 fs, acc => if fs.isEmpty then .ok acc else .error s!"Elab.StxList.nil: {fs.size} fields, expected 0"
  | .obj 5 fs, acc =>
    if fs.size != 2 then .error s!"Elab.StxList.cons: {fs.size} fields, expected 2"
    else do
      let h ← decodeStx fs[0]!
      decodeStxListGo fs[1]! (acc.push h)
  | .obj t _, _ => .error s!"Elab.StxList: tag {t}, expected 4 (nil) or 5 (cons)"
  | _, _ => .error "Elab.StxList: malformed list"
end

def decodeStxList (v : RVal) : Except String (Array Syntax) := decodeStxListGo v #[]

/-- Decode an `Elab.PD` runtime value into a `ParserDescr`. -/
partial def decodePD (v : RVal) : Except String ParserDescr := do
  let (t, fs) ← tagOf "Elab.PD" v
  match t with
  | 0 => (ParserDescr.atom ·) <$> decodeString fs[0]!
  | 1 => (ParserDescr.nonReserved ·) <$> decodeString fs[0]!
  | 2 => pure .ident
  | 3 => pure .num
  | 4 => pure .str
  | 5 => do
    let n ← decodeString fs[0]!
    let p ← checkNat fs[1]!
    pure (.cat n p)
  | 6 => do
    let p ← decodePD fs[0]!
    let q ← decodePD fs[1]!
    match q with
    | .seq qs => pure (.seq (#[p] ++ qs))
    | _ => pure (.seq #[p, q])
  | 7 => ParserDescr.many <$> decodePD fs[0]!
  | 8 => ParserDescr.many1 <$> decodePD fs[0]!
  | 9 => ParserDescr.optional <$> decodePD fs[0]!
  | 10 => do
    let p ← decodePD fs[0]!
    let sep ← decodeString fs[1]!
    let tr ← checkBool fs[2]!
    pure (.sepBy p sep tr)
  | 11 => do
    let p ← decodePD fs[0]!
    let sep ← decodeString fs[1]!
    let tr ← checkBool fs[2]!
    pure (.sepBy1 p sep tr)
  | 12 => do
    let p ← decodePD fs[0]!
    let q ← decodePD fs[1]!
    pure (.orelse p q)
  | 13 => do
    let k ← decodeString fs[0]!
    let p ← decodePD fs[1]!
    pure (.node k p)
  | 14 => ParserDescr.withPosition <$> decodePD fs[0]!
  | 15 => ParserDescr.withoutPosition <$> decodePD fs[0]!
  | 16 => pure .colGt
  | 17 => pure .colGe
  | 18 => pure .noWs
  | 19 => ParserDescr.checkPrec <$> checkNat fs[0]!
  | 20 => pure (.seq #[])
  | _ => .error s!"Elab.PD: unknown constructor tag {t}"

/-! ## Validators (the runtime check) -/

def pdArity : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 0
  | 5 => 2 | 6 => 2 | 7 => 1 | 8 => 1 | 9 => 1
  | 10 => 3 | 11 => 3 | 12 => 2 | 13 => 2 | 14 => 1 | 15 => 1
  | 16 => 0 | 17 => 0 | 18 => 0 | 19 => 1 | 20 => 0
  | _ => 0

partial def checkPD (v : RVal) : Except String Unit := do
  let (t, fs) ← tagOf "Elab.PD" v
  let want := pdArity t
  if fs.size != want then .error s!"Elab.PD tag {t}: {fs.size} fields, expected {want}"
  else match t with
  | 0 => do checkString fs[0]!
  | 1 => do checkString fs[0]!
  | 2 => pure ()
  | 3 => pure ()
  | 4 => pure ()
  | 5 => do checkString fs[0]!; let _ ← checkNat fs[1]!
  | 6 => do checkPD fs[0]!; checkPD fs[1]!
  | 7 => checkPD fs[0]!
  | 8 => checkPD fs[0]!
  | 9 => checkPD fs[0]!
  | 10 => do checkPD fs[0]!; checkString fs[1]!; let _ ← checkBool fs[2]!
  | 11 => do checkPD fs[0]!; checkString fs[1]!; let _ ← checkBool fs[2]!
  | 12 => do checkPD fs[0]!; checkPD fs[1]!
  | 13 => do checkString fs[0]!; checkPD fs[1]!
  | 14 => checkPD fs[0]!
  | 15 => checkPD fs[0]!
  | 16 => pure ()
  | 17 => pure ()
  | 18 => pure ()
  | 19 => do let _ ← checkNat fs[0]!
  | 20 => pure ()
  | _ => .error s!"Elab.PD: unknown constructor tag {t}"

def checkFormat (v : RVal) : Except String Unit := do
  let fs ← structFields "Elab.Format" v 7
  checkString fs[0]!
  checkString fs[1]!
  let _ ← checkBool fs[2]!
  let _ ← checkNat fs[3]!
  let _ ← checkNat fs[4]!
  checkPD fs[5]!
  checkList "Elab.Format.raw" checkString fs[6]!

def checkFormats (v : RVal) : Except String Unit :=
  checkList "Elab.Format list" checkFormat v

mutual
partial def checkStx (v : RVal) : Except String Unit := do
  let (t, fs) ← tagOf "Elab.Stx" v
  let want := match t with | 0 => 0 | 1 => 3 | 2 => 3 | 3 => 4 | _ => 0
  if fs.size != want then .error s!"Elab.Stx tag {t}: {fs.size} fields, expected {want}"
  else match t with
  | 0 => pure ()
  | 1 => do let _ ← checkNat fs[0]!; let _ ← checkNat fs[1]!; checkString fs[2]!
  | 2 => do let _ ← checkNat fs[0]!; let _ ← checkNat fs[1]!; checkString fs[2]!
  | 3 =>
    do
      let _ ← checkNat fs[0]!
      let _ ← checkNat fs[1]!
      checkString fs[2]!
      checkStxList fs[3]!
  | _ => .error s!"Elab.Stx: unknown constructor tag {t}"

partial def checkStxList (v : RVal) : Except String Unit :=
  -- the indexed family's flat tags: `Stx` is 0..3, so `StxList` is 4 (nil), 5 (cons)
  match v with
  | .obj 4 fs => if fs.isEmpty then .ok () else .error "Elab.StxList: malformed nil"
  | .obj 5 fs =>
    if fs.size != 2 then .error s!"Elab.StxList: cons has {fs.size} fields"
    else do checkStx fs[0]!; checkStxList fs[1]!
  | .obj t _ => .error s!"Elab.StxList: tag {t}, expected 4 (nil) or 5 (cons)"
  | _ => .error "Elab.StxList: malformed list"
end

def checkSource (v : RVal) : Except String Unit := checkString v

end Wiz.HostMFfi
