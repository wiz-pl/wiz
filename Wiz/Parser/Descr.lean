import Std.Data.HashMap
import Wiz.Syntax.Basic

/-!
# Grammars as data

Every parser, built in or user-declared, is a `ParserDescr`: a small combinator
language that `Wiz.Parser.Interp` interprets. Keeping grammars as **data** instead of
compiled code means a `syntax` declaration works without a compiler, and parser tables
can be serialised and cached like any other declaration.

Grammars are organised into **syntax categories** (`term`, `command`, user-declared
ones). Each category has

* **leading** parsers, which start a phrase (`fun x => b`, `(t)`, an identifier), and
* **trailing** parsers, which continue a phrase that already has a left-hand side
  (application `f a`, an infix operator `a + b`).

This is Pratt parsing. Precedences follow Lean: higher binds tighter.

* A leading parser has a precedence: the phrase it builds can only appear where at
  least that precedence is allowed.
* `cat c p` parses category `c` at minimum precedence `p`.
* A trailing parser has its own precedence and a `lhsPrec`: it only applies if the
  phrase to its left has at least that precedence.
-/

namespace Wiz

def maxPrec : Nat := 1024
def argPrec : Nat := 1023
def leadPrec : Nat := 1022
def minPrec : Nat := 10

inductive ParserDescr where
  /-- a keyword or symbol token, added to the token table -/
  | atom (tok : String)
  /-- an identifier spelled `tok`, *not* reserved (so `name` stays usable as a variable) -/
  | nonReserved (tok : String)
  | ident
  | num
  | str
  /-- a phrase of category `name` with precedence at least `prec` -/
  | cat (name : Name) (prec : Nat)
  | seq (ps : Array ParserDescr)
  /-- zero or more; result is one `null` node -/
  | many (p : ParserDescr)
  | many1 (p : ParserDescr)
  /-- result is a `null` node, empty if `p` didn't match -/
  | optional (p : ParserDescr)
  /-- `p (sep p)*`, separators included in the `null` node -/
  | sepBy (p : ParserDescr) (sep : String) (allowTrailing : Bool := false)
  | sepBy1 (p : ParserDescr) (sep : String) (allowTrailing : Bool := false)
  /-- ordered choice: try `p`, and only if it fails try `q` -/
  | orelse (p q : ParserDescr)
  /-- wrap the results of `p` in a node of the given kind -/
  | node (kind : Name) (p : ParserDescr)
  /-- remember the position of the next token, for `colGt`/`colGe` inside `p` -/
  | withPosition (p : ParserDescr)
  /-- forget the remembered position (inside brackets, layout doesn't matter) -/
  | withoutPosition (p : ParserDescr)
  /-- the next token is in a column strictly right of the remembered position -/
  | colGt
  | colGe
  /-- no whitespace between the previous token and the next one -/
  | noWs
  /-- succeed only if the enclosing category is being parsed at precedence ≤ `prec`.
  `Type u` uses this so that in `f Type A`, `A` is an argument and not a level. -/
  | checkPrec (prec : Nat)
  deriving Repr, Inhabited, BEq

namespace ParserDescr

instance : Coe String ParserDescr := ⟨atom⟩

/-- All reserved tokens a descriptor mentions. -/
partial def tokens : ParserDescr → List String
  | atom t => [t]
  | seq ps => ps.toList.flatMap tokens
  | many p | many1 p | optional p | node _ p | withPosition p | withoutPosition p => tokens p
  | sepBy p s _ | sepBy1 p s _ => s :: tokens p
  | orelse p q => tokens p ++ tokens q
  | _ => []

end ParserDescr

/-- The key an `ident`-leading parser is indexed under. A real token may spell `ident`;
a collision only adds one candidate the parser itself rejects. -/
def identToken : String := "ident"
/-- The key a numeral-leading parser is indexed under. -/
def numToken : String := "num"
/-- The key a string-leading parser is indexed under. -/
def strToken : String := "str"

/-- The tokens a leading/trailing parser can start with, for the first-token dispatch
table (Lean's `FirstTokens`). `unknown`: a category/dynamic parser, always tried through
the unindexed fallback; `epsilon`: consumes nothing, always tried. -/
inductive FirstTokens where
  | epsilon
  | unknown
  | tokens (ts : List String)
  | optTokens (ts : List String)
  deriving Repr, BEq, Inhabited

namespace FirstTokens

/-- The first tokens of `p q`: if `p` can consume nothing, `q`'s; if `p` can be empty,
the union (still optional). -/
def seq : FirstTokens → FirstTokens → FirstTokens
  | epsilon, t => t
  | optTokens a, optTokens b => optTokens (a ++ b)
  | optTokens a, tokens b => tokens (a ++ b)
  | optTokens _, unknown => unknown
  | t, _ => t

/-- The first tokens of `p?`/`p*`. -/
def toOptional : FirstTokens → FirstTokens
  | tokens ts => optTokens ts
  | t => t

/-- The first tokens of `p | q`. -/
def merge : FirstTokens → FirstTokens → FirstTokens
  | epsilon, t => t.toOptional
  | t, epsilon => t.toOptional
  | tokens a, tokens b => tokens (a ++ b)
  | optTokens a, optTokens b => optTokens (a ++ b)
  | tokens a, optTokens b => optTokens (a ++ b)
  | optTokens a, tokens b => optTokens (a ++ b)
  | _, _ => unknown

end FirstTokens

namespace ParserDescr

/-- The first tokens of a descriptor (Lean's `ParserInfo.firstTokens`); used by
`ParserTables.addLeading`/`addTrailing` to build the dispatch tables. -/
partial def firstTokens : ParserDescr → FirstTokens
  | atom t => .tokens [t]
  | nonReserved t => .tokens [t]
  | ident =>
    -- an antiquotation `$x` starts an identifier inside quotations too (the
    -- `ident` parser consumes `$` and the following identifier), so the `$` atom
    -- must be one of its first-token keys; without it the layout/`do` bind
    -- patterns in `macro_rules` are skipped by the dispatch table
    .tokens [identToken, "$"]
  | num => .tokens [numToken]
  | str => .tokens [strToken]
  | cat _ _ => .unknown
  | seq ps => ps.foldl (fun acc p => acc.seq p.firstTokens) .epsilon
  | many p => (firstTokens p).toOptional
  | many1 p => firstTokens p
  | optional p => (firstTokens p).toOptional
  | sepBy p _ _ => (firstTokens p).toOptional
  | sepBy1 p _ _ => firstTokens p
  | orelse p q => (firstTokens p).merge (firstTokens q)
  | node _ p => firstTokens p
  | withPosition p => firstTokens p
  | withoutPosition p => firstTokens p
  | colGt | colGe | noWs | checkPrec _ => .epsilon

end ParserDescr

structure LeadingParser where
  kind : Name
  prec : Nat
  priority : Nat := 0
  p : ParserDescr
  deriving Repr, Inhabited

structure TrailingParser where
  kind : Name
  prec : Nat
  lhsPrec : Nat
  priority : Nat := 0
  p : ParserDescr
  deriving Repr, Inhabited

structure Category where
  leading : Array LeadingParser := #[]
  /-- token → indices into `leading`: the first-token dispatch table. -/
  leadingTable : Std.HashMap String (Array Nat) := {}
  /-- indices whose first tokens are `unknown`/`epsilon`: always tried. -/
  leadingFallback : Array Nat := #[]
  trailing : Array TrailingParser := #[]
  /-- token → indices into `trailing`: the first-token dispatch table. -/
  trailingTable : Std.HashMap String (Array Nat) := {}
  /-- indices whose first tokens are `unknown`/`epsilon`: always tried. -/
  trailingFallback : Array Nat := #[]
  /-- the keyword scope the category belongs to (13j): `declare_syntax_cat c (keywords := s)` -/
  scope : Option Name := none
  deriving Inhabited

/-- All grammar state. Lives in the environment once stage 3 introduces one. -/
structure ParserTables where
  cats : Std.HashMap Name Category := {}
  /-- reserved tokens; a list is fine at our scale (see the optional trie exercise) -/
  tokens : Array String := #[]
  /-- token → membership, the index of `tokens`: `addTokens` must not scan the array
  (callgrind put this O(n²) at 72% of a cold `hdl.wiz` check) -/
  tokenMap : Std.HashMap String Unit := {}
  /-- Syntax that must parse **without evaluating any dependency**, so no `syntax`
  declaration may take it away. `import` is the first user: the header is parsed before any
  module is loaded, so a rule claiming `import` would make an importer unreadable until its
  own dependencies had been elaborated — the thing the header exists to avoid.
  A protected KIND cannot be registered at all; a protected TOKEN cannot be claimed as the
  first item of a `command` rule (that is where the header competes). -/
  protectedKinds : Array Name := #[]
  /-- tokens the header competes for: a `command` rule may not claim one as its first item
  (`import` is the first user; see `protectedKinds`) -/
  protectedTokens : Array String := #[]
  /-- every node kind in use, so generated kind names stay unique -/
  kinds : Std.HashMap Name Unit := {}
  /-- keyword scopes (13j): the words that are not identifiers inside the categories of a
  scope. They are the identifier-like atoms of those categories' rules. -/
  scopes : Std.HashMap Name (Array String) := {}
  deriving Inhabited

namespace ParserTables

def addTokens (t : ParserTables) (toks : List String) : ParserTables :=
  toks.foldl (fun (t : ParserTables) tok =>
    if t.tokenMap.contains tok then t
    else { t with tokens := t.tokens.push tok, tokenMap := t.tokenMap.insert tok () }) t

def declareCategory (t : ParserTables) (c : Name) : ParserTables :=
  if t.cats.contains c then t else { t with cats := t.cats.insert c {} }

/-- Keywords spelled like identifiers are reserved only by `term` and `command` syntax:
elsewhere (tactics such as `first` or `exact`) they are `nonReserved`, so they stay
usable as names (stage 13). -/
partial def _root_.Wiz.ParserDescr.unreserve : ParserDescr → ParserDescr
  | .atom t => if t != "" && (t.front.isAlpha || t.front == '_') && t.all (fun c => c.isAlphanum || c == '_') then .nonReserved t else .atom t
  | .seq ps => .seq (ps.map unreserve)
  | .many p => .many p.unreserve
  | .many1 p => .many1 p.unreserve
  | .optional p => .optional p.unreserve
  | .sepBy p s tr => .sepBy p.unreserve s tr
  | .sepBy1 p s tr => .sepBy1 p.unreserve s tr
  | .orelse p q => .orelse p.unreserve q.unreserve
  | .node k p => .node k p.unreserve
  | .withPosition p => .withPosition p.unreserve
  | .withoutPosition p => .withoutPosition p.unreserve
  | p => p

def reservesKeywords (c : Name) : Bool := c == "term" || c == "command"

/-- The identifier-like atoms of a rule outside `term` and `command`. -/
partial def _root_.Wiz.ParserDescr.keywords : ParserDescr → List String
  | .nonReserved t => [t]
  | .seq ps => ps.toList.flatMap keywords
  | .many p | .many1 p | .optional p | .node _ p | .withPosition p | .withoutPosition p => keywords p
  | .sepBy p _ _ | .sepBy1 p _ _ => keywords p
  | .orelse p q => keywords p ++ keywords q
  | _ => []

/-- **Keyword scopes (13j).** Keywords of `term` and `command` rules are reserved
everywhere, and those of other categories nowhere: there `"if"` matches an identifier
spelled `if`, and so does an `ident` item, so in a category with identifiers and
juxtaposition `if c then a else b` is also an application of `if`. A category declared
with `(keywords := s)` belongs to the *keyword scope* `s`: the identifier-like atoms of
its rules are the scope's keywords, and an `ident` item inside a category of the scope
does not match them. Outside those categories (in a `term` nested in one, too) the words
are ordinary identifiers. Several categories share a scope by naming it, since a keyword
of one (`return`, of statements) must not be an identifier of another (expressions). -/
def setScope (t : ParserTables) (c : Name) (scope : Name) : ParserTables :=
  { t with
    cats := t.cats.insert c { t.cats.getD c {} with scope := some scope }
    scopes := if t.scopes.contains scope then t.scopes else t.scopes.insert scope #[] }

/-- Add a rule's keywords to the scope of its category, if it has one. -/
def addKeywords (t : ParserTables) (c : Name) (p : ParserDescr) : ParserTables :=
  match (t.cats.getD c {}).scope with
  | none => t
  | some s =>
    let kws := p.keywords.foldl (fun acc k => if acc.contains k then acc else acc.push k) (t.scopes.getD s #[])
    { t with scopes := t.scopes.insert s kws }

/-- The words an `ident` item refuses inside category `c`. -/
def reservedIn (t : ParserTables) (c : Name) : Array String :=
  match t.cats[c]? with
  | some { scope := some s, .. } => t.scopes.getD s #[]
  | _ => #[]

def addLeading (t : ParserTables) (c : Name) (lp : LeadingParser) : ParserTables :=
  let lp := if reservesKeywords c then lp else { lp with p := lp.p.unreserve }
  let cat := t.cats.getD c {}
  let idx := cat.leading.size
  let cat := { cat with leading := cat.leading.push lp }
  let cat := match lp.p.firstTokens with
    | .tokens ts =>
      ts.foldl (fun (cat : Category) tok =>
        let cur := cat.leadingTable.getD tok #[]
        { cat with leadingTable := cat.leadingTable.insert tok (cur.push idx) }) cat
    | .optTokens ts =>
      let cat := ts.foldl (fun (cat : Category) tok =>
        let cur := cat.leadingTable.getD tok #[]
        { cat with leadingTable := cat.leadingTable.insert tok (cur.push idx) }) cat
      { cat with leadingFallback := cat.leadingFallback.push idx }
    | _ => { cat with leadingFallback := cat.leadingFallback.push idx }
  { (t.addTokens lp.p.tokens).addKeywords c lp.p with
    cats := t.cats.insert c cat
    kinds := t.kinds.insert lp.kind () }

def addTrailing (t : ParserTables) (c : Name) (tp : TrailingParser) : ParserTables :=
  let tp := if reservesKeywords c then tp else { tp with p := tp.p.unreserve }
  let cat := t.cats.getD c {}
  let idx := cat.trailing.size
  let cat := { cat with trailing := cat.trailing.push tp }
  let cat := match tp.p.firstTokens with
    | .tokens ts =>
      ts.foldl (fun (cat : Category) tok =>
        let cur := cat.trailingTable.getD tok #[]
        { cat with trailingTable := cat.trailingTable.insert tok (cur.push idx) }) cat
    | .optTokens ts =>
      let cat := ts.foldl (fun (cat : Category) tok =>
        let cur := cat.trailingTable.getD tok #[]
        { cat with trailingTable := cat.trailingTable.insert tok (cur.push idx) }) cat
      { cat with trailingFallback := cat.trailingFallback.push idx }
    | _ => { cat with trailingFallback := cat.trailingFallback.push idx }
  { (t.addTokens tp.p.tokens).addKeywords c tp.p with
    cats := t.cats.insert c cat
    kinds := t.kinds.insert tp.kind () }

end ParserTables

end Wiz
