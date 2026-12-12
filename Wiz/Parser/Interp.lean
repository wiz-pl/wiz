import Wiz.Parser.Monad

/-!
# Interpreting grammars

`runDescr` interprets one `ParserDescr`, and `categoryParser` is the Pratt loop for a
syntax category. They are mutually recursive because `cat` descriptors call back into
categories.

## Choosing between parsers

Within a category, *all* applicable leading parsers are tried from the same offset and
the one that consumes the **most input** wins. Ties go to the higher priority, then to
the parser **declared later**, so a user `syntax` declaration can override a built-in
one deterministically. Trailing parsers are chosen the same way.

Longest match makes grammars compose: `(x : A) → B` (a dependent arrow) and `(x : A)`
(a type ascription) both start with `(`. The arrow consumes more, so it wins.

Trying every alternative would be exponential on nested input, so category parses are
memoised by `(category, precedence, offset, saved position)`. This is packrat parsing.
-/

namespace Wiz

open P

/-- Column of an offset (0-based), with every offset it walked over added to `cache`.

The column of `i` is the column of an earlier offset plus the distance, so the walk
stops at an offset whose column is already known (or at the start of the line) and keeps
the columns it passed: the characters of a line are scanned once, not once per token.
`colGt`/`colGe` run for every application argument and every entry of a layout block, so
the old walk back to the line start per check was quadratic in the width of a line. -/
def colOfCached (input : Array Char) (i : Nat) (cache : Std.HashMap Nat Nat) :
    Nat × Std.HashMap Nat Nat := Id.run do
  let mut cache := cache
  let mut walked : Array Nat := #[] -- offsets on the way back whose column is not known
  let mut j := i
  let mut base : Option Nat := none -- the column at `j`, once found
  while base.isNone do
    match cache[j]? with
    | some col => base := some col
    | none =>
      if j == 0 || input[j - 1]! == '\n' then
        base := some 0
        cache := cache.insert j 0
      else
        walked := walked.push j
        j := j - 1
  let col := base.getD 0 + (i - j)
  for k in walked do
    cache := cache.insert k (col - (i - k))
  return (col, cache)

/-- Column of an offset, 0-based, memoised in the parser state. -/
def colOf (i : Nat) : P Nat := fun c s =>
  let (col, cache) := colOfCached c.input i s.cols
  .ok col { s with cols := cache }

private def tokSyntax (t : TokInfo) : Syntax :=
  let info := { start := t.start, stop := t.stop }
  match t.tok with
  | .atom v => .atom info v
  | .ident n => .ident info n
  | .num d => .node info Syntax.numKind #[.atom info d]
  | .str s => .node info Syntax.strKind #[.atom info s]

/-- Pack the results of one iteration of `many`/`optional`: a single result stays as
is, otherwise wrap them in a `null` node. -/
def packItems (items : Array Syntax) : Syntax :=
  if h : items.size = 1 then items[0] else Syntax.mkNull items

/-- A successful alternative: what it built, where it stopped, and its rank. -/
structure Candidate where
  stx : Syntax
  stop : Nat
  prec : Nat
  priority : Nat
  index : Nat
  /-- the parser state after it ran (offset, errors; not the memo or token cache) -/
  state : PState

/-- **Exercise 2.5a.** Pick the winning candidate: the furthest `stop`, then the
highest `priority`, then the highest `index` (declared latest). -/
def Candidate.best (cs : Array Candidate) : Option Candidate :=
  --<sol
  cs.foldl (init := none) fun acc c => match acc with
    | none => some c
    | some b =>
      let better := c.stop > b.stop || (c.stop == b.stop &&
        (c.priority > b.priority || (c.priority == b.priority && c.index > b.index)))
      if better then some c else some b
  --sol>

/-- Run `p` from the current state as one alternative among several. On success it
returns the candidate *without* committing to its state; on failure it still keeps the
error and memo information. -/
def tryAlternative (p : P Syntax) (prec priority index : Nat) : P (Option Candidate) :=
  fun c s =>
    -- what to come back to, without the tables: keeping `s` itself while `p` runs would
    -- share them with `p`'s state, so that every insertion in `p` copied them
    let s₀ := { s with memo := {}, toks := {} }
    match p c s with
    | .ok stx s' =>
      -- the candidate doesn't keep the memo (`commit` replaces it anyway): sharing it would
      -- make the next `memoStore` copy the whole table
      let memo := s'.memo
      let toks := s'.toks
      let cols := s'.cols
      let state := { s' with memo := {}, toks := {} }
      .ok (some { stx, stop := s'.pos, prec, priority, index, state })
        { s₀ with err := s'.err, memo, toks, cols, seeds := s'.seeds, seedsUsed := s'.seedsUsed, journal := s'.journal, journalLen := s'.journalLen }
    | .error s' =>
      -- (the journal matters as much as the memo: an entry added by a failing
      -- alternative is in both, and a growing pass undoes the two together)
      .ok none { s₀ with err := s'.err, memo := s'.memo, toks := s'.toks, cols := s'.cols, seeds := s'.seeds, seedsUsed := s'.seedsUsed, journal := s'.journal, journalLen := s'.journalLen }

/-- Commit to a candidate's state, keeping the accumulated errors and memo. The journal
stays the caller's: it holds every entry in `s.memo` (all the alternatives' and the
candidate's), and the next growing pass undoes exactly those. -/
def commit (cand : Candidate) : P Unit := fun _ s =>
  .ok () { cand.state with err := s.err, memo := s.memo, toks := s.toks, seeds := s.seeds, seedsUsed := s.seedsUsed, journal := s.journal, journalLen := s.journalLen }

/-- A parser's first token, as the keys of the dispatch table: an atom by its spelling, an
identifier by the ident key and its spelling, numerals/strings by their keys. -/
def tokenKeys : Token → List String
  | .atom v => [v]
  | .ident v => [identToken, v]
  | .num _ => [numToken]
  | .str _ => [strToken]

/-- The indices to try at the current token: the unindexed fallback first, then the
table's entries (Lean's `leadingParsers ++ indexed table`). -/
def tableIndices (table : Std.HashMap String (Array Nat)) (fallback : Array Nat)
    (tk : Option TokInfo) : Array Nat :=
  let keys := match tk with
    | some t => tokenKeys t.tok
    | none => []
  keys.foldl (fun (acc : Array Nat) k =>
    (table.getD k #[]).foldl (fun (a : Array Nat) x => a.push x) acc) fallback


mutual

/-- **Exercise 2.4.** Interpret a descriptor, returning the syntax it produced.
Most cases are done; implement `many`, `many1`, `optional`, `sepBy` and `sepBy1`.

* `many p`: repeat `p` (with `try?`) until it fails **or stops making progress**, and
  return a single `null` node of the iterations, each one packed with `packItems`.
* `many1 p`: the same, but at least one iteration is required.
* `optional p`: a `null` node containing `p`'s items, or an empty one.
* `sepBy p sep allowTrailing`: `p (sep p)*` with the separator atoms included in the
  `null` node. With `allowTrailing`, a final `sep` is allowed. Empty input is fine.
* `sepBy1`: at least one `p`. -/
partial def runDescr : ParserDescr → P (Array Syntax)
  | .atom tok => do
    let i ← nextPos
    match ← peekToken with
    | some t@{ tok := .atom v, .. } =>
      if v == tok then setPos t.stop; pure #[tokSyntax t] else failAt i s!"'{tok}'"
    | _ => failAt i s!"'{tok}'"
  | .nonReserved tok => do
    let i ← nextPos
    match ← peekToken with
    | some t@{ tok := .ident v, .. } | some t@{ tok := .atom v, .. } =>
      if v == tok then setPos t.stop; pure #[.atom { start := t.start, stop := t.stop } tok]
      else failAt i s!"'{tok}'"
    | _ => failAt i s!"'{tok}'"
  | .ident => do
    let i ← nextPos
    match ← peekToken with
    | some t@{ tok := .ident v, .. } =>
      -- a keyword of the category's scope is not an identifier here (13j)
      if (← ctx).reserved.contains v then failAt i s!"identifier ('{v}' is a keyword here)" else
      setPos t.stop; pure #[tokSyntax t]
    | some t@{ tok := .atom "$", .. } =>
      -- an antiquotation where an identifier is expected (inside quotations)
      setPos t.stop
      match ← peekToken with
      | some t'@{ tok := .ident _, .. } =>
        if t'.start != t.stop then failAt i "identifier" else
        setPos t'.stop
        pure #[.node { start := t.start, stop := t'.stop } "antiquot" #[tokSyntax t, tokSyntax t']]
      | _ => failAt i "identifier"
    -- a word that a `term`/`command` rule reserved: say so (`ParseError.explainKeywords`
    -- names the rule when the error is reported, 13o)
    | some { tok := .atom v, .. } =>
      if v != "" && isIdStart v.front && v.all isIdRest then failAt i s!"identifier ('{v}' is a keyword)"
      else failAt i "identifier"
    | _ => failAt i "identifier"
  | .num => do
    let i ← nextPos
    match ← peekToken with
    | some t@{ tok := .num _, .. } => setPos t.stop; pure #[tokSyntax t]
    | _ => failAt i "numeral"
  | .str => do
    let i ← nextPos
    match ← peekToken with
    | some t@{ tok := .str _, .. } => setPos t.stop; pure #[tokSyntax t]
    | _ => failAt i "string literal"
  | .cat c prec => return #[← categoryParser c prec]
  | .seq ps => ps.foldlM (fun acc p => return acc ++ (← runDescr p)) #[]
  --<sol
  | .many p => return #[Syntax.mkNull (← manyLoop p #[])]
  | .many1 p => do
    let first ← runDescr p
    return #[Syntax.mkNull (← manyLoop p #[packItems first])]
  | .optional p => do
    let r ← try? (runDescr p)
    return #[Syntax.mkNull (r.getD #[])]
  | .sepBy p sep trailing => do
    match ← try? (runDescr p) with
    | none => return #[Syntax.mkNull #[]]
    | some first => return #[Syntax.mkNull (← sepLoop p sep trailing #[packItems first])]
  | .sepBy1 p sep trailing => do
    let first ← runDescr p
    return #[Syntax.mkNull (← sepLoop p sep trailing #[packItems first])]
  --|ex
  --| | .many p => sorry
  --| | .many1 p => sorry
  --| | .optional p => sorry
  --| | .sepBy p sep trailing => sorry
  --| | .sepBy1 p sep trailing => sorry
  --sol>
  | .orelse p q => runDescr p <|> runDescr q
  | .node k p => do
    let start ← nextPos
    let items ← runDescr p
    let stop := (← state).pos
    return #[.node { start := min start stop, stop } k items]
  | .withPosition p => do
    let i ← nextPos
    withCtx (fun c => { c with savedPos? := some i }) (runDescr p)
  | .withoutPosition p => withCtx (fun c => { c with savedPos? := none }) (runDescr p)
  | .colGt => do
    let c ← ctx
    let i ← nextPos
    match c.savedPos? with
    | some sp =>
      let spCol ← colOf sp
      let iCol ← colOf i
      if iCol > spCol then pure #[]
      else failAt i s!"token right of column {spCol + 1}"
    | none => pure #[]
  | .colGe => do
    let c ← ctx
    let i ← nextPos
    match c.savedPos? with
    | some sp =>
      let spCol ← colOf sp
      let iCol ← colOf i
      if iCol ≥ spCol then pure #[]
      else failAt i s!"token at or right of column {spCol + 1}"
    | none => pure #[]
  | .noWs => do
    let s ← state
    if (← nextPos) == s.pos then pure #[] else failAt s.pos "no space before this token"
  | .checkPrec p => do
    if (← ctx).prec ≤ p then pure #[] else failAt (← nextPos) s!"precedence at most {p}"

--<sol
/-- Iterations of `many` after the ones already in `acc`. -/
partial def manyLoop (p : ParserDescr) (acc : Array Syntax) : P (Array Syntax) := do
  let before := (← state).pos
  match ← try? (runDescr p) with
  | some items =>
    if (← state).pos == before then setPos before; pure acc
    else manyLoop p (acc.push (packItems items))
  | none => pure acc

/-- `(sep p)*`, then an optional trailing `sep`. -/
partial def sepLoop (p : ParserDescr) (sep : String) (trailing : Bool)
    (acc : Array Syntax) : P (Array Syntax) := do
  match ← try? (runDescr (.atom sep)) with
  | none => pure acc
  | some sepStx =>
    match ← try? (runDescr p) with
    | some items => sepLoop p sep trailing (acc ++ sepStx |>.push (packItems items))
    | none => if trailing then pure (acc ++ sepStx) else failAt (← nextPos) "separated item"

--|ex
--sol>
/-- **Exercise 2.5b.** The Pratt loop for category `c` at minimum precedence `rbp`.

1. Leading: try every leading parser of `c` with `prec ≥ rbp` (as `node kind p`,
   using `tryAlternative`). If none succeeds, fail with `"<c>"` expected. Otherwise
   `commit` to `Candidate.best`. The current left-hand side is now that node, and the
   current `lhsPrec` is that parser's `prec`.
2. Trailing, repeatedly: try every trailing parser with `prec ≥ rbp` and
   `lhsPrec ≤ current lhsPrec`. The result is a node of the trailing parser's kind whose
   children are the current left-hand side followed by the trailing parser's items.
   Ignore alternatives that consume nothing, or the loop would never end. Commit to
   the best one and continue; stop when none applies.

The memoisation around this is already written in `categoryParser`. -/
partial def categoryLoop (c : Name) (rbp : Nat) : P Syntax := do
  let tables := (← ctx).tables
  let some cat := tables.cats[c]? | failAt (← nextPos) s!"declared syntax category {c}"
  --<sol
  let errBefore := (← state).err
  let tk ← peekToken
  -- the command grammar has layout/equation continuations the first-token table
  -- does not model (a `def` body's `|` arms, `attribute`'s bracketed name,
  -- `#eval` after a local attribute): keep the command category on the full loop
  let idxs :=
    if c == "command" then Array.range cat.leading.size
    else tableIndices cat.leadingTable cat.leadingFallback tk
  let runAlts (idxs : Array Nat) : P (Option Candidate) := do
    let mut leading := #[]
    for i in idxs do
      let lp := cat.leading[i]!
      if lp.prec ≥ rbp then
        let run := withCtx (fun c => { c with prec := rbp }) (runDescr (.node lp.kind lp.p))
        if let some cand ← tryAlternative (run >>= fun r => pure r[0]!)
            lp.prec lp.priority i then
          leading := leading.push cand
    pure (Candidate.best leading)
  let best? ← runAlts idxs
  let best ← match best? with
    | some b => pure b
    | none =>
      -- the indexed set found nothing (a local attribute can leave the imported
      -- category's table stale): retry the full leading array, the pre-table loop
      let full? ← runAlts (Array.range cat.leading.size)
      match full? with
      | some b => pure b
      | none =>
        let p ← nextPos
        collapseErrAt p errBefore c
        failAt p c
  commit best
  trailingLoop c cat rbp best.stx best.prec
  --|ex
  --| sorry
  --sol>

--<sol
partial def trailingLoop (c : Name) (cat : Category) (rbp : Nat) (lhs : Syntax) (lhsPrec : Nat) :
    P Syntax := do
  let start := (← state).pos
  let errBefore := (← state).err
  let tk ← peekToken
  -- trailing alternatives are few and their first tokens are mostly `unknown`
  -- (`term.app` is `many1 (colGt term)`), so the full loop is the safe shape: the
  -- indexed set let `CellOp V l` parse `CellOp` alone and fail at `V`
  let idxs := Array.range cat.trailing.size
  let mut cands := #[]
  for i in idxs do
    let tp := cat.trailing[i]!
    if tp.prec ≥ rbp && tp.lhsPrec ≤ lhsPrec then
      let p : P Syntax := do
        let items ← runDescr tp.p
        let stop := (← state).pos
        pure (.node { start := lhs.info.start, stop } tp.kind (#[lhs] ++ items))
      if let some cand ← tryAlternative p tp.prec tp.priority i then
        if cand.stop > start then cands := cands.push cand
  match Candidate.best cands with
  | none =>
    -- nothing continues the phrase here: what a continuation would have needed at the
    -- next token (an operator, an argument) is not what to report if the parse fails
    -- there ("expected ')'", not every infix operator)
    markSecondaryAt (← nextPos) errBefore
    pure lhs
  | some best =>
    commit best
    trailingLoop c cat rbp best.stx best.prec

--|ex
--sol>
/-- Memoised category parser. -/
partial def categoryParser (c : Name) (rbp : Nat) : P Syntax := do
  -- the saved position only matters through its column (`colGt`/`colGe`), so key on that:
  -- nested layout blocks then share their memo entries
  let saved ←
    match (← ctx).savedPos? with
    | some sp => some <$> colOf sp
    | none => pure none
  let key : MemoKey := { cat := c, prec := rbp, pos := (← state).pos, saved }
  match ← memoLookup key with
  | some (some (stx, stop)) => setPos stop; pure stx
  | some none => failAt (← nextPos) c
  | none =>
    -- a category parse already growing at this key: a left-recursive call. Give it the
    -- seed (the best parse so far, `none` on the first pass) instead of re-entering.
    match ← seedLookup key with
    | some seed =>
      markSeedUsed key
      match seed with
      | some (stx, stop) => setPos stop; pure stx
      | none => failAt (← nextPos) c
    | none =>
      let reserved := (← ctx).tables.reservedIn c
      let start := (← state).pos
      -- the memo's journal at entry: a growing pass undoes only the entries added
      -- after this mark, keeping the caller's (clearing threw them away, and the
      -- do-block grammar re-parses the rest of a block through two routes). Erasing
      -- them beats restoring a saved map: a saved map is shared with the state, and an
      -- insert into a shared `Std.HashMap` copies the whole table.
      let mark ← journalMark
      seedStore key none
      let mut best : Option (Syntax × Nat) := none
      let mut lastRes : Option (Syntax × Nat) := none
      let mut more := true
      -- seed-growing: re-run the category body until its result stops consuming more
      -- input. An ordinary (non-left-recursive) category runs once: `seedWasUsed` is
      -- false, so the first result is the answer.
      while more do
        undoMemoTo mark
        setPos start
        match ← try? (withCtx (fun x => { x with reserved }) (categoryLoop c rbp)) with
        | none => more := false
        | some stx =>
          let stop := (← state).pos
          -- an ordinary (non-left-recursive) category never used a seed: one pass is
          -- the answer, and re-running would only double every parse
          let usedNow ← seedWasUsed key
          match best with
          | none =>
            best := some (stx, stop)
            seedStore key best
            unless usedNow do more := false
          | some (_, bstop) =>
            if stop > bstop then
              best := some (stx, stop)
              seedStore key best
            else
              -- equal: the new tree is as good (prefer it); shorter: a non-growing pass
              -- may pick a *different*, shorter leading alternative (the `num` at the
              -- start after the chain), and the seed remains the longest parse
              if stop == bstop then lastRes := some (stx, stop)
              more := false
      let used ← seedWasUsed key
      seedErase key
      let result := if used && lastRes.isSome then lastRes else best
      match result with
      | some (stx, stop) => memoStore key (some (stx, stop)); setPos stop; pure stx
      | none => memoStore key none; failAt (← nextPos) c

end

/-- Parse one phrase of a category, then require the end of input. Mainly for tests. -/
def parseCategory (tables : ParserTables) (c : Name) (input : String) :
    Except String Syntax :=
  let chars := input.toList.toArray
  let p : P Syntax := do
    let stx ← categoryParser c 0
    let i ← nextPos
    if i < chars.size then failAt i "end of input" else pure stx
  match p.run chars tables with
  | .ok (stx, _) => .ok stx
  | .error e => .error (e.render input)

end Wiz
