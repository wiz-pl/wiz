import Wiz.Frontend.Frontend
import Wiz.HostM

set_option maxHeartbeats 1000000

/-!
# `wiz fmt`: reprinting source from the syntax tree

A formatter has two possible architectures:

1. **reprint from the tree**: parse the file, then print every command from its syntax
   tree, using the parser's own grammar (the `PPFormat` table the notation-aware printer
   walks, 11r) to place the tokens, and a small pretty-printing document (`Doc`, below)
   to choose line breaks; or
2. **rewrite the token/whitespace stream**, keeping every token and every line as it is
   and normalising the space between tokens.

This module takes (1). The grammar is the single source of truth for what the tokens are
and how they bind, so a formatter built on it cannot disagree with the parser about
`a + b` or `(fun x => b) c`; it formats user-declared `syntax` (the tables are the same
ones the parser used); and it can check itself: **the formatted text of a command must
parse back, with the tables that were in effect at that command, to the same tree**, or
the command keeps its original text and is reported. A token-rewriting formatter keeps
comments for free, but it can never reindent a block, join or split lines, or drop the
parentheses a reprint makes unnecessary, and it must reimplement the declared spacing of
every `syntax` rule anyway.

Comments are the one thing a syntax tree does not keep (`Token.skipWs` drops them). They
are recovered from the source: every leaf keeps its byte range (`SourceInfo`), so the
text between two consecutive leaves is a run of comments. One written at the end of a
token's line stays there (`let x := 1; -- one`); the others go on their own line before
the leaf they precede. Layout-sensitive constructs (`match`'s alternatives, `by`'s
tactics, `calc`'s steps, `let`'s chains) are printed with the breaks the parser's
`colGe`/`colGt` rules need: one alternative, tactic or calc step per line at the
construct's indent, a step under the first relation, and a `let` on a line of its own
(its `withPosition` stays in force for the terms after it).

## The fragment

Everything the grammar can parse is reprinted. A command is **refused** (kept verbatim,
reported, exit status 1) when its kind has no grammar in the tables, when the source has
something between two tokens that is not a comment, or when the reprint does not parse
back to the same tree. Outside the fragment nothing changes: the formatter never
guesses.
-/

namespace Wiz
namespace Fmt

/-! ### A pretty-printing document

Strictly pretty (Lindig): `group` decides, by measuring the flat rendering against the
remaining width, whether the `line`s inside it are spaces or newlines. `line true` always
breaks. A `group` is measured together with the text that follows on the line, so a break
is only taken when it is needed. -/

inductive Doc where
  | nil
  | txt (s : String)
  | cat (ds : Array Doc)
  | line (hard : Bool)
  | nest (n : Int) (d : Doc)
  /-- indent what follows like the construct it belongs to: at the line's indentation
  when the construct starts its line, else two columns deeper (`match`'s alternatives,
  `by`'s tactics) -/
  | align (d : Doc)
  /-- indent what follows at the column it starts at: a `calc`'s steps line up under its
  first step, wherever the `calc` itself starts -/
  | atCol (d : Doc)
  /-- indent what follows at an absolute column (`deriving` under the construct's fields) -/
  | atIndent (n : Int) (d : Doc)
  | group (d : Doc)
  deriving Inhabited

namespace Doc

partial def first? : Doc → Option Char
  | .txt s => s.toList.head?
  | .cat ds => ds.toList.findSome? first?
  | .nest _ d | .group d | .align d | .atCol d | .atIndent _ d => first? d
  | _ => none

partial def last? : Doc → Option Char
  | .txt s => s.toList.getLast?
  | .cat ds => ds.toList.reverse.findSome? last?
  | .nest _ d | .group d | .align d | .atCol d | .atIndent _ d => last? d
  | _ => none

/-- Does the document end by ending its line (a hard break, or text with a newline)? A
child that does has already moved to the next line, so its parent must not add a space or
another break in front of the next token. -/
partial def endsHard : Doc → Bool
  | .nil => false
  | .txt s => s.endsWith "\n"
  | .line _ => true
  | .nest _ d | .group d | .align d | .atCol d | .atIndent _ d => endsHard d
  | .cat ds =>
    match ds.toList.reverse.find? (fun d => !(d matches .nil)) with
    | some d => endsHard d
    | none => false

/-- The column after printing `s`, starting at `col` (text may contain newlines). -/
def colAfter (col : Int) (s : String) : Int :=
  match s.splitOn "\n" with
  | [one] => col + one.length
  | lines => (lines.getLast!).length

/-- Remove trailing hard breaks from a document: the parent's own break will end the line
at the parent's indentation, so the child's break would only add a blank line (or leave the
next token at the child's indentation). -/
partial def dropTrailingLine : Doc → Doc
  | .line _ => .nil
  | .nil => .nil
  | .txt s => .txt s
  | .nest n d =>
    match dropTrailingLine d with
    | .nil => .nil
    | d => .nest n d
  | .align d =>
    match dropTrailingLine d with
    | .nil => .nil
    | d => .align d
  | .atCol d =>
    match dropTrailingLine d with
    | .nil => .nil
    | d => .atCol d
  | .atIndent n d =>
    match dropTrailingLine d with
    | .nil => .nil
    | d => .atIndent n d
  | .group d =>
    match dropTrailingLine d with
    | .nil => .nil
    | d => .group d
  | .cat ds =>
    let rec fix (a : Array Doc) : Array Doc :=
      if a.isEmpty then a
      else
        match dropTrailingLine a.back! with
        | .nil => fix a.pop
        | d => a.set! (a.size - 1) d
    .cat (fix ds)

end Doc

open Doc

/-- A document, the indentation of its line, and whether it is flat. -/
structure Cmd where
  indent : Int
  flat : Bool
  doc : Doc

/-- Does the flat rendering of these commands fit in `w` columns? A break in non-flat
mode ends the measurement (`true`: it fits up to there). -/
partial def fits (w : Int) : List Cmd → Bool
  | [] => true
  | c :: rest =>
    match c.doc with
    | .nil => fits w rest
    | .txt s =>
      if s.contains '\n' then true
      else if w - s.length < 0 then false
      else fits (w - s.length) rest
    | .cat ds => fits w (ds.toList.map (fun d => { c with doc := d }) ++ rest)
    | .nest _ d => fits w ({ c with doc := d } :: rest)
    | .align d => fits w ({ c with doc := d } :: rest)
    | .atCol d => fits w ({ c with doc := d } :: rest)
    | .atIndent _ d => fits w ({ c with doc := d } :: rest)
    | .group d => fits w ({ c with flat := true, doc := d } :: rest)
    | .line hard =>
      -- a hard break ends the line the group is measured on
      if hard then true
      else if c.flat then (if w <= 0 then false else fits (w - 1) rest) else true

/-- Render a document at most `width` columns wide (text with no break point in it may
be longer).

A `nest n` is relative to the **indentation of the line it starts on**, not to the
column: a `match` in `def f := match x with` puts its alternatives at 2, and the same
`match` on a line already indented by 2 puts them at 4. That is the house layout, and it
is what the parser's `colGe` rules accept. -/
partial def render (width : Nat) (d : Doc) : String :=
  let rec go (out : String) (col lineIndent : Int) (empty : Bool) : List Cmd → String
    | [] => out
    | c :: rest =>
      match c.doc with
      | .nil => go out col lineIndent empty rest
      | .txt s =>
        -- a token may itself end a line (a multi-line block comment)
        let empty := if s.isEmpty then empty else s.endsWith "\n"
        go (out ++ s) (Doc.colAfter col s) lineIndent empty rest
      | .cat ds => go out col lineIndent empty (ds.toList.map (fun d => { c with doc := d }) ++ rest)
      | .nest n d => go out col lineIndent empty ({ c with indent := lineIndent + n, doc := d } :: rest)
      | .align d =>
        let ind := if col == lineIndent then col else lineIndent + 2
        go out col lineIndent empty ({ c with indent := ind, doc := d } :: rest)
      | .atCol d =>
        -- the construct's lines are indented at the column the construct starts at
        -- (`col` may be past the line's indentation: the line is not empty)
        go out col col empty ({ c with indent := col, doc := d } :: rest)
      | .atIndent n d =>
        go out col lineIndent empty ({ c with indent := n, doc := d } :: rest)
      | .group d =>
        let flat := fits (Int.ofNat width - col) ({ c with flat := true, doc := d } :: rest)
        go out col lineIndent empty ({ c with flat, doc := d } :: rest)
      | .line hard =>
        if hard || !c.flat then
          let ind := if c.indent < 0 then 0 else c.indent
          -- nothing on this line yet: the break is already taken (a comment ends its line,
          -- then the layout asks for one as well)
          if empty then go out col lineIndent empty rest
          else go (out ++ "\n" ++ String.ofList (List.replicate ind.toNat ' ')) ind ind true rest
        else if empty then go out col lineIndent empty rest
        else go (out ++ " ") (col + 1) lineIndent false rest
  go "" 0 0 true [{ indent := 0, flat := false, doc := d }]

/-! ### Chunks: tokens, and the spacing the grammar asks for

A node is printed by walking its `ParserDescr` against its children. Each item becomes a
`text` chunk; the space between two of them follows the declared spelling (`" + "`,
`"!"`, from `syntax`/`notation`) when there is one, and otherwise the rules the
infoview's printer uses: keywords are separated, nothing goes inside brackets or before
a `,`/`;`, and `noWs` glues. `brk`/`nest` chunks are layout: a break after `:=` or
`with`, and the nesting of what follows. -/

inductive Chunk where
  /-- a token (or a whole child), with the source range it came from -/
  | text (doc : Doc) (first last : Option Char) (raw : Option String) (sep : Bool := false)
      (start stop : Nat := 0)
  | brk (hard : Bool)
  /-- nest what follows in this node (a negative number dedents) -/
  | nest (n : Int)
  /-- indent what follows like its construct (`match`'s alternatives, `by`'s tactics) -/
  | align
  /-- indent what follows at its current column (`calc`'s steps) -/
  | atCol
  /-- indent what follows at an absolute column (`deriving`, `mutual`'s `end`) -/
  | atIndent (n : Int)
  /-- no space before the next token (`noWs`) -/
  | glue
  /-- a comment, and whether it starts on the same source line as the token before it
  (then it stays on that line, before the break that follows) -/
  | comment (s : String) (trailing : Bool)

def mkChunk (d : Doc) (raw : Option String) (sep : Bool := false) (start stop : Nat := 0) : Chunk :=
  .text d d.first? d.last? raw sep start stop

/-- Identifier and keyword characters (Greek letters and subscripts too). -/
def identish (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || (c.val ≥ 0x370 && c.val < 0x400) ||
  (c.val ≥ 0x2080 && c.val < 0x209d)

def endsWithWs (s : String) : Bool := s.toList.getLast?.any (·.isWhitespace)

def startsWithWs (s : String) : Bool := s.toList.head?.any (·.isWhitespace)

/-- Is a space needed between two chunks? (The rules of `Core/Pretty.lean`'s
`needSpace`.) -/
def needSpace (a b : Chunk) : Bool :=
  match a, b with
  | .text _ _ al ar asep _ astop, .text _ bf _ br bsep bstart _ =>
    match al, bf with
    | some x, some y =>
      if ar.any endsWithWs then false
      else if br.any startsWithWs then false
      else if bsep then false
      else if asep || x == ',' || x == ';' then true
      else if "([{⟨".toList.contains x || ")]}⟩,;".toList.contains y then false
      -- tokens that were written together stay together (`!b`, `nat_ring! m` keeps its
      -- space: an identifier may end in `!`)
      else if astop > 0 && bstart > 0 then astop != bstart
      else if !identish x && !identish y then true
      else if ar.isSome && !identish x then false
      else if br.isSome && !identish y then false
      else true
    | _, _ => false
  | _, _ => false

/-- Move a comment that was written at the end of a line in front of the break the layout
put there, so it stays there. -/
def attachTrailing : List Chunk → List Chunk
  | .brk h :: .comment s true :: rest => .comment s true :: .brk h :: attachTrailing rest
  | c :: rest => c :: attachTrailing rest
  | [] => []

def commentsToText : List Chunk → List Chunk
  | .comment s _ :: rest => mkChunk (.txt s) none :: commentsToText rest
  | c :: rest => c :: commentsToText rest
  | [] => []

/-- Trim the declared spelling of the first token of a node: the spaces at its end are the
parent's business. -/
def trimFirst : List Chunk → List Chunk
  | [] => []
  | c :: rest =>
    match c with
    | .text _ _ _ (some r) _ start stop =>
      let t := String.ofList (r.toList.dropWhile (·.isWhitespace))
      mkChunk (.txt t) (some t) (start := start) (stop := stop) :: rest
    -- the first token has no declared spelling: nothing to trim
    | .text .. => c :: rest
    | _ => c :: trimFirst rest

/-- … and of the last token of a node. -/
def trimLast : List Chunk → List Chunk
  | [] => []
  | c :: rest =>
    match trimLast rest with
    | [] =>
      match c with
      | .text _ _ _ (some r) _ start stop =>
        let t := String.ofList (r.toList.reverse.dropWhile (·.isWhitespace)).reverse
        [mkChunk (.txt t) (some t) (start := start) (stop := stop)]
      | _ => [c]
    | rest' => c :: rest'

/-- Join chunks: the tokens with their spacing, the breaks and nests as they come. -/
partial def joinChunks (cs : List Chunk) : Doc :=
  let cs := trimLast (trimFirst (commentsToText (attachTrailing cs)))
  let endsHard? : Option Chunk → Bool
    | some (.text d ..) => d.endsHard
    | _ => false
  let rec go (cs : List Chunk) (prev : Option Chunk) (glue : Bool) (out : Array Doc) : Doc :=
    match cs with
    | [] => .cat out
    | .glue :: rest => go rest prev true out
    | .brk h :: rest =>
      -- a child whose last token carried a trailing comment already ended its line:
      -- drop that break and take this one, at the parent's indentation
      let out :=
        if endsHard? prev then
          match out.back? with
          | some d => (out.pop).push d.dropTrailingLine
          | none => out
        else out
      let rest := rest.dropWhile (fun c => c matches .brk _)
      go rest none true (out.push (.line h))
    | .nest n :: rest => .cat (out.push (.nest n (go rest prev glue #[])))
    | .align :: rest => .cat (out.push (.align (go rest prev glue #[])))
    | .atCol :: rest => .cat (out.push (.atCol (go rest prev glue #[])))
    | .atIndent n :: rest => .cat (out.push (.atIndent n (go rest prev glue #[])))
    -- (comments are turned into text before the loop; this keeps the match total)
    | .comment s _ :: rest => go (mkChunk (.txt s) none :: rest) prev glue out
    | c@(.text ..) :: rest =>
      let sp := match prev with
        | some p => !(endsHard? (some p)) && !glue && needSpace p c
        | none => false
      let out := if sp then out.push (.txt " ") else out
      let d := match c with | .text d .. => d | _ => .nil
      go rest (some c) false (out.push d)
  go cs none false #[]

/-! ### The syntax table -/

/-- How a syntax kind formats: its rule (see `PPFormat`), from the parser tables. -/
def formatsOf (s : CommandState ZeroOneMany) : Std.HashMap Name PPFormat :=
  let m := s.tables.cats.fold (init := ({} : Std.HashMap Name PPFormat)) fun m c cat =>
    let m := cat.leading.foldl (init := m) fun m lp =>
      let raw := s.rawAtoms.getD lp.kind #[]
      m.insert lp.kind { cat := c, leading := true, prec := lp.prec, p := lp.p, raw := raw }
    cat.trailing.foldl (init := m) fun m tp =>
      let raw := s.rawAtoms.getD tp.kind #[]
      m.insert tp.kind { cat := c, leading := false, prec := tp.prec, lhsPrec := tp.lhsPrec, p := tp.p, raw := raw }
  -- the import header is not a category rule (13u), so it has no table entry of its own
  m.insert "command.import" { cat := "command", leading := true, prec := maxPrec, p := Builtin.seqs ["import", ParserDescr.ident] }

/-! ### Layout: where the breaks go

The parser's layout rules are relative columns (`colGt`/`colGe`), so a reprint that keeps
blocks at their construct's indent re-parses the same way: `match`'s alternatives at the
`match` line's indent + 2, `by`'s tactics likewise, a `let`'s body at the `let`'s. -/

/-- Chunks to insert after the atom `tok` of a node of kind `kind`. -/
def layoutAfter (kind : Name) (tok : String) : List Chunk :=
  match kind, tok with
  | "command.def", ":=" => [.nest 2, .brk false]
  | "term.fun", "=>" | "term.fun", "↦" => [.nest 2, .brk false]
  | "match.alt", "=>" => [.nest 2, .brk false]
  -- the first `calc` step follows the keyword on its line; the rest line up under it
  -- (a space of its own: the step's column is the alignment, whether or not the generic
  -- spacing would have put one there)
  | "term.calc", "calc" => [.glue, mkChunk (.txt " ") (some " "), .atCol]
  -- a step's proof stays on its relation's line unless the step is too long for one
  | "calc.step", ":=" => [.brk false]
  -- a `let` starts a line: the parser remembers its column (`withPosition`) for the
  -- terms after it, so a `let` in the middle of a line would forbid the continuation
  -- lines (of the `let`'s own body) to its left
  | "term.let", ";" | "term.letPair", ";" | "term.letUnit", ";"
  | "term.letPat", ";" => [.brk true]
  | _, _ => []

/-- Chunks to insert before the atom `tok` of a node of kind `kind`. -/
def layoutBefore (kind : Name) (tok : String) : List Chunk :=
  match kind, tok with
  | "command.mutual", "end" => [.atIndent 0, .brk true]
  | "command.inductive", "deriving" | "command.structure", "deriving" | "command.cStruct", "deriving" =>
    [.atIndent 2, .brk true]
  | _, _ => []

/-- Chunks to insert after a child node of kind `child` inside a node of kind `kind`. -/
def layoutAfterNode (_kind _child : Name) : List Chunk := []

/-- Do the items of this descriptor go one per line (alternatives, constructors,
tactics, fields, a `mutual` block's commands)? -/
partial def hardItems : ParserDescr → Bool
  | .node k _ => k == "match.alt" || k == "inductive.ctor" || k == "structure.field" ||
      k == "instance.field" || k.startsWith "command."
  | .cat "tactic" _ | .cat "command" _ => true
  | .seq ps => ps.any hardItems
  | .many p | .many1 p | .optional p | .withPosition p | .withoutPosition p => hardItems p
  | .sepBy p _ _ | .sepBy1 p _ _ => hardItems p
  | .orelse p q => hardItems p || hardItems q
  | _ => false

/-! ### Walking the grammar -/

/-- How many syntax items a descriptor produces (`none`: it depends). -/
partial def itemCount : ParserDescr → Option Nat
  | .seq ps => ps.foldlM (fun n p => (n + ·) <$> itemCount p) 0
  | .withPosition p | .withoutPosition p => itemCount p
  | .orelse p q => do let a ← itemCount p; let b ← itemCount q; if a == b then some a else none
  | .colGt | .colGe | .noWs | .checkPrec _ => some 0
  | _ => some 1

/-- The precedence of the term that ends a descriptor, if it ends in one (`fun x => b`
ends in `term 0`: open to the right). -/
partial def lastCatPrec : ParserDescr → Option Nat
  | .cat "term" p => some p
  | .seq ps => (ps.toList.reverse.find? (itemCount · != some 0)).bind lastCatPrec
  | .withPosition p | .withoutPosition p | .many p | .many1 p | .optional p => lastCatPrec p
  | .sepBy p _ _ | .sepBy1 p _ _ => lastCatPrec p
  | .orelse p q => match lastCatPrec p, lastCatPrec q with
    | some a, some b => some (min a b)
    | a, b => a <|> b
  | _ => none

def effPrec (f : PPFormat) : Nat := match lastCatPrec f.p with
  | some q => min f.prec q
  | none => f.prec

def rawOf (f : PPFormat) (tok : String) : Option String :=
  f.raw.find? fun r =>
    String.ofList ((r.toList.dropWhile (·.isWhitespace)).reverse.dropWhile (·.isWhitespace)).reverse == tok

/-- What the printer needs: the grammar of every kind, and the source (for the text of
literals and for the comments between tokens). -/
structure Ctx where
  fmts : Std.HashMap Name PPFormat
  src : Array Char
  /-- the comments that go on their own line before the leaf that starts at this offset -/
  comments : Std.HashMap Nat (Array String) := {}
  /-- the comments written at the end of the line of the leaf that stops at this offset
  (after its token) -/
  trailing : Std.HashMap Nat (Array String) := {}

abbrev EM := Except String

/-- Where two s-expressions first differ, with a window around it (for `--explain`). -/
def kDiff (a b : String) : String :=
  let al := a.toList
  let bl := b.toList
  let rec first (i : Nat) : Nat → List Char → List Char → Nat
    | 0, _, _ => i
    | _, [], _ | _, _, [] => i
    | n + 1, x :: xs, y :: ys => if x == y then first (i + 1) n xs ys else i
  let i := first 0 (max al.length bl.length) al bl
  let win (l : List Char) : String := String.ofList (l.drop (i - min i 60) |>.take 160)
  s!"\n-- original: …{win al}…\n-- reprint:  …{win bl}…"

/-- Drop trailing whitespace. -/
def trimRight (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (·.isWhitespace)).reverse

/-- The source text of a leaf (its original spelling: `0x3F` stays hex, a string keeps
its escapes), or a fallback when there is no range. -/
def leafText (ctx : Ctx) (s : Syntax) : String :=
  let i := s.info
  if !i.synthetic && i.stop > i.start && i.stop ≤ ctx.src.size then
    String.ofList (ctx.src.extract i.start i.stop).toList
  else match s with
    | .atom _ v => v
    | .ident _ n => n
    | .node _ "num" #[.atom _ v] => v
    | .node _ "str" #[.atom _ v] => v.quote
    | _ => ""

/-- Does this syntax contain a `let` chain, a `calc`, or a comment? Then a construct that
`withPosition` (a `let`, see `Parser/Builtin.lean`) must not be started in the middle of
a line: its own continuation lines would be left of the column its `colGt` rules saved,
and the reprint would not parse back. So a `def`'s body, an alternative's or a `fun`'s
body is put on its own line in that case. (`calc` aligns its own steps, but starting it
on its own line keeps that alignment at the construct's indent, as the stage docs show.) -/
partial def needsOwnLine (ctx : Ctx) (s : Syntax) : Bool :=
  match s with
  | .atom i _ | .ident i _ => !(ctx.comments.getD i.start #[]).isEmpty
  | .node i k as =>
    k.startsWith "term.let" || k == "term.calc" ||
      !(ctx.comments.getD i.start #[]).isEmpty || as.any (needsOwnLine ctx)
  | _ => false

/-- The chunks for a leaf: the comments in front of it (each on its own line), then the
token with its declared spelling. -/
def leafChunks (ctx : Ctx) (s : Syntax) (raw : Option String) : Array Chunk := Id.run do
  let mut out : Array Chunk := #[]
  for c in ctx.comments.getD s.info.start #[] do
    out := out.push (.brk true) |>.push (.comment c false)
  if !out.isEmpty then out := out.push (.brk true)
  out := out.push (mkChunk (.txt (raw.getD (leafText ctx s))) raw (start := s.info.start) (stop := s.info.stop))
  -- a comment written after this token, on its line: it stays there, then the line ends
  for c in ctx.trailing.getD s.info.stop #[] do
    out := out.push (.comment c true) |>.push (.brk true)
  out

/-- Insert layout chunks right after the token of a leaf's chunks. A trailing comment
comes after the token, so layout that must surround every line of the construct (the
`calc` alignment) has to go between the two. -/
def insertAfterToken (cs extra : Array Chunk) : Array Chunk := Id.run do
  let mut out : Array Chunk := #[]
  let mut done := false
  for c in cs do
    out := out.push c
    if !done && c matches .text .. then
      out := out ++ extra
      done := true
  pure out

/-- Insert the layout that follows an atom (`nest` then a break) before the break that the
trailing comment already put there, so the comment stays on the token's line and the break
it ends takes the new indentation. The atom's own break is not added again. -/
def insertLayoutAfterToken (cs after : Array Chunk) : Array Chunk := Id.run do
  let mut commentAt : Option Nat := none
  for (c, i) in cs.toList.zipIdx do
    if commentAt.isNone && (c matches .comment _ true) then commentAt := some i
  let some ci := commentAt | return cs ++ after
  let extra := after.filter fun c => !(c matches .brk _)
  if extra.isEmpty then return cs
  let mut out : Array Chunk := #[]
  let mut done := false
  for (c, i) in cs.toList.zipIdx do
    if !done && i > ci && (c matches .brk _) then
      out := out ++ extra
      done := true
    out := out.push c
  if done then out else out ++ extra

/-- `$x` or `$x:cat` inside a quotation (both antiquot shapes share the kind
`antiquot`, so the grammar in the table is only one of them). -/
def antiquotChunks (ctx : Ctx) (s : Syntax) : Array Chunk :=
  match s with
  | .node _ "antiquot" args =>
    match args.toList with
    | [_, x] => #[mkChunk (.txt "$") none, .glue] ++ leafChunks ctx x none
    | [_, x, _, c] =>
      (#[mkChunk (.txt "$") none, .glue] ++ leafChunks ctx x none) ++
        #[.glue, mkChunk (.txt ":") none, .glue] ++ leafChunks ctx c none
    | _ => leafChunks ctx s none
  | _ => leafChunks ctx s none

mutual

partial def fmtNode (ctx : Ctx) (s : Syntax) (cat : Name) (_prec : Nat) : EM Doc := do
  match s with
  | .missing => throw "missing syntax"
  | .atom .. | .ident .. => pure (.group (joinChunks (leafChunks ctx s none).toList))
  | .node _ "null" _ => throw "a `null` node where a node was expected"
  | .node _ "antiquot" _ => pure (.group (joinChunks (antiquotChunks ctx s).toList))
  | .node _ k args =>
    let some f := ctx.fmts[k]? | throw s!"no grammar for the syntax kind {k}"
    -- no parentheses are added or dropped: a `term.paren` node is the author's, and a
    -- node printed at the position it was parsed at needs no more (verification would
    -- catch it if it did)
    if f.leading then
      let (cs, j) ← walk ctx cat k f args 0 f.p
      if j != args.size then throw s!"{k}: its children don't fit its grammar"
      let cs := if k == "term.match" || k == "term.by" then #[.align] ++ cs else cs
      pure (.group (joinChunks cs.toList))
    else
      let some lhs := args[0]? | throw s!"{k}: no left-hand side"
      let ld ← fmtNode ctx lhs f.cat f.lhsPrec
      let (cs, j) ← walk ctx cat k f args 1 f.p
      if j != args.size then throw s!"{k}: its children don't fit its grammar"
      pure (.group (joinChunks ((#[mkChunk ld none] ++ cs).toList)))

/-- Walk a descriptor over the children `args` from `i`: the chunks, and the next child. -/
partial def walk (ctx : Ctx) (cat : Name) (kind : Name) (f : PPFormat) (args : Array Syntax)
    (i : Nat) (d : ParserDescr) : EM (Array Chunk × Nat) := do
  match d with
  | .atom tok | .nonReserved tok =>
    match args[i]? with
    | some a@(.atom _ v) =>
      if v != tok then throw s!"{kind}: expected '{tok}', found '{v}'"
      let cs := leafChunks ctx a (rawOf f tok)
      let after :=
        if (kind == "command.def" && tok == ":=") || (kind == "match.alt" && tok == "=>") ||
            (kind == "term.fun" && (tok == "=>" || tok == "↦")) ||
            (kind.startsWith "term.let" && tok == ";") then
          match args[i + 1]? with
          | some body => if needsOwnLine ctx body then
              (layoutAfter kind tok).map fun c => match c with
                | .brk _ => .brk true
                | c => c
            else layoutAfter kind tok
          | none => layoutAfter kind tok
        else layoutAfter kind tok
      -- a `calc`'s alignment has to enclose its trailing comment as well; for the
      -- other atoms a trailing comment keeps the layout's break (at its new indent)
      let cs := if kind == "term.calc" && tok == "calc"
        then insertAfterToken cs after.toArray
        else insertLayoutAfterToken cs after.toArray
      pure ((layoutBefore kind tok).toArray ++ cs, i + 1)
    | _ => throw s!"{kind}: expected '{tok}'"
  | .ident =>
    match args[i]? with
    | some a@(.ident ..) => pure (leafChunks ctx a none, i + 1)
    | some a@(.node _ "antiquot" _) => pure (antiquotChunks ctx a, i + 1)
    | _ => throw s!"{kind}: expected an identifier"
  | .num =>
    match args[i]? with
    | some a@(.node _ "num" _) => pure (leafChunks ctx a none, i + 1)
    | _ => throw s!"{kind}: expected a numeral"
  | .str =>
    match args[i]? with
    | some a@(.node _ "str" _) => pure (leafChunks ctx a none, i + 1)
    | _ => throw s!"{kind}: expected a string"
  | .cat c p =>
    match args[i]? with
    | some a => do
      let d ← fmtNode ctx a c p
      pure (#[mkChunk d none (start := a.info.start) (stop := a.info.stop)], i + 1)
    | none => throw s!"{kind}: missing a {c}"
  | .seq ps =>
    let mut acc : Array Chunk := #[]
    let mut j := i
    for p in ps do
      let (xs, j') ← walk ctx cat kind f args j p
      acc := acc ++ xs
      j := j'
    pure (acc, j)
  | .withPosition p | .withoutPosition p => walk ctx cat kind f args i p
  | .colGt | .colGe | .checkPrec _ => pure (#[], i)
  | .noWs => pure (#[.glue], i)
  | .orelse p q =>
    match walk ctx cat kind f args i p with
    | .ok r => pure r
    | .error e1 => match walk ctx cat kind f args i q with
      | .ok r => pure r
      | .error e2 => throw s!"{e1} / {e2}"
  | .node k p =>
    match args[i]? with
    | some (.node _ k' as) =>
      if k != k' then throw s!"{kind}: expected a {k}, found a {k'}"
      let (cs, j) ← walk ctx cat k f as 0 p
      if j != as.size then throw s!"{kind}: a {k} doesn't fit its grammar"
      -- the child's layout nests are its own (they must not reach the next sibling),
      -- and a line of its own (an alternative, a constructor, a field)
      pure (#[mkChunk (.group (joinChunks cs.toList)) none (start := (args[i]!).info.start)
        (stop := (args[i]!).info.stop)] ++ (layoutAfterNode kind k).toArray, i + 1)
    | _ => throw s!"{kind}: expected a {k}"
  | .many p | .many1 p =>
    match args[i]? with
    | some (.node _ "null" es) =>
      if d matches .many1 _ && es.isEmpty then throw s!"{kind}: expected one more item"
      let hard := hardItems p
      -- `calc`'s first step stays on the keyword's line (its alignment is an `atCol`
      -- from the keyword); the rest go one per line under it
      let isCalc := kind == "term.calc"
      -- `match` and `by` align their own lines; other hard item lists (constructors,
      -- fields, mutual members) are one block indented by two, so the nest must end with
      -- the list and not reach the `deriving`/`end` that follows it
      let aligned := kind == "term.match" || kind == "term.by" || isCalc
      if hard && !aligned && !es.isEmpty then
        let mut cs : Array Chunk := #[]
        for e in es do
          cs := cs.push (.brk true)
          cs := cs ++ (← iter ctx cat kind f p e)
        pure (#[mkChunk (.nest 2 (joinChunks cs.toList)) none], i + 1)
      else
        let mut acc : Array Chunk := #[]
        for (e, k) in es.toList.zipIdx do
          if isCalc then
            if k > 0 then acc := acc.push (.brk true)
          else if hard then acc := acc.push (.brk true)
          acc := acc ++ (← iter ctx cat kind f p e)
        pure (acc, i + 1)
    | _ => throw s!"{kind}: expected a list"
  | .optional p =>
    match args[i]? with
    | some (.node _ "null" es) =>
      if es.isEmpty then
        -- a `let` without a `;` still puts its body on its own line; otherwise the body
        -- would be read as one more argument of the value (`let r := x s f r`)
        if kind.startsWith "term.let" && (match p with | .atom ";" => true | _ => false) then
          pure (#[.brk true], i + 1)
        else pure (#[], i + 1)
      else
        let (xs, j) ← walk ctx cat kind f es 0 p
        if j != es.size then throw s!"{kind}: an optional part doesn't fit"
        pure (xs, i + 1)
    | _ => throw s!"{kind}: expected an optional part"
  | .sepBy p sep _ | .sepBy1 p sep _ =>
    match args[i]? with
    | some (.node _ "null" es) =>
      if d matches .sepBy1 .. && es.isEmpty then throw s!"{kind}: expected one more item"
      -- (breaking a separated list at its separators is only useful where the
      -- separators are data, as in a tuple: in a binder list it would break the header)
      let breaks := kind == "term.tuple" || kind == "term.anon"
      let mut acc : Array Chunk := #[]
      for (e, k) in es.toList.zipIdx do
        if k % 2 == 1 then
          unless e matches .atom .. do throw s!"{kind}: expected a separator"
          acc := acc.push (mkChunk (.txt sep) none (sep := true))
          if breaks then acc := acc.push (.brk false)
        else
          let xs ← iter ctx cat kind f p e
          acc := acc ++ xs
      pure (acc, i + 1)
    | _ => throw s!"{kind}: expected a list"

/-- One iteration of `many`/`sepBy`: a single item stays as it is, several are a `null`
node (`packItems`). -/
partial def iter (ctx : Ctx) (cat : Name) (kind : Name) (f : PPFormat) (p : ParserDescr)
    (e : Syntax) : EM (Array Chunk) := do
  let whole (xs : Array Syntax) : EM (Array Chunk) := do
    let (ps, j) ← walk ctx cat kind f xs 0 p
    if j != xs.size then throw s!"{kind}: an item doesn't fit its grammar"
    pure ps
  match itemCount p with
  | some 1 => whole #[e]
  | some _ => match e with
    | .node _ "null" xs => whole xs
    | _ => throw s!"{kind}: expected a list of items"
  | none =>
    match whole #[e] with
    | .ok r => pure r
    | .error _ => match e with
      | .node _ "null" xs => whole xs
      | _ => throw s!"{kind}: an item doesn't fit its grammar"

end

/-! ### Comments, from the source between the leaves -/

/-- The leaves of a command, in source order: atoms and identifiers, and the `num`/`str`
nodes (whose range covers the whole literal). -/
partial def leafSpans (s : Syntax) (acc : Array (Nat × Nat) := #[]) : Array (Nat × Nat) :=
  match s with
  | .atom i _ | .ident i _ => acc.push (i.start, i.stop)
  | .node i "num" _ | .node i "str" _ => acc.push (i.start, i.stop)
  | .node _ _ as => as.foldl (fun acc a => leafSpans a acc) acc
  | _ => acc

/-- The comments in `[lo, hi)`, with whether each starts on the same line as `lo`
(the end of the token before it). Every non-whitespace run must be a comment. -/
partial def commentsIn (src : Array Char) (lo hi : Nat) : EM (Array (String × Bool)) := do
  let mut out : Array (String × Bool) := #[]
  let mut i := lo
  while i < hi do
    let c := src[i]!
    if c.isWhitespace then i := i + 1
    else if c == '-' && src[i + 1]? == some '-' then
      let mut j := i + 2
      while j < hi && src[j]! != '\n' do j := j + 1
      let text := trimRight (String.ofList (src.extract i j).toList)
      out := out.push (text, !(src.extract lo i).toList.contains '\n')
      i := j
    else if c == '/' && src[i + 1]? == some '-' then
      let mut j := i + 2
      let mut depth := 1
      while j < hi && depth > 0 do
        if src[j]? == some '/' && src[j + 1]? == some '-' then depth := depth + 1; j := j + 2
        else if src[j]? == some '-' && src[j + 1]? == some '/' then depth := depth - 1; j := j + 2
        else j := j + 1
      if depth != 0 then throw "an unterminated block comment inside a command"
      let text := trimRight (String.ofList (src.extract i j).toList)
      out := out.push (text, !(src.extract lo i).toList.contains '\n')
      i := j
    else throw s!"something between two tokens that is not a comment (offset {i})"
  pure out

/-- The comments of `cmd`: those on their own line, by the start offset of the leaf they
come before; and those at the end of a token's line, by that token's stop offset. -/
structure Comments where
  before : Std.HashMap Nat (Array String) := {}
  trailing : Std.HashMap Nat (Array String) := {}

def commentsOf (src : Array Char) (cmd : Syntax) : EM Comments := do
  let spans := leafSpans cmd
  let mut c : Comments := {}
  let mut prev := cmd.info.start
  for (start, stop) in spans do
    if start > prev then
      let cs ← commentsIn src prev start
      match cs.toList with
      | (first, true) :: rest =>
        let before := if rest.isEmpty then c.before else c.before.insert start (rest.map (·.1)).toArray
        c := { before, trailing := c.trailing.insert prev (c.trailing.getD prev #[] |>.push first) }
      | cs => if !cs.isEmpty then c := { c with before := c.before.insert start (cs.map (·.1)).toArray }
    prev := max prev stop
  pure c

/-! ### Formatting a command -/

/-- The text of a command, reprinted from its tree (comments included). -/
def formatCommand (tables : Std.HashMap Name PPFormat) (src : Array Char) (cmd : Syntax)
    (width : Nat := 100) : EM String := do
  let comments ← commentsOf src cmd
  let ctx : Ctx := { fmts := tables, src, comments := comments.before, trailing := comments.trailing }
  let doc ← fmtNode ctx cmd "command" 0
  pure (render width doc)

/-! ### Running the Wiz formatter

`lib/Fmt.wiz` is the same algorithm above `Elab.HostM`. `prepareWiz` compiles it from a
state that has `import Fmt`; `formatCommandWiz` encodes the parser rules, the source and
the position-annotated syntax, runs `Fmt.driver`, and reads back the `Option String`.
The Lean `formatCommand` stays as the reference oracle: the `=fmt` group's Wiz cases
compare the two on the corpus, so a divergence is a test failure rather than a silent
change. -/

structure WizFmt where
  code : Wiz.Code
  /-- declarations on the formatter's call graph that could not be erased; a reached one
  is `Prim.unreachable` at runtime, so the test/prepare surfaces them by name -/
  failed : List (Name × String) := []

/-- Compile the Wiz formatter from a state whose globals include `import Fmt`. -/
def prepareWiz (s : CommandState ZeroOneMany) : Except String WizFmt := do
  match Wiz.compileReachableE s.globals s.builtins ["Fmt.driver"] (externImpls := false) with
  | .error e => throw s!"cannot compile Fmt.driver: {e}"
  | .ok (code, failed) =>
    -- a declaration with neither a value nor an impl (`eraseDecl`'s `none` branch) is
    -- erased as `Prim.unreachable` *without* an entry in `failed`; a reached one is the
    -- panic this names, so surface it with the erasure failures
    let noBody := code.toList.filterMap fun (n, e) => match e with
      | .prim .unreachable args => if args.isEmpty then some (n, "no body (erased as unreachable)") else none
      | _ => none
    pure { code, failed := failed ++ noBody }

/-- Format one command with the Wiz implementation. -/
def formatCommandWiz (w : WizFmt) (tables : Std.HashMap Name PPFormat) (src : Array Char)
    (cmd : Syntax) (width : Nat) : Except String String := do
  let formats := Wiz.HostMFfi.encodeFormats tables
  let source := Wiz.HostMFfi.encodeSource (String.ofList src.toList)
  let stx := Wiz.HostMFfi.encodeStx cmd
  -- the FFI values are checked on this side before they cross: a malformed value would
  -- match a constructor the Wiz side does not have, which is an `unreachable` there
  match Wiz.HostMFfi.checkFormats formats with
  | .error e => throw s!"the formats FFI value is malformed: {e}"
  | .ok () => pure ()
  match Wiz.HostMFfi.checkStx stx with
  | .error e => throw s!"the syntax FFI value is malformed: {e}"
  | .ok () => pure ()
  let f := Wiz.run w.code [] (.global "Fmt.driver")
  let f := Wiz.apply w.code f stx
  let f := Wiz.apply w.code f (.nat width)
  let out ← Wiz.HostM.runHostM Wiz.ZeroOneMany w.code formats source f
  match Wiz.HostM.decodeOptionString out with
  | .ok (some text) => pure text
  | .ok none => throw "the Wiz formatter refused this command"
  | .error e => throw s!"the Wiz formatter's result is malformed: {e}"

/-! ### The driver: parse, format, check the reprint, repeat -/

structure Options where
  width : Nat := 100
  /-- print the reprint of a refused command (what it would have been) -/
  explain : Bool := false
  /-- (LSP range formatting) reprint only the commands that lie wholly inside this
  character span; every other command keeps its original text, byte for byte. `none`
  formats the whole file, as `wiz fmt` does. -/
  range : Option (Nat × Nat) := none
  deriving Inhabited

structure Result where
  /-- the formatted file -/
  text : String := ""
  /-- commands kept as they were, with the reason (by line) -/
  refused : Array String := #[]
  /-- the file didn't parse: nothing was formatted -/
  errors : Array String := #[]
  deriving Inhabited

/-- Drop trailing spaces from every line. -/
def stripTrailing (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").map trimRight)

def sliceText (chars : Array Char) (lo hi : Nat) : String :=
  if lo ≥ hi then "" else String.ofList (chars.extract lo (min hi chars.size)).toList

/-- Format a file with a given per-command formatter: parse each command with the tables
in effect at it (imports and `syntax` commands included), reprint it, and keep the
reprint only when it parses back to the same tree. -/
partial def runWithFormat
    (formatOne : Std.HashMap Name PPFormat → Array Char → Syntax → Nat → Except String String)
    (init : CommandState ZeroOneMany) (input : String) (opts : Options := {}) : Result :=
  let chars := input.toList.toArray
  let rec go (s : CommandState ZeroOneMany) (pos prevStop : Nat) (out : String)
      (refused : Array String) : Result :=
    if skipWs chars pos ≥ chars.size then
      -- (LSP range formatting) outside the range every character is kept, trailing
      -- spaces included; a whole-file format still strips them
      let tail := sliceText chars prevStop chars.size
      { text := if opts.range.isSome then out ++ tail else stripTrailing (out ++ tail), refused }
    else match parseCommand chars s.tables pos with
    | .error e => { refused, errors := #[e.render input] }
    | .ok (cmd, stop) =>
      let rawGap := sliceText chars prevStop cmd.info.start
      let gap := if !rawGap.isEmpty && rawGap.toList.getLast! != '\n' then rawGap ++ "\n" else rawGap
      let original := sliceText chars cmd.info.start stop
      let fmts := formatsOf s
      let s' := runFrontend.go input init (chars.extract 0 stop) pos s
      -- (LSP range formatting) a command outside the range keeps its text exactly; the
      -- range's whitespace gaps are not rewritten either
      let wanted := match opts.range with
        | none => true
        | some (lo, hi) => lo ≤ cmd.info.start && stop ≤ hi
      if !wanted then
        go s' stop stop (out ++ rawGap ++ original) refused
      else
        -- the reprint, but only when it parses back to the same tree with these tables
        let checked : Except String String :=
          match formatOne fmts chars cmd opts.width with
          | .error e => .error e
          | .ok text =>
            let fchars := text.toList.toArray
            match parseCommand fchars s.tables 0 with
            | .error e =>
              let (l, c) := lineCol text e.pos
              .error s!"the reprint does not parse at {l + 1}:{c + 1}: {(e.render text).splitOn ": " |>.drop 1 |> ": ".intercalate}"
            | .ok (cmd', stop') =>
              if skipWs fchars stop' != fchars.size then
                let off := skipWs fchars stop'
                let (l, c) := lineCol text off
                Except.error (s!"the reprint does not parse to one command (stops at {l + 1}:{c + 1}, " ++
                  s!"before '{String.ofList (fchars.extract off (min fchars.size (off + 40))).toList}')")
              else
                let k := cmd.toSExpr (atoms := true)
                let k' := cmd'.toSExpr (atoms := true)
                if k' != k then .error s!"the reprint parses to a different tree{kDiff k k'}" else .ok text
        let lineNo := (lineCol input cmd.info.start).1 + 1
        match checked with
        | .error why =>
          let note := match formatOne fmts chars cmd opts.width with
            | .ok text => if opts.explain then s!"\n-- would be:\n{text}" else ""
            | .error e => if opts.explain then s!"\n-- no reprint: {e}" else ""
          go s' stop stop (out ++ gap ++ original) (refused.push s!"line {lineNo}: left as written ({why}){note}")
        | .ok text =>
          -- a range's reprint is trailing-space free on its own: the whole file's
          -- `stripTrailing` would also touch the text outside the range
          let text := if opts.range.isSome then stripTrailing text else text
          go s' stop stop (out ++ gap ++ text) refused
  go init 0 0 "" #[]

/-- Format a file with the Lean reference formatter (`Wiz/Format.lean`'s own walker). -/
def run (init : CommandState ZeroOneMany) (input : String) (opts : Options := {}) : Result :=
  runWithFormat (fun tables src cmd width => formatCommand tables src cmd width) init input opts

/-- Format a file with the Wiz implementation (`lib/Fmt.wiz`), same driver, same checks. -/
def runWiz (w : WizFmt) (init : CommandState ZeroOneMany) (input : String) (opts : Options := {}) : Result :=
  runWithFormat (fun tables src cmd width => formatCommandWiz w tables src cmd width) init input opts

/-! ### `--self-test`: small fixtures that exercise the constructs the formatter lays out

The fixtures are self-contained (the builtin tables only), so this is a quick check that a
change to the formatter did not break `let`, `calc`, tactics, attributes, patterns,
structures, implicit binders, long applications, strings, or comments. `wiz fmt
--self-test` runs them and prints any fixture that is not idempotent or that loses a
comment. -/

structure Fixture where
  name : String
  src : String
  /-- text that must still appear in the reprint (a comment marker, say) -/
  marks : Array String := #[]

def selfTestFixtures : Array Fixture := #[
  { name := "let without a semicolon", src :=
      "def bind (x : Nat) (f : Nat → Nat) : Nat := fun s =>\n  let r := x\n  f r\n" },
  { name := "calc with comments", marks := #["-- chain", "-- middle", "-- last"], src :=
      "infix:50 \" ≤ \" => Nat.le\ninfix:50 \" < \" => Nat.lt\ndef t (a b c : Nat) (h1 : a ≤ b) (h2 : b < c) : a < c :=\n  -- chain\n  calc a ≤ b := h1 -- first\n       -- middle\n       _ < c := h2 -- last\n" },
  { name := "tactic with an argument list", src :=
      "syntax \"simp\" \"[\" term \"]\" : tactic\ndef t (a b : Nat) (h : a = b) : a = b := by\n  simp [h]\n" },
  { name := "attributes", src :=
      "def f : Nat := 1\nattribute [inline] f\nattribute [deriver Foo] d\nlocal attribute [macro term.x] m\n" },
  { name := "match and patterns", src :=
      "inductive T where\n  | a\n  | b (n : Nat) (m : T)\ndef f (t : T) : Nat :=\n  match t with\n  | .a => 0\n  | .b n .a => n\n  | .b n (.b m r) => match n with\n    | 0 => 1\n    | _ => 2\n" },
  { name := "structure, implicit binders, long application", src :=
      "structure P where\n  x : Nat\n  y : Nat\ndef p : P := ⟨1, 2⟩\ndef im {α : Type} [Inhabited α] (x : α) : α := x\ndef long : Nat := Nat.add (Nat.add (Nat.add 1 2) (Nat.add 3 4)) (Nat.add (Nat.add 5 6) (Nat.add 7 8))\n" },
  { name := "string literals are not comments", marks := #["\"a -- not a comment /- nor this -/ b\""], src :=
      "def s : String := \"a -- not a comment /- nor this -/ b\"\n" },
  { name := "comments in odd places", marks := #["-- after let", "-- after value", "-- before body", "-- after body"], src :=
      "def f (x : Nat) : Nat :=\n  let -- after let\n    y := x -- after value\n  -- before body\n  y -- after body\n" }
]

def selfTest : Array String := Id.run do
  let mut bad : Array String := #[]
  for f in selfTestFixtures do
    let init : CommandState ZeroOneMany := {}
    let r := run init f.src {}
    if !r.errors.isEmpty then
      bad := bad.push s!"{f.name}: parse error: {" ".intercalate r.errors.toList}"
    else if !r.refused.isEmpty then
      bad := bad.push s!"{f.name}: refused: {" ".intercalate r.refused.toList}"
    else
      let r2 := run init r.text {}
      if !r2.errors.isEmpty then
        bad := bad.push s!"{f.name}: the reprint does not parse: {" ".intercalate r2.errors.toList}"
      else if !r2.refused.isEmpty then
        bad := bad.push s!"{f.name}: the reprint is refused: {" ".intercalate r2.refused.toList}"
      else if r2.text != r.text then
        bad := bad.push s!"{f.name}: formatting is not idempotent"
      else
        for m in f.marks do
          unless r.text.contains m do bad := bad.push s!"{f.name}: lost the comment {m}"
  bad

end Fmt
end Wiz
