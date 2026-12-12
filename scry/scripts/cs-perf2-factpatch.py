#!/usr/bin/env python3
"""cs-perf2: replace per-node column walks in `scry cs --bundle`'s `ast` rows with per-file
tables. Applied to a clean `scry/src/Scry/CsCmd.wiz`; each anchor must occur exactly once
(a silent no-op would leave the O(n^2) in place and the before/after table would lie).

    cs-perf2-factpatch.py SRC_DIR
"""
import sys

P = []

UNIT_TABLE = '''/-- The UTF-16 offset of the character at UTF-8 byte `b`. -/
def Scry.Cs.unitOfByte (text : String) (b : Nat) : Option Nat :=
  Scry.Cs.unitOfByteGo b (String.chars text) 0 0

-- ## The per-file unit table (`--bundle`)

/-- One file's UTF-8 byte → UTF-16 unit layout, as columns read by index: character `k`'s
first byte (`starts`), its UTF-16 offset (`units`) and its UTF-16 width (`widths`, 1 or 2),
plus the text's byte `size`. Built once per file: `Scry.Cs.unitOfByte` walks the text's
characters from the start on **every** call, and the bundle's `ast` rows asked it twice
per parse node (plus re-sliced the whole text per title), so one big file cost
O(nodes × text). The columns are what make it O(nodes + text). -/
structure Scry.Cs.UnitTable where
  starts : U32Array
  units : U32Array
  widths : U32Array
  size : Nat

/-- The table's row for character `k` (`none` past the last character): its first byte, its
UTF-16 offset and its UTF-16 width. -/
def Scry.Cs.unitRow (t : Scry.Cs.UnitTable) (k : Nat) : Option (Nat × Nat × Nat) :=
  match Nat.lt k (U32Array.size t.starts) with
  | .true => .some ((U32Array.get t.starts k).toNat, (U32Array.get t.units k).toNat,
      (U32Array.get t.widths k).toNat)
  | .false => .none

/-- The UTF-16 offset of the character at UTF-8 byte `b`, by binary search over `starts`
(increasing): the last character whose first byte is at or before `b`, and `none` when `b`
is inside that character or past the last one's first byte - `Scry.Cs.unitOfByte`'s
answer in O(log chars) instead of O(chars). -/
def Scry.Cs.unitAtLinear (t : Scry.Cs.UnitTable) (b k : Nat) :
    Nat → Option Nat → Option Nat
  | .zero, best => best
  | .succ m, best =>
    match Scry.Cs.unitRow t k with
    | .none => best
    | .some r => match Nat.le r.1 b with
      | .false => best
      | .true => match Nat.lt b (Nat.add r.1 r.2.2) with
        | .true => .some r.2.1
        | .false => Scry.Cs.unitAtLinear t b (Nat.succ k) m (.some r.2.1)

partial def Scry.Cs.unitAtFrom (t : Scry.Cs.UnitTable) (b : Nat) (lo hi : Nat) :
    Option Nat :=
  match Nat.lt (Nat.add lo 4) hi with
  | .true =>
    let mid := Nat.div (Nat.add lo hi) 2;
    match Scry.Cs.unitRow t mid with
    | .none => .none
    | .some r => match Nat.le r.1 b with
      | .true => Scry.Cs.unitAtFrom t b mid hi
      | .false => Scry.Cs.unitAtFrom t b lo mid
  | .false => Scry.Cs.unitAtLinear t b lo (Nat.sub hi lo) .none

def Scry.Cs.unitAt (t : Scry.Cs.UnitTable) (b : Nat) : Option Nat :=
  Scry.Cs.unitAtFrom t b 0 (U32Array.size t.starts)

/-- The reader's span for a parse node, read from the file's unit table: `some` when both
byte ends land on characters of the text (a non-ASCII byte before the node's end does
not), exactly as `Scry.Cs.nodeSpan` decides. -/
def Scry.Cs.tableSpan (t : Scry.Cs.UnitTable) (sp : Scry.Span) : Option Source.Span :=
  match Scry.Cs.unitAt t sp.start, Scry.Cs.unitAt t sp.stop with
  | .some a, .some b => .some (Source.Span.make a b)
  | _, _ => .none

/-- One pass over a text's characters: `(first byte, UTF-16 offset, UTF-16 width)` per
character, prefix-first, and the byte length. -/
def Scry.Cs.unitRowsGo : List Char → Nat → Nat → List (Nat × Nat × Nat) →
    List (Nat × Nat × Nat) × Nat
  | .nil, bytes, _, out => (List.reverse out, bytes)
  | .cons c rest, bytes, units, out =>
    let n := Scry.webUtf8Len (Char.code c);
    let step := match n with
      | 0 => 1
      | _ => n;
    let w := List.length (EditorModel.unitsOf c);
    Scry.Cs.unitRowsGo rest (Nat.add bytes step) (Nat.add units w)
      (List.cons (bytes, units, w) out)

/-- The unit table of `text` (one pass over its characters). -/
def Scry.Cs.unitTable (text : String) : Scry.Cs.UnitTable :=
  let rows := Scry.Cs.unitRowsGo (String.chars text) 0 0 (.nil : List (Nat × Nat × Nat));
  Scry.Cs.UnitTable.mk
    (U32Array.ofList (List.map (fun r => U32.ofNat r.1) rows.1))
    (U32Array.ofList (List.map (fun r => U32.ofNat r.2.1) rows.1))
    (U32Array.ofList (List.map (fun r => U32.ofNat r.2.2) rows.1))
    rows.2

/-- The first character (in `[lo, hi)`) whose UTF-16 range reaches unit `u`, by binary
search over the non-decreasing `units` column. -/
partial def Scry.Cs.firstUnitIn (t : Scry.Cs.UnitTable) (lo hi : Nat) (u : Nat) : Nat :=
  match Nat.lt (Nat.add lo 1) hi with
  | .false => lo
  | .true =>
    let mid := Nat.div (Nat.add lo hi) 2;
    match Scry.Cs.unitRow t mid with
    | .none => lo
    | .some r => match Nat.le r.2.1 u with
      | .true => Scry.Cs.firstUnitIn t mid hi u
      | .false => Scry.Cs.firstUnitIn t lo mid u

/-- The units of one character's range that land in `[from, to)`. -/
partial def Scry.Cs.unitsOfChar (from to base : Nat) : Nat → List Nat → List Nat
  | .zero, acc => List.reverse acc
  | .succ n, acc =>
    let x := Nat.add base n;
    match Bool.and (Nat.le from x) (Nat.lt x to) with
    | .true => Scry.Cs.unitsOfChar from to base n (List.cons x acc)
    | .false => Scry.Cs.unitsOfChar from to base n acc

/-- The UTF-16 units `[from, to)` of the file, from the unit table starting at character
`k`: one character's range at a time, stopping at the first character that starts at or
after `to`. One span's slice is a few dozen units, so this costs the span's length, not the
text's. -/
partial def Scry.Cs.unitsRangeGo (t : Scry.Cs.UnitTable) (from to k : Nat)
    (acc : List Nat) : List Nat :=
  match Scry.Cs.unitRow t k with
  | .none => List.reverse acc
  | .some r => match Nat.lt to r.2.1 with
    | .true => List.reverse acc
    | .false =>
      Scry.Cs.unitsRangeGo t from to (Nat.succ k)
        (List.append acc (Scry.Cs.unitsOfChar from to r.2.1 r.2.2 (.nil : List Nat)))

/-- The text between two UTF-16 unit offsets, from the unit table. -/
def Scry.Cs.sliceUnits (t : Scry.Cs.UnitTable) (from to : Nat) : String :=
  match Nat.le to from with
  | .true => ""
  | .false => EditorModel.stringOfUnits
      (Scry.Cs.unitsRangeGo t from to (Scry.Cs.firstUnitIn t 0 (U32Array.size t.starts) from)
        (.nil : List Nat))
'''

P.append(("unit table", '''/-- The UTF-16 offset of the character at UTF-8 byte `b`. -/
def Scry.Cs.unitOfByte (text : String) (b : Nat) : Option Nat :=
  Scry.Cs.unitOfByteGo b (String.chars text) 0 0
''', UNIT_TABLE))

PLACES = '''/-- An `ast` fact row for CST node `i`: its `kind` and `title`, its `parent`'s node id
(`""` for the tree's root), its `field` on that arc, its sibling `order` and its `depth`.
`none` when the node's byte span does not land on the reader's text (a non-ASCII byte
before the node's end): the node is left out rather than given a wrong span.

A node whose parent is also left out (its parent's own span is unplaceable, or sits in a
file the reader does not have) gets its parent's id all the same: the reader's tree is
walked from the root by `parent`, so a row whose parent is absent shows up under the root
rather than disappearing, and the row still says which node it belongs to. -/
def Scry.Cs.astFactOf (store : Scry.CstStore) (text fileId : String) (base i : Nat) :
    Option Source.FactRow :=
  match Scry.Cs.nodeSpan text (Scry.CstStore.spanOf store i) with
  | .none => .none
  | .some span =>
    -- A depth past the walk's bound is not 0 (that would sort a deep node to the root
    -- and let the cap drop the skeleton): it keeps its parse order at the deepest slot.
    -- No tree is deeper than the document's node count, and `nodeDepth`'s bound (512) is
    -- far above any real one, so this constant is only a sort key for a broken parse.
    let deep := 1000000;
    let parentOf := Scry.CstStore.parentOf store i;
    let parent := match parentOf with
      | .some p => String.append "n" (Nat.repr (Nat.add base p.n))
      | .none => "";
    let slot := match parentOf with
      | .some p => Scry.Cs.nodeSlot store p.n i
      | .none => 0;
    .some (Source.FactRow.mk "ast" (String.append "n" (Nat.repr (Nat.add base i))) fileId
      span
      [ ("kind", Scry.CstStore.kindName store i)
      , ("title", Scry.Cs.nodeTitle store text i)
      , ("parent", parent)
      , ("field", Scry.CstStore.fieldName store i)
      , ("order", Nat.repr slot)
      , ("depth", Nat.repr (match Scry.Cs.nodeDepth store i with
          | .some d => d
          | .none => deep))
      , ("named", match Scry.CstStore.namedOf store i with
          | .true => "named"
          | .false => "anonymous")
      ])
'''

PLACES_NEW = '''-- ## The per-node columns, built once per file

/-- The per-file place of a node in its parse: its parent, its sibling slot, its depth and
the reader's span of its byte span; `none` when the byte span does not land on the
reader's text (the node is left out rather than given a wrong span).

A node whose parent is also left out (its parent's span is unplaceable, or it sits in a
file the reader does not have) gets its parent's id all the same: the reader's tree is
walked from the root by `parent`, so a row whose parent is absent shows up under the root
rather than disappearing. Its `depth` is `999999`: not 0 (a depth at the cap's sort bound
must not sort the node to the root and let the cap drop the file's skeleton) and distinct
from any real depth. -/
structure Scry.Cs.NodePlace where
  parent : Option Nat
  slot : Nat
  depth : Nat
  span : Source.Span

/-- The index of node `i` among its parent's children: a walk of that child list only (the
sum over all nodes is the edge count, so the file stays linear). -/
partial def Scry.Cs.slotFrom (i : Nat) : List Scry.NodeId → Nat → Nat
  | .nil, n => n
  | .cons j rest, n => match Nat.beq j.n i with
    | .true => n
    | .false => Scry.Cs.slotFrom i rest (Nat.succ n)

/-- The place of node `i`, from the places built so far (in id order) and the file's unit
table. -/
def Scry.Cs.placeOf (store : Scry.CstStore) (t : Scry.Cs.UnitTable)
    (places : List (Option Scry.Cs.NodePlace)) (i : Nat) : Option Scry.Cs.NodePlace :=
  match Scry.Cs.tableSpan t (Scry.CstStore.spanOf store i) with
  | .none => .none
  | .some span =>
    let p := UIntN.toNat (U32Array.get store.parent i);
    let parent : Option Nat := match Nat.beq p 0 with
      | .true => .none
      | .false => .some (Nat.sub p 1);
    let depth := match parent with
      | .none => 0
      | .some pi => match List.getD places pi .none with
        | .some pl => Nat.succ pl.depth
        | .none => 999999;
    let slot := match parent with
      | .none => 0
      | .some pi => Scry.Cs.slotFrom i (Scry.CstStore.childrenOf store pi) 0;
    Scry.Cs.NodePlace.mk parent slot depth span

/-- Every node's place, one pass in id order (tree order: a tree-sitter parse numbers a
parent before all its children, so a parent's entry is already built). -/
partial def Scry.Cs.placesFrom (store : Scry.CstStore) (t : Scry.Cs.UnitTable)
    (n k : Nat) (acc : List (Option Scry.Cs.NodePlace)) : List (Option Scry.Cs.NodePlace) :=
  match Nat.sub n k with
  | 0 => List.reverse acc
  | _ => Scry.Cs.placesFrom store t n (Nat.succ k)
      (List.cons (Scry.Cs.placeOf store t acc k) acc)

/-- The cap's selection, first half: the places at depth `≤ cut`, `none` for the rest. The
caller has chosen `cut` so those are at least `cap` (or `cut` is the deepest level). -/
partial def Scry.Cs.capCut (cut : Nat) :
    List (Option Scry.Cs.NodePlace) → List (Option Scry.Cs.NodePlace)
  | .nil => .nil
  | .cons p rest => match p with
    | .none => List.cons .none (Scry.Cs.capCut cut rest)
    | .some pl => match Nat.le pl.depth cut with
      | .true => List.cons p (Scry.Cs.capCut cut rest)
      | .false => List.cons .none (Scry.Cs.capCut cut rest)

/-- The number of placeable nodes at depth `≤ cut`. -/
def Scry.Cs.depthCount (cut : Nat) (places : List (Option Scry.Cs.NodePlace)) : Nat :=
  List.length (List.filter (fun p => match p with
    | .none => .false
    | .some pl => Nat.le pl.depth cut) places)

/-- The distinct depths at which the places sit, lowest first, each once: the tree's
height, not its node count, and the levels the cap chooses between. -/
def Scry.Cs.depthsOf (places : List (Option Scry.Cs.NodePlace)) : List Nat :=
  List.foldl (fun acc p => match p with
    | .none => acc
    | .some pl => match List.any (Nat.beq pl.depth) acc with
      | .true => acc
      | .false => List.append acc (List.cons pl.depth .nil)) .nil places

/-- The cap's rows for the threshold level `d`: every place below `d` is kept (they all
fit, `room` counts only depth-`d` rows), the first `room` placeable places at `d` in id
order are kept, and every place above is left out. -/
partial def Scry.Cs.capLevel (d room : Nat) :
    List (Option Scry.Cs.NodePlace) → Nat → List (Option Scry.Cs.NodePlace)
  | .nil, r => .nil
  | .cons p rest, r => match p with
    | .none => List.cons .none (Scry.Cs.capLevel d room rest r)
    | .some pl => match Nat.lt pl.depth d, Nat.lt 0 r with
      | .true, _ => List.cons p (Scry.Cs.capLevel d room rest r)
      | .false, .true => List.cons p (Scry.Cs.capLevel d room rest (Nat.sub r 1))
      | .false, .false => List.cons .none (Scry.Cs.capLevel d room rest r)

/-- Walk the depths lowest first until the places at `≤ d` reach `cap`: that level is the
threshold, and the rows below it are all kept. At most one `depthCount` per level. -/
partial def Scry.Cs.capFrom (cap : Nat) :
    List Nat → List (Option Scry.Cs.NodePlace) → List (Option Scry.Cs.NodePlace)
  | .nil, places => Scry.Cs.capCut 0 places
  | .cons d rest, places => match Nat.le cap (Scry.Cs.depthCount d places) with
    | .true =>
      Scry.Cs.capLevel d (Nat.sub cap (Scry.Cs.depthCount (Nat.sub d 1) places)) places
        (Nat.sub cap (Scry.Cs.depthCount (Nat.sub d 1) places))
    | .false => Scry.Cs.capFrom cap rest places

/-- The cap's selection: the placeable rows to keep (`none` for the rest, aligned with
`places`) in the id order `astRowsGo` builds them, and how many placeable rows there are.
The set kept is `insertAstKey`'s (shallowest first, then id), without sorting. -/
def Scry.Cs.capKept (cap : Nat) (places : List (Option Scry.Cs.NodePlace)) :
    List (Option Scry.Cs.NodePlace) × Nat :=
  let seen := Scry.Cs.depthCount 999999 places;
  (Scry.Cs.capFrom cap (Scry.Cs.depthsOf places) places, seen)

/-- The row for node `i` from its place: its `kind` and `title`, its `parent`'s node id
(`""` for the root), its `field` on that arc, its sibling `order` and its `depth`. The
`title` reuses the row's own span and the file's unit table instead of re-slicing the
whole text through a new `EditorModel.index` per node. -/
def Scry.Cs.astFactOfPlaced (store : Scry.CstStore) (t : Scry.Cs.UnitTable) (fileId : String)
    (base i : Nat) (pl : Scry.Cs.NodePlace) : Source.FactRow :=
  let kind := Scry.CstStore.kindName store i;
  let parent := match pl.parent with
    | .some p => String.append "n" (Nat.repr (Nat.add base p))
    | .none => "";
  Source.FactRow.mk "ast" (String.append "n" (Nat.repr (Nat.add base i))) fileId pl.span
    [ ("kind", kind)
    , ("title", Scry.Cs.nodeTitleIn t pl.span kind)
    , ("parent", parent)
    , ("field", Scry.CstStore.fieldName store i)
    , ("order", Nat.repr pl.slot)
    , ("depth", Nat.repr pl.depth)
    , ("named", match Scry.CstStore.namedOf store i with
        | .true => "named"
        | .false => "anonymous")
    ]

/-- A node's title from the file's unit table and a reader span: its kind, plus its text
when its kind holds a value, clipped at 40 units - the answer `Scry.Cs.nodeTitle` gives,
without rebuilding the text's index per node. -/
def Scry.Cs.nodeTitleIn (t : Scry.Cs.UnitTable) (span : Source.Span) (kind : String) : String :=
  let valueKind : Bool := List.any (fun k => String.eq kind k)
    ["identifier", "integer_literal", "real_literal", "string_literal",
     "verbatim_string_literal", "character_literal", "operator", "predefined_type"];
  match valueKind with
  | .false => kind
  | .true =>
    let text := Scry.Cs.sliceUnits t span.start span.stop;
    let clipped := match Nat.le 40 (String.length text) with
      | .true => String.append (String.take 40 text) "..."
      | .false => text;
    match String.eq clipped "" with
    | .true => kind
    | .false => kind ++ " " ++ clipped
'''

SORT_OLD = '''/-- `a` before `b` for the AST cap: shallower first, then the parse's own node order. -/
def Scry.Cs.astKeyBefore (a b : Nat × Nat) : Bool :=
  match Nat.lt a.1 b.1 with
  | .true => .true
  | .false => match Nat.lt b.1 a.1 with
    | .true => .false
    | .false => Nat.lt a.2 b.2

def Scry.Cs.insertAstKey (k : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | .nil => List.cons k .nil
  | .cons x rest => match Scry.Cs.astKeyBefore k x with
    | .true => List.cons k (List.cons x rest)
    | .false => List.cons x (Scry.Cs.insertAstKey k rest)

/-- A node's `depth` as the cap's sort key. `1000000` (a sort key past any real tree's
depth, and what `astFactOf` writes as the row's `depth`) when the 512-level walk gives up:
`none` is not a depth, and reading it as `0` would sort the node to the root and let the
cap drop the file's own skeleton first - the one thing the cap must keep. -/
def Scry.Cs.astDepthOf (store : Scry.CstStore) (i : Nat) : Nat :=
  match Scry.Cs.nodeDepth store i with
  | .some d => d
  | .none => 1000000

/-- `factsOf`'s row builder: each kept node's `ast` row, in the tree's order. -/
partial def Scry.Cs.astRowsGo (store : Scry.CstStore) (text fileId : String) (base : Nat) :
    List (Nat × Nat) → List Source.FactRow
  | .nil => []
  | .cons k rest => match Scry.Cs.astFactOf store text fileId base k.2 with
    | .some r => List.cons r (Scry.Cs.astRowsGo store text fileId base rest)
    | .none => Scry.Cs.astRowsGo store text fileId base rest
'''

SORT_NEW = '''/-- `factsOf`'s row builder over the nodes in id order: each kept node's `ast` row, in the
parse's own order. -/
partial def Scry.Cs.astRowsGo (store : Scry.CstStore) (t : Scry.Cs.UnitTable) (fileId : String)
    (base k : Nat) : List (Option Scry.Cs.NodePlace) → List Source.FactRow
  | .nil => []
  | .cons pl rest => match pl with
    | .some p => List.cons (Scry.Cs.astFactOfPlaced store t fileId base k p)
        (Scry.Cs.astRowsGo store t fileId base (Nat.succ k) rest)
    | .none => Scry.Cs.astRowsGo store t fileId base (Nat.succ k) rest
'''

P.append(("astFactOf", PLACES, PLACES_NEW))
P.append(("astRowsGo", SORT_OLD, SORT_NEW))

P.append(("factsOf", '''/-- The `ast` rows of one file's parse (the infotree's tree): every placeable node,
shallowest first, at most `Scry.Cs.astFactCap`. The second number is how many rows the
cap left out, which the manifest and the run report. -/
def Scry.Cs.factsOf (store : Scry.CstStore) (text fileId : String) (base : Nat) :
    List Source.FactRow × Nat :=
  let keys := List.foldl (fun acc i =>
      match Scry.Cs.astFactOf store text fileId base i with
      | .some _ => Scry.Cs.insertAstKey (Scry.Cs.astDepthOf store i, i) acc
      | .none => acc) (.nil : List (Nat × Nat)) (Scry.range (Scry.CstStore.nodeCount store));
  let rows : List Source.FactRow := Scry.Cs.astRowsGo store text fileId base keys;
  let kept := List.take Scry.Cs.astFactCap rows;
  (kept, Nat.sub (List.length rows) (List.length kept))
''', '''/-- The `ast` rows of one file's parse (the infotree's tree): up to `Scry.Cs.astFactCap`
placeable nodes, shallowest first and, at one depth, in the parse's own order; and how many
placeable rows the cap left out (the manifest and the run report say so).

**The columns are per file, not per node.** The old version asked, for every node, its
span (`unitOfByte` over the whole text, twice), then its depth (`nodeDepth`: one
`parentOf` per ancestor), its slot (`nodeSlot`: a walk of the parent's whole child list)
and its title (`nodeTitle`: `EditorModel.index text` on the whole text, then two more full
scans per end) - and asked the depth again through `astDepthOf`, then inserted the node
into a sorted list. On a file of n nodes that is O(n · (depth + chars) + Σchildren) per
file: a large tree's bundle was superlinear in the tree while the fixpoint after it stayed
linear. Here the text is walked once into a unit table and the nodes once in id order, and
the cap keeps the shallow levels whole and takes the threshold level in id order, so
neither a span, a depth nor a title is recomputed per node and nothing is sorted. -/
def Scry.Cs.factsOf (store : Scry.CstStore) (text fileId : String) (base : Nat) :
    List Source.FactRow × Nat :=
  let t := Scry.Cs.unitTable text;
  let places := Scry.Cs.placesFrom store t (Scry.CstStore.nodeCount store) 0
    (.nil : List (Option Scry.Cs.NodePlace));
  let kept := Scry.Cs.capKept Scry.Cs.astFactCap places;
  let rows := Scry.Cs.astRowsGo store t fileId base 0 kept.1;
  (rows, Nat.sub kept.2 (List.length rows))
'''))


def main(argv):
    if len(argv) != 2:
        sys.exit("usage: cs-perf2-factpatch.py SRC_DIR")
    path = argv[1] + "/Scry/CsCmd.wiz"
    with open(path) as f:
        s = f.read()
    for name, old, new in P:
        if s.count(old) != 1:
            sys.exit(f"{name}: anchor occurs {s.count(old)} times, not once")
        s = s.replace(old, new)
    with open(path, "w") as f:
        f.write(s)
    print("patched", path)


if __name__ == "__main__":
    main(sys.argv)
