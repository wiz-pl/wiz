#!/usr/bin/env python3
"""scry cs: the fact-table rewrite's two follow-ups, O(1) per node.

    cs-perf2-optpatch.py SRC_DIR

Run after `cs-perf2-factpatch.py`. Two walks survived the rewrite and both are per node:

* **the sibling slot** now walks the parent's child list from its start (`slotFrom`), which
  over a tree is the edge count — but at a node with many children it is O(children²).
  The store's `nextSib` column answers the same question with one hop per child, so the
  slot is a `nextSib` walk from the parent's first child: O(edges) over the file, whatever
  the width of any one node.
* **`storeFits`** asked `Scry.webUtf8Size text` — a full pass over the file — once **per
  node**. The predicate is one bound, so the size is computed once.
"""
import sys

P = []

P.append(("slot helpers", '''/-- The index of node `i` among its parent's children: a walk of that child list only (the
sum over all nodes is the edge count, so the file stays linear). -/
partial def Scry.Cs.slotFrom (i : Nat) : List Scry.NodeId → Nat → Nat
  | .nil, n => n
  | .cons j rest, n => match Nat.beq j.n i with
    | .true => n
    | .false => Scry.Cs.slotFrom i rest (Nat.succ n)
''', '''/-- `Scry.Cs.slotOf`'s walk: hop `nextSib` from `j` until `i` is reached, counting hops.
One hop per child, and the hops over all nodes of a tree are its edge count. -/
partial def Scry.Cs.sibHops (store : Scry.CstStore) (i n : Nat) (j : Option Scry.NodeId) : Nat :=
  match j with
  | .none => n
  | .some k => match Nat.beq k.n i with
    | .true => n
    | .false => Scry.Cs.sibHops store i (Nat.succ n) (Scry.CstStore.nextSiblingOf store k.n)

/-- The index of node `i` among its parent's children (`0` for a root). The walk starts at
the parent's first child (`childOff`/`children`) and follows `nextSib`, which is the
store's own sibling order, so the answer is the child list's index without walking the
list from its start for every node (that was O(children²) at a node with many children,
e.g. a file whose top level is thousands of statements). -/
def Scry.Cs.slotOf (store : Scry.CstStore) (i : Nat) : Nat :=
  match Scry.CstStore.parentOf store i with
  | .none => 0
  | .some p =>
    let kids := U32Array.toList store.children;
    Scry.Cs.sibHops store i 0
      (.some (Scry.nodeId (List.getD kids (UIntN.toNat (U32Array.get store.childOff p.n)) i)))
'''))

P.append(("slot call", '''    let slot := match parent with
      | .none => 0
      | .some pi => Scry.Cs.slotFrom i (Scry.CstStore.childrenOf store pi) 0;
''', '''    let slot := Scry.Cs.slotOf store i;
'''))

P.append(("storeFits", '''/-- Whether the store's byte spans index `text` exactly: it holds one file, that file is
`rel`, and every node's span lies inside the text's UTF-8 length. The AST facts slice the
reader's UTF-16 text by the store's byte spans, which is the same source only under this
condition; a mismatch is reported, never guessed at. -/
def Scry.Cs.storeFits (cst : Scry.CstStore) (rel text : String) : Bool :=
  Bool.and (String.eq (Scry.CstStore.pathName cst 0) rel)
    (List.all (fun i => let sp := Scry.CstStore.spanOf cst i;
        Bool.and (Nat.le sp.start sp.stop) (Nat.le sp.stop (Scry.webUtf8Size text)))
      (Scry.range (Scry.CstStore.nodeCount cst)))
''', '''/-- Whether the store's byte spans index `text` exactly: it holds one file, that file is
`rel`, and every node's span lies inside the text's UTF-8 length. The AST facts slice the
reader's UTF-16 text by the store's byte spans, which is the same source only under this
condition; a mismatch is reported, never guessed at.

The text's UTF-8 length is computed **once**: it used to be `Scry.webUtf8Size text` inside
the per-node predicate, a pass over the whole file per node. -/
def Scry.Cs.storeFits (cst : Scry.CstStore) (rel text : String) : Bool :=
  match String.eq (Scry.CstStore.pathName cst 0) rel with
  | .false => .false
  | .true => do
    let size := Scry.webUtf8Size text;
    List.all (fun i => let sp := Scry.CstStore.spanOf cst i;
        Bool.and (Nat.le sp.start sp.stop) (Nat.le sp.stop size))
      (Scry.range (Scry.CstStore.nodeCount cst))
'''))


def main(argv):
    if len(argv) != 2:
        sys.exit("usage: cs-perf2-optpatch.py SRC_DIR")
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
