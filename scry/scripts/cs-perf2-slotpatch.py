#!/usr/bin/env python3
"""cs-perf2: keep `scry cs`'s per-node `ast` columns O(1) per node on a tall parse.

    cs-perf2-slotpatch.py SRC_DIR

`cs-perf2-factpatch.py` replaced the per-node `nodeDepth`/`nodeSlot`/`unitOfByte` walks;
what is left is the sibling slot, which walks the parent's child list up to the node. Over
all nodes that sum is the edge count (linear in a tree), so it is only a problem when a
parent has many children - and a long statement list (thousands of top-level statements,
or thousands of members) is exactly that. The store's `nextSib` column already answers the
same question in O(1): the slot is how many `nextSib` hops from the parent's first child
reach the node. Measured, not assumed: `cs-perf/2`'s phase table shows `facts` per file
after this patch, and the tests compare the slot to the old walk
(`tests/cs-ast-facts.wiz`).
"""
import sys

OLD = '''    let slot := match parent with
      | .none => 0
      | .some pi => Scry.Cs.slotFrom i (Scry.CstStore.childrenOf store pi) 0;
'''

NEW = '''    let slot := Scry.Cs.slotOf store i;
'''

P = [
    ("slot helpers", '''/-- The index of node `i` among its parent's children: a walk of that child list only (the
sum over all nodes is the edge count, so the file stays linear). -/
partial def Scry.Cs.slotFrom (i : Nat) : List Scry.NodeId → Nat → Nat
  | .nil, n => n
  | .cons j rest, n => match Nat.beq j.n i with
    | .true => n
    | .false => Scry.Cs.slotFrom i rest (Nat.succ n)
''', '''/-- The index of node `i` among its parent's children, in O(1)-per-child hops: walk the
`nextSib` chain from the parent's first child (`childOff`/`children`) and count the hops
until `i` is reached. Over every node of one tree that is the edge count exactly, where
walking the child list from its start per node is O(children²) at a node with many
children. -/
partial def Scry.Cs.sibHops (store : Scry.CstStore) (i : Nat) : Nat → Option Scry.NodeId → Nat
  | n, .none => n
  | n, .some j => match Nat.beq j.n i with
    | .true => n
    | .false => Scry.Cs.sibHops store i (Nat.succ n) (Scry.CstStore.nextSiblingOf store j.n)

/-- `i`'s slot among its parent's children (`0` for a root). -/
def Scry.Cs.slotOf (store : Scry.CstStore) (i : Nat) : Nat :=
  match Scry.CstStore.parentOf store i with
  | .none => 0
  | .some p =>
    let kids := U32Array.toList store.children;
    Scry.Cs.sibHops store i 0
      (.some (Scry.nodeId (List.getD kids (UIntN.toNat (U32Array.get store.childOff p.n)) i)))
'''),
    ("slot call", OLD, NEW),
]


def main(argv):
    if len(argv) != 2:
        sys.exit("usage: cs-perf2-slotpatch.py SRC_DIR")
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
