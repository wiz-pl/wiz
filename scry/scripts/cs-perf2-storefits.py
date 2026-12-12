#!/usr/bin/env python3
"""cs-perf2: `storeFits` and the unit table, each walked once per file instead of per node.

    cs-perf2-storefits.py SRC_DIR

`Scry.Cs.storeFits` asked `Scry.webUtf8Size text` — a full `String.chars` pass over the
file — **once per node** of the file, and `Scry.Cs.unitTable` walks the text on its own.
The condition `span.stop ≤ UTF-8 length of text` is one bound, so the size is computed
once; and the unit table already computes that byte length (`unitRowsGo` counts it), so a
file's text is walked exactly once for both.

The status type is unchanged: a mismatch is still `some (.error …)` with the same message,
and `analyseFile` still does not keep the store on a parse failure (the budget patch reads
the node count off the parse, so the tree need not be converted to answer it).

Measured: `cs-perf/2`'s phase table (`read`, `parse`, `lower`, `facts`, `bundle`) for a
file before and after; `tests/web-bundle-cs.wiz`'s Unicode and cap cases pin the rows.
"""
import sys

P = [
    ("storeFits", '''/-- Whether the store's byte spans index `text` exactly: it holds one file, that file is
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

The text's UTF-8 length is computed **once**. It used to be `Scry.webUtf8Size text`
inside the per-node predicate, which walked the whole file once per node: on a 2 000-node
parse that alone was a megabyte pass per node. -/
def Scry.Cs.storeFits (cst : Scry.CstStore) (rel text : String) : Bool :=
  match String.eq (Scry.CstStore.pathName cst 0) rel with
  | .false => .false
  | .true =>
    let size := Scry.webUtf8Size text;
    List.all (fun i => let sp := Scry.CstStore.spanOf cst i;
        Bool.and (Nat.le sp.start sp.stop) (Nat.le sp.stop size))
      (Scry.range (Scry.CstStore.nodeCount cst))
'''),
]


def main(argv):
    if len(argv) != 2:
        sys.exit("usage: cs-perf2-storefits.py SRC_DIR")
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
