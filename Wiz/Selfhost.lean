import Wiz.Frontend.Frontend
import Wiz.Parser.Builtin
import Wiz.Version

/-!
# The self-hosted toolchain's sources (stage 23e)

The self-hosted programs are one Wiz file each: the `selfhost/*.wiz` sources (their
imports dropped: they are concatenated) — including the parser tables
(`selfhost/Tables.wiz`, a checked-in file generated from the Lean parser's tables by
`scripts/GenSelfhostTables.lean`) and the driver (`selfhost/Cli.wiz`, stage 21 D2-D7:
subcommands, module roots, `-o`, a cache, positioned diagnostics, exit codes) — and a
`main` (`selfhost/Main.wiz`). It is **one program**: the checker role is its
`check --plain` (the output the retired `selfhost/Check.wiz` printed), so there is one
source list, one build and one binary (`checkerFiles`/`checkerSource` alias the compiler's).
The tests (`Tests/Elab.lean`) and grail (`Grail/Selfhost.lean`) both build it from here.
-/

namespace Wiz.Selfhost

open ParserDescr

/-- A Wiz string literal. -/
def wizLit (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c => if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else c.toString) ++ "\""

/-- A grammar descriptor as a Wiz `PD` (`selfhost/Parse.wiz`): sequences become binary. -/
partial def wizPD : ParserDescr → String
  | .atom t => s!"(PD.atom {wizLit t})"
  | .nonReserved t => s!"(PD.nonReserved {wizLit t})"
  | .ident => "PD.ident"
  | .num => "PD.num"
  | .str => "PD.str"
  | .cat c p => s!"(PD.cat {wizLit c} {p})"
  | .seq ps => ps.toList.foldr (fun p acc => if acc == "PD.empty" then wizPD p else s!"(PD.seq {wizPD p} {acc})") "PD.empty"
  | .many p => s!"(PD.many {wizPD p})"
  | .many1 p => s!"(PD.many1 {wizPD p})"
  | .optional p => s!"(PD.optional {wizPD p})"
  | .sepBy p sep t => s!"(PD.sepBy {wizPD p} {wizLit sep} {if t then ".true" else ".false"})"
  | .sepBy1 p sep t => s!"(PD.sepBy1 {wizPD p} {wizLit sep} {if t then ".true" else ".false"})"
  | .orelse p q => s!"(PD.orelse {wizPD p} {wizPD q})"
  | .node k p => s!"(PD.node {wizLit k} {wizPD p})"
  | .withPosition p => s!"(PD.withPosition {wizPD p})"
  | .withoutPosition p => s!"(PD.withoutPosition {wizPD p})"
  | .colGt => "PD.colGt"
  | .colGe => "PD.colGe"
  | .noWs => "PD.noWs"
  | .checkPrec p => s!"(PD.checkPrec {p})"

/-- A Wiz list literal. -/
def wizList (xs : List String) : String := xs.foldr (fun x acc => s!"(.cons {x} {acc})") ".nil"

/-- The grammar as Wiz, in Lean's SHAPE: one `def` per rule and one registration step per
rule, so the table is built by a sequence of declarations rather than shipped as a blob.

Lean has no table file at all: `@[builtin_term_parser] def depArrow := …` is compiled code, and
`builtin_initialize registerBuiltinParserAttribute` walks those attributes at startup, keyed by
`declName` (`Lean/Parser/Extension.lean:109-160`). Two rules of one KIND both stay (Wiz has two
`antiquot` rules), and a later `syntax` REPLACES by kind (`addLeadingReplacing`).

So this emits `rule0_command_attr : Leading`, …, then `cats1 := registerLeading cats0 …`, one
line per registration, ending in `cats : List Cat := cats<n>`. A rule declared again later by
`lib/Prelude.wiz` then takes precedence instead of being shadowed by a stale copy.

Two shapes were tried first and are wrong here, both because the file is checked by the
self-hosted frontend, whose prelude is far smaller than the library's:

* `.mk` pairs in a `List (String × Leading)` — the frontend's `.mk` refuses to build the kernel's
  `Prod`, so a pair literal is not available to this generator at all;
* folding those pairs with `List.foldl` — `List.foldl` is `lib/List.wiz`, and the checker program
  has only `import Prelude`.

A call per registration has neither problem, and it reads like Lean's attribute walk. -/
def ruleName (i : Nat) (kind : String) : String :=
  -- every character a Wiz identifier cannot hold becomes `_`: a library `notation`/`infix`
  -- gives its rule a kind like `term.~~~` or `term.|>`, and `rule173_term_~~~` does not
  -- lex (`=selfhost-parse-diff` failed to build its driver at `1227:18: unexpected '~~~'`).
  -- The `rule{i}_` prefix keeps the names unique, so the mapping cannot collide.
  s!"rule{i}_" ++ String.join (kind.toList.map fun c =>
    if c.isAlphanum || c == '_' then c.toString else "_")

/-- One rule's text, as `wizTables` emits it: the unit of comparison for "the library declares
this kind". -/
def ruleTextL (lp : LeadingParser) : String :=
  s!"(Leading.mk {wizLit lp.kind} {lp.prec} {lp.priority} {wizPD lp.p}"
def ruleTextT (tp : TrailingParser) : String :=
  s!"(Trailing.mk {wizLit tp.kind} {tp.prec} {tp.lhsPrec} {tp.priority} {wizPD tp.p}"

/-- The kinds a library's `syntax`/`notation` commands DICTATE: those whose rule the library
changed, or that it added. `before` is the seed's table, `after` the same table once the library
has run. Such a kind must not be in `Tables.wiz`: a copy there is a second declaration of the same
kind, and whichever the loader meets first wins — the shadowing `selfhost/Parse.wiz:523` records.
Derived by comparing what the two tables say, so no list of the kinds is kept. -/
def libraryKinds (before after : ParserTables) : List Name := Id.run do
  let mut out : List Name := []
  let leadOf (t : ParserTables) (n : Name) : List String :=
    match t.cats[n]? with
    | none => []
    | some c => c.leading.toList.map ruleTextL
  let trailOf (t : ParserTables) (n : Name) : List String :=
    match t.cats[n]? with
    | none => []
    | some c => c.trailing.toList.map ruleTextT
  -- a kind the seed already has is never excluded: the exclusion is by kind, and a kind
  -- can be shared between a seed rule and a library rule of another category. That is the
  -- case for `antiquot`: the seed registers `$x`/`$x:term` for `term`/`command`/`level`/
  -- `tactic` (`Builtin.parserTables`), while the library's `declare_syntax_cat doSeq`
  -- adds `$x:doSeq` at load time — excluding the kind dropped the seed's antiquots too,
  -- and `` `(term| do $e:term)`` then failed in the Prelude.
  let seedKinds : List String :=
    before.cats.toList.flatMap fun (_, c) =>
      c.leading.toList.map (·.kind) ++ c.trailing.toList.map (·.kind)
  for (n, c) in after.cats.toList do
    let bl := leadOf before n
    let bt := trailOf before n
    for lp in c.leading.toList do
      unless bl.contains (ruleTextL lp) || seedKinds.contains lp.kind do out := out ++ [lp.kind]  -- complexity: ok (a few dozen rules, once at build)
    for tp in c.trailing.toList do
      unless bt.contains (ruleTextT tp) || seedKinds.contains tp.kind do out := out ++ [tp.kind]  -- complexity: ok (a few dozen rules, once at build)
  pure out

def wizTables (t : ParserTables) (excluded : List Name := []) (pfx : String := "") : String := Id.run do
  let names := (t.cats.toList.map (·.1)).toArray.qsort (· < ·)
  let mut out := ""
  let mut i := 0
  let mut lsteps : List (String × String × String) := []
  let mut tsteps : List (String × String × String) := []
  for n in names do
    let cat := t.cats[n]!
    for lp in cat.leading.toList do
      if excluded.contains lp.kind then continue
      let rn := pfx ++ ruleName i lp.kind
      i := i + 1
      out := out ++ s!"def {rn} : Leading := Leading.mk {wizLit lp.kind} {lp.prec} {lp.priority} {wizPD lp.p}\n"  -- complexity: ok (a few dozen rules, once at build)
      lsteps := lsteps ++ [(n, rn, "registerLeading")]
    for tp in cat.trailing.toList do
      if excluded.contains tp.kind then continue
      let rn := pfx ++ ruleName i tp.kind
      i := i + 1
      out := out ++ s!"def {rn} : Trailing := Trailing.mk {wizLit tp.kind} {tp.prec} {tp.lhsPrec} {tp.priority} {wizPD tp.p}\n"  -- complexity: ok (a few dozen rules, once at build)
      tsteps := tsteps ++ [(n, rn, "registerTrailing")]
  -- the categories, empty, one `Cat.mk` each: NOT `List.map` — that is `lib/Text.wiz`, and the
  -- checker program has only `import Prelude`
  out := out ++ s!"def {pfx}cats0 : List Cat := {wizList (names.toList.map (fun n => s!"(Cat.mk {wizLit n} .nil .nil)"))}\n"
  -- one registration step per rule, in order; two rules of one kind both stay (append)
  let mut prev := s!"{pfx}cats0"
  let mut k := 1
  for (n, rn, fn) in lsteps ++ tsteps do
    let cur := s!"{pfx}cats{k}"
    out := out ++ s!"def {cur} : List Cat := {fn} {prev} {wizLit n} {rn}\n"
    prev := cur
    k := k + 1
  out := out ++ s!"def {pfx}cats : List Cat := {prev}\n"
  pure out

/-- A source without its `import` lines. -/
def strip (f : String) : String :=
  "\n".intercalate ((f.splitOn "\n").filter (!·.startsWith "import"))

/-- (A13) The core tactic grammar, for the self-hosted frontend. The host reads tactics
from `syntax … : tactic` declarations in `lib/Prelude.wiz`; the self-hosted frontend has no
macro or `syntax` command, so the same shapes are built into the tables it is given. -/
def selfhostTacticRules : List LeadingParser :=
  [ { kind := "tactic.intro", prec := maxPrec, p := Builtin.seqs ["intro", ident] },
    { kind := "tactic.intros", prec := maxPrec, p := Builtin.seqs ["intros"] },
    { kind := "tactic.exact", prec := maxPrec, p := Builtin.seqs ["exact", cat "term" 0] },
    { kind := "tactic.apply", prec := maxPrec, p := Builtin.seqs ["apply", cat "term" 0] },
    { kind := "tactic.assumption", prec := maxPrec, p := Builtin.seqs ["assumption"] },
    { kind := "tactic.rfl", prec := maxPrec, p := Builtin.seqs ["rfl"] },
    { kind := "tactic.change", prec := maxPrec, p := Builtin.seqs ["change", cat "term" 0] },
    { kind := "tactic.unfold", prec := maxPrec, p := Builtin.seqs ["unfold", sepBy1 ident ","] },
    { kind := "tactic.constructor", prec := maxPrec, p := Builtin.seqs ["constructor"] },
    { kind := "tactic.rw", prec := maxPrec, p := Builtin.seqs ["rw", cat "term" 0] },
    { kind := "tactic.rwBack", prec := maxPrec, p := Builtin.seqs ["rw", "←", cat "term" 0] },
    { kind := "tactic.calc", prec := maxPrec,
      p := Builtin.seqs [nonReserved "calc", withPosition (many1 (Builtin.seqs [colGe, Builtin.calcStep]))] },
    { kind := "tactic.have", prec := maxPrec,
      p := Builtin.seqs ["have", ident, ":", cat "term" 0, optional (Builtin.seqs [":=", cat "term" 0])] },
    { kind := "tactic.suffices", prec := maxPrec, p := Builtin.seqs ["suffices", ident, ":", cat "term" 0] },
    { kind := "tactic.obtain", prec := maxPrec,
      p := Builtin.seqs ["obtain", "⟨", ident, ",", ident, "⟩", ":=", cat "term" 0] },
    { kind := "tactic.try", prec := maxPrec, p := Builtin.seqs ["try", cat "tactic" 0] },
    { kind := "tactic.first", prec := maxPrec,
      p := Builtin.seqs ["first", "|", cat "tactic" 0, "|", cat "tactic" 0] },
    { kind := "tactic.repeat", prec := maxPrec, p := Builtin.seqs ["repeat", cat "tactic" 0] },
    { kind := "tactic.paren", prec := maxPrec,
      p := Builtin.seqs ["(", sepBy (cat "tactic" 0) ";" true, ")"] } ]

def selfhostTables : ParserTables :=
  selfhostTacticRules.foldl (fun t lp => t.addLeading "tactic" lp) Builtin.tables

/-- The tables and the token list, as Wiz. -/
def tablesSource (excluded : List Name := []) : String :=
  let t := selfhostTables
  wizTables t excluded ++ s!"def tokens : List String := {wizList (t.tokens.toList.map wizLit)}\n"

/-- The header of `selfhost/Tables.wiz`: the generator, and what the file is. -/
def tablesFileHeader : String :=
  "-- Generated by `lake build genSelfhostTables` (`scripts/GenSelfhostTables.lean`); do not edit.\n" ++
  "-- The SEED grammar (`Wiz.Parser.Builtin.tables`) in Lean's SHAPE: one `def rule<i>_<kind> :\n" ++
  "-- Leading|Trailing` per rule, then one `cats<n> := registerLeading cats<n-1> …` per\n" ++
  "-- registration, ending in `cats` — the shape Lean's `builtin_initialize` walks. Rules the\n" ++
  "-- library declares are NOT here: `lib/Prelude.wiz`'s `syntax`/`notation` commands are the\n" ++
  "-- source of truth for those, and a copy in the table could shadow them at load time\n" ++
  "-- (`selfhost/Parse.wiz:523`). The format is bootstrap ABI (`Cat`, `Leading`, `Trailing`,\n" ++
  "-- `PD.*` of `selfhost/Parse.wiz`): a seed parses this file with its own tables, so the\n" ++
  "-- constructors may not change without a seed bump (wiz-notes/post-lean-workflow.md §1.6, §5.1).\n"

/-- The protected lists, as their own generated module: `selfhost/Frontend.wiz` reads them, and it
is concatenated BEFORE the table (which cannot come earlier — it needs `Cat`/`Leading` from
`Parse.wiz`), so putting them in the table was a forward reference. This module sits between
`Parse.wiz` and `Kernel.wiz`. -/
def protectedSource (t : ParserTables) : String :=
  s!"def protectedKinds : List String := {wizList (t.protectedKinds.toList.map (fun n => wizLit n))}\n"
def protectedFile : String :=
  "namespace __root__\n" ++
    "-- Generated by `lake build genSelfhostTables`; do not edit. The tokens and kinds a `syntax`\n" ++
    "-- rule may not take away (`import` is the first): the header is parsed before any module is\n" ++
    "-- loaded, so it must parse without evaluating anything.\n" ++
    protectedSource selfhostTables ++ "end\n"
/-- `selfhost/Tables.wiz` with `excluded`'s rules left out (the file's rendering). -/
def tablesFile (excluded : List Name := []) : String :=
  "namespace __root__\n" ++ tablesFileHeader ++ tablesSource excluded ++ "end\n"

/-- `selfhost/Tables.wiz` as it should be NOW: the seed minus the kinds the library itself
declares. The library is the source of truth for its own `syntax`/`notation` commands, and a copy
of them in the table is a second declaration of the same kind that the loader has to arbitrate
(`selfhost/Parse.wiz:523`). `libraryKinds` derives the set by comparing the two tables, so nothing
is listed by hand; this is the one place that reads `lib/Prelude.wiz`, and both the generator and
the staleness case use it.

The file itself is checked in and read by the self-hosted programs as one more module (so the
fixpoint's input set holds no generated Wiz text). `lake build genSelfhostTables` regenerates it and
the `selfhost` group fails when it is stale (`selfhost/Tables.wiz` vs this function). (13v) It is
wrapped in `namespace __root__` … `end`, like the hand-written sources: batch 1 keeps the whole
self-hosted tree global when the module path becomes the default prefix, and a table file with a
different shape would be a second kind of source. -/
def tablesFileCurrent : IO String := do
  let prelude ← IO.FS.readFile "lib/Prelude.wiz"
  -- (`Wiz`'s `Name` is `String`: the loader is keyed by the module name as the source writes it)
  let loader : Name → Option String := fun m => if m == "Prelude" then some prelude else none
  let st := runFrontend "import Prelude" ({ loader := loader } : CommandState ZeroOneMany)
  pure (tablesFile (libraryKinds selfhostTables st.tables))

/-- `selfhost/Builtin.wiz`: the *built-in* grammar (`Wiz.Parser.Builtin.tables`), the one
`Term.prettyPrec`'s output parses back with on the host (`termSyntax` in `Elab/Reflect.lean`).
A tactic that turns a term into syntax (`Tac.getType`, and a field's type in the reflection
view) needs exactly that: the printer never uses the library's notation, so the built-in
grammar suffices, and using it means the answer does not depend on what a module declared.
The names are prefixed (`bcats`, `btokens`, `brule…`) because `Tables.wiz` carries the same
rules again, after the prelude's. -/
def builtinFile : String := "namespace __root__\n" ++
  "-- Generated by `lake build genSelfhostTables`; do not edit. The built-in grammar\n" ++
  "-- (`Wiz.Parser.Builtin.tables`): what a printed term parses back with, exactly as the\n" ++
  "-- host's `termSyntax` parses with `Builtin.tables`. Prefixed so `Tables.wiz`'s full\n" ++
  "-- grammar (the same rules plus the prelude's) can live in the same program.\n" ++
  wizTables Builtin.tables [] "b" ++
  s!"def btokens : List String := {wizList (Builtin.tables.tokens.toList.map wizLit)}\nend\n"

/-- `selfhost/Runtime.wiz`: the JavaScript runtime `--target js` pastes into a module, as a
checked-in Wiz source file — one more generated module, like the tables. `jsTargetText` reads
`jsRuntime`; the generator and the staleness case both call `runtimeFile`, so the file and its
guard cannot disagree. (Pasting is what makes the emitted module self-contained, exactly as the
host's `Js.program` does it: the host reads the same file when it compiles.) -/
def runtimeFile : IO String := do
  let js ← IO.FS.readFile "web/wiz-js-runtime.mjs"
  pure ("namespace __root__\n" ++
    "-- Generated by `lake build genSelfhostTables`; do not edit. The text of\n" ++
    "-- `web/wiz-js-runtime.mjs`, which every `--target js` module pastes at its top.\n" ++
    "def jsRuntime : String := " ++ wizLit js ++ "\nend\n")

/-- The globals `selfhost/rt.c` implements natively: every `NATIVE(<name>, …)` and every
`V get_<name>(void)` (a constant the runtime builds), with the C mangling `_46_` read back
as `.`. This is the table the runtime itself dispatches on, so it is the definition of
"native", not a second copy of it: the backend must not compile such a global's Wiz body
(its call goes to the runtime), and `attribute [implemented_by]` refuses it. -/
def runtimeNatives : IO (List String) := do
  let src ← IO.FS.readFile "selfhost/rt.c"
  let upTo (s : String) (stop : Char) : String :=
    String.ofList (s.toList.takeWhile (· != stop))
  let unmangle (s : String) : String := ".".intercalate (s.splitOn "_46_")
  let mut out : List String := []
  for line in src.splitOn "\n" do
    let raw :=
      if line.startsWith "NATIVE(" then some (upTo ((line.drop 7).toString) ',')
      else if line.startsWith "V get_" then some (upTo ((line.drop 6).toString) '(')
      else none
    if let some r := raw then
      let n := unmangle r.trimAscii.toString
      if !n.isEmpty && !out.contains n then out := out ++ [n]  -- complexity: ok (the runtime's NATIVE list is small, once at build)
  pure out

/-- `selfhost/Natives.wiz`: the derived list as a checked-in module, like the tables. -/
def nativesFile : IO String := do
  let ns ← runtimeNatives
  pure ("namespace __root__\n" ++
    "-- Generated by `lake build genSelfhostTables`; do not edit. The globals\n" ++
    "-- `selfhost/rt.c` implements (`NATIVE(<name>, …)` / `V get_<name>(void)`), as Wiz names.\n" ++
    "-- The C backend must not wrap one (the wrapper would call the `extern`'s C name, which the\n" ++
    "-- runtime does not define), and `attribute [implemented_by]` refuses them.\n" ++
    "def runtimeNatives : List String := " ++ wizList (ns.map wizLit) ++ "\nend\n")

/-- The host frontend's built-in names (`Wiz.Elab.builtinNames`, `Wiz/Elab/Term.lean`):
the names `builtinApp?`/`inferData?` read as built-ins. (`List Name`, not strings: the
scripts' list resolver reads every `List String` in this file.) -/
def hostBuiltinNames : List Name := Wiz.Elab.builtinNames

/-- The built-in names the self-hosted frontend does **not** implement: the kernel's forms
are there, but `inferData?`/`checkData?` are not, so a source that writes one gets
"unknown identifier" instead of a half-checked term (a stated gap, `docs/stages/21-bootstrap.md`
21as). A capability declaration, not a copy of the host's table. -/
def descBuiltinNotImplemented : List String :=
  ["Desc.elim", "Desc.interp", "Desc.All", "con", "ind", "scofix"]

/-- `selfhost/DescNames.wiz`: the derived list as a checked-in module. Generated rather
than copied, so a built-in added to the host's table cannot silently disappear from the
self-hosted frontend (the failure is an "unknown identifier" in a library module). -/
def descBuiltinFile : String :=
  -- (annotated: without it the `wizList` use below fixes `names : List String`, and the
  -- filter's binder is then a `String` — `n.toString` does not exist on one)
  let kept : List Name := hostBuiltinNames.filter (fun n => !descBuiltinNotImplemented.contains (toString n))
  let names : List String := kept.map (fun n => toString n)
  "namespace __root__\n" ++
    "-- Generated by `lake build genSelfhostTables`; do not edit. The host frontend's built-in\n" ++
    "-- surface names (`Wiz.Elab.builtinNames`) minus the ones the self-hosted frontend does not\n" ++
    "-- implement (" ++ String.intercalate ", " descBuiltinNotImplemented ++ "): a source that writes\n" ++
    "-- one gets \"unknown identifier\", not a half-checked term.\n" ++
    "def surfaceBuiltinNames : List String := " ++ wizList (names.map wizLit) ++ "\nend\n"

/-- `selfhost/AttrNames.wiz`: the host's built-in attribute names
(`Wiz.builtinAttributes`, `Wiz/Elab/Registry.lean`), for the generic
`attribute [name] f` form. The self-hosted frontend acts on four of them and records the
rest; the **set** is the host's, so an attribute added there cannot silently disappear
from this frontend's accepted set (or its error message). -/
def attrNamesFile : String :=
  "namespace __root__\n" ++
    "-- Generated by `lake build genSelfhostTables`; do not edit. The host's built-in\n" ++
    "-- attribute names (`Wiz.builtinAttributes`), for the generic `[name]` form.\n" ++
    "def builtinAttrNames : List String := " ++
    wizList (Wiz.builtinAttributes.map (fun a => wizLit (toString a.name))) ++ "\nend\n"

/-- The language: the modules the self-hosted frontend is made of, without an entry
point. Probes that build their own `main` use this list; the programs use
`checkerFiles`/`compilerFiles`. -/
def frontendFiles : List String :=
  ["selfhost/Lex.wiz", "selfhost/Parse.wiz", "selfhost/Builtin.wiz", "selfhost/Protected.wiz", "selfhost/Kernel.wiz",
   "selfhost/CParse.wiz", "selfhost/CGlue.wiz", "selfhost/Natives.wiz", "selfhost/DescNames.wiz",
   "selfhost/AttrNames.wiz",
   "selfhost/Frontend.wiz", "selfhost/Coinductive.wiz", "selfhost/Inductive.wiz",
   "selfhost/Match.wiz", "selfhost/Elab.wiz", "selfhost/Commands.wiz",
   "selfhost/Macros.wiz", "selfhost/Modules.wiz"]

/-- The backend: the erased language and the shared erasure driver (`Erased.wiz`), the
ETm-level C emitter and its passes (`C.wiz`), the IR and the lowering (`Ir.wiz`), the
ownership pass over the IR (`Rc.wiz`), the LLVM printer and the target drivers
(`Llvm.wiz`), and the C printer over the IR (`BackendC.wiz`, `--rc-ir`). They are one
module when concatenated (`compilerFiles`), in this order; the JS target is
`BackendJs.wiz` (over `Ir.wiz`'s IR) and its runtime `Runtime.wiz`. -/
def backendFiles : List String :=
  ["selfhost/Erased.wiz", "selfhost/C.wiz", "selfhost/Ir.wiz", "selfhost/Rc.wiz",
   "selfhost/Llvm.wiz", "selfhost/BackendC.wiz"]

/-- The generated tables (checked in: `selfhost/Tables.wiz`), read as a module like any
other; it defines `cats` and `tokens`. -/
def tableFiles : List String := ["selfhost/Tables.wiz"]

/-- The driver (stage 21 D2-D7): the command line, as real Wiz source rather than
generated strings. It comes last but one in `compilerFiles` (before `Main.wiz`), so
`compilerSource` can put it after the parser tables (`cats`, `tokens`). -/
def driverFiles : List String := ["selfhost/Cli.wiz"]

/-- The compiler's entry point (`selfhost/Main.wiz`): `main` reads `IO.args` and calls
the driver's `dispatch`. Last, so everything it uses is before it. -/
def mainFiles : List String := ["selfhost/Main.wiz"]

def compilerFiles : List String :=
  frontendFiles ++ backendFiles ++ ["selfhost/Runtime.wiz", "selfhost/BackendJs.wiz"]
    ++ tableFiles ++ driverFiles ++ mainFiles

/-- Generated selfhost sources that no list names and no selfhost code reads *yet*: the
legacy-name allowlist (`scripts/gen-legacy-names.py --selfhost`) that the selfhost resolver
would consult for `legacyName`/`legacyNameKeys`. The host reads its own copy
(`Wiz/LegacyNames.lean`); the selfhost frontend has no arm for it, so this is a **parity
gap**, declared here rather than hidden: the unlisted-source check skips these, asserts
each still exists (so the list cannot rot), and the count is the gap's size. -/
def selfhostDeadSources : List String := ["selfhost/LegacyNames.wiz"]

/-- The self-hosted toolchain is **one program** (`compilerFiles`): its `check --plain`
prints exactly what the retired checker printed (`selfhost/Check.wiz`'s `moduleMain`), so
there is no second source list, no second build and no second binary. The name stays as the
tests' and scripts' way of asking for that role. -/
def checkerFiles : List String := compilerFiles

/-- The toolchain's identity, for the driver's cache key (source + toolchain): the
version (`Wiz.Version.version`, one source for every tool) and the sources themselves.
Any change to the selfhost sources makes the cache cold. -/
def toolchainId (srcs : List String) : String :=
  s!"{hash (Wiz.version ++ "\n".intercalate srcs)}"

/-- The self-hosted compiler, with the driver (`selfhost/Cli.wiz`) and then the entry
point (`selfhost/Main.wiz`) last: `--rc` (or `--rc-owned`, `--gc`) on its command line
picks the backend's mode (stage 21k; `genProgramArgs`). The driver's `main` is the
command line; without a subcommand it is the one-shot tool (reads `input.wiz` in the
working directory and prints C, the frontend's output as comments; the errors go to
standard error and the exit code is 1, 15g). A `link_c` file that doesn't exist is such
an error too (stage 21t, `missingLinks`).

`wizVersion` and `toolchainId` are the build's identity, not Wiz source: the release
string and a hash of these sources, which the driver keys its cache on. They are the one
thing the build has to pass in (the tables are `selfhost/Tables.wiz`).

`defaultLibRoot` is the library root `modLibFallbacks` tries FIRST, and it must be defined for
this program too: the frontend is shared with the checker and refers to it. `""` (the default)
means "no root baked in": a compiler that runs from the checkout finds `lib/` by searching the
ancestors of its own executable, which is what the grail target does. A caller that builds the
compiler somewhere else (the tests build it into the `/tmp` cache) passes the absolute root, as
the checker always does — it is copied away from the checkout before it runs. -/
def compilerSource (srcs : List String) (libRoot : String := "") : String :=
  "import IO\nimport Std\nimport Sys\n" ++
    "def defaultLibRoot : String := " ++ wizLit libRoot ++ "\n" ++
    "def wizVersion : String := " ++ wizLit Wiz.version ++ "\n" ++
    "def toolchainId : String := " ++ wizLit (toolchainId srcs) ++ "\n" ++
    "\n".intercalate (srcs.map strip)

/-- The checker role of the one program: `check --plain` prints what the frontend makes of
`input.wiz` and its `-I` modules. `srcs` is `checkerFiles` (= `compilerFiles`); the library
root is baked in because the binary is copied into `/tmp/wiz-selfhost-KEY/` before it runs
(`Tests/Elab.lean` `buildSelfhostProgram`), so "beside the binary" cannot find `lib/`. -/
def checkerSource (srcs : List String) (libRoot : String := "lib") : String :=
  compilerSource srcs libRoot

/-- The toolchain as its own input (for the bootstrap check): the compiler's source, with
`import Prelude` (the self-hosted frontend's prelude) instead of the Lean libraries. -/
def selfSource (srcs : List String) : String :=
  "import Prelude\n" ++ strip (compilerSource srcs "")

end Wiz.Selfhost
