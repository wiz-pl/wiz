import Wiz
import Tests.Harness

/-!
# Tests for scry's C# frontend (`Scry.CsCst`, `Scry.CsLower`)

The design is `scry/CSHARP.md`. C# is parsed by **tree-sitter-c-sharp** (fetched by Nix,
`scry/native/README.md`) through the shim; every fixture under `scry/corpus/csharp/`
has its checked-in `scry-cst` spill next to it (`FILE.cs` → `FILE.cst`, regenerated with
`scry-cst FILE.cs > FILE.cst`), so the tests need no native build, like `scry-c2wil`.

* **Spills**: each spill is a `c_sharp` store whose root spans its `.cs` text (a stale
  spill fails here first).
* **View goldens**: each `parse/*.cs` through `Scry.CsCst.Cs.ofStore` against its `*.sexp`, a
  tree-sitter-style S-expression with field names: the grammar's tree as the lowering
  sees it (named nodes, field tokens, and the normalised fields of `Scry.CsCst`).
  `parse/contextual` is the grammar-patch case (contextual keywords as identifiers and a
  list-pattern slice).
* **Lowering golden**: `lower/*.cs` against `*.wil` (every lowered function and the
  warnings), plus an execution check: a lowered C# method runs under `Wil.runFunction`
  and returns the value C# would. `lower/modern` covers records, partial parts, switch
  expressions, LINQ, `with`, collection expressions and a constructor initialiser;
  `lower/switch` covers compared int/string/enum labels, stacked labels, a typed
  `case T x` binding, `when` guards and switch-expression arms;
  `lower/toplevel` covers top-level statements (lowered as `<stem>.Main`);
  `lower/init-order` pins field/property initialisers in declaration order (and runs one
  under `Wil.runFunction`), `lower/local-function` a local function's captures and direct
  call, `lower/wrappers` the `lock`/`fixed`/`checked`/`unsafe`/label/`#if` bodies, and
  `lower/lambda-direct` a direct lambda inlined at a modelled callee;
  `lower/unsupported` is the warning golden for everything out of scope.
* **Silent skip**: `lower/{modern,toplevel,unsupported}` must each keep the warning that
  names every out-of-scope construct they contain. The case fails when one of them
  regresses from a warning to a silent skip (a construct that lowers to nothing without
  a diagnostic, so the analysis reports nothing about code it never read).
* **Nullability**: `null/*.cs` pairs each fact with its counter-case — an unguarded
  `T?` dereference (`cwe476-deref-unsafe`), the `x != null` / `x is not null` /
  `x is T y` guards (`cwe476-deref-safe`), `?.`/`??` (`cwe476-coalesce-safe`), a
  non-null-annotated local assigned `null` (`cwe476-annotated-unsafe`, which reports
  `scry/cs/nullable-assignment` separately from the dereference), `!`
  (`cwe476-forgiving-safe`), a `T?` field read (`cwe476-field-unsafe`), and the
  `as`/`FirstOrDefault` models (`cwe476-models-unsafe`). The tests run
  `Scry.CsNull.Cs.nullWarningsOf` (the `Scry.Nullness` pass over the facts the lowering
  publishes in `Scry.Cs.Lowered.nulls`/`nullPoints`) and pin the annotation EDB
  (`nullable(func, %var)` / `nonnull(func, %var)`) with `nullEdbText`. `coalesce` and
  `forgiving` also have lowering goldens.
* **End-to-end taint**: `taint/cwe78-process-unsafe.cs` (console input reaches
  `Process.Start` through string concatenation) fires the `command-injection` rule of
  `scry/corpus/csharp/csharp.scry`; its sanitised twin (`int.Parse` first) does not. Two
  more unsafe fixtures cover interpolation plus a `ProcessStartInfo` object, and an
  instance helper method (interprocedural parameter/return flow), and
  `taint/cwe78-switch-unsafe` shows a `case string command:` binding (and a
  `string command =>` arm binding) carrying the sink on the label's true edge.

A golden mismatch prints the actual text. Setting `SCRY_CS_WRITE=1` writes the actual
text over the expected file **and still fails the case**, so a regenerated golden is
always reviewed in the diff and never passes silently.

`lower/lambda.cs` is a port of Joern's `csharpsrc2cpg` `LambdaTests` fixture. Both
shapes are now lowered: a lambda assigned to a local and invoked in the same method is
inlined at the call, and a lambda passed directly to a callee whose invocation policy the
callback table knows (`Select` here) is lowered at the call site too, so `Main`'s body is
in the program. The golden records the body's operator on the bound element as an
unknown-typed havoc (`operator * on ? and ?`), because the lowering binds a collection
operator's parameter to the receiver, not to an element location (generics are erased).
Joern's `TopLevelStatementTests` fixture is `lower/toplevel.cs`; that gap is fixed, so it
is an ordinary lowering case (lowered as `<stem>.Main`).
-/

open Wiz

namespace Tests.ScryCSharp

/-- Every `lib/*.wiz`, `lib/*/*.wiz` (as `D.X`) and `scry/src/Scry/*.wiz` (as `Scry.X`),
by module name: one loader for the suite (`Tests.scryLoader`). -/
def loader : IO (Name → Option String) := Tests.scryLoader

/-- Undo `#eval`'s quoting of a string result (`"…"` with `\"`, `\\`, `\n`, `\t`). -/
def unquote (s : String) : String := Id.run do
  let cs := s.toList
  let cs := if cs.head? == some '"' then cs.drop 1 else cs
  let cs := if cs.getLast? == some '"' then cs.dropLast else cs
  let mut out := ""
  let mut esc := false
  for c in cs do
    if esc then
      out := out.push (match c with
        | 'n' => '\n'
        | 't' => '\t'
        | c => c)
      esc := false
    else if c == '\\' then esc := true
    else out := out.push c
  pure out

/-- Run `body` (after the imports) and return the `#eval` message texts. -/
def runProbe (imports body : String) : IO (List String) := do
  let src := imports ++ body ++ "\n"
  let loader ← loader
  let s := runFrontend (R := ZeroOneMany) src { trustedModule := Tests.libModule, loader }
  let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render src
  unless errs.isEmpty do
    throw (IO.userError s!"unexpected errors:\n{"\n".intercalate errs.toList}")
  pure (s.messages.toList.map (·.text))

def parseImports : String := "import Deriving\nimport Scry.CsCst\nimport Scry.CstStore\n"
def lowerImports : String := "import Deriving\nimport Scry.CsLower\n"
def taintImports : String :=
  "import Deriving\nimport Scry.CsLower\nimport Scry.Rules\nimport Scry.Models\nimport Scry.RuleTaint\nimport Scry.Interproc\n"


def csCmdImports : String :=
  "import Deriving\nimport Scry.CsCmd\nimport Scry.Wil\nimport Scry.Rules\nimport Scry.Interproc\nimport Json\n"

def modelImports : String := "import Deriving\nimport Scry.Models\n"

def nullImports : String :=
  "import Deriving\nimport Scry.CsLower\nimport Scry.CsNull\nimport Scry.Nullness\nimport Scry.RuleTaint\n"

def readsImports : String :=
  "import Deriving\nimport Scry.CsLower\nimport Scry.Rules\nimport Scry.Interproc\nimport Scry.Reads\n"

/-- A fixture's C# text and its checked-in spill (`dir/name.cs`, `dir/name.cst`). -/
def fixture (dir name : String) : IO (String × String) := do
  let src ← IO.FS.readFile s!"scry/corpus/csharp/{dir}/{name}.cs"
  let spill ← IO.FS.readFile s!"scry/corpus/csharp/{dir}/{name}.cst"
  pure (src, spill)

/-- The Wiz definitions `src` and `spill` of a fixture. -/
def fixtureDefs (src spill : String) : String :=
  s!"def src : String := {wizStr src}\n" ++ s!"def spill : String := {wizStr spill}\n"

/-- Every fixture, as `(dir, name)`. -/
def fixtures : List (String × String) :=
  [("parse", "hello"), ("parse", "members"), ("parse", "statements"), ("parse", "expressions"),
   ("parse", "modern"), ("parse", "contextual"),
   ("lower", "basic"), ("lower", "modern"), ("lower", "toplevel"), ("lower", "unsupported"),
   ("lower", "patterns"), ("lower", "switch"),
   ("lower", "primary-ctor"), ("lower", "lambda"),
   ("lower", "unicode"), ("lower", "expansions"),
   ("lower", "init-order"), ("lower", "local-function"),
   ("lower", "wrappers"), ("lower", "lambda-direct"),
   ("taint", "cwe78-process-unsafe"), ("taint", "cwe78-process-safe"),
   ("taint", "cwe78-fieldinit-unsafe"), ("taint", "cwe78-lock-unsafe"),
   ("taint", "cwe78-local-function-unsafe"),
   ("taint", "cwe78-linq-lambda-unsafe"), ("taint", "cwe78-linq-lambda-safe"),
   ("taint", "cwe78-startinfo-unsafe"), ("taint", "cwe78-helper-unsafe"),
   ("taint", "cwe78-modern-unsafe"), ("taint", "cwe78-modern-safe"),
   ("taint", "cwe78-stringop-unsafe"), ("taint", "cwe78-macro-unsafe"),
   ("taint", "cwe78-pattern-unsafe"), ("taint", "cwe78-switch-unsafe"), ("taint", "cwe78-await-unsafe"),
   ("taint", "cwe78-lambda-unsafe"), ("taint", "cwe78-bcl-unsafe"),
   ("taint", "cwe117-log-unsafe"), ("taint", "cwe117-log-safe"),
   ("null", "cwe476-deref-unsafe"), ("null", "cwe476-deref-safe"),
   ("null", "cwe476-coalesce-safe"), ("null", "cwe476-annotated-unsafe"),
   ("null", "cwe476-forgiving-safe"), ("null", "cwe476-field-unsafe"),
   ("null", "cwe476-models-unsafe"),
   ("reads", "one-read-one-statement")]

/-- Compare `actual` with the golden file `path` (see the module doc for `SCRY_CS_WRITE`). -/
def golden (path : String) (actual : String) : IO Unit := do
  let actual := String.ofList (actual.toList.reverse.dropWhile Char.isWhitespace).reverse ++ "\n"
  if (← IO.getEnv "SCRY_CS_WRITE").isSome then
    IO.FS.writeFile path actual
    throw (IO.userError s!"SCRY_CS_WRITE: wrote {path}; review the diff and rerun without it")
  let expected ← (try IO.FS.readFile path catch _ => pure "")
  unless expected == actual do
    throw (IO.userError s!"golden {path} differs; actual:\n{actual}")

def parseGolden (name : String) : IO Unit := do
  let (src, spill) ← fixture "parse" name
  match ← runProbe parseImports (fixtureDefs src spill ++
      s!"#eval Scry.CsCst.Cs.renderSpill {wizStr (name ++ ".cs")} src spill\n") with
  | [m] => golden s!"scry/corpus/csharp/parse/{name}.sexp" (unquote m)
  | ms => throw (IO.userError s!"expected one #eval message, got {ms.length}: {ms}")

def lowerGolden (name : String) : IO Unit := do
  let (src, spill) ← fixture "lower" name
  match ← runProbe lowerImports (fixtureDefs src spill ++
      s!"#eval Scry.CsLower.Cs.lowerRender {wizStr (name ++ ".cs")} src spill\n") with
  | [m] => golden s!"scry/corpus/csharp/lower/{name}.wil" (unquote m)
  | ms => throw (IO.userError s!"expected one #eval message, got {ms.length}: {ms}")

/-- The warnings of a fixture with their `line:col`, as a golden: the location golden. -/
def lowerLocGolden (name : String) : IO Unit := do
  let (src, spill) ← fixture "lower" name
  match ← runProbe lowerImports (fixtureDefs src spill ++
      s!"#eval Scry.CsLower.Cs.lowerLocations {wizStr (name ++ ".cs")} src spill\n") with
  | [m] => golden s!"scry/corpus/csharp/lower/{name}.loc" (unquote m)
  | ms => throw (IO.userError s!"expected one #eval message, got {ms.length}: {ms}")

/-- The lowering golden of a `null/*.cs` fixture (the `?.`/`??`/`!` lowering). -/
def nullGolden (name : String) : IO Unit := do
  let (src, spill) ← fixture "null" name
  match ← runProbe lowerImports (fixtureDefs src spill ++
      s!"#eval Scry.CsLower.Cs.lowerRender {wizStr (name ++ ".cs")} src spill\n") with
  | [m] => golden s!"scry/corpus/csharp/null/{name}.wil" (unquote m)
  | ms => throw (IO.userError s!"expected one #eval message, got {ms.length}: {ms}")

/-- The nullness diagnostics of a `null/*.cs` fixture, as their rules in program order
(the pass's own `Scry.CsNull.Cs.nullWarningsOf`; no C toolchain, the spill is checked in). -/
def nullWarnings (name : String) : IO (List String) := do
  let (src, spill) ← fixture "null" name
  let body := fixtureDefs src spill ++
    s!"#eval match Scry.CsLower.Cs.frontend {wizStr (name ++ ".cs")} src spill with\n" ++
    "  | .ok l => Text.String.intercalate \"|\" (Text.List.map (fun w => Scry.RuleTaint.MemWarnKind.ruleId w.kind) (Scry.CsNull.Cs.nullWarningsOf l))\n" ++
    "  | .err m => m\n"
  match ← runProbe nullImports body with
  | [m] =>
    let s := unquote m
    if s.startsWith "error" then throw (IO.userError s!"{name}: {s}") else
    pure (if s.isEmpty then [] else s.splitOn "|")
  | ms => throw (IO.userError s!"expected one #eval message, got {ms.length}: {ms}")

/-- The annotation EDB (`nullable(func, %var)` / `nonnull(func, %var)`) of a fixture. -/
def nullEdb (name : String) : IO String := do
  let (src, spill) ← fixture "null" name
  let body := fixtureDefs src spill ++
    s!"#eval match Scry.CsLower.Cs.frontend {wizStr (name ++ ".cs")} src spill with\n" ++
    "  | .ok l => Scry.CsNull.Cs.nullEdbText l\n" ++
    "  | .err m => m\n"
  match ← runProbe nullImports body with
  | [m] => pure (unquote m)
  | ms => throw (IO.userError s!"expected one #eval message, got {ms.length}: {ms}")

/-- The rendering of a lowered fixture (functions and warnings), read from the lowering
itself rather than from its golden. -/
def loweredText (name : String) : IO String := do
  let (src, spill) ← fixture "lower" name
  match ← runProbe lowerImports (fixtureDefs src spill ++
      s!"#eval Scry.CsLower.Cs.lowerRender {wizStr (name ++ ".cs")} src spill\n") with
  | [m] => pure (unquote m)
  | ms => throw (IO.userError s!"expected one #eval message, got {ms.length}: {ms}")

/-- `(fixture, message substring)` pairs the lowering must still report. Every construct
of the first slice's out-of-scope list is here: the case fails when one of them regresses
from a warning to a **silent skip** (the analysis then says nothing about code it never
looked at), which is the failure mode this table exists to prevent. -/
def requiredWarnings : List (String × String) :=
  [("modern", "target-typed new() without a declared type"),
   ("modern", "with expression: the copy's members are not updated"),
   ("unsupported", "indexer_declaration member not modelled"),
   ("unsupported", "operator_declaration member not modelled"),
   ("unsupported", "destructor_declaration member not modelled"),
   ("unsupported", "delegate_declaration not modelled"),
   ("unsupported", "lambda body not lowered"),
   ("unsupported", "passed to Demo.Unsupported.Control.Apply"),
   ("unsupported", "lock_statement not modelled"),
   ("unsupported", "goto_statement not modelled"),
   ("unsupported", "labeled_statement not modelled"),
   ("unsupported", "yield_statement not modelled"),
   ("unsupported", "preproc_if not modelled"),
   ("unsupported", "nested pattern binding inner")]

/-- A spill's freshness, read from its text (no Wiz evaluation): the `language` is
`c_sharp`, the `bytes` row is the `.cs` file's UTF-8 size, and the root's span starts at
0 with only whitespace after it. -/
def spillCheck (dir name : String) : IO String := do
  let (src, spill) ← fixture dir name
  let lines := (spill.splitOn "\n").toArray
  let after (h : String) : Option String := do
    let i ← lines.findIdx? (· == h)
    lines[i + 1]?
  let lang := (lines.find? (·.startsWith "language\t")).map (·.drop 9)
  let bytes := after "bytes\t1"
  let root := (lines.find? (·.startsWith "nodes\t")).bind fun h =>
    (lines.findIdx? (· == h)).bind fun i => lines[i + 1]?
  let (start, stop) := match root.map (·.splitOn "\t") with
    | some [_, _, _, _, _, a, b] => (a.toNat!, b.toNat!)
    | _ => (1, 0)
  let tailWs := (src.toList.drop stop).all (fun c => c == ' ' || c == '\n' || c == '\r')
  if lang == some "c_sharp" && bytes == some (toString src.utf8ByteSize) && start == 0 && tailWs then
    pure s!"{dir}/{name}: ok"
  else
    pure s!"{dir}/{name}: stale (language {lang}, bytes {bytes} of {src.utf8ByteSize}, root {start}..{stop})"

/-- The findings of the C# rule pack on a taint fixture, one `rule func arg` line each. -/
def taintFindings (name : String) : IO (List String) := do
  let (src, spill) ← fixture "taint" name
  let pack ← IO.FS.readFile "scry/corpus/csharp/csharp.scry"
  let body :=
    fixtureDefs src spill ++
    s!"def pack : Scry.Rules.RulePack := Scry.Rules.parseRulePack {wizStr pack}\n" ++
    s!"def prog : Scry.Wil.Program := Scry.CsLower.Cs.programOf {wizStr (name ++ ".cs")} src spill\n" ++
    "def line (f : Scry.Rules.RuleFinding) : String := f.rule ++ \" \" ++ f.func ++ \" \" ++ f.name ++ \" arg \" ++ Text.Nat.repr f.arg\n" ++
    "#eval List.length prog.funcs\n" ++
    "#eval Text.String.intercalate \"|\" (Text.List.map line (Scry.Interproc.programFindings (Scry.Interproc.analyze prog pack)))\n"
  match ← runProbe taintImports body with
  | [nf, fs] =>
    if nf == "0" then throw (IO.userError s!"{name}: the frontend produced no functions")
    let fs := unquote fs
    pure (if fs.isEmpty then [] else fs.splitOn "|")
  | ms => throw (IO.userError s!"expected two #eval messages, got {ms}")


/-- The findings of the C# rule pack on a taint fixture under the **entry policy** the
`scry cs` driver uses (`Scry.Interproc.analyzeC`): a public method with no caller in the unit is
reachable from outside, so its parameters are sources. -/
def taintFindingsEntry (name : String) : IO (List String) := do
  let (src, spill) ← fixture "taint" name
  let pack ← IO.FS.readFile "scry/corpus/csharp/csharp.scry"
  let body :=
    fixtureDefs src spill ++
    s!"def pack : Scry.Rules.RulePack := Scry.Rules.parseRulePack {wizStr pack}\n" ++
    s!"def prog : Scry.Wil.Program := Scry.CsLower.Cs.programOf {wizStr (name ++ ".cs")} src spill\n" ++
    "def line (f : Scry.Rules.RuleFinding) : String := f.rule ++ \" \" ++ f.func ++ \" \" ++ f.name ++ \" arg \" ++ Text.Nat.repr f.arg\n" ++
    "#eval List.length prog.funcs\n" ++
    "#eval Text.String.intercalate \"|\" (Text.List.map line (Scry.Interproc.programFindings (Scry.Interproc.analyzeC prog pack)))\n"
  match ← runProbe taintImports body with
  | [nf, fs] =>
    if nf == "0" then throw (IO.userError s!"{name}: the frontend produced no functions")
    let fs := unquote fs
    pure (if fs.isEmpty then [] else fs.splitOn "|")
  | ms => throw (IO.userError s!"expected two #eval messages, got {ms}")

/-- The unmodelled external callees of a taint fixture, in program order (deduplicated).
A modelled call is absent, and the fixture's finding still has to fire: that is the pair
a model must satisfy. -/
def taintUnmodelled (name : String) : IO (List String) := do
  let (src, spill) ← fixture "taint" name
  let pack ← IO.FS.readFile "scry/corpus/csharp/csharp.scry"
  let body :=
    fixtureDefs src spill ++
    s!"def pack : Scry.Rules.RulePack := Scry.Rules.parseRulePack {wizStr pack}\n" ++
    s!"def prog : Scry.Wil.Program := Scry.CsLower.Cs.programOf {wizStr (name ++ ".cs")} src spill\n" ++
    "def names (r : Scry.RuleTaint.FuncResult) : List String := Text.List.map (fun nc => nc.1) (Scry.Interproc.unmodelledCallsOf prog r)\n" ++
    "#eval Text.String.intercalate \"|\" (Text.List.concat (Text.List.map names (Scry.Interproc.analyze prog pack).results))\n"
  match ← runProbe taintImports body with
  | [ns] =>
    let ns := unquote ns
    pure (if ns.isEmpty then [] else ns.splitOn "|")
  | ms => throw (IO.userError s!"expected one #eval message, got {ms}")

/-- The read sites a `reads/*.cs` fixture lowers, one `function member` line each: the
facts `Scry.Reads` counts, with the receiver spelling dropped (`?.ToListAsync` and
`Fixtures.Repo.ToListAsync` both print `ToListAsync`). -/
def readSites (name : String) : IO (List String) := do
  let (src, spill) ← fixture "reads" name
  let body :=
    fixtureDefs src spill ++
    s!"def prog : Scry.Wil.Program := Scry.CsLower.Cs.programOf {wizStr (name ++ ".cs")} src spill\n" ++
    "def line (s : Scry.Reads.ReadSite) : String := s.func ++ \" \" ++ Scry.Reads.readMember s.callee\n" ++
    "#eval Text.String.intercalate \"|\" (Text.List.map line (Scry.Reads.readSitesOf prog))\n"
  match ← runProbe readsImports body with
  | [m] =>
    let s := unquote m
    pure (if s.isEmpty then [] else s.splitOn "|")
  | ms => throw (IO.userError s!"expected one #eval message, got {ms.length}: {ms}")

/-- The `one-read-one-statement` findings of a `reads/*.cs` fixture under `packPath`,
one `rule function pathLength` line each. -/
def readFindings (name packPath : String) : IO (List String) := do
  let (src, spill) ← fixture "reads" name
  let pack ← IO.FS.readFile packPath
  let body :=
    fixtureDefs src spill ++
    s!"def pack : Scry.Rules.RulePack := Scry.Rules.parseRulePack {wizStr pack}\n" ++
    s!"def prog : Scry.Wil.Program := Scry.CsLower.Cs.programOf {wizStr (name ++ ".cs")} src spill\n" ++
    "def line (f : Scry.Rules.RuleFinding) : String := f.rule ++ \" \" ++ f.func ++ \" \" ++ Text.Nat.repr (List.length f.path)\n" ++
    "#eval List.length prog.funcs\n" ++
    "#eval Text.String.intercalate \"|\" (Text.List.map line (Scry.Interproc.programFindings (Scry.Interproc.analyze prog pack)))\n"
  match ← runProbe readsImports body with
  | [nf, fs] =>
    if nf == "0" then throw (IO.userError s!"{name}: the frontend produced no functions")
    let fs := unquote fs
    pure (if fs.isEmpty then [] else fs.splitOn "|")
  | ms => throw (IO.userError s!"expected two #eval messages, got {ms.length}: {ms}")

/-! ## The `scry cs` fixture tree

`scry/corpus/csharp/repo/` is a small tree with two excluded directories and three
excluded file names. The group enumerates it with Lean's own `readDir` (the Wiz
interpreter cannot call `FS.listDir`), hands the listing to `Scry.Cs.walkOfPaths` (the
same exclusion rule the driver uses) and lowers the checked-in spills, so the report's
counts and coverage rows are the driver's own aggregation, not a second implementation.
`Broken.cs` is deliberately invalid C#; `KeywordIdentifier.cs` and `SlicePattern.cs` are
the two grammar-gap reproducers that now parse (CSHARP.md §8.2), so they have spills.
`Broken.cs` has none: `scry-cst` refuses a tree with `ERROR` nodes, so the test builds
the `.err` result the native path produces. -/

partial def repoCs (dir : System.FilePath) (rel : String) : IO (List (String × String)) := do
  let mut out : List (String × String) := []
  for e in ← dir.readDir do
    let name := e.fileName
    let relC := if rel.isEmpty then name else rel ++ "/" ++ name
    if ← e.path.isDir then
      out := out ++ (← repoCs e.path relC)
    else if name.endsWith ".cs" then
      out := out ++ [(relC, e.path.toString)]   -- complexity: ok (test helper: walks the 75-file fixture tree)
  pure out

def repoFiles : IO (List (String × String)) := do
  let fs ← repoCs ("scry/corpus/csharp/repo" : System.FilePath) ""
  pure (fs.toArray.qsort (fun a b => a.1 < b.1)).toList

/-- Wiz definitions for the whole tree: each `.cs` text, its spill when it has one, the
listing, and one `FileResult` per file. -/
def repoDefs (files : List (String × String)) : IO String := do
  let mut defs := ""
  let mut entries : List String := []
  let mut i := 0
  for (rel, full) in files do
    let text ← IO.FS.readFile full
    defs := defs ++ s!"def repoText{i} : String := {wizStr text}\n"
    let spillPath := (full.take (full.length - 3)).toString ++ ".cst"
    let spill? ← try some <$> IO.FS.readFile spillPath catch _ => pure none
    match spill? with
    | some spill =>
      defs := defs ++ s!"def repoSpill{i} : String := {wizStr spill}\n"   -- complexity: ok (test helper: one chunk per fixture file)
      entries := entries ++ [s!"  Scry.CsCmd.Cs.resultOfFront {wizStr rel} (Scry.CsLower.Cs.frontend {wizStr rel} repoText{i} repoSpill{i})"]   -- complexity: ok (test helper: one row per fixture file)
    | none =>
      entries := entries ++ [s!"  Scry.CsCmd.Cs.resultOfFront {wizStr rel} (.err \"no spill: the native parse rejects this file (invalid C#, or a known grammar gap; CSHARP.md §8.2)\")"]   -- complexity: ok (test helper: one row per fixture file)
    i := i + 1
  let paths := "[" ++ ", ".intercalate (files.map fun (r, _) => s!"({wizStr r}, {wizStr r})") ++ "]"
  pure (defs ++ s!"def repoPaths : List (String × String) := {paths}\n"
    ++ s!"def repoResults : List Scry.CsCmd.Cs.FileResult := [\n{",\n".intercalate entries}]\n")

/-- The tree's report, built by the same functions `scry cs` calls. -/
def repoBody (files : List (String × String)) : IO String := do
  let defs ← repoDefs files
  let pack ← IO.FS.readFile "scry/corpus/csharp/csharp.scry"
  pure (defs ++
    s!"def repoPack : Scry.Rules.RulePack := Scry.Models.RulePack.withModels (Scry.Rules.parseRulePack {wizStr pack})\n" ++
    "def repoWalk : Scry.CsCmd.Cs.Walk := Scry.CsCmd.Cs.walkOfPaths repoPaths\n" ++
    "def repoKept : List Scry.CsCmd.Cs.FileResult := Text.List.filter (fun r => Text.List.any (fun p => Text.String.eq p.1 r.path) repoWalk.files) repoResults\n" ++
    "def repoFuncs : List Scry.Wil.Func := Text.List.concat (Text.List.map (fun r => r.funcs) repoKept)\n" ++
    "def repoOrigins : Scry.Sarif.OriginMap := Scry.CsCmd.Cs.originMapOf repoKept\n" ++
    "def repoProgram : Scry.Interproc.ProgramResult := Scry.Interproc.analyzeC (Scry.CsLower.Cs.resolveCalls (Scry.Wil.program repoFuncs)) repoPack\n" ++
    "def repoFindings : List Scry.CsCmd.Cs.FindingRow := Scry.CsCmd.Cs.findingRows repoOrigins (Scry.Interproc.programFindings repoProgram)\n" ++
    "def repoDiags : List Scry.CsCmd.Cs.CoverRow := Scry.CsCmd.Cs.coverageOfDiags (Text.List.map (Scry.CsCmd.Cs.diagOfMem repoOrigins) repoProgram.warnings)\n" ++
    "def repoReport : Scry.CsCmd.Cs.Report := Scry.CsCmd.Cs.reportOf \"scry/corpus/csharp/repo\" \"directory\" repoWalk repoKept (.some \"scry/corpus/csharp/csharp.scry\") (List.length repoPack.rules) repoFindings repoDiags\n")

def oneMessage (what body : String) : IO String := do
  match ← runProbe csCmdImports body with
  | [m] => pure (unquote m)
  | ms => throw (IO.userError s!"{what}: expected one #eval message, got {ms.length}: {ms}")

def repoSummary : IO Unit := do
  let files ← repoFiles
  let body ← repoBody files
  golden "scry/corpus/csharp/repo/report.txt" (← oneMessage "repo summary" (body ++
    "#eval Scry.CsCmd.Cs.render repoReport\n"))

def repoJsonGolden : IO Unit := do
  let files ← repoFiles
  let body ← repoBody files
  golden "scry/corpus/csharp/repo/report.json" (← oneMessage "repo json" (body ++
    "#eval Json.render (Scry.CsCmd.Cs.jsonOf repoReport (Scry.CsCmd.Cs.statusOf (.report repoReport (.some .error))))\n"))

def repoCounts : IO Unit := do
  let files ← repoFiles
  let body ← repoBody files
  let m ← oneMessage "repo counts" (body ++
    "#eval \"before=\" ++ Text.Nat.repr repoReport.before ++ \" found=\" ++ Text.Nat.repr repoReport.found ++ \" excluded=\" ++ Text.Nat.repr repoReport.excluded ++ \" parsed=\" ++ Text.Nat.repr repoReport.parsed ++ \" lowered=\" ++ Text.Nat.repr repoReport.lowered ++ \" failed=\" ++ Text.Nat.repr repoReport.failed\n")
  checkEq "before=11 found=6 excluded=5 parsed=5 lowered=5 failed=1" m

def repoCoverage : IO Unit := do
  let files ← repoFiles
  let body ← repoBody files
  let m ← oneMessage "repo coverage" (body ++
    "#eval Text.String.intercalate \"|\" (Text.List.map (fun r => Scry.Rules.Severity.show r.level ++ \" \" ++ Text.Nat.repr r.count ++ \" \" ++ r.construct) repoReport.coverage)\n")
  checkEq
    ("error 1 parse failure"
     ++ "|warning 1 lambda body not lowered: assigned to local twice but never invoked in this method, so its call site is unknown"
     -- Equal severity and count sort by construct name: "unknown…" < "unmodelled…".
     ++ "|warning 1 unknown name not modelled: havoc"
     ++ "|warning 1 unmodelled-external"
     ++ "|note 1 excluded: *.Designer.cs"
     ++ "|note 1 excluded: *.g.cs"
     ++ "|note 1 excluded: bin/"
     ++ "|note 1 excluded: node_modules/"
     ++ "|note 1 excluded: obj/") m

/-- Every failed file is named: error rows are not summed into one "parse failure 3" row
with a single example (the sweep's 16 failures used to hide fifteen file names; the
two grammar-gap reproducers now parse, so only the deliberately invalid file is left). -/
def repoFailureRows : IO Unit := do
  let files ← repoFiles
  let body ← repoBody files
  let m ← oneMessage "repo failure rows" (body ++
    "#eval Text.String.intercalate \"|\" (Text.List.map (fun r => Scry.Rules.Severity.show r.level ++ \" \" ++ r.construct ++ \" \" ++ r.example) (Text.List.filter (fun r => Text.String.eq (Scry.Rules.Severity.show r.level) \"error\") repoReport.coverage))\n")
  checkEq "error parse failure src/Broken.cs" m

def repoExitCodes : IO Unit := do
  let files ← repoFiles
  let body ← repoBody files
  let ms ← runProbe csCmdImports (body ++
    "def repoEmpty : Scry.CsCmd.Cs.Report := Scry.CsCmd.Cs.reportOf \"empty\" \"directory\" (Scry.CsCmd.Cs.walkOfPaths []) [] .none 0 [] []\n" ++
    "def repoFailed : Scry.CsCmd.Cs.Report := Scry.CsCmd.Cs.reportOf \"failed\" \"directory\" (Scry.CsCmd.Cs.walkOfPaths [(\"x.cs\",\"x.cs\")]) [Scry.CsCmd.Cs.resultOfFront \"x.cs\" (.err \"no parse\")] .none 0 [] []\n" ++
    "#eval Text.Nat.repr (Scry.CsCmd.Cs.statusOf .usage)\n" ++
    "#eval Text.Nat.repr (Scry.CsCmd.Cs.statusOf (.report repoEmpty (Option.none : Option Scry.Rules.Severity)))\n" ++
    "#eval Text.Nat.repr (Scry.CsCmd.Cs.statusOf (.report repoFailed (Option.some .error)))\n" ++
    "#eval Text.Nat.repr (Scry.CsCmd.Cs.statusOf (.report repoReport (Option.none : Option Scry.Rules.Severity)))\n" ++
    "#eval Text.Nat.repr (Scry.CsCmd.Cs.statusOf (.report repoReport (Option.some .error)))\n" ++
    "#eval Text.Nat.repr (Scry.CsCmd.Cs.statusOf (.report repoReport (Option.some .warning)))\n" ++
    "#eval match Scry.CsCmd.Cs.parseArgs [\"--bogus\"] with | .error _ => \"usage-error\" | .ok _ => \"accepted\"\n")
  checkEq ["2", "3", "3", "0", "1", "1", "usage-error"] (ms.map unquote)

def group : Group where
  name := "scry-csharp"
  exercise := "scry C# frontend (tree-sitter-c-sharp view, lowering, taint)"
  parallel := true
  cases := [
    { name := "spills: every fixture's spill is tree-sitter-c-sharp and spans its text",
      run := fun _ => do
        let mut rs := []
        for (d, n) in fixtures do
          rs := rs ++ [← spillCheck d n]
        checkEq (fixtures.map fun (d, n) => s!"{d}/{n}: ok") rs },
    { name := "view: using, namespace, static class, Main, conditional, interpolation",
      run := fun _ => parseGolden "hello" },
    { name := "view: file-scoped namespace, generics, fields, properties, constructor, enum, struct, interface",
      run := fun _ => parseGolden "members" },
    { name := "view: for/foreach/while/do/if/switch/try-catch-finally/using/throw",
      run := fun _ => parseGolden "statements" },
    { name := "view: precedence, casts, is/as, new forms, lambdas, generic calls, ref/out, interpolation",
      run := fun _ => parseGolden "expressions" },
    { name := "view: record, switch expression, with, collection expression, query syntax",
      run := fun _ => parseGolden "modern" },
    { name := "view: contextual keywords as identifiers and a list-pattern slice (grammar patch)",
      run := fun _ => parseGolden "contextual" },
    { name := "lower: classes, fields, constructors, calls, strings, control flow, try/catch to Wil",
      run := fun _ => lowerGolden "basic" },
    { name := "lower: record and record struct, partial parts, switch expression, LINQ, with, collection, ctor init, async",
      run := fun _ => lowerGolden "modern" },
    { name := "lower: top-level statements become <stem>.Main (with the file's classes)",
      run := fun _ => lowerGolden "toplevel" },
    { name := "lower: out-of-scope constructs are reported by name, never skipped silently",
      run := fun _ => lowerGolden "unsupported" },
    { name := "lower: is-test bindings, is null / is not null and a conditional binding",
      run := fun _ => lowerGolden "patterns" },
    { name := "lower: switch labels compared (int, string, enum), typed binding, when guard, arms",
      run := fun _ => lowerGolden "switch" },
    { name := "lower: a multibyte character before a token keeps its name and character column",
      run := fun _ => lowerLocGolden "unicode" },
    { name := "lower: a record's and a primary constructor's implicit constructor (field stores, base call)",
      run := fun _ => lowerGolden "primary-ctor" },
    { name := "lower: known expansions (method groups, Format, FromResult, ConfigureAwait, ThrowIfNull)",
      run := fun _ => lowerGolden "expansions" },
    { name := "nullness: a T? parameter dereferenced without a guard is a finding",
      run := fun _ => do
        checkEq ["scry/memory/null-dereference"] (← nullWarnings "cwe476-deref-unsafe") },
    { name := "nullness: x != null and x is not null guards silence the dereference",
      run := fun _ => do
        checkEq ([] : List String) (← nullWarnings "cwe476-deref-safe") },
    { name := "nullness: ?. and ?? guard the receiver and yield a non-null value",
      run := fun _ => do
        checkEq ([] : List String) (← nullWarnings "cwe476-coalesce-safe") },
    { name := "nullness: a non-null-annotated local assigned null is nullable-assignment plus a dereference",
      run := fun _ => do
        checkEq ["scry/cs/nullable-assignment", "scry/memory/null-dereference"]
          (← nullWarnings "cwe476-annotated-unsafe") },
    { name := "nullness: ! records an assertion and suppresses the dereference alarm",
      run := fun _ => do
        checkEq ([] : List String) (← nullWarnings "cwe476-forgiving-safe") },
    { name := "nullness: a T? field read is maybe-null, so the next member access is a finding",
      run := fun _ => do
        checkEq ["scry/memory/null-dereference"] (← nullWarnings "cwe476-field-unsafe") },
    { name := "nullness: the annotation EDB publishes nullable(var) and nonnull(var)",
      run := fun _ => do
        checkEq "nullable(NullFixtures.Unsafe.Length, %0)" (← nullEdb "cwe476-deref-unsafe")
        checkEq "nonnull(NullFixtures.Violation.Length, %1)" (← nullEdb "cwe476-annotated-unsafe") },
    { name := "lower: ?. and ?? lower as guarded branches (the null path yields default)",
      run := fun _ => nullGolden "cwe476-coalesce-safe" },
    { name := "lower: the ! null-forgiving operator copies its operand and records an assertion",
      run := fun _ => nullGolden "cwe476-forgiving-safe" },
    { name := "nullness: as and FirstOrDefault are maybe-null, so assigning them to a non-null local is a violation",
      run := fun _ => do
        checkEq ["scry/cs/nullable-assignment", "scry/memory/null-dereference",
          "scry/cs/nullable-assignment", "scry/memory/null-dereference"]
          (← nullWarnings "cwe476-models-unsafe") },
    { name := "macro guard: an unknown name is still a havoc with a warning, not a value",
      run := fun _ => do
        let text ← loweredText "expansions"
        let has (sub : String) : Bool := (text.splitOn sub).length > 1
        checkEq [true, false, true, true, false]
          [has "unknown name Mystery not modelled: havoc",
           has "unknown name Handlers.Sink",
           has "fnptr $method:Demo.Expansions.Handlers.Sink",
           has "$str:Sink",
           has "$str:nameof"] },
    { name := "silent skip: every out-of-scope construct keeps the warning that names it",
      run := fun _ => do
        let mut missing : List String := []
        for name in ["modern", "toplevel", "unsupported"] do
          let text ← loweredText name
          for (n, sub) in requiredWarnings do
            if n == name && !((text.splitOn sub).length > 1) then
              missing := s!"{name}: no warning contains \"{sub}\"" :: missing
        checkEq ([] : List String) missing.reverse },
    { name := "lower: a lowered C# loop runs under Wil.runFunction (Sum(10) = 45, Fact(5) = 120)",
      run := fun _ => do
        let (src, spill) ← fixture "lower" "basic"
        let body :=
          fixtureDefs src spill ++
          "def prog : Scry.Wil.Program := Scry.CsLower.Cs.programOf \"basic.cs\" src spill\n" ++
          "#eval Scry.Wil.Result.show (Scry.Wil.runFunction prog 10000 \"Demo.Calc.Sum\" [Scry.Wil.Val.ofNat 32 .true 10])\n" ++
          "#eval Scry.Wil.Result.show (Scry.Wil.runFunction prog 10000 \"Demo.Calc.Fact\" [Scry.Wil.Val.ofNat 32 .true 5])\n"
        let ms ← runProbe lowerImports body
        checkEq ["\"ok 45\"", "\"ok 120\""] ms },
    { name := "lower: a lambda assigned to a local and a direct lambda passed to a known callee",
      run := fun _ => lowerGolden "lambda" },
    { name := "lower: field and property initialisers run in declaration order (ctor and synthetic .cctor)",
      run := fun _ => lowerGolden "init-order" },
    { name := "lower: the constructors run the initialisers (Seeded.Check = 42 under Wil)",
      run := fun _ => do
        let (src, spill) ← fixture "lower" "init-order"
        let body :=
          fixtureDefs src spill ++
          "def prog : Scry.Wil.Program := Scry.CsLower.Cs.programOf \"init-order.cs\" src spill\n" ++
          "#eval Scry.Wil.Result.show (Scry.Wil.runFunction prog 10000 \"Demo.InitOrder.Seeded.Check\" ([] : List Scry.Wil.Val))\n"
        let ms ← runProbe lowerImports body
        checkEq ["\"ok 42\""] ms },
    { name := "lower: a local function is a function with its captures as parameters, called directly",
      run := fun _ => lowerGolden "local-function" },
    { name := "lower: lock/fixed/checked/unsafe/label/#if bodies are ordinary code",
      run := fun _ => lowerGolden "wrappers" },
    { name := "lower: a lambda passed directly to a modelled callee is lowered at the call site",
      run := fun _ => lowerGolden "lambda-direct" },
    { name := "taint: CWE-78, console input concatenated into Process.Start fires command-injection",
      run := fun _ => do
        let fs ← taintFindings "cwe78-process-unsafe"
        checkEq ["command-injection Fixtures.Runner.Main System.Diagnostics.Process.Start arg 1"] fs },
    { name := "taint: CWE-78 sanitised twin (int.Parse before Process.Start) has no finding",
      run := fun _ => do
        let fs ← taintFindings "cwe78-process-safe"
        checkEq ([] : List String) fs },
    { name := "taint: CWE-78 through a field initialiser run by the implicit constructor",
      run := fun _ => do
        let fs ← taintFindings "cwe78-fieldinit-unsafe"
        checkEq ["command-injection Fixtures.FieldShell.Run System.Diagnostics.Process.Start arg 1"] fs },
    { name := "taint: CWE-78 inside a lock body",
      run := fun _ => do
        let fs ← taintFindings "cwe78-lock-unsafe"
        checkEq ["command-injection Fixtures.LockShell.Run System.Diagnostics.Process.Start arg 1"] fs },
    { name := "taint: CWE-78 across a local function (the sink is in the hoisted function)",
      run := fun _ => do
        let fs ← taintFindings "cwe78-local-function-unsafe"
        checkEq ["command-injection Fixtures.LocalShell.Run.$local:Launch System.Diagnostics.Process.Start arg 1"] fs },
    { name := "taint: CWE-78 through a direct lambda at a modelled callee (ForEach), safe twin quiet",
      run := fun _ => do
        let fs ← taintFindingsEntry "cwe78-linq-lambda-unsafe"
        checkEq ["command-injection Fixtures.CallbackShell.Run System.Diagnostics.Process.Start arg 1"] fs
        let safe ← taintFindingsEntry "cwe78-linq-lambda-safe"
        checkEq ([] : List String) safe },
    { name := "taint: CWE-78 through interpolation and a ProcessStartInfo object (constructor and receiver)",
      run := fun _ => do
        let fs ← taintFindings "cwe78-startinfo-unsafe"
        checkEq ["command-injection Fixtures.Pinger.Ping System.Diagnostics.ProcessStartInfo..ctor arg 1",
          "command-injection Fixtures.Pinger.Ping System.Diagnostics.Process.Start arg 0"] fs },
    { name := "taint: CWE-78 across an instance helper (parameter and return summary)",
      run := fun _ => do
        let fs ← taintFindings "cwe78-helper-unsafe"
        checkEq ["command-injection Fixtures.Shell.Run System.Diagnostics.Process.Start arg 1"] fs },
    { name := "taint: a modelled String operation between source and sink neither warns nor launders",
      run := fun _ => do
        let fs ← taintFindings "cwe78-stringop-unsafe"
        checkEq ["command-injection Fixtures.Slicer.Main System.Diagnostics.Process.Start arg 1"] fs
        let us ← taintUnmodelled "cwe78-stringop-unsafe"
        checkEq ["System.Diagnostics.Process.Start"] us },
    { name := "taint: a method group carries the flow to the method it names (and a re-assignment clears it)",
      run := fun _ => do
        let fs ← taintFindings "cwe78-macro-unsafe"
        checkEq ["command-injection Fixtures.Macro.Dispatcher.Sink System.Diagnostics.Process.Start arg 0"] fs
        let us ← taintUnmodelled "cwe78-macro-unsafe"
        checkEq ["System.Diagnostics.Process.Start"] us },
    { name := "models: CLR reads and ASP.NET fluent calls are covered; writes and bare C names are not",
      run := fun _ => do
        let ms ← runProbe modelImports (
          "#eval if Scry.Models.isModelled \"System.Int32[].get_Length\" then 1 else 0\n" ++
          "#eval if Scry.Models.isModelled \"System.Int32[].get_Item\" then 1 else 0\n" ++
          "#eval if Scry.Models.isModelled \"?.get_TenantId\" then 1 else 0\n" ++
          "#eval if Scry.Models.isModelled \"System.String.Concat\" then 1 else 0\n" ++
          "#eval if Scry.Models.isModelled \"?.Produces\" then 1 else 0\n" ++
          "#eval if Scry.Models.isModelled \"System.Array.$new\" then 1 else 0\n" ++
          "#eval if Scry.Models.isModelled \"System.Collections.Generic.Dictionary.set_Item\" then 0 else 1\n" ++
          "#eval if Scry.Models.isModelled \"get_Length\" then 0 else 1\n" ++
          "#eval List.length (Scry.Models.sourcesOf \"System.Console.ReadLine\")\n")
        checkEq ["1", "1", "1", "1", "1", "1", "1", "1", "1"] (ms.map unquote) },
    { name := "cs: the fixture tree's walk counts (before/after exclusions, parsed/lowered/failed)",
      run := fun _ => repoCounts },
    { name := "cs: the summary lists every skipped or warned construct with a count and an example",
      run := fun _ => repoCoverage },
    { name := "cs: every parse failure is its own row, with its file named",
      run := fun _ => repoFailureRows },
    { name := "cs: the human report (counts, findings and coverage rows)",
      run := fun _ => repoSummary },
    { name := "cs: the JSON report (same counts, findings by rule and exit status)",
      run := fun _ => repoJsonGolden },
    { name := "cs: exit 0 clean, 1 gated, 2 usage, 3 nothing analysed",
      run := fun _ => repoExitCodes },
    { name := "taint: CWE-78 through a LINQ query, a switch expression, a record field and a with copy",
      run := fun _ => do
        let fs ← taintFindings "cwe78-modern-unsafe"
        checkEq ["command-injection Fixtures.Modern.CommandEndpoints.Run System.Diagnostics.ProcessStartInfo.set_Arguments arg 1"] fs },
    { name := "taint: CWE-117, an entry parameter reaches a log sink (log-injection)",
      run := fun _ => do
        let fs ← taintFindingsEntry "cwe117-log-unsafe"
        checkEq ["log-injection Fixtures.Logger.Record ILogger.LogWarning arg 2"] fs },
    { name := "taint: CWE-117 safe twin logs a constant, so there is no finding",
      run := fun _ => do
        let fs ← taintFindingsEntry "cwe117-log-safe"
        checkEq ([] : List String) fs },
    { name := "taint: CWE-78 sanitised twin (int.Parse) over the same constructs has no finding",
      run := fun _ => do
        let fs ← taintFindings "cwe78-modern-safe"
        checkEq ([] : List String) fs },
    { name := "taint: CWE-78 through a pattern binding (the sink is on the test's true edge)",
      run := fun _ => do
        let fs ← taintFindings "cwe78-pattern-unsafe"
        checkEq ["command-injection Fixtures.PatternGate.Run System.Diagnostics.Process.Start arg 1"] fs },
    { name := "taint: CWE-78 through a switch label's typed binding, statement and arm",
      run := fun _ => do
        let fs ← taintFindings "cwe78-switch-unsafe"
        checkEq ["command-injection Fixtures.SwitchGate.Run System.Diagnostics.Process.Start arg 1",
          "command-injection Fixtures.SwitchGate.RunExpression System.Diagnostics.Process.Start arg 1"] fs },
    { name := "taint: CWE-78 across an await (the awaited Task<T> value reaches the setter sink)",
      run := fun _ => do
        let fs ← taintFindings "cwe78-await-unsafe"
        checkEq ["command-injection Fixtures.AsyncShell.Run System.Diagnostics.ProcessStartInfo.set_Arguments arg 1"] fs },
    { name := "taint: CWE-78 through an invoked lambda (captured value and a sink in the body)",
      run := fun _ => do
        let fs ← taintFindings "cwe78-lambda-unsafe"
        checkEq ["command-injection Fixtures.LambdaShell.Run System.Diagnostics.Process.Start arg 0"] fs },
    { name := "taint: CWE-78 through a modelled BCL call (Process.get_StartInfo -> set_Arguments)",
      run := fun _ => do
        let fs ← taintFindings "cwe78-bcl-unsafe"
        checkEq ["command-injection Fixtures.BclShell.Run System.Diagnostics.ProcessStartInfo.set_Arguments arg 1"] fs },
    { name := "reads: one-read-one-statement counts every read terminal in a method and skips a single read",
      run := fun _ => do
        checkEq
          ["Fixtures.WidgetReader.ReadTwiceAsync ToListAsync",
           "Fixtures.WidgetReader.ReadTwiceAsync ToListAsync",
           "Fixtures.WidgetReader.ReadOnceAsync ToListAsync",
           "Fixtures.WidgetReader.ReadThroughHelperAsync ReadAsync",
           "Fixtures.WidgetReader.ReadThroughHelperAsync ToListAsync",
           "Fixtures.WidgetTotals.ReadAsync ToListAsync"]
          (← readSites "one-read-one-statement")
        checkEq
          ["one-read-one-statement Fixtures.WidgetReader.ReadThroughHelperAsync 2",
           "one-read-one-statement Fixtures.WidgetReader.ReadTwiceAsync 2"]
          (← readFindings "one-read-one-statement" "scry/rules/read-count.scry") },
    { name := "reads: the rule is opt-in (the default C# pack selects no read-count analysis)",
      run := fun _ => do
        checkEq ([] : List String)
          (← readFindings "one-read-one-statement" "scry/corpus/csharp/csharp.scry") },
    { name := "save-presence: the pack is one forbidden rule matching any SaveChangesAsync",
      run := fun _ => do
        let pack ← IO.FS.readFile "scry/rules/save-presence.scry"
        let body :=
          s!"def pack : Scry.Rules.RulePack := Scry.Rules.parseRulePack {wizStr pack}\n" ++
          "#eval Nat.beq (List.length (Scry.Rules.RulePack.forbiddenRules pack)) 1\n" ++
          "#eval Scry.Rules.nameMatches \"*SaveChangesAsync\" \"DbContext.SaveChangesAsync\"\n" ++
          "#eval Scry.Rules.nameMatches \"*SaveChangesAsync\" \"SaveChangesAsync\"\n" ++
          "#eval Scry.Rules.nameMatches \"*SaveChangesAsync\" \"SaveChanges\"\n"
        checkEq [".true", ".true", ".true", ".false"] (← runProbe readsImports body) }
  ]

builtin_initialize registerGroup group

end Tests.ScryCSharp
