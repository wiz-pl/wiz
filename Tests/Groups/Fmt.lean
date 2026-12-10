import Wiz
import Tests.Harness

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

/-!
# `wiz fmt` gate

A fixed, small corpus that must format idempotently and whose reprint must parse with the
same tables. It runs as `lake test -- '=fmt'` (the `fmt` group). The formatter's own
`--self-test` fixtures (`Wiz/Format.lean`) cover the constructs; this group keeps the
formatter honest on real files, including comments and the layout-sensitive constructs in
the library and the tour.

The files are read from the checkout's `lib/`, `examples/` (Lake runs tests from the
repository root). Each file is formatted twice: the second run must leave the first
reprint exactly as it is, and neither run may refuse a command.
-/

namespace Tests.Fmt

/-- The gate's fixed corpus: small files with different constructs (imports, deriving,
tactics, structures, implicit binders, comments). Hdl files are left out: importing
`Hdl.Core` makes a case take half a minute, which is not a fast gate. -/
def corpus : List String := [
  "lib/Logic.wiz",
  "lib/Text.wiz",
  "lib/Vec.wiz",
  "examples/tactics.wiz",
  "examples/tour/03-structures.wiz",
  "examples/tour/06-proofs.wiz"
]

/-- The frontend state for `path`: the toolchain's `lib/` and the file's own directory as
module roots, so imports and `syntax` declarations are the ones the file really sees. -/
def initial (path : String) (src : String) : IO (CommandState ZeroOneMany) := do
  let root := (System.FilePath.mk path).parent.getD "."
  let mods ← Module.loadClosure ["lib", root] src
  pure { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }

def fail (path what : String) (why : Array String) : IO Unit :=
  throw (IO.userError s!"{path}: {what}: {" ".intercalate why.toList}")

/-- Format `path`; the reprint must parse and be a fixed point. -/
def checkFile (path : String) : IO Unit := do
  let src ← IO.FS.readFile path
  let once := Fmt.run (← initial path src) src {}
  unless once.errors.isEmpty do fail path "the file does not parse" once.errors
  unless once.refused.isEmpty do fail path "a command was refused" once.refused
  let twice := Fmt.run (← initial path once.text) once.text {}
  unless twice.errors.isEmpty do fail path "the reprint does not parse" twice.errors
  unless twice.refused.isEmpty do fail path "the reprint has a refused command" twice.refused
  checkEq once.text twice.text

/-- The state the Wiz formatter is compiled from: the module `Fmt` and its imports. -/
def wizInitial : IO (CommandState ZeroOneMany) := do
  let mods ← Module.loadClosure ["lib"] "import Fmt\n"
  pure (runFrontend (R := ZeroOneMany) "import Fmt\n"
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule })

/-- The Wiz formatter, compiled once per process (the `=fmt` differential cases share it). -/
initialize wizRef : IO.Ref (Option Wiz.Fmt.WizFmt) ← IO.mkRef none

def wizFormatter : IO Wiz.Fmt.WizFmt := do
  match ← wizRef.get with
  | some w => pure w
  | none =>
    let s ← wizInitial
    match Wiz.Fmt.prepareWiz s with
    | .error e => throw (IO.userError s!"cannot compile the Wiz formatter: {e}")
    | .ok w =>
      unless w.failed.isEmpty do
        throw (IO.userError s!"the Wiz formatter has unerasable declarations: {w.failed}")
      wizRef.set (some w)
      pure w

/-- The Wiz formatter (`lib/Fmt.wiz`) gives the same text, refusals and parse errors as
the Lean reference formatter on this file. -/
def checkWizFile (w : Wiz.Fmt.WizFmt) (path : String) : IO Unit := do
  let src ← IO.FS.readFile path
  let lean := Fmt.run (← initial path src) src {}
  let wiz := Wiz.Fmt.runWiz w (← initial path src) src {}
  checkEq ("\n".intercalate lean.errors.toList) ("\n".intercalate wiz.errors.toList)
  checkEq lean.text wiz.text
  checkEq ("\n".intercalate lean.refused.toList) ("\n".intercalate wiz.refused.toList)

/-- The selfhost conversion (`selfhost/FmtConv.wiz`): the parser's `SpT` span tree and
`Tables.cats` become `Elab.Stx`/`Elab.Format`, and `Elab.run` (the Wiz-side interpreter)
formats the command with no Lean host. The sample is the seed's `command.namespace` rule;
`namespace Foo` must come back byte for byte. -/
def checkSelfhostConv : IO Unit := do
  let src := "import selfhost.FmtConv\nimport selfhost.Tables\nimport Deriving\n" ++
    "def stx0 : Syntax := Syntax.mkNode \"command.namespace\" (List.cons (.atom \"namespace\") (List.cons (.ident \"Foo\") List.nil))\n" ++
    "def sp0 : Option SpT := .some (.node \"command.namespace\" 0 13 (.cons (.leaf 0 9) (.cons (.leaf 10 13) .nil)))\n" ++
    "#eval (runFmt 100 stx0 sp0 (convCats cats) \"namespace Foo\")\n"
  let mods ← Module.loadClosure ["lib", "."] src
  let s := runFrontend (R := ZeroOneMany) src
    { loader := fun m => (mods[m]?).map (·.2), trustedModule := Tests.libModule }
  let errs := (s.messages.filter (·.severity == .error)).map (·.render src)
  unless errs.isEmpty do
    throw (IO.userError s!"selfhost conversion errors:\n{"\n".intercalate errs.toList}")
  let infos := (s.messages.filter (·.severity == .info)).toList.map (·.text)
  checkEq "Option.some \"namespace Foo\"" ("\n".intercalate infos)

def group : Group where
  name := "fmt"
  exercise := "11aa: wiz fmt gate (idempotence and reparse)"
  cases := corpus.map (fun path => { name := path, run := fun _ => checkFile path }) ++
    corpus.map (fun path => { name := s!"{path} (Wiz)", run := fun _ => do checkWizFile (← wizFormatter) path }) ++
    [{ name := "selfhost SpT/table conversion (Elab.run)", run := fun _ => checkSelfhostConv }]

builtin_initialize registerGroup group

end Tests.Fmt
