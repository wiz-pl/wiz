import Wiz.Elab.Recursor
import Wiz.Elab.Mark
import Wiz.Compiler.Run
import Wiz.Compiler.Native
import Wiz.Compiler.IRRun
import Wiz.Compiler.Lower
import Wiz.FFI.CParse
import Wiz.FFI.CGlue
import Wiz.Compiler.C
import Wiz.Elab.ProcMacro
import Wiz.HostMFfi
import Wiz.Elab.Reflect
import Wiz.Frontend.Parse
import Wiz.Elab.Witness
import Wiz.Elab.Info
import Wiz.Lint.Basic
import Wiz.Elab.Registry

/-!
# Elaborating commands

* `def f binders : T := v`: elaborate the binders into a local context, then `T` and
  `v` inside it, abstract over the binders, zonk, and hand the result to the
  **kernel** (`addDecl`). The kernel re-checks everything, including quantities, so
  linearity errors come from there.
* `axiom f binders : T`
* `#check t`: print `t : T` without inserting implicit arguments.
* `#reduce t`: print the normal form of `t`.
* `#eval t`: evaluate `t` and print the value through its `Repr` instance; a type with no
  instance is refused (the instance search's message, at the term).
* `#term t`: print the evaluated value read back as a term (what `#eval` printed before
  it printed through `Repr`; the self-hosted frontend prints its kernel's term).
* `syntax`, `declare_syntax_cat`: update the parser tables.

There is no recursion: a definition can't mention itself, because its name isn't in
the environment until the kernel has accepted it. Recursion over data arrives in
stage 4, through eliminators.
-/

namespace Wiz

open Elab

variable {R : Type} [QRig R] [DecidableEq R] [ToString R] [QuantitySyntax R]

inductive Severity where
  | info
  | error
  | warning
  deriving BEq, Repr, Inhabited

structure Msg where
  info : SourceInfo
  severity : Severity
  text : String
  /-- a stable name for the kind of error (`unknown-identifier`, …), or `""` -/
  code : String := ""
  /-- (lint) a finding's stable baseline key (a declaration name plus an occurrence,
  never a line); `""` for an ordinary message. `Lint.Finding.toMsg` carries it, so a
  baseline can be compared without re-running the rule. -/
  anchor : String := ""
  deriving Repr, Inhabited

def Msg.render (input : String) (m : Msg) : String :=
  let (l, c) := lineCol input m.info.start
  let sev := match m.severity with | .error => "error" | .warning => "warning" | .info => "info"
  s!"{l + 1}:{c + 1}: {sev}: {m.text}"

/-- The error at an `import` of a module `m` (text `src`) whose own check reported
`errs`. Its own errors are listed once, one per line with their positions in `m`; an
error that is itself about a module `m` imports (code `module-errors`) is passed on as
it is, named through `m`, instead of nested inside another list. So a broken module's
errors appear once in every importer, however deep. -/
def importErrorsText (m : String) (src : String) (errs : Array Msg) : String :=
  let own := errs.filter (·.code != "module-errors")
  let through := errs.filter (·.code == "module-errors")
  let ownTxt := if own.isEmpty then "" else
    s!"module {m} has errors:" ++ String.join (own.toList.map fun e => s!"\n  {m}:{e.render src}")
  let throughTxt := through.toList.map fun e => s!"imported module {m} → {e.text}"
  "\n".intercalate ((if ownTxt.isEmpty then [] else [ownTxt]) ++ throughTxt)

/-- The normalized options of a `test` line (`lib/Test.wiz`): the implementation(s)
the case is for, the expectation, its output payload, and the declared time limit.
Malformed options are collected with their position, not raised: they are reported by
the command that owns them, and an error in a test file is the file's error. -/
structure TestOpts where
  /-- `lean`, `wiz`, `both`; empty is `both` -/
  impls : List String := []
  /-- seconds, for an out-of-process driver; the in-process check is bounded by the
  checker itself -/
  timeout : Option Nat := none
  /-- malformed options, with their position -/
  errors : Array (SourceInfo × String) := #[]
  deriving Inhabited

/-- Read the `test_opt` children of a `test` line (`lib/Test.wiz`). -/
def parseTestOpts (opts : Array Syntax) : TestOpts :=
  let bad (info : SourceInfo) (text : String) (o : TestOpts) : TestOpts :=
    { o with errors := o.errors.push (info, text) }
  let o := opts.foldl (init := {}) fun o opt =>
    match opt.kind with
    | "test_opt.optImpl" => match (opt.getArg 1).getId? with
      | some n => { o with impls := o.impls ++ [n] }
      | none => bad opt.info "impl needs an implementation (lean, wiz or both)" o
    | "test_opt.optTimeout" => match (opt.getArg 1).getNat? with
      | some n => { o with timeout := some n }
      | none => bad opt.info "timeout needs a number of seconds" o
    | k => bad opt.info s!"unknown test option '{k}'" o
  o

/-- The implementation names a `test` line asks for, normalized (`both` when none is
written). -/
def TestOpts.implNames (o : TestOpts) : List String :=
  if o.impls.isEmpty then ["both"] else o.impls

/-- The `impl …` text of a test's result line. -/
def TestOpts.implText (o : TestOpts) : String := ", ".intercalate o.implNames

/-- Whether the implementation `impl` (`lean` for the Lean host, `wiz` for the
self-hosted compiler) should run this case. -/
def TestOpts.wants (o : TestOpts) (impl : String) : Bool :=
  o.implNames.contains impl || o.implNames.contains "both"

/-- One stable line of `test.runner` output. -/
def testLine (verdict desc implText detail : String) : String :=
  let d := if detail.isEmpty then "" else ": " ++ detail
  s!"test {verdict}: \"{desc}\" (impl {implText}){d}"

/-- (11s) A declaration, for documentation: what made it (`def`, `inductive`,
`structure`, `class`, `instance`, `axiom`, `coinductive`, `extern`, …, or `constructor`
and `field` for those of a type, `auxiliary` for what the elaborator adds for its own
use), its doc comment (`/-- … -/`, Markdown, delimiters and indentation removed), and,
for a constructor or field, its type. -/
structure DeclDoc where
  kind : String
  doc : Option String := none
  parent : Option Name := none
  /-- where it is declared (its command, constructor or field; an offset in its module):
  a `mutual` block's definitions each have their own -/
  start : Nat := 0
  deriving Inhabited, Repr, BEq

/-- (lint P1) One rule a package lint module registered with a `lint` command. The
metadata is the registry's data; `runner` names the module's pure `String → String`
function, which reads the stable `Lint.Command` view and writes its findings. -/
structure LintRuleDecl where
  code : String := ""
  name : String := ""
  category : Lint.Category := .api
  defaultSeverity : Lint.Severity := .warning
  scope : Lint.Scope := .declaration
  requires : List Lint.Capability := []
  suppressible : Bool := true
  runner : Name := "_"
  deriving Repr, Inhabited

/-- (lint P1) The header a package lint module declares with `lint-set`: the set's name,
the ABI range it was written against, and the capabilities its rules may read. The
registry checks every rule's `requires` against `capabilities`. -/
structure LintSetDecl where
  name : String := ""
  abi : String := ""
  capabilities : List Lint.Capability := []
  rules : Array LintRuleDecl := #[]
  deriving Repr, Inhabited

/-- (lint P1) A validated package lint set: the metadata and the erased code of the
set's module (its runners run in the interpreter, never as host code). -/
structure LintPackageSet where
  name : String
  abi : String
  capabilities : List Lint.Capability
  rules : Array LintRuleDecl
  code : Code := {}
  deriving Inhabited

/-- Is a definition's body syntactically a constructor application (an identifier, a dotted
constructor, an application, a list literal, a tuple, a numeral or a string)? Only those can
be a `[match_pattern]`: the body is put in place of a pattern, and `patView` needs a
constructor application there. -/
def isCtorShapedStx : Syntax → Bool
  | .node _ k _ =>
    k == "term.app" || k == "term.ident" || k == "term.dotIdent" || k == "term.listLit" ||
    k == "term.tuple" || k == "term.num" || k == "term.str" || k == "term.anon"
  | _ => false

/-- The persistent environment: declarations, parser tables, registrations, options and
 elaboration metadata. It is an immutable value; a command produces a new `CommandEnv`
 that shares its unchanged structure. Transient per-command state lives in
 `CommandState`. -/
structure CommandEnv (R : Type) where
  globals : Globals R := {}
  tables : ParserTables := Builtin.tables
  /-- coinductive types and their observations (name, recursive?) -/
  coinductives : List (Name × List (Name × Bool)) := []
  /-- `builtin key := name` registrations -/
  builtins : List (Name × Name) := []
  /-- `attribute [macro k] f` registrations, latest first -/
  procMacros : List (Name × Name) := []
  /-- `attribute [tactic k] f` registrations, latest first -/
  tactics : List (Name × Name) := []
  /-- (B1) `attribute [term_elab k] f` registrations, latest first -/
  termElabs : List (Name × Name) := []
  /-- (6h S2) `attribute [simp] f` registrations, latest first (the default set `simp`
  uses; `local` ones are dropped by `endModule`) -/
  simpLemmas : List SimpLemma := []
  /-- `[match_pattern]` candidates: a `def` whose body is (syntactically) a constructor
  application, kept as its parameters and body. Only the attribute makes one usable in a
  pattern, as in Lean. -/
  matchPatDefs : List (Name × List Name × Syntax) := []
  /-- the definitions `attribute [match_pattern]` activated: a pattern `f p…` is read as
  `f`'s body with `p…` put for its parameters (`expandPattern` in `Wiz/Elab/Term.lean`) -/
  matchPats : List (Name × List Name × Syntax) := []
  /-- (HD8) `attribute [macro k] f` for `f : CommandMacro`, and `attribute [deriver C] f`,
  latest first -/
  cmdMacros : List (Name × Name) := []
  derivers : List (Name × Name) := []
  /-- the erased code of every registered macro and tactic, made on first use (a `Thunk`
  remembers its value) and remade when one is registered -/
  metaCode : Thunk (Except String Code) := Thunk.pure (.ok {})
  /-- type classes and instances (stage 7) -/
  classes : List ClassInfo := []
  instances : Array InstanceInfo := #[]
  /-- preprocessed C headers, for `import_c` (the command line runs the preprocessor) -/
  cHeaders : String → Option String := fun _ => none
  /-- the C functions glue code may call: from imported headers, and earlier glue -/
  cFuncs : List (String × List FFI.GTy × FFI.GTy) := []
  /-- (9i) the structs of imported headers, for glue code: fields by spelling -/
  cStructs : List (String × List (String × FFI.GTy)) := []
  /-- C code to emit: header includes and the glue functions -/
  cCode : Array String := #[]
  /-- foreign pointer types and their finalizers -/
  foreignTypes : List (Name × String) := []
  /-- (9f) where the `link_c "f.c"` files are: by module (`""`: the main file) and the path
  as written, the file's absolute path, or `none` if it doesn't exist (the command line
  resolves them, relative to each module's file: the frontend is pure). Without a
  resolver (the language server), paths are kept as written and not checked. -/
  cSources : Option (String → String → Option String) := none
  /-- (include-str) the contents of the `include_str "f"` files: by module (`""`: the main
  file) and the path as written, the file's contents or the error to report at the include.
  The drivers read them, relative to each `.wiz` file (`Module.includeTable`): the
  frontend is pure and macros stay pure. The command line reads them in
  `Main.elaborate`; the language server from each document's URI (`LSP.includeTable`).
  With no resolver at all, an `include_str` is an error. -/
  includes : Option (String → String → Except String String) := none
  /-- (9f) the C files to compile and link with the program, and the libraries (`link_lib`) -/
  linkC : Array String := #[]
  linkLibs : Array String := #[]
  /-- (lint P1) what a package lint module's `lint-set`/`lint` commands declared; the
  loader reads it once, and a target elaboration never carries it -/
  lintSetDecl : LintSetDecl := {}
  /-- record the expected type of every checked term (the language server turns it on) -/
  termInfo : Bool := false
  declSites : Std.HashMap Name (SourceInfo × String) := {}
  /-- (11s) what each declaration is and its doc comment (`/-- … -/`), for `wiz doc` and
  hovers: filled by the frontend (`runFrontend.step`), replayed by the cache -/
  declDocs : Std.HashMap Name DeclDoc := {}
  /-- the module being elaborated (`""` for the main file) -/
  module : String := ""
  /-- (13t) the `namespace`s opened in this file, innermost first, with where each was
  declared (for a missing `end` at the end of the file), and the `open`s and aliases the
  block started with (`open` is block-scoped: `end` restores them) -/
  nsStack : List (Name × SourceInfo × List Name × List (Name × Name)) := []
  /-- the modules whose `builtin` registrations are trusted: the toolchain's library
  (`lib/`). The main file never is, nor a module from a `-I` directory. -/
  trustedModule : String → Bool := fun _ => false
  /-- (27a) `--trust-native`: `native_refl` may decide a closed equation by running it
  (off by default: it trusts the compiler, see `Native.lean`) -/
  trustNative : Bool := false
  /-- (27a) `--native-fuel N`: the interpreter steps `native_refl` may take -/
  nativeFuel : Nat := NativeRun.defaultFuel
  /-- (28) solvers: `--sat-solver`, `--solver-timeout`, the answer cache -/
  smt : Smt.Config := {}
  /-- macro rules, latest first -/
  macros : List MacroRule := []
  /-- (11q) where each syntax kind and syntax category was declared (the command's range,
  and module), for go to definition on syntax -/
  kindSites : Std.HashMap Name (SourceInfo × String) := {}
  catSites : Std.HashMap Name (SourceInfo × String) := {}
  nextScope : Nat := 1000000
  /-- inside the commands a `mutual` block of inductive types expands to: its family's
  constructors are named by their members (`A.c`, `ctorConst`) -/
  mutualCtors : Bool := false
  /-- (13m) what `local` commands of the module being elaborated added, latest first: node
  kinds and syntax categories, and macro rules and `attribute [macro]` registrations
  (numbered from the oldest). They are dropped when the module's import ends
  (`CommandState.endModule`). -/
  localKinds : List Name := []
  localCats : List Name := []
  localRules : List Nat := []
  localProcs : List Nat := []
  /-- (11w) `local instance`s: their positions in `instances` (numbered from the oldest) -/
  localInsts : List Nat := []
  /-- (6h S2) `local attribute [simp]` registrations: their positions in `simpLemmas`
  (numbered from the oldest) -/
  localSimps : List Nat := []
  /-- `local attribute [term_elab k] f` registrations: their positions in `termElabs`. Lean's
  registry is a `ScopedEnvExtension`, so a term elaborator registered `local` is visible only
  in its own module; without this the attribute was refused outright. -/
  localTermElabs : List Nat := []
  /-- `local attribute [tactic k] f` registrations: their positions in `tactics` (the same
  scoped behaviour, for the sibling registry). -/
  localTactics : List Nat := []
  /-- the attribute registry, latest first: the built-in names and user no-ops
  (`register_attribute`). `[inline]` and every no-op application are looked up here. -/
  attrDecls : List AttributeDecl := builtinAttributes
  /-- the option registry, latest first (`pp.notation`, `pp.all`, and user no-ops from
  `register_option`). -/
  optDecls : List OptDecl := builtinOptions
  /-- the options explicitly set in this module; an option not here has its declared
  default (`CommandState.optValue?`). A module's options end with its import. -/
  optValues : Std.HashMap Name OptValue := {}
  /-- `--set-option NAME=VALUE` from the command line, as written: read by
  `optValue?` against the option's declared kind, so the CLI never guesses a type
  before the module that registers the option is loaded. The CLI wins over a file's
  `set_option`; a value that does not parse is reported at the `register_option`. -/
  cliOptions : List (Name × String) := []
  /-- no-op attribute applications `(attribute, target, arguments)`, latest first -/
  attrUses : List (Name × Name × Array String) := []
  /-- (local) the positions of no-op applications that end with the module -/
  localAttrUses : List Nat := []
  /-- (local) the positions of attributes registered by `local register_attribute` -/
  localAttrDecls : List Nat := []
  /-- (local) the positions of options registered by `local register_option` -/
  localOptDecls : List Nat := []
  /-- (11r) unexpanders declared with `app_unexpander c` and `attribute [app_unexpander c] f`,
  latest first, and which of them are `local` (numbered from the oldest) -/
  ppUser : List UnexpanderEntry := []
  localPP : List Nat := []
  /-- (11r) the atoms of `syntax`/`notation` rules as declared, whitespace included, by
  node kind: they decide the spacing of printed notation -/
  rawAtoms : Std.HashMap Name (Array String) := {}

/-- The command loop state: the persistent environment (inherited fields are accessed and
 updated directly, e.g. `s.globals`) plus the transient session data. -/
structure CommandState (R : Type) extends CommandEnv R where
  messages : Array Msg := #[]
  /-- library sources by module name (supplied by the caller: the frontend is pure) -/
  loader : Name → Option String := fun _ => none
  imported : List Name := []
  /-- for the language server (stage 11): the info tree of this file (identifiers, expected
  types, tactic states, …), and where each global was declared (its command's range, and
  module; `""` is the main file) -/
  infos : Array (Info R) := #[]
  /-- (lint) run `Wiz.Lint` after each command of the target. Off by default: `wiz lint`
  turns it on; `wiz check`, `wiz build` and the language server do not. -/
  lintEnabled : Bool := false
  /-- (lint) the file being linted, for public-root decisions and reports -/
  lintPath : String := ""
  /-- (lint) the roots whose declarations are public (`lib/`, a package's library
  roots); a path under one is linted by `W301` -/
  lintPublicRoots : List String := ["lib"]
  /-- (lint) only these rule ids (empty: the registry's defaults) -/
  lintRules : List String := []
  /-- (lint) the target's direct imports, with the `import` command's range -/
  lintImports : Array (Name × SourceInfo) := #[]
  /-- (test) the `test.runner` cases run, for the per-file summary line -/
  testPassed : Nat := 0
  /-- (test) the cases whose expectation failed -/
  testFailed : Nat := 0
  /-- (test) the cases skipped because they are for the other implementation -/
  testSkipped : Nat := 0
  /-- (test) the source text being elaborated, so a test expectation can render an
  error with its position (`Msg.render`); the frontend sets it per file, and it is not
  part of the cache effect -/
  source : String := ""
  /-- (lint) direct imports that contribute an effect (instance, syntax, notation,
  builtin, attribute, export, FFI/link code), so `W302` never reports them -/
  lintEffectful : Std.HashSet Name := {}
  /-- (lint P1) the package lint sets the driver loaded (a package contributes one; the
  loader validates it before it enters the state) -/
  lintPackageSets : Array LintPackageSet := #[]
  /-- (lint P1) the package set names enabled for this run (`wiz lint --set NAME`);
  empty means none. A package set is opt-in and never transitive. -/
  lintSets : List String := []
  /-- (`runFrontend`) the modules already checked in isolation, with their errors
  (`none` while one is being checked: an import cycle) -/
  checked : Std.HashMap Name (Option (Array Msg)) := {}
  /-- no command has been elaborated into this state yet (it is the initial state, up to
  messages and the info tree) -/
  pristine : Bool := true
  /-- (import header) a command that is not an `import` has been elaborated in this file:
  from then on an `import` is an error ("imports must precede declarations"). A module's
  own state starts `false`; `endModule` restores the importer's value, so importing a
  module does not close the importer's header. -/
  headerDone : Bool := false

instance (R : Type) : Coe (CommandState R) (CommandEnv R) := ⟨CommandState.toCommandEnv⟩

/-- (11r) Normalise syntax for an unexpander: no positions, no parentheses (the
formatter puts them where precedence needs them), and the variables of a `notation`
(`vars`, plain identifiers in its template) as antiquotations. -/
partial def ppNormalize (vars : List Name) : Syntax → Syntax
  | .node _ "term.paren" #[_, t, _] => ppNormalize vars t
  | .node _ "term.ident" #[.ident _ n] =>
    if vars.contains n then .node {} "antiquot" #[.atom {} "$", .ident {} n]
    else .node {} "term.ident" #[.ident {} n]
  | .node _ k as => .node {} k (as.map (ppNormalize vars))
  | .atom _ v => .atom {} v
  | .ident _ n => .ident {} n
  | .missing => .missing

/-- (11r) The atoms of a `syntax` rule's items as written (`stx.atom`), in order. -/
partial def stxAtoms : Syntax → Array String
  | .node _ "stx.atom" as => ((as[0]?.bind Syntax.getStr?)).toArray
  | .node _ _ as => as.foldl (· ++ stxAtoms ·) #[]
  | _ => #[]

/-- The antiquotations of syntax. -/
partial def antiquotVars : Syntax → List Name
  | .node _ "antiquot" as => match as[1]? with
    | some (Syntax.ident _ x) => [x]
    | _ => []
  | .node _ _ as => as.toList.flatMap antiquotVars
  | _ => []

/-- (11r) An application pattern for `head`: `c $x₁ … $xₙ` as syntax, its head, and `n`. -/
def ppAppPattern? (pat : Syntax) : Option (Option Name × Nat) :=
  match pat with
  | .node _ "term.app" #[f, .node _ "null" args] => match f with
    | .node _ "term.ident" #[.ident _ c] => some (some c, args.size)
    | .node _ "antiquot" _ => some (none, args.size)
    | _ => none
  | .node _ "term.ident" #[.ident _ c] => some (some c, 0)
  | .node _ "antiquot" _ => some (none, 0)
  | _ => none

/-- (11r) A macro rule read backwards, when its template is a constant applied to
arguments (`notation:65 a " + " b => Add.add a b`, `- $x => Neg.neg $x`) and every
variable of its pattern occurs in the template: an unexpander for that constant, from
the template back to the pattern (Lean makes these for `notation`). -/
def invertMacroRule? (r : MacroRule) : Option UnexpanderEntry := do
  let tmpl := ppNormalize r.vars r.template
  let (some c, arity) ← ppAppPattern? tmpl | none
  let pat := ppNormalize r.vars r.pattern
  unless pat.isOfKind r.kind && r.kind.startsWith "term." do none
  let tv := antiquotVars tmpl
  unless (antiquotVars pat).all tv.contains do none
  pure { head := c, arity, how := .rule tmpl pat }

/-- (11r) Make the pretty printer's table (`Globals.pp`) from the macro rules, the declared
unexpanders and the grammar; the `pp.notation` option stays as it is. Procedural
unexpanders run in the interpreter, on code compiled once, on first use. -/
def CommandState.refreshPP (s : CommandState R) : CommandState R :=
  let fromMacros := s.macros.reverse.filterMap invertMacroRule?
  let entries := fromMacros ++ s.ppUser.reverse
  let unexpanders := entries.foldl (init := ({} : Std.HashMap Name (List UnexpanderEntry))) fun m e =>
    m.insert e.head (e :: m.getD e.head [])
  let formats := s.tables.cats.fold (init := ({} : Std.HashMap Name PPFormat)) fun m c cat =>
    let m := cat.leading.foldl (init := m) fun m lp =>
      if lp.kind == "antiquot" || lp.kind.startsWith "quote." then m else
      m.insert lp.kind { cat := c, leading := true, prec := lp.prec, p := lp.p, raw := s.rawAtoms.getD lp.kind #[] }
    cat.trailing.foldl (init := m) fun m tp =>
      m.insert tp.kind { cat := c, leading := false, prec := tp.prec, lhsPrec := tp.lhsPrec, p := tp.p,
                         raw := s.rawAtoms.getD tp.kind #[] }
  let fns := s.ppUser.filterMap fun e => match e.how with
    | .fn f => some f
    | _ => none
  let g := s.globals
  let builtins := s.builtins
  let code : Thunk (Except String Code) := Thunk.mk fun _ =>
    (compileReachable g builtins ("Macro.run" :: fns) (externImpls := false)).mapError toString
  let run (f : Name) (stx : Syntax) : Option Syntax := match code.get with
    | .ok c => match (Elab.runProcMacro c f stx 0).2 with
      | .ok (out, _) => some out
      | .error _ => none
    | .error _ => none
  let run := if fns.isEmpty then fun _ _ => none else run
  { s with globals := { s.globals with pp := { s.globals.pp with unexpanders, formats, run } } }


/-- Refresh the pretty-printer tables of a `CommandEnv` after a PP registry change. -/
def CommandEnv.refreshPP (e : CommandEnv R) : CommandEnv R :=
  (CommandState.refreshPP ({ toCommandEnv := e } : CommandState R)).toCommandEnv

/-- Run a kernel entry on a declaration, with the proof markers the kernel requires
(`Mark`) **when it asks for them**. The marking pass is a typed traversal of the whole
term, about as much work as the kernel's own check, and most declarations need at most a
marker on their body. So the kernel is tried on, in turn:

1. the declaration with a marker on its body, if the body is a proof that is not
   neutral-shaped (`Decl.withTopMarks`: a theorem; any other declaration is left as it is);
2. the declaration marked by the pass (`Decl.withMarks`), only if the kernel answered
   "unmarked proof" to the first.

The error reported is the last attempt's, and the kernel has accepted exactly the term
that is stored. -/
def withMarksOnDemand (g : Globals R) (d : Decl R) (k : Decl R → TCM (Globals R)) : TCM (Globals R) :=
  match k (d.withTopMarks g) with
  | .error (.unmarkedProof t ty l) =>
    let go := fun (_ : Unit) => k (d.withMarks g)
    if g.traceProofSteps then dbgTrace s!"marks-on-demand {d.name}: {(t.take 80).replace "\n" " "} : {(ty.take 60).replace "\n" " "} in Sort {l}" go else go ()
  | r => r

/-- (11s) The doc comment of a declaration, if it has one. -/
def CommandState.docOf? (s : CommandState R) (n : Name) : Option String :=
  (s.declDocs.get? n).bind (·.doc)

/-- The registry entry for an attribute, if `n` is registered. -/
def CommandState.attrDecl? (s : CommandState R) (n : Name) : Option AttributeDecl :=
  s.attrDecls.find? (·.name == n)

/-- The registry entry for an option, if `n` is registered. -/
def CommandEnv.optDecl? (s : CommandEnv R) (n : Name) : Option OptDecl :=
  s.optDecls.find? (·.name == n)

/-- The registry entry for an option, if `n` is registered. -/
def CommandState.optDecl? (s : CommandState R) (n : Name) : Option OptDecl :=
  s.toCommandEnv.optDecl? n

/-- Parse a command-line option value by its declared kind. `String` and `Name` take the
text as written; `Bool`/`Nat` must be the literal (`true`, `false`, digits). -/
def parseOptText (kind : OptKind) (text : String) : Option OptValue :=
  match kind with
  | .boolean => match text with
    | "true" => some (.bool true)
    | "false" => some (.bool false)
    | _ => none
  | .natural => text.toNat?.map .nat
  | .string => some (.str text)
  | .name => some (.name text)

/-- The current value of an option in a persistent environment: a `--set-option` value
wins over the file's `set_option`, which wins over the option's declared default. -/
def CommandEnv.optValue? (s : CommandEnv R) (n : Name) : Option OptValue :=
  match s.cliOptions.find? (fun kv => kv.1 == n) with
  | some (_, text) => (s.optDecl? n).bind fun d => parseOptText d.kind text
  | none =>
    match s.optValues.get? n with
    | some v => some v
    | none => (s.optDecl? n).map (·.default)

def CommandState.optValue? (s : CommandState R) (n : Name) : Option OptValue :=
  s.toCommandEnv.optValue? n

/-- (test) The per-file summary line for `test.runner`, appended once by the driver
that checked the target: a suite that ran no cases and a suite that silently lost them
look the same otherwise. A module's cases never reach the importer (its `test.runner`
is its own), so only the target (`module` `""`) is summarized. -/
def CommandState.finishTests (s : CommandState R) : CommandState R :=
  if s.module == "" && s.testPassed + s.testFailed + s.testSkipped > 0 then
    let msg : Msg := { info := {}, severity := .info,
                       text := s!"test summary: {s.testPassed} passed, {s.testFailed} failed, {s.testSkipped} skipped" }
    { s with messages := s.messages.push msg }
  else s

/-- Set an option's value in the state, and apply its action (`pp.notation`/`pp.all`
update the pretty printer's `useNotation`). -/
def CommandState.setOptValue (s : CommandState R) (d : OptDecl) (v : OptValue) : CommandState R :=
  let s := { s with optValues := s.optValues.insert d.name v }
  match d.action, v with
  | .ppNotation, .bool b => { s with globals := { s.globals with pp := { s.globals.pp with useNotation := b } } }
  | .ppAll, .bool b => { s with globals := { s.globals with pp := { s.globals.pp with useNotation := !b } } }
  | .elabTrace, .bool b => { s with globals := { s.globals with traceElab := b } }
  | _, _ => s

/-- "'n' has already been declared", naming the module that declared it if that is not
the one being elaborated (two modules, or a module and the file importing it). -/
def CommandState.alreadyDeclared (s : CommandState R) (n : Name) : String :=
  let whose (m : String) : String := if m.isEmpty then "this file" else s!"module {m}"
  match s.declSites.get? n with
  | some (_, m) => if m == s.module then s!"'{n}' has already been declared" else
    -- (the message of the cache's replay, `Cache.Effect.apply`)
    s!"'{n}' is declared by both {whose m} and {whose s.module}"
  | none => s!"'{n}' has already been declared"

/-- (13b) The types that are opaque in the module being elaborated: declared in another
module with a private constructor, field or observation. Sorted, for stable messages. -/
def foreignOpaques (g : Globals R) : List Name :=
  (g.opaques.toList.filterMap fun (n, m) => if m == g.module then none else some n).mergeSort

/-- (13b) **The strict privacy check** (`wiz --strict-privacy`; off by default, an
experiment). The kernel compares types by shape, so it takes a
look-alike for a type whose constructor is private to another module, and every
comparison the elaborator leaves to it is answered that way (`rfl`, a term assigned by a
tactic while it had holes, the solutions of untyped unification). So when such a type is
visible, the declaration is checked a second time, by the same kernel checker, against
the elaborator's view of the environment (`Globals.elabView`), where those types have no
definition. A declaration that passes used no hidden shape. The first check, against the
real environment, is the one soundness rests on; this one only rejects.

It is off by default because it also rejects legitimate declarations: the elaborator
quotes evaluated values into terms, so a proof that computes through a library operation
on such a type contains a raw pair or projection at it, which has no type with the
definition hidden (`drafts/rust/lowered/03_get_mut.wiz`: `get_mut.is_place`,
`get_mut.spec_under`). With it on, a type with private parts is abstract for proofs too.

On a failure, the types whose shape was used are those that make the check fail when
hidden alone. `kind` chooses the kernel entry (`addDecl`, or `addPartialDecl`). `force`
runs the check even without `--strict-privacy`: a declaration whose elaboration used a
first-order solution (`checkGuessedDecl`) leaves a type comparison to the kernel, so it
gets this check; `display` is the name to report when the checked copy has another. -/
def privacyCheck (g : Globals R) (d : Decl R) (kind : Globals R → Decl R → TCM (Globals R) := addDecl)
    (force : Bool := false) (display : Option Name := none) : TCM Unit := do
  unless force || g.strictPrivacy do return
  let ops := foreignOpaques g
  if ops.isEmpty then return
  let shown := display.getD d.name
  match kind g.elabView d with
  | .ok _ => pure ()
  | .error e =>
    let hide (n : Name) : Globals R := match g.decls[n]? with
      | some t => { g with decls := g.decls.insert n { t with value := none } }
      | none => g
    let used := ops.filter fun n => match kind (hide n) d with
      | .ok _ => false
      | .error _ => true
    let used := if used.isEmpty then ops else used
    let show1 (n : Name) : String := s!"{n} (module {(g.opaques[n]?).getD "?"})"
    throw (.other (s!"{shown} depends on the definition of {", ".intercalate (used.map show1)}, which is hidden outside " ++
      s!"its module (it has private parts): with the definition hidden, {e}"))

/-- The implicit binders written in `stx` (a command), wherever they are. -/
partial def implicitBinderViews (stx : Syntax) : Array Elab.BinderView :=
  if stx.isOfKind "binder.implicit" then Elab.binderViews stx else stx.args.flatMap implicitBinderViews

/-- The implicit binders of a declaration's type `ty` (its leading `Π`s) at the quantity
rule (b) gives a data implicit, when that differs from the one for a type (ω, not 0). -/
def dataImplicits (ty : Term R) : List Name :=
  match ty with
  | .pi x bi q _ B _ =>
    let here : Bool := match q with
      | .qlit r => bi == .implicit && r == QuantitySyntax.implicitDataDefault &&
          r != QuantitySyntax.implicitDefault (R := R)
      | _ => false
    (if here then [x] else []) ++ dataImplicits B
  | _ => []

/-- `addDecl` with the sorts of the elaborator's `Π`/`Σ` filled in first (`Sorts`), the
proof markers the kernel requires (`withMarksOnDemand`), and then the privacy check (with
the markers too: an unmarked proof is not a privacy failure). -/
def addDeclSorted (g : Globals R) (d : Decl R) : TCM (Globals R) := do
  -- the kernel's own check is against the full environment: never the elaborator's view,
  -- whose `hidden` definitions (13b) `conv` would consult
  unless g.hidden.isEmpty do throw (.other s!"internal error: {d.name} checked against the elaborator's view")
  let d := d.withSorts g
  -- (the sorts pass is untrusted and it is total — but it can be incomplete, and the hole
  -- it left is a bug in this elaborator, not in the declaration. Report it here, where the
  -- pass is, as an ordinary error: the kernel's message for the same hole says "internal
  -- error", which is not a user-facing message. The kernel keeps its check: it is the
  -- invariant's last line of defence, for declarations built by hand or by a tactic.)
  if d.type.hasHole || d.value.any (·.hasHole) || d.impl.any (·.hasHole) || d.witness.any (·.hasHole) then
    throw (.other "a Π/Σ/ULift sort could not be inferred: the sorts pass left it a hole (add a type annotation to the term that contains it)")
  let kind := fun (g' : Globals R) (d' : Decl R) => withMarksOnDemand g' d' (addDecl g')
  let g' ← kind g d
  privacyCheck g d kind
  pure g'

/-- Remove a placeholder declaration from an environment while keeping `order` and
`heights` consistent. Used by mutual blocks whose members include opaque axioms: the
signature is declared first so later signatures can see it, then replaced in place by
its inductive declaration. -/
private def dropDecl (g : Globals R) (n : Name) : Globals R :=
  let order := g.order.filter (· != n)
  { g with decls := g.decls.erase n, order := order,
           heights := Std.HashMap.ofList (order.toList.zipIdx),
           instCache := g.instCache.erase n,
           declModule := g.declModule.erase n }

/-- Replace each const `n` by `f n`. -/
partial def Term.renameConsts (f : Name → Name) (t : Term R) : Term R :=
  match t with
  | .const n ls => .const (f n) ls
  | t => Id.run (t.mapChildrenM pure fun _ c => pure (c.renameConsts f))

/-- (13b) Give the declarations `added` (just declared, privately, in `s.module`) their
private kernel names (`Globals.privateName`), in the declarations themselves (a recursive
definition mentions itself) and in the `builtin`/`extern` registrations. -/
def renamePrivate (s : CommandState R) (added : Array Name) : CommandState R :=
  if added.isEmpty then s else
  let f (n : Name) : Name := if added.contains n then Globals.privateName s.module n else n
  let rn (t : Term R) := t.renameConsts f
  let g := s.globals
  let decls := added.foldl (fun m n => match m[n]? with
    | some d => (m.erase n).insert (f n) { d with name := f n, type := rn d.type, value := d.value.map rn,
                                                   impl := d.impl.map rn, witness := d.witness.map rn }
    | none => m) g.decls
  let order := g.order.map f
  let heights := Std.HashMap.ofList (order.toList.zipIdx)
  let rb (bs : List (Name × Name)) := bs.map fun (k, n) => (k, f n)
  -- (the instantiation cache follows the renamed values: `Globals.instValue`)
  let instCache := added.foldl (fun c n => match decls[f n]? with
    | some d => { g with instCache := c.erase n }.cacheInst d
    | none => c.erase n) g.instCache
  { s with globals := { g with decls, order, heights, instCache, assumed := rb g.assumed }.setBuiltins (rb g.builtins),
           builtins := rb s.builtins }

/-- Metas are untyped, so `?A : Sort ?u` never learns `?u` from `?A := A`, and
`?C : Category.{?a, ?b}` never learns `?a`, `?b` from `?C := C`. For each recorded
constraint (`addSortConstraint`, `addTypeConstraint`) whose hole is now solved, ask the
kernel for the solution's type and unify it with the recorded one. A solved level may
complete another constraint's solution, so this runs until nothing changes. -/
def solveSortConstraints : ElabM R Unit := do
  finishInstances
  -- size metavariables nothing constrained default to `∞`
  let ms := (← get).metas
  for e in ms, m in [0:ms.size] do
    if e.desc == "a size" && e.solution.isNone then
      let sol : Term R := (List.range e.arity).foldl (fun t _ => .lam "_" t) .szInf
      solveMeta m (eval (← getGlobals) [] sol)
  -- the solution's type, if it is complete and the elaborator's typed traversal can infer
  -- it (in the context of the hole, with the variables' types as they are now: a binder's
  -- type may have been a hole when it was bound)
  let typeOf (ctx : LocalCtx R) (t : Term R) : ElabM R (Option (VTy R)) := do
    let t ← zonk ctx.lvl t
    if !t.mvars.isEmpty then return none
    let kctx : Ctx R := { globals := { (← getGlobals) with sortHolesOk := true }, env := ctx.env,
                          names := ctx.names.reverse.toArray,
                          qtys := (ctx.names.map fun _ => QPoly.const QuantitySyntax.explicitDefault).reverse.toArray,
                          types := ctx.types.reverse.toArray, lvl := ctx.lvl, proof := true }
    match inferTermType kctx t with
    | .ok ty => return some ty
    | .error _ =>
      match inferTermType { kctx with types := (← zonkedTypes ctx) } t with
      | .ok ty => return some ty
      | .error _ => return none
  let solvedLevels : ElabM R Nat := do
    return (← get).levelMetas.foldl (fun n l => if l.isSome then n + 1 else n) 0
  let mut doneSort : Std.HashSet Nat := {}
  let mut doneType : Std.HashSet Nat := {}
  repeat
    let before ← solvedLevels
    for (ctx, t, l) in (← get).sortConstraints, i in [0:(← get).sortConstraints.size] do
      if doneSort.contains i then continue
      let some ty ← typeOf ctx t | continue
      doneSort := doneSort.insert i
      if let .sort l' ← force ty then
        try unifyLevel l l' catch e => throwAt ctx.info e.msg
    for (ctx, t, A) in (← get).typeConstraints, i in [0:(← get).typeConstraints.size] do
      if doneType.contains i then continue
      -- (nothing left to learn once the type's levels are known)
      let g ← getGlobals
      unless (← zonk ctx.lvl (quote g ctx.lvl A)).hasLevelMVar do
        doneType := doneType.insert i; continue
      let some ty ← typeOf ctx t | continue
      doneType := doneType.insert i
      -- (a mismatch is the kernel's to report, with the whole declaration)
      let s ← get
      try unify ctx.lvl (← refreshVal ctx A) ty catch _ => set s
    if (← solvedLevels) == before then break

/-- (13b, `--trace-guess-fallback` of `wiz` and of the tests binary) print each declaration
that reaches `checkGuessedDecl` (stderr). A process-wide switch, set once before anything
is elaborated: the elaborator is pure and the test suite builds its states in some 180
places, so it is read as the frontend reads its isolation memo (`isoGet`).

**Invariant: the switch changes only what is printed, never what is accepted, rechecked
or cached in a run without the flag.** It is false unless `--trace-guess-fallback` is
given, and it is read in three places only: here, where it gates a `dbgTrace` and nothing
else (whether `checkGuessedDecl` rechecks depends on `unifyGuessed` and the foreign
opaque types alone); in `Cache.elaborateCached`, where a traced run reads and writes no
cache (a cache is transparent by contract, so that changes no result either); and in
`wiz`'s own cache switch (`Main.lean`). Like `isoGet`/`isoPut`, this host-side `unsafe`
read is outside the trust ledger, which covers the Wiz sources of `lib/`. -/
initialize traceGuessesRef : IO.Ref Bool ← IO.mkRef false

private unsafe def traceGuessesOnImpl (_ : Name) : Bool := unsafeBaseIO traceGuessesRef.get

/-- Is `--trace-guess-fallback` on? (The argument, the declaration's name, only keeps the
compiler from evaluating this once, as a constant, before the switch is set.) -/
@[implemented_by traceGuessesOnImpl]
opaque traceGuessesOn (name : Name) : Bool

/-- A declaration whose elaboration used a first-order solution that could not be typed
where it was guessed (`ElabState.unifyGuessed`; a guess is normally checked against its
hole's type on the spot, `checkGuess` in `Unify.lean`) is checked once more where opaque
types have no definition: the kernel's check of the declaration is in the full
environment, where a private type is its definition again, so it would accept a
look-alike (the same view `rfl` and a holed `assign` already compare in). This is the
fallback only: a quoted term can carry an evaluated `μ (T.desc …)` without the name `T`,
which has no type in that view, so the check also rejects some honest declarations
(`privacyCheck`). A declaration whose guesses were all typed is not affected. A guess
whose type comparison met a hole is compared again first, with the declaration's holes
solved (`recheckDeferredGuesses`): only one that is still undecided then reaches this
recheck. -/
def checkGuessedDecl (info : SourceInfo) (name : Name) (ty : Term R) (val : Option (Term R)) :
    ElabM R Unit := do
  -- (#411) the guesses whose comparison met a hole, now that the holes are solved
  recheckDeferredGuesses info
  if (← get).unifyGuessed then
    let g := (← getGlobals).fullView
    let recheck := !(foreignOpaques g).isEmpty
    -- (`--trace-guess-fallback`) one line per declaration that reaches the fallback: the
    -- count to drive to zero (`scripts/guess-fallback-stats.sh`)
    if traceGuessesOn name then
      let reasons := "; ".intercalate (← get).guessReasons.toList
      dbgTrace s!"guess-fallback: {if g.module.isEmpty then "_" else g.module} {name} recheck={if recheck then "ran" else "skipped"} reasons={reasons}" fun _ => pure ()
    if recheck then
      -- (a partial definition's signature is already a global: the checked copy gets
      -- an internal name, and the message the declaration's)
      let internal := if g.contains name then name ++ "✝" else name
      let d : Decl R := { name := internal, levelParams := (← get).levelParams, type := ty, value := val }
      let kind := fun (g' : Globals R) (d' : Decl R) => withMarksOnDemand g' d' (addDecl g')
      match privacyCheck g (d.withSorts g) kind (force := true) (display := some name) with
      | .ok _ => pure ()
      | .error e =>
        throw { info, msg := s!"a hole solved by shape takes a private type for a look-alike; with the definition hidden: {e}",
                code := ErrorCode.private_ }

/-- Does the syntax contain a named match (`match h : e with`)? Those need their
expected equation kept as written, below. -/
partial def hasNamedMatch (stx : Syntax) : Bool :=
  stx.isOfKind "match.scrut" || stx.args.any hasNamedMatch

/-- Elaborate the header and body of a `def` or `axiom` to closed, zonked terms. -/
def elabDeclTerms (binders : Array Syntax) (typeStx : Option Syntax) (valStx : Option Syntax)
    (info : SourceInfo) (declName? : Option (Name × SourceInfo × Nat) := none)
    (checkName? : Option Name := none) :
    ElabM R (Term R × Option (Term R)) := do
  let (ctx, tele) ← elabTelescope { info } (binders.flatMap binderViews).toList
  let ty ← match typeStx with
    | some s => pure (← Elab.checkType ctx s).1
    | none => freshTypeMeta ctx "the type of this definition"
  -- (for the language server) the type after the binders, and where ` : T` would go
  if let some (n, ni, at_) := declName? then
    pushInfo (.decl ni n ctx ty typeStx.isSome at_)
    modify fun s => { s with defining := some n }
  -- the type's instance problems that are already determined, solved before the body is
  -- checked: an equation stuck on such a hole then computes when it meets the body's type
  -- (`unifyAt`). (The type isn't zonked here: an equation that stays as written lets
  -- `rfl` be `refl` of its sides.) (7f) Stuck problems get their default instances here:
  -- the type is complete before the body is checked (`theorem t : 1 + 1 = 2 := rfl`).
  synthDefaults
  -- (7e) with the instances solved, the type's instance holes are replaced by their
  -- solutions: the kernel's native arithmetic (`vNatOp`) can't see a solved hole, so
  -- `Nat.land a (b + 5)` with `+`'s instance a hole would unfold `Nat.land`'s unary
  -- definition instead. (Only the instance holes, `zonkInsts`: the other holes stay, so
  -- the equation stays as written, as above.)
  let ty ← if (← get).pendingInsts.isEmpty then zonkInsts ctx.lvl ty else pure ty
  let val ← valStx.mapM fun s => do
    Elab.check ctx s (← if hasNamedMatch s then evalExpected ctx ty else evalIn ctx ty)
  let ty := tele.foldr (fun (x, bi, q, a) b => Term.pi x bi q a b .hole) ty
  let val := val.map fun v => tele.foldr (fun (x, _, _, _) b => Term.lam x b) v
  solveSortConstraints
  let ty ← zonk 0 ty
  ensureNoMVars ty info
  let val ← val.mapM (zonk 0)
  if let some v := val then ensureNoMVars v info
  checkGuessedDecl info (checkName?.getD ((declName?.map (·.1)).getD "_privacyCheck")) ty val
  pure (ty, val)

/-- Where a type ascription goes in `def f binders := v`: after the last of the name, the
universe parameters and the binders. -/
def declInsertAt (cmd : Syntax) : Nat :=
  [1, 2, 3].foldl (fun acc i => max acc (cmd.getArg i).info.stop) 0

/-- The number of leading λs of a declaration's value, through proof markers
(`Decl.withTopMarks`): its parameters, as opposed to the Πs written in its type. -/
private partial def declLeadingLambdas : Term R → Nat
  | .lam _ b => declLeadingLambdas b + 1
  | .prf _ v => declLeadingLambdas v
  | _ => 0

partial def syntaxMentions (n : Name) : Syntax → Bool
  | .ident _ m => m == n
  | .node _ _ as => as.any (syntaxMentions n)
  | _ => false

/-- A recursive definition with a sized first argument, `def f {i : Size} : T^i → … | …`,
compiles to `sfix`. Inside, `f` is a local definition `fun {j : Size< s} y => rec j () y`,
so a recursive call type-checks only on an argument of a smaller size: that is the
termination check. Nested matches give fields of ever smaller sizes, so
course-of-values recursion (`fib (n + 2) = fib n + fib (n + 1)`) works. (Non-indexed
types only, for now.) -/
def elabSizedDef (name written : Name) (cmd : Syntax) (ctx : LocalCtx R) (tele : Array (Name × BinderInfo × Term R × Term R))
    (ty : Term R) (si : Lvl) (clauses : List (MClause R)) : ElabM R (Term R × Term R) := do
  let info := cmd.info
  let g ← getGlobals
  let w : R := QuantitySyntax.explicitDefault
  let .pi x0 bi0 q0 A0 B s0 := ty | throwAt info "internal error: sized definition"
  -- the outer `fun x0 =>`
  let vA0 ← evalIn ctx A0
  let .mu l I D idx _ hint _ ← force vA0 | throwAt info "internal error: sized argument"
  -- (an index type that is only a phantom tail, `phantomTail`, has one value too)
  unless (← force I) matches .unit _ | .pi .. do
    throwAt info "sized recursion is only supported on non-indexed types (for now)"
  let c1 := ctx.bind x0 vA0
  let q (c : LocalCtx R) (v : Val R) : Term R := quote g c.lvl v
  -- P := fun _ x' => B[x0 := x']   (B is under the x0 binder)
  -- (in `c1`: `B` lives under `x0`, which becomes the inner binder; the rest shift by 2)
  let P : Term R := .lam "_" (.lam x0 (B.lift 2 1))
  let vP ← evalIn c1 P
  let some vlev := typeSort? g c1.types.reverse.toArray (← evalIn c1 B)
    | throwAt info "could not determine the universe of the result"
  -- F := fun s rec i x' => let f := …; fun rest => tree
  let fty := sfixFunTy g l vlev I D vP w
  let .pi _ _ _ _ c_s _ ← force fty | throwAt info "internal error"
  let ctxS := c1.bind "s" .size
  let sv := Val.var c1.lvl
  let afterS ← instM c_s sv
  let .pi _ _ _ recTy c_rec _ ← force afterS | throwAt info "internal error"
  let ctxR := ctxS.bind "rec" recTy
  let recV := Val.var ctxS.lvl
  let afterRec ← instM c_rec recV
  let .pi _ _ _ iTy c_i _ ← force afterRec | throwAt info "internal error"
  let ctxI := ctxR.bind "i" iTy
  let iV := Val.var ctxR.lvl
  let afterI ← instM c_i iV
  let .pi _ _ _ xTy c_x _ ← force afterI | throwAt info "internal error"
  -- keep the nominal display (the match compiler finds `T` through it)
  let xTy := match xTy with
    | .mu l' I' D' i' s' _ _ => Val.mu l' I' D' i' s' hint false
    | t => t
  let ctxX := ctxI.bind x0 xTy
  let xLvl := ctxI.lvl
  let goalP ← instM c_x (Val.var xLvl)
  -- the local `f : {j : Size< s} → (y : T^j) → P () y`
  let L := ctxX.lvl
  let sT : Term R := .var (L - c1.lvl - 1)
  let recT : Term R := .var (L - ctxS.lvl - 1)
  -- (the hint sits in `y`'s domain, under `j` only)
  let hintT := hint.map fun (n, us, as) => (n, us, as.map (quote g (L + 1)))
  let fTyTm : Term R := .pi "j" .implicit (.qlit 0) (.sizeLt sT)
    (.pi "y" .default (.qlit w) (.mu l (q ctxX I |>.lift 1) (q ctxX D |>.lift 1) (q ctxX idx |>.lift 1) (.var 0) hintT false)
      ((Term.app (Term.app ((P.lift (L - c1.lvl)).lift 2) ((q ctxX idx).lift 2)) (.var 0))) .hole) .hole
  -- β-reduce `P () y` (the kernel can't infer the type of an applied lambda)
  let fTyTm := quote g L (← evalIn ctxX fTyTm)
  let fValTm : Term R := .lam "j" (.lam "y" (.app (.app (.app (recT.lift 2) (.var 1)) ((q ctxX idx).lift 2)) (.var 0)))
  -- the body writes the *source* name for a recursive call: bind that (and the full name
  -- too, for a body that writes it qualified); one extra local, same value
  let fTyV ← evalIn ctxX fTyTm
  let fValV ← evalIn ctxX fValTm
  let ctxL0 := ctxX.define written fTyV fValV
  let ctxL ← if written == name then pure ctxL0
    else do
      let ty ← evalIn ctxL0 (fTyTm.lift 1)
      let v ← evalIn ctxL0 (fValTm.lift 1)
      pure (ctxL0.define name ty v)
  -- introduce the remaining arguments
  let mut ctx' := ctxL
  let mut goal := goalP
  let mut vars : List Lvl := [xLvl]
  let mut names : List Name := []
  let n := (clauses.head?.map (·.pats.length)).getD 1
  for k in [1:n] do
    let .pi x _ xq A Bc _ ← force goal | throwAt info s!"{name} takes fewer than {n} arguments" ErrorCode.wrongArgumentCount
    let x := if x == "_" then s!"a{k}" else x
    vars := vars ++ [ctx'.lvl]
    names := names ++ [x]
    goal ← instM Bc (Val.var ctx'.lvl)
    if ((Val.toPoly? xq).bind (·.isConst?)) == some 0 then
      ctx' := { ctx' with erasedLvls := ctx'.lvl :: ctx'.erasedLvls }
    ctx' := ctx'.bindQ x A ((Val.toPoly? xq).bind (·.isConst?))
  let tree ← compileMatch ctx' vars clauses goal none true
  let body := Term.letE name (.qlit w) fTyTm fValTm (names.foldr .lam tree)
  let F : Term R := .lam "s" (.lam "rec" (.lam "i" (.lam x0 body)))
  let sizeVarT : Term R := .var (c1.lvl - si - 1)
  let sfixT : Term R := .sfix l (q c1 I) (q c1 D) vlev P F sizeVarT (q c1 idx) (.var 0)
  solveSortConstraints
  let val := tele.foldr (fun (x, _, _, _) b => Term.lam x b) (.lam x0 sfixT)
  let fullTy := tele.foldr (fun (x, bi, qq, a) b => Term.pi x bi qq a b .hole) (Term.pi x0 bi0 q0 A0 B s0)
  let val ← zonk 0 val
  ensureNoMVars val info
  let fullTy ← zonk 0 fullTy  -- (the telescope's holes, solved by now)
  ensureNoMVars fullTy info
  pure (fullTy, val)

/-- Derivation gives up (`fn` and the reason are for debugging). -/
def deriveBail {α : Type} (_fn _why : String) : Option α := none

/-- **The compiled equations of a structurally recursive definition, derived from its
checked value** (docs/Status.md T1; wiz-notes/impl-unchecked.md, "Design"). `val` is
`λ tele cols. [let …] T.rec Δ motive m₁ … mₙ ξ x rs` (`compileMatch` with a recursion
context; `nT` telescope variables, `n` columns, the structural one at `pos`). The result
is the same term with `T.casesOn` for `T.rec` and each method
`m_c = λ fields ihs. body` replaced by `λ fields. body[ih := C]`, where `C` is the direct
call the hypothesis stands for:

* a field `y : T Δ js`: `λ rs. @f tele[ξ := js] (y at pos, rs elsewhere)`;
* an infinitary field `k : (h : H) → T Δ (js h)`: `λ h rs. @f tele[ξ := js h] (k h …)`.

Nothing is elaborated again, so the source can't be read differently. `none` (compiled
code then runs the value) for an index-unification match (mode B: the hypothesis wants the
index equation) and when an index variable occurs in `Δ`, the motive or a method (the
recursor keeps the outer index in every step, a direct call would pass the field's). -/
partial def deriveImpl (g : Globals R) (fn : Name) (us : List Level) (nT n pos : Nat) (val : Term R) :
    Option (Term R) := do
  let (xs, body) ← peel (nT + n) val
  let body' ← go (nT + n) body
  let body' := Push.betaCalls fn body'
  pure (xs.foldr .lam body')
where
  peel : Nat → Term R → Option (List Name × Term R)
    | 0, t => some ([], t)
    | k + 1, .lam x b => do let (xs, r) ← peel k b; pure (x :: xs, r)
    | _, _ => none
  go (L : Nat) : Term R → Option (Term R)
    | .letE x q ty v b => do pure (.letE x q ty v (← go (L + 1) b))
    | t => split L t
  recView (T : Name) (nΔ : Nat) (A : Term R) : Option (Option (Name × Term R) × List (Term R)) :=
    match Term.spine A with
    | (.const m _, args) => if m == T then some (none, args.drop nΔ) else none
    | (.pi h _ _ H Bd _, []) => match Term.spine Bd with
      | (.const m _, args) => if m == T then some (some (h, H), args.drop nΔ) else none
      | _ => none
    | _ => none
  lamN (x : Name) : Nat → (Array (B R) → B R) → B R
    | 0, k => k #[]
    | m + 1, k => B.lam x fun v => lamN x m fun vs => k (#[v] ++ vs)
  split (L : Nat) (t : Term R) : Option (Term R) := do
    let (.const r rus, args) := t.spine | deriveBail fn "not a spine"
    let base (k : Nat) : Name := String.ofList (r.toList.take (r.length - k))
    let (T, cases) ← if r.endsWith ".recN" then some (base 5, base 5 ++ ".casesOnN")
      else if r.endsWith ".rec" then some (base 4, base 4 ++ ".casesOn") else deriveBail fn s!"head {r}"
    let Td ← g.find? T
    let descD ← g.find? (T ++ ".desc")
    let rd ← g.find? r
    let nΔ := (piInfos descD.type).length
    let nΞ := (piInfos Td.type).length - nΔ
    let recBs := piInfos rd.type
    let nc := recBs.length - nΔ - nΞ - 2
    -- mode A: Δ, motive, methods, ξ, x, then the other columns (mode B has the index
    -- equation's proof after `x`)
    let modeB := args.length == recBs.length + n
    unless args.length == recBs.length + (n - 1) || modeB do
      deriveBail fn s!"arity {args.length} {recBs.length} {n}"
    let Δargs := args.take nΔ
    let motive := args[nΔ]!
    let methods := (args.drop (nΔ + 1)).take nc
    let ξ := (args.drop (nΔ + 1 + nc)).take nΞ
    let rest := args.drop (nΔ + 1 + nc + nΞ)
    -- the index variables: telescope variables, by level
    let idxLvls ← if modeB then pure [] else ξ.mapM fun a => match a with
      | .var i => if L - 1 - i < nT then some (L - 1 - i) else deriveBail fn "idx not tele"
      | _ => deriveBail fn "idx not var"
    if idxLvls.any (fun l => (Δargs ++ [motive] ++ methods).any (·.hasVar (L - 1 - l))) then deriveBail fn "idx escapes"
    let ctors := ((recBs.drop (nΔ + 1)).take nc).map fun (m, _, _) => String.ofList (m.toList.drop 2)
    let Δb : List (B R) := Δargs.map fun a => fun d => a.lift (d - L)
    let mut methods' : List (Term R) := []
    for c in ctors, m in methods do
      let cd ← g.find? (ctorConst T c)
      let fields := (peelPis cd.type).1.drop nΔ
      let F := fields.length
      let recs := fields.zipIdx.filterMap fun ((_, _, _, A), fi) => (recView T nΔ A).map (·, fi)
      let k := recs.length
      let (fieldNames, m1) ← peel F m
      let (_, mbody) ← peel k m1
      let fieldB (fi : Nat) : B R := B.bvar (L + fi)
      let call (js : List (B R)) (y : B R) : B R :=
        lamN "r" (n - 1) fun rsB =>
          let teleArgs := (List.range nT).map fun tv => match idxLvls.idxOf? tv with
            | some q => js[q]!
            | none => B.bvar tv
          let colArgs := (List.range n).map fun cI =>
            if cI == pos then y else rsB[if cI < pos then cI else cI - 1]!
          B.app (B.closed (.const fn us)) (teleArgs ++ colArgs)
      -- mode B: the hypothesis takes the index equation first. Where the field's index is
      -- the scrutinee's (`js ≡ ξ`), the direct call fits; otherwise the hypothesis can
      -- only be used with an equation between different indices (a field of another
      -- sort of a mutual family, typically unused): it stays the recursor itself, which
      -- is what the value computes there
      let liftB (t : Term R) : B R := fun d => t.lift (d - L)
      let sameIdx (js : List (B R)) (d : Nat) : Bool :=
        js.length == ξ.length && (js.zip ξ).all fun (j, x) => B.norm g j d == B.norm g (liftB x) d
      let viaRec (js : List (B R)) (y : B R) : B R :=
        B.app (B.closed (.const r rus)) (Δb ++ [liftB motive] ++ methods.map liftB ++ js ++ [y])
      let hyp (js : List (B R)) (y : B R) (d : Nat) : B R :=
        if !modeB then call js y
        else if sameIdx js d then B.lam "e" fun _ => call js y
        -- (under its equation, so that compiled code builds a closure, never runs it:
        -- such a hypothesis is only ever applied to a proof that two different indices
        -- are equal)
        else B.lam "e" fun ev => B.app (viaRec js y) [ev]
      let Cs : List (B R) := recs.map fun ((v, js), fi) =>
        let σ : Array (B R) := (Δb ++ (List.range fi).map fieldB).toArray
        match v with
        | none => hyp (js.map (B.ofTele · σ)) (fieldB fi) (L + F)
        | some (h, _) => B.lam h fun hv => hyp (js.map (B.ofTele · (σ.push hv))) (B.app (fieldB fi) [hv]) (L + F + 1)
      let mut b := mbody
      for j in [0:k] do
        let i := k - 1 - j
        b := b.instantiateAt 0 ((Cs[i]! (L + F)).lift i)
      methods' := methods' ++ [fieldNames.foldr .lam b]
    pure ((Δargs ++ [motive] ++ methods' ++ ξ ++ rest).foldl .app (.const cases rus))

/-- Does the checked value of a structurally recursive definition use an index variable
of its scrutinee's type anywhere but as the recursor's index argument (in the parameters,
the motive or a method: a right-hand side mentions the outer index)? `val` is
`λ tele cols. [let …] T.rec Δ motive m… ξ x …`. Then direct recursion is not what the
recursor computes: the recursor's hypothesis keeps the outer index in every step, while a
direct call `f xs` passes the field's index (it is an implicit argument, inferred from
`xs`). `def g {n} : V n → Nat | .cons _ xs => n + g xs` computes `3 + 3 + 3` by its value
and `3 + 2 + 1` by such an implementation. The definition then gets no implementation
(compiled code runs the value). -/
def indexEscapes (g : Globals R) (val : Term R) : Bool :=
  let rec body : Term R → Term R
    | .lam _ b => body b
    | .letE _ _ _ _ b => body b
    | t => t
  match (body val).spine with
  | (.const r _, args) =>
    let base (k : Nat) : Name := String.ofList (r.toList.take (r.length - k))
    let T := if r.endsWith ".recN" then some (base 5) else if r.endsWith ".rec" then some (base 4) else none
    match T.bind fun T => (g.find? T).bind fun Td => (g.find? (T ++ ".desc")).bind fun descD =>
        (g.find? r).map fun rd => (Td, descD, rd) with
    | some (Td, descD, rd) =>
      let nΔ := (piInfos descD.type).length
      let nΞ := (piInfos Td.type).length - nΔ
      -- Δ, the motive and the methods come before the indices
      let nBefore := (piInfos rd.type).length - nΞ - 1
      let before := args.take nBefore
      let idxVars := (args.drop nBefore).take nΞ |>.filterMap fun a => match a with
        | .var i => some i
        | _ => none
      idxVars.any fun i => before.any (·.hasVar i)
    | none => false
  | _ => false

/-- `def f binders : T | p… => rhs …`: the alternatives match the leading explicit
arguments of `T`; a right-hand side that calls `f` makes it structurally recursive. -/
def elabDefEqns (name written : Name) (cmd : Syntax) (isPartial : Bool := false) :
    ElabM R (Term R × Term R × Option (Term R)) := do
  let info := cmd.info
  let (ctx, tele) ← elabTelescope { info } (((cmd.getArg 3).args.flatMap binderViews)).toList
  let tyStx := (cmd.getArg 4).getArg 1
  let (ty, _) ← Elab.checkType ctx tyStx
  finishInstances
  let ty ← zonk ctx.lvl ty
  ensureNoMVars ty info
  let alts := (cmd.getArg 5).args
  let clauses : List (MClause R) ← alts.toList.mapM fun a => do
    pure { pats := ← ((a.getArg 1).args.filter (!· matches .atom ..)).toList.mapM expandPattern, rhs := a.getArg 3 }
  let n := (clauses.head?.map (·.pats.length)).getD 0
  -- The alternatives match the last `n` arguments (Lean's rule). If the type after the
  -- binders has fewer Pis than there are patterns, the missing arguments are the
  -- signature's trailing binders: `def f (a : A) (b : B) : C | .mk … =>` matches `b`.
  -- Move them into the type, so that the introduction below sees arrows only.
  let (ctx, tele, ty) ← do
    if n == 0 then pure (ctx, tele, ty) else do
      let mut c := ctx
      let mut tv ← evalIn ctx ty
      let mut pis := 0
      for _ in [0:n] do
        match ← force tv with
        | .pi _ _ _ A B _ =>
          tv ← instM B (Val.var c.lvl)
          c := c.bind "_" A
          pis := pis + 1
        | _ => pure ()
      let k := n - pis
      if k == 0 then pure (ctx, tele, ty)
      else if k > tele.size then
        throwAt tyStx.info s!"{name} takes fewer than {n} arguments" ErrorCode.wrongArgumentCount
      else
        let kept := tele.extract 0 (tele.size - k)
        let moved := tele.extract (tele.size - k) tele.size
        pure (ctx.dropNewest k, kept,
          moved.foldr (fun (x, bi, q, a) b => Term.pi x bi q a b .hole) ty)
  -- introduce `n` arguments of the type
  let mut ctx' := ctx
  let mut tyv ← if clauses.any fun c => hasNamedMatch c.rhs then evalExpected ctx ty else evalIn ctx ty
  let mut vars : List Lvl := []
  let mut names : List Name := []
  let mut colExplicit : List Bool := []
  for i in [0:n] do
    let .pi x bi xq A B _ ← force tyv | throwAt tyStx.info s!"{name} takes fewer than {n} arguments" ErrorCode.wrongArgumentCount
    colExplicit := colExplicit ++ [bi == .default]
    let x := if x == "_" then s!"a{i}" else x
    vars := vars ++ [ctx'.lvl]
    names := names ++ [x]
    tyv ← instM B (Val.var ctx'.lvl)
    if ((Val.toPoly? xq).bind (·.isConst?)) == some 0 then
      ctx' := { ctx' with erasedLvls := ctx'.lvl :: ctx'.erasedLvls }
    ctx' := ctx'.bindQ x A ((Val.toPoly? xq).bind (·.isConst?))
  -- (recursive-name) a call written `f` (the module's own spelling) is as recursive as
  -- one written `M.f`
  let mentions (stx : Syntax) : Bool := syntaxMentions name stx || syntaxMentions written stx
  -- (a partial definition calls itself as a declared constant instead)
  let recursive := !isPartial && clauses.any (fun c => mentions c.rhs)
  -- structural recursion is on the first argument the first clause matches: put its
  -- column first (the others follow in order, as the hypotheses take them)
  let g ← getGlobals
  let pos : Nat := if !recursive then 0 else
    match clauses.head? with
    | some c => (c.pats.findIdx? (patIsCtor g)).getD 0
    | none => 0
  let perm {α : Type} (xs : List α) : List α :=
    match xs.drop pos with
    | x :: rest => if pos == 0 then xs else x :: (xs.take pos ++ rest)
    | [] => xs
  let params := (tele.filterMap fun (x, bi, _, _) => if bi == .default then some x else none).toList
  let allParams := (tele.map fun (x, bi, _, _) => (x, bi == .default)).toList
  -- (fixed-params) a parameter before the colon that a recursive call changes is not
  -- fixed: it is elaborated as if it were after the colon, i.e. the motive abstracts it
  -- and the hypothesis takes its value (Lean's rule)
  let fixedOf (ch : List (Name × Nat)) : List Name :=
    params.filter fun p => !ch.any (·.1 == p)
  let found := if recursive then
      changedParams g ({ fn := name, written, params, pos, cols := n, allParams, colExplicit } : RecCtx) clauses
    else []
  let changed := params.zipIdx.filterMap fun (p, i) => if found.any (·.1 == p) then some (p, i) else none
  let rc : Option RecCtx := if recursive then
    some { fn := name, written, params := fixedOf changed, pos, cols := n, allParams, colExplicit, changed }
    else none
  if let some x := vars.head? then recordMatch cmd.info alts clauses ctx'.types[ctx'.lvl - x - 1]! ctx'.types.reverse.toArray
  -- a recursive definition whose first argument has a size-variable size: compile to `sfix`
  if rc.isSome && pos == 0 && changed.isEmpty then
    if let some x0 := vars.head? then
      if let .mu _ _ _ _ (.neutral (.local si) #[]) _ _ ← force ctx'.types[ctx'.lvl - x0 - 1]! then
        if si < ctx.lvl then
          let (t, v) ← elabSizedDef name written cmd ctx tele ty si clauses
          return (t, v, none)
  -- (fixed-params) the changed parameters join the matched arguments (after them): the
  -- motive reverts them, and the recursor is applied to their value, so that a recursive
  -- call passes a new one to the hypothesis. A telescope binder `i` is at level `i` (the
  -- telescope is the context's first `tele.size` binders).
  let changedLvls : List Lvl := changed.map fun (p, _) =>
    ((tele.toList.zipIdx.find? fun ((x, _, _, _), _) => x == p).map (·.2)).getD 0
  let changedPats : List Syntax := changed.map fun (p, _) => .node {} "term.ident" #[.ident {} p]
  let clauses := clauses.map fun c => { c with pats := perm c.pats ++ changedPats }
  let body ← compileMatch ctx' (perm vars ++ changedLvls) clauses tyv rc true
  solveSortConstraints
  let val := tele.foldr (fun (x, _, _, _) b => Term.lam x b) (names.foldr .lam body)
  let fullTy := tele.foldr (fun (x, bi, q, a) b => Term.pi x bi q a b .hole) ty
  let val ← zonk 0 val
  ensureNoMVars val info
  let fullTy ← zonk 0 fullTy  -- (the telescope's holes, solved by now)
  ensureNoMVars fullTy info
  -- for the compiler: the value with each hypothesis replaced by the direct call it stands
  -- for (`deriveImpl`), so that only the recursive calls the program makes are computed;
  -- the kernel checks that it agrees with the value (`checkImplAgrees`). None when an
  -- index variable escapes into a method (`indexEscapes`): compiled code runs the value
  let g ← getGlobals
  let us := (← get).levelParams.map Level.param
  let impl := if rc.isNone || !changed.isEmpty || indexEscapes g val then none
    else deriveImpl g name us tele.size names.length pos val
  checkGuessedDecl info name fullTy (some val)
  pure (fullTy, val, impl)

/-- Does the identifier `n` occur anywhere in `stx`? -/
partial def mentionsIdent (n : Name) (stx : Syntax) : Bool :=
  (stx.isOfKind "term.ident" && (stx.getArg 0).getId? == some n) || stx.args.any (mentionsIdent n)

/-- The names a `fun`'s binders bind, and its body under any nested `fun`s; `none` for an
implicit or instance binder. -/
partial def peelFunBinders (t : Syntax) (acc : Array Name := #[]) : Option (Array Name × Syntax) :=
  if t.isOfKind "term.fun" then do
    let mut acc := acc
    for b in (t.getArg 1).args do
      match b with
      | .ident _ n => acc := acc.push n
      | _ =>
        if b.isOfKind "term.hole" then acc := acc.push "_"
        else if b.isOfKind "binder.explicit" then
          for n in (b.getArg 2).args do
            acc := acc.push (match n with | .ident _ m => m | _ => "_")
        else none
    peelFunBinders (t.getArg 3) acc
  else some (acc, t)

/-- (recursive-name) The name a definition's body writes for a recursive call: the
declaration is prefixed (`M.f`, `M.N.f`) by `prefixDeclName`, but bodies are untouched,
so every self-reference test must accept `f` as well as `M.f`. Derived from the same
prefix, so it cannot drift from the naming rule. -/
def writtenName (namespacePrefix name : Name) : Name :=
  if namespacePrefix.isEmpty || !name.startsWith (namespacePrefix ++ ".") then name
  else (name.drop (namespacePrefix.length + 1)).toString

/-- A recursive `def f bs : T := fun ys => match x₁, …, xₖ with | p… => rhs …` whose
scrutinees are parameters (of `bs` or `ys`), as the equations it means:
`def f bs₀ : (bs₁) → T | q… => rhs …`, where `bs₁` are the parameters from the first
scrutinee on (moved into the type; explicit, with a type) and the columns `q` are the
alternative's pattern for a scrutinee (`x@p` if the right-hand side mentions `x`) and the
variable itself for any other parameter. A plain `def` can't call itself (it is no
global yet); its equations are structurally recursive. `none` if the body has another
shape: it is then elaborated as it is. -/
def defMatchAsEqns? (name written : Name) (cmd : Syntax) : Option Syntax := do
  let val := cmd.getArg 6
  -- the body may write the definition qualified (`M.f`) or as it reads in the module (`f`)
  guard (syntaxMentions name val || syntaxMentions written val)
  let tyStx ← (cmd.getArg 4).args[1]?
  -- the def's binders, one per name: (name, the binder for it alone, explicit with a type)
  let mut items : Array (Name × Option Syntax × Bool) := #[]
  for b in (cmd.getArg 3).args do
    if b.isOfKind "binder.explicit" || b.isOfKind "binder.implicit" then
      for n in (b.getArg 2).args do
        let single : Syntax := .node b.info b.kind #[b.getArg 0, b.getArg 1, .node {} "null" #[n], b.getArg 3, b.getArg 4]
        let nm := match n with | .ident _ m => m | _ => "_"
        items := items.push (nm, some single, b.isOfKind "binder.explicit" && (b.getArg 3).args.size > 0)
    else items := items.push ("inst✝", some b, false)
  let (funNames, body) ← peelFunBinders val
  guard (body.isOfKind "term.match")
  let nDef := items.size
  for n in funNames do items := items.push (n, none, true)
  let scruts := (body.getArg 1).args.filter (!· matches .atom ..)
  let scrutNames ← scruts.toList.mapM fun t =>
    if t.isOfKind "term.ident" then (t.getArg 0).getId? else none
  guard (scrutNames.eraseDups.length == scrutNames.length)
  -- each scrutinee is exactly one parameter (not `_`, not shadowed)
  for x in scrutNames do
    guard (x != "_" && (items.filter (·.1 == x)).size == 1)
  let i0 ← items.findIdx? fun (n, _, _) => scrutNames.contains n
  let moved := items.extract i0 items.size
  guard (moved.all (·.2.2))
  let info := cmd.info
  let ident (n : Name) : Syntax := .node {} "term.ident" #[.ident {} n]
  let hole : Syntax := .node {} "term.hole" #[.atom {} "_"]
  -- the type: the moved binders of the def, then `T`
  let movedDef := (items.extract i0 nDef).toList
  let ty := movedDef.foldr (fun (_, b, _) acc => match b with
    | some b => Syntax.node info "term.depArrow" #[b, .atom {} "→", acc]
    | none => acc) tyStx
  let kept := (items.extract 0 (min i0 nDef)).filterMap (·.2.1)
  let alts ← (body.getArg 3).args.mapM fun a => do
    guard (a.isOfKind "match.alt")
    let ps := (a.getArg 1).args.filter (!· matches .atom ..)
    guard (ps.size == scrutNames.length)
    let rhs := a.getArg 3
    let cols := moved.toList.map fun (n, _, _) =>
      match scrutNames.idxOf? n with
      | some k =>
        let p := ps[k]!
        let simple := p.isOfKind "term.ident" && (p.getArg 0).getId? == some n
        if !simple && mentionsIdent n rhs then
          Syntax.node p.info "term.asPat" #[ident n, .atom {} "@", p]
        else p
      | none => if n == "_" then hole else ident n
    let sep := (cols.flatMap fun c => [Syntax.atom {} ",", c]).drop 1
    pure (Syntax.node a.info "match.alt" #[a.getArg 0, .node {} "null" sep.toArray, a.getArg 2, rhs])
  pure (.node info "command.defEqns" #[cmd.getArg 0, cmd.getArg 1, cmd.getArg 2, .node {} "null" kept,
    .node {} "null" #[.atom {} ":", ty], .node {} "null" alts])

/-- How the fields of the coinductive type `T` sit in its payload (Q4: a small field is
lifted, `descFieldLifts`), read off `T.desc`. -/
def coinductiveLifts (g : Globals R) (T : Name) : List FieldLift :=
  match g.find? (T ++ ".desc") with
  | some { value := some v, type, .. } =>
    let rec strip : Nat → Term R → Term R
      | n + 1, .lam _ b => strip n b
      | _, t => t
    descFieldLifts (strip (peelPis type).1.length v)
  | _ => []

/-- The copattern alternative for observation `o`, if any. -/
def copatternAlt? (alts : List Syntax) (o : Name) : Option Syntax :=
  alts.find? fun a =>
    match (a.getArg 1).args[0]? with
    | some p => p.isOfKind "term.dotIdent" && (p.getArg 1).getId? == some o
    | none => false

/-- Is `rhs` a corecursive call `f e…` (or a bare `f`)? -/
def isCorecCall (name written : Name) (rhs : Syntax) : Bool :=
  let h := if rhs.isOfKind "term.app" then rhs.getArg 0 else rhs
  h.isOfKind "term.ident" &&
    ((h.getArg 0).getId? == some name || (h.getArg 0).getId? == some written)

/-! ### Sized copatterns → `scofix`

`def f {i : Size} (s : T^i) : T^i` with copatterns is compiled to a `scofix` whose body is
at `↑j`: the declared size `i` is viewed as a successor (every size is `∞` or `↑j`), the
explicit binders are the state at the declared size, and a recursive call is the `rec`
argument at the predecessor `j`. The clause syntax is rewritten (observations of a sized
explicit binder become payload projections of `out`, and recursive calls become `rec`
applications) so the existing term elaborator checks the clauses at the body size. -/

/-- Remove the last `n` binders and substitute `ps` (the terms for the binders, in order
`x₁ … xₙ`) for them. `ps` live in the context without those binders. -/
partial def substLastVars (n : Nat) (ps : List (Term R)) (t : Term R) (depth : Nat := 0) : Term R :=
  match t with
  | .var i =>
    if i < depth || i < depth + n then
      if i < depth then .var i
      else match ps[n - 1 - (i - depth)]? with
        | some p => p.lift depth
        | none => .var i
    else .var (i - n)
  | t => Id.run <| t.mapChildrenM pure (fun d c => pure (substLastVars n ps c (depth + d)))

/-- Replace the free variable `k` by `s` (a term in the same context). -/
partial def replaceFree (k : Nat) (s : Term R) (t : Term R) (depth : Nat := 0) : Term R :=
  match t with
  | .var i => if i == k + depth then s.lift depth else .var i
  | t => Id.run <| t.mapChildrenM pure (fun d c => pure (replaceFree k s c (depth + d)))

private def sIdent (info : SourceInfo) (n : Name) : Syntax :=
  .node info "term.ident" #[.ident info n]

private def sApp (info : SourceInfo) (f : Syntax) (args : List Syntax) : Syntax :=
  if args.isEmpty then f else .node info "term.app" #[f, .node info "null" args.toArray]

private def sProj (info : SourceInfo) (t : Syntax) (n : Nat) : Syntax :=
  .node info "term.proj" #[t, .atom info ".", numStx info n]

private def sUnit (info : SourceInfo) : Syntax :=
  .node info "term.unitVal" #[.atom info "(", .atom info ")"]

/-- `let (x, y) := v; body` as syntax (the pair split, not a projection: the
payload of a signal has a 0-quantity phantom index field, which R1 forbids
projecting). -/
private def sLetPair (info : SourceInfo) (x y : Name) (v body : Syntax) : Syntax :=
  .node info "term.letPair"
    #[.atom info "let", .node info "null" #[], .atom info "(",
      .ident info x, .atom info ",", .ident info y, .atom info ")",
      .atom info ":=", v, .node info "null" #[], body]

/-- The observation `o` of the explicit binder `x` at the body size, as a pair split
of `out x` (first field) or of its second component, and so on. -/
private def sObs (info : SourceInfo) (x : Name) (pos : Nat) : Syntax :=
  let outx := sApp info (sIdent info "out") [sIdent info x]
  let rec go (src : Syntax) : Nat → Syntax
    | 0 =>
      let v := x ++ "✝v0"
      let r := x ++ "✝r0"
      sLetPair info v r src (sIdent info v)
    | k + 1 =>
      let v := x ++ "✝v" ++ toString (k + 1)
      let r := x ++ "✝r" ++ toString (k + 1)
      sLetPair info v r src (go (sIdent info r) k)
  go outx pos

/-- `(e₁, …, eₙ, ())`: the state tuple of the explicit binders (plus the trailing unit,
which the `Σ` state type has). -/
private def sStateTuple (info : SourceInfo) (args : List Syntax) : Syntax :=
  match args ++ [sUnit info] with
  | [t] => t
  | t :: rest => .node info "term.tuple" #[.atom info "(", t, .atom info ",", .node info "null" rest.toArray, .atom info ")"]
  | [] => sUnit info

/-- Rewrite a sized clause's right-hand side: an observation `x.o` of a sized explicit
binder `x` is `out x`'s field, and a recursive call `f e…` is the body's `rec` applied to
the index and the state tuple. The head names `rec` and `idx` are the fresh binders the
body context uses. -/
partial def rewriteSizedRhs (info : SourceInfo) (name recName idxName : Name) (n : Nat)
    (coid : List (Name × List Name)) (stx : Syntax) : Syntax :=
  match stx with
  | .node i "term.ident" #[.ident j nm] =>
    match (coid.findSome? fun (x, os) =>
        if nm.startsWith (x ++ ".") then
          let o := (nm.drop (x.length + 1)).toString
          os.idxOf? o |>.map fun pos => sObs info x pos
        else none) with
    | some t => t
    | none => .node i "term.ident" #[.ident j nm]
  | .node i "term.field" #[b, d, .ident j o] =>
    let base := match b with
      | .node _ "term.ident" #[.ident _ x] => some x
      | _ => none
    match base.bind fun x => (coid.find? (·.1 == x)).map (x, ·.2) with
    | some (x, os) => match os.idxOf? o with
      | some pos => sObs info x pos
      | none => .node i "term.field" #[b, d, .ident j o]
    | none => .node i "term.field" #[b, d, .ident j o]
  | .node i "term.app" #[h, .node j "null" args] =>
    let h' := rewriteSizedRhs info name recName idxName n coid h
    let args' := args.map (rewriteSizedRhs info name recName idxName n coid)
    if h'.isOfKind "term.ident" && (h'.getArg 0).getId? == some name then
      if args'.size == n then
        sApp info (sIdent info recName) [sIdent info idxName, sStateTuple info args'.toList]
      else .node i "term.app" #[h', .node j "null" args']
    else .node i "term.app" #[h', .node j "null" args']
  | .node i k as => .node i k (as.map (rewriteSizedRhs info name recName idxName n coid))
  | s => s

/-- Is the result syntax a sized type `T^s` whose size is a variable (an identifier),
rather than `↑s` or `∞`? (Parentheses are transparent.) -/
partial def sizedVarSyntax? (stx : Syntax) : Bool :=
  if stx.isOfKind "term.paren" then sizedVarSyntax? (stx.getArg 1)
  else if stx.isOfKind "term.sized" then
    stx.args.any (·.isOfKind "term.ident") &&
      !stx.args.any fun a => a.isOfKind "term.szSuc" || a.isOfKind "term.szInf"
  else false

/-- The size variable of a `T^s` result, if the result type is written as a sized type
with a size variable. (Parentheses are transparent.) -/
partial def resultSizeVar? (stx : Syntax) : Option Name :=
  if stx.isOfKind "term.paren" then resultSizeVar? (stx.getArg 1)
  else if stx.isOfKind "term.sized" then
    match stx.args.back? with
    | some s => s.getId?
    | none => none
  else none

/-- Does the syntax mention a sized type `_^i`? -/
partial def mentionsSizedAt (i : Name) (stx : Syntax) : Bool :=
  (stx.isOfKind "term.sized" &&
    (match stx.args.back? with
     | some s => s.getId? == some i
     | none => false)) ||
    stx.args.any (mentionsSizedAt i)

/-- Does a binder of the definition have a type sized by `i`? -/
def hasBinderSizedAt (cmd : Syntax) (i : Name) : Bool :=
  (cmd.getArg 3).args.any fun b =>
    (binderViews b).any fun v => v.bi == .default && v.type.any (mentionsSizedAt i)

/-- The corecursive case of `elabCopatterns`: `coit`. -/
def elabCopatternsCoit (name : Name) (cmd : Syntax) (obs : List (Name × Bool)) : ElabM R (Term R × Term R) := do
  let info := cmd.info
  let g ← getGlobals
  let (ctx, tele) ← elabTelescope { info } (((cmd.getArg 3).args.flatMap binderViews)).toList
  let tyStx := (cmd.getArg 4).getArg 1
  let (ty, _) ← Elab.checkType ctx tyStx
  finishInstances
  let ty ← zonk ctx.lvl ty
  ensureNoMVars ty info
  let .nu l I D i _ (some (T, us, args)) ← force (← evalIn ctx ty)
    | throwAt tyStx.info "copatterns need a coinductive result type"
  let q (lvl : Lvl) (v : Val R) : Term R := quote g lvl v
  -- the state: the explicit binders
  let explicit := (tele.toList.zipIdx.filter fun ((_, bi, _, _), _) => bi == .default)
  let w : Term R := .qlit QuantitySyntax.explicitDefault
  let stateTy : Term R := explicit.zipIdx.foldr (fun (((x, _, _, _), k), j) acc =>
    .sigma x w ((q ctx.lvl ctx.types[ctx.lvl - k - 1]!).lift j) acc .hole) (.unit (.succ l))
  let vS ← evalIn ctx stateTy
  -- the step function's context: i, s, then the explicit binders re-bound from s
  let mut sctx := (ctx.bind "i" I).bind "s" vS
  let sLvl := ctx.lvl + 1
  let mut sv : Val R := Val.var sLvl
  for ((x, _, _, _), k) in explicit do
    sctx := sctx.define x ctx.types[ctx.lvl - k - 1]! (vFst sv)
    sv := vSnd sv
  -- one component per observation, in order
  let alts := (cmd.getArg 5).args.toList
  let lifts := coinductiveLifts g T
  let mut comps : List (Term R) := []
  for (o, isRec) in obs, k in [0:obs.length] do
    let some alt := alts.find? fun a =>
        match (a.getArg 1).args[0]? with
        | some p => p.isOfKind "term.dotIdent" && (p.getArg 1).getId? == some o
        | none => false
      | throwAt info s!"missing copattern .{o}" ErrorCode.missingCopattern
    let rhs := alt.getArg 3
    if isRec then
      -- `f e…`: the next state
      let (h, es) := if rhs.isOfKind "term.app" then (rhs.getArg 0, (rhs.getArg 1).args.toList) else (rhs, [])
      unless h.isOfKind "term.ident" && (h.getArg 0).getId? == some name do
        throwAt rhs.info s!"the observation .{o} must be a corecursive call of {name} (guardedness)"
      unless es.length == explicit.length do
        throwAt rhs.info s!"{name} takes {plural explicit.length "explicit argument"}, but is given {es.length}" ErrorCode.wrongArgumentCount
      let mut es' : List (Term R) := []
      for e in es, ((_, _, _, _), k) in explicit do
        es' := es' ++ [← Elab.check sctx e ctx.types[ctx.lvl - k - 1]!]
      comps := comps ++ [es'.foldr .pair .tt]
    else
      let some od := g.find? (T ++ "." ++ o) | throwAt info s!"unknown observation {o}"
      -- the observation's type at our parameters: {Δ} → T Δ → F
      let mut oty : VTy R := eval g [] (od.type.instLevels od.levelParams us)
      for a in args do
        let .pi _ _ _ _ cod _ ← force oty | throwAt info "internal error: observation type"
        oty ← instM cod a
      let .pi _ _ _ _ cod _ ← force oty | throwAt info "internal error: observation type"
      let F ← instM cod (Val.var 0)
      comps := comps ++ [(lifts[k]?.getD .none).wrap (← Elab.check sctx rhs F)]
  -- the index equation: `()` at `Unit`; for a phantom tail (`phantomTail`), `refl`
  let e : Term R ← match ← force I with
    | .unit _ => pure .tt
    | _ => pure (.refl (q sctx.lvl I) (q sctx.lvl i))
  let payload : Term R := comps.foldr .pair (.pair e .tt)
  -- wrap the lets for the re-bound binders
  let mut stepBody := payload
  let mut lvl := sctx.lvl
  for ((x, _, _, _), _) in explicit.reverse do
    lvl := lvl - 1
    stepBody := .letE x w (q lvl sctx.types[sctx.lvl - lvl - 1]!) (q lvl (vFst (Val.var 0))) stepBody
  -- recompute the let values properly (projections of s), innermost last
  let mut body := payload
  let mut j := explicit.length
  for ((x, _, _, _), k) in explicit.reverse do
    j := j - 1
    let lv := sLvl + 1 + j
    let proj : Term R := .fst ((List.range j).foldl (fun t _ => .snd t) (.var (lv - sLvl - 1)))
    body := .letE x w (q lv ctx.types[ctx.lvl - k - 1]!) proj body
  let _ := stepBody
  let step : Term R := .lam "i" (.lam "s" body)
  let Sfun : Term R := .lam "_" (stateTy.lift 1)
  let init : Term R := (explicit.map fun ((_, _, _, _), k) => (.var (ctx.lvl - k - 1) : Term R)).foldr .pair .tt
  let coit : Term R := .coit l (q ctx.lvl I) (q ctx.lvl D) Sfun step (q ctx.lvl i) init
  let val := tele.foldr (fun (x, _, _, _) b => Term.lam x b) coit
  let fullTy := tele.foldr (fun (x, bi, qq, a) b => Term.pi x bi qq a b .hole) ty
  -- (7e) the right-hand sides' instance problems (`nats (n + 1)`)
  finishInstances
  let val ← zonk 0 val
  ensureNoMVars val info
  let fullTy ← zonk 0 fullTy  -- (the telescope's holes, solved by now)
  ensureNoMVars fullTy info
  pure (fullTy, val)

/-- **Exercise 4.24.** The non-corecursive case of `elabCopatterns`: `cocon` of the
observations, so `register a s | .head => a | .tail => s` is one cell in front of `s`.

The result type is `ν^sz D i`; its payload is `⟦D⟧ (ν^{s'}) i` for `sz = ↑s'` (or `∞`).
Walk that Σ type: check each observation's right-hand side against the component (a
recursive observation against the nominal type one size down, so its hint survives),
and instantiate the rest with the value. Reject a right-hand side that mentions the
definition itself (guardedness). The payload ends in `((), ())`. -/
def elabCopatternsCocon (name : Name) (cmd : Syntax) (obs : List (Name × Bool)) : ElabM R (Term R × Term R) := do
  let info := cmd.info
  let g ← getGlobals
  let (ctx, tele) ← elabTelescope { info } (((cmd.getArg 3).args.flatMap binderViews)).toList
  let tyStx := (cmd.getArg 4).getArg 1
  let (ty, _) ← Elab.checkType ctx tyStx
  finishInstances
  let ty ← zonk ctx.lvl ty
  ensureNoMVars ty info
  let .nu l I D i sz hint ← force (← evalIn ctx ty)
    | throwAt tyStx.info "copatterns need a coinductive result type"
  let some s' := sizePred? sz
    | throwAt tyStx.info s!"a copattern definition builds a value of size ↑s or ∞, not {← showVal ctx sz}"
  --<sol
  let alts := (cmd.getArg 5).args.toList
  -- walk the payload's Σ type, one component per observation
  let mut pty : VTy R := vInterp g l I D (nuFamilyAt l I D s') i
  let mut comps : List (Term R) := []
  for (o, isRec) in obs do
    let some alt := copatternAlt? alts o | throwAt info s!"missing copattern .{o}" ErrorCode.missingCopattern
    let rhs := alt.getArg 3
    if mentionsIdent name rhs then
      throwAt rhs.info s!"the observation .{o} must be a corecursive call of {name} (guardedness)"
    let .sigma _ _ A B _ ← force pty | throwAt info "internal error: observation type"
    -- a recursive observation: the same nominal type, one size down
    let A := if isRec then .nu l I D i s' hint else A
    -- (Q4) a lifted field (`ULift A'`, made by the elaborator): check against the
    -- field's own type, and box it
    let (A, lifted) ← match isRec, ← force A with
      | false, .ulift _ _ A' => pure (A', true)
      | _, _ => pure (A, false)
    let c ← Elab.check ctx rhs A
    let c := if lifted then .up c else c
    comps := comps ++ [c]
    pty ← instM B (← evalIn ctx c)
  -- the index equation: `()` at `Unit`; for a phantom tail (`phantomTail`), `refl`
  let e : Term R ← match ← force I with
    | .unit _ => pure .tt
    | _ => pure (.refl (quote g ctx.lvl I) (quote g ctx.lvl i))
  let payload : Term R := comps.foldr .pair (.pair e .tt)
  let val := tele.foldr (fun (x, _, _, _) b => Term.lam x b) (Term.cocon payload)
  let fullTy := tele.foldr (fun (x, bi, qq, a) b => Term.pi x bi qq a b .hole) ty
  -- (7e) the right-hand sides' instance problems (`nats (n + 1)`)
  finishInstances
  let val ← zonk 0 val
  ensureNoMVars val info
  let fullTy ← zonk 0 fullTy  -- (the telescope's holes, solved by now)
  ensureNoMVars fullTy info
  pure (fullTy, val)
  --|ex
  --| sorry
  --sol>

/-- Does `stx` contain a recursive call `f e…` with a bare sized binder as an
argument? That is a call at the body size (the state at `↑j`), which subtyping would
otherwise accept as a value at the predecessor; it must be a size error. -/
partial def sameSizeRec? (name : Name) (sized : List Name) (stx : Syntax) : Bool :=
  let bare (a : Syntax) : Bool := match a with
    | .node _ "term.ident" #[.ident _ x] => sized.contains x
    | _ => false
  match stx with
  | .node _ "term.app" #[h, .node _ "null" args] =>
    (h.isOfKind "term.ident" && (h.getArg 0).getId? == some name && args.any bare) ||
      args.any (sameSizeRec? name sized) || sameSizeRec? name sized h
  | .node _ _ as => as.any (sameSizeRec? name sized)
  | _ => false

/-- The sized case of `elabCopatterns`: `def f {i : Size} … : T^i | .o => rhs` with a
binder at size `i` compiles to `scofix`. The state family is the tuple of the explicit
binders at a size, the seed is their tuple at `i`, and the body is checked at a fresh
predecessor `j` (the suc view `i = ↑j`): observations of a sized binder read `out`, and a
recursive call becomes the `rec` argument at `j`. -/
def elabCopatternsScofix (name : Name) (cmd : Syntax) (obs : List (Name × Bool)) :
    ElabM R (Term R × Term R) := do
  let info := cmd.info
  let g ← getGlobals
  let (ctx, tele) ← elabTelescope { info } (((cmd.getArg 3).args.flatMap binderViews)).toList
  let tyStx := (cmd.getArg 4).getArg 1
  let (ty, _) ← Elab.checkType ctx tyStx
  finishInstances
  let ty ← zonk ctx.lvl ty
  ensureNoMVars ty info
  let .nu l I D idx sz hint ← force (← evalIn ctx ty)
    | throwAt tyStx.info "copatterns need a coinductive result type"
  let some si := (match sizeView sz with
    | (some (.neutral (.local si) #[]), 0) => some si
    | _ => none)
    | throwAt tyStx.info s!"a sized copattern definition needs a size variable as its result size, not {← showVal ctx sz}"
  let w : R := QuantitySyntax.explicitDefault
  let wT : Term R := .qlit w
  let q := quote g ctx.lvl
  let explicit := (tele.toList.zipIdx.filter fun ((_, bi, _, _), _) => bi == .default)
  let n := explicit.length
  -- the state type at the declared size, and the seed (the explicit binders' tuple)
  let stateTy0 : Term R := explicit.zipIdx.foldr (fun (((x, _, _, _), k), j) acc =>
    .sigma x wT ((q ctx.types[ctx.lvl - k - 1]!).lift j) acc .hole) (.unit (.succ l))
  let init : Term R := (explicit.map fun ((_, _, _, _), k) => (.var (ctx.lvl - k - 1) : Term R)).foldr .pair .tt
  -- A := fun j => fun _ => stateTy0[si := j]
  -- `si` is a level; the de Bruijn index of the size variable in `stateTy0` is
  -- `ctx.lvl - 1 - si`, and `lift 2` adds the two binders of `A`.
  let A : Term R := .lam "j" (.lam "_" (replaceFree (ctx.lvl + 1 - si) (.var 1) (stateTy0.lift 2)))
  let vA ← evalIn ctx A
  let vI := I
  let vD := D
  -- the body context: j, rec, idx, a
  let ctxJ := ctx.bind "j" .size
  let vJ := Val.var ctx.lvl
  let vF := scofixFunTy g l vI vD vA w
  let .pi _ _ _ _ codJ _ := whnf vF
    | panic! "scofix f type is not a pi"
  let vAfterJ := Closure.inst g codJ vJ
  let .pi _ _ _ vRecDom codR _ := whnf vAfterJ
    | panic! "scofix rec type is not a pi"
  let recName : Name := name ++ "✝rec"
  let idxName : Name := "idx✝"
  let aName : Name := "a✝"
  let ctxJR := ctxJ.bind recName vRecDom
  let vRec := Val.var ctxJ.lvl
  let ctxJRI := ctxJR.bind idxName vI
  let vIdx := Val.var ctxJR.lvl
  let vAfterRec := Closure.inst g codR vRec
  let .pi _ _ _ _ codI _ := whnf vAfterRec
    | panic! "scofix index type is not a pi"
  let vAfterIdx := Closure.inst g codI vIdx
  let vStateBody := match whnf vAfterIdx with
    | .pi _ _ _ dom _ _ => dom
    | _ => panic! "scofix body state"
  -- the explicit binders at the body size, as real context binders (from the state)
  let mut cctx := ctxJRI.bind aName vStateBody
  let mut sty := vStateBody
  for ((x, _, qq, _), _) in explicit do
    match whnf sty with
    | .sigma _ _ Aty B _ =>
      cctx := cctx.bindQ x Aty ((Val.toPoly? (← evalIn cctx qq)).bind (·.isConst?))
      sty := Closure.inst g B (Val.var (cctx.lvl - 1))
    | _ => throwAt info "internal error: state tuple"
  -- the explicit binders that are the same coinductive type as the result: their
  -- observations are read with `out` at the body size
  let some (T0, _, _) := hint
    | throwAt tyStx.info "a sized copattern definition needs a nominal coinductive result type"
  let coid : List (Name × List Name) := explicit.filterMap fun ((x, _, _, _), k) =>
    match whnf ctx.types[ctx.lvl - k - 1]! with
    | .nu _ _ _ _ _ (some (T, _, _)) => if T == T0 then some (x, obs.map (·.1)) else none
    | _ => none
  -- the clauses at the body size; a recursive call is `rec idx (args, ())`
  let alts := (cmd.getArg 5).args.toList
  let mut pty : VTy R := vInterp g l I D (nuFamilyAt l I D vJ) vIdx
  let mut comps : List (Term R) := []
  for (o, isRec) in obs do
    let some alt := copatternAlt? alts o
      | throwAt info s!"missing copattern .{o}" ErrorCode.missingCopattern
    let rhs0 := alt.getArg 3
    if sameSizeRec? name (coid.map (·.1)) rhs0 then
      throwAt info s!"type mismatch: the recursive call must be at the predecessor size, not the body size (a combinational loop)"
    let rhs := rewriteSizedRhs info name recName idxName n coid rhs0
    let .sigma _ _ Aty B _ ← force pty
      | throwAt info "internal error: observation type"
    let Aty := if isRec then .nu l I D vIdx vJ hint else Aty
    let (Aty, lifted) ← match isRec, ← force Aty with
      | false, .ulift _ _ A' => pure (A', true)
      | _, _ => pure (Aty, false)
    let c ← Elab.check cctx rhs Aty
    let c := if lifted then .up c else c
    comps := comps ++ [c]   -- complexity: ok (one component per constructor argument)
    pty ← instM B (← evalIn cctx c)
  let e : Term R ← match ← force I with
    | .unit _ => pure .tt
    | _ => pure (.refl (quote g cctx.lvl I) (quote g cctx.lvl vIdx))
  let payload : Term R := comps.foldr .pair (.pair e .tt)
  -- substitute the body binders by the projections of the state `a`
  let ps : List (Term R) := explicit.zipIdx.map fun ((_, _), pos) =>
    .fst ((List.range pos).foldl (fun t _ => .snd t) (.var 0) : Term R)
  let body := substLastVars n ps (.cocon payload)
  let F : Term R := .lam "j" (.lam recName (.lam idxName (.lam aName body)))
  let scofixT : Term R := .scofix l (q I) (q D) A F (q sz) (q idx) init
  let val := tele.foldr (fun (x, _, _, _) b => Term.lam x b) scofixT
  let fullTy := tele.foldr (fun (x, bi, qq, a) b => Term.pi x bi qq a b .hole) ty
  finishInstances
  let val ← zonk 0 val
  ensureNoMVars val info
  let fullTy ← zonk 0 fullTy
  ensureNoMVars fullTy info
  pure (fullTy, val)

/-- Copatterns: `def f binders : T args | .obs => rhs …` for a coinductive `T`
compiles to `coit`. The state is the tuple of the explicit binders; a recursive
observation must be a corecursive call `f e…` (that is the guardedness condition),
whose arguments become the next state.

When no observation is corecursive (`register a s | .head => a | .tail => s`), the
definition is not recursive at all: it compiles to `cocon` of the observations, one
cell in front of the given streams, and `f` may not occur on any right-hand side.

A result `T^i` at a size variable with a binder also sized at `i` is the sized case:
`elabCopatternsScofix` compiles it to `scofix`. -/
def elabCopatterns (name : Name) (cmd : Syntax) (obs : List (Name × Bool)) : ElabM R (Term R × Term R) := do
  let alts := (cmd.getArg 5).args.toList
  for (o, _) in obs do
    if (copatternAlt? alts o).isNone then throwAt cmd.info s!"missing copattern .{o}" ErrorCode.missingCopattern
  let g ← getGlobals
  let written := writtenName g.namespacePrefix name
  let corecursive := obs.any fun (o, isRec) =>
    isRec && ((copatternAlt? alts o).map fun a => isCorecCall name written (a.getArg 3)).getD false
  let sized := corecursive && sizedVarSyntax? ((cmd.getArg 4).getArg 1)
  let r ← if sized then elabCopatternsScofix name cmd obs
    else if corecursive then elabCopatternsCoit name cmd obs else elabCopatternsCocon name cmd obs
  checkGuessedDecl cmd.info name r.1 (some r.2)
  pure r

/-- `runElabH`, with (28) the solver settings and the definition's name, and the axioms
that tactics added on success (`ElabState.sideDecls`; the trusted `smt` of 28a will). -/
def runElabS (g : Globals R) (x : ElabM R α) (levelParams : List Name := [])
    (macros : List MacroRule := []) (builtins : List (Name × Name) := [])
    (procMacros : List (Name × Name) := []) (tactics : List (Name × Name) := [])
    (termElabs : List (Name × Name) := [])
    (simpLemmas : List SimpLemma := [])
    (matchPats : List (Name × List Name × Syntax) := [])
    (metaCode : Thunk (Except String Code) := Thunk.pure (.ok {}))
    (classes : List ClassInfo := []) (instances : Array InstanceInfo := #[]) (termInfo : Bool := false)
    (smt : Smt.Config := {}) (smtDecl : Name := "") (metaState : MetaState R := {}) :
    Except (ElabError R) (α × Array (Decl R) × MetaState R) × Array (Info R) :=
  -- macros and tactics run against the globals as they are when this command starts
  let compileCode (roots : List Name) := match metaCode.get with
    | .ok c => if roots.all c.contains then .ok c
      else (compileReachable g builtins roots (externImpls := false)).mapError (s!"cannot compile the environment: {·}")
    | .error e => .error e
  let runProcMacro f stx scope := match compileCode [f, "Macro.run"] with
    | .ok code => Elab.runProcMacro code f stx scope (macroEnv g)
    | .error e => (#[], .error e)
  -- (the elaborator's terms carry no proof markers yet: `proof`)
  -- (mandatory sorts: an elaboration-time type, where a sort may still be a hole)
  let inferComplete (ctx : Ctx R) (t : Term R) :=
    inferTermType { ctx with proof := true, globals := { ctx.globals with sortHolesOk := true } } t
  -- (13b) structures with a constructor private to another module don't unfold here
  let init : ElabState R :=
    metaState.instElabState
      { globals := g.elabView, levelParams, macros, builtins, procMacros, runProcMacro,
        tactics, termElabs, simpLemmas, matchPats, compileCode, inferComplete, classes,
        instances, termInfo, smt, smtDecl }
  match x.run init with
  | .ok (a, st) => (.ok (a, st.sideDecls, metaState.withElabState st), finishInfos st)
  | .error e => (.error e, (e.state?.map finishInfos).getD #[])

/-- Run the elaborator; also returns the info tree it recorded (even after an error). -/
def runElabH (g : Globals R) (x : ElabM R α) (levelParams : List Name := [])
    (macros : List MacroRule := []) (builtins : List (Name × Name) := [])
    (procMacros : List (Name × Name) := []) (tactics : List (Name × Name) := [])
    (termElabs : List (Name × Name) := [])
    (simpLemmas : List SimpLemma := [])
    (matchPats : List (Name × List Name × Syntax) := [])
    (metaCode : Thunk (Except String Code) := Thunk.pure (.ok {}))
    (classes : List ClassInfo := []) (instances : Array InstanceInfo := #[]) (termInfo : Bool := false) :
    Except (ElabError R) α × Array (Info R) :=
  -- (one body: `runElabS` without solver settings, so no tactic adds a declaration)
  match runElabS g x levelParams macros builtins procMacros tactics termElabs simpLemmas matchPats metaCode classes instances termInfo with
  | (.ok (a, _, _), infos) => (.ok a, infos)
  | (.error e, infos) => (.error e, infos)

def runElab (g : Globals R) (x : ElabM R α) (levelParams : List Name := [])
    (macros : List MacroRule := []) (builtins : List (Name × Name) := [])
    (procMacros : List (Name × Name) := []) (tactics : List (Name × Name) := [])
    (termElabs : List (Name × Name) := [])
    (simpLemmas : List SimpLemma := [])
    (matchPats : List (Name × List Name × Syntax) := [])
    (metaCode : Thunk (Except String Code) := Thunk.pure (.ok {}))
    (classes : List ClassInfo := []) (instances : Array InstanceInfo := #[]) : Except (ElabError R) α :=
  (runElabH g x levelParams macros builtins procMacros tactics termElabs simpLemmas matchPats metaCode classes instances).1

/-- The erased code of the registered macros and tactics (and what they reach), on demand. -/
def mkMetaCode (g : Globals R) (builtins procMacros tactics : List (Name × Name)) (more : List Name := []) :
    Thunk (Except String Code) :=
  Thunk.mk fun _ =>
    let roots := "TacticM.run" :: "Macro.run" :: (procMacros ++ tactics).map (·.2) ++ more
    (compileReachable g builtins roots (externImpls := false)).mapError (s!"cannot compile the macros and tactics: {·}")

/-- The projection `t.2…2.1` of a right-nested Σ, with `i` projections: field `i` of a
value of a structure whose value is `x₀, (x₁, …)`. -/
def projField (i : Nat) (t : Term R) : Term R :=
  let rec snds : Nat → Term R → Term R
    | 0, t => t
    | n + 1, t => snds n (.snd t)
  .fst (snds i t)

/-- The type `A` of field `k` lives in `[f_{k-1} … f_0, Δ]`; in a method's context
`[self, Δ]` field `f_i` is `projField i self`. Substituting them one at a time rebuilds
`A` once per field, and copies each earlier projection into it (`k` rebuilds of a term
that grows to `k²`); here they are replaced in one pass, each by a term of its own size. -/
partial def substProjFields (k : Nat) (t : Term R) (d : Nat := 0) : Term R :=
  match t with
  | .var i =>
    if i < d then t
    else if i - d < k then projField (k - 1 - (i - d)) (.var d)
    else .var (i + 1 - k)
  | t => Id.run <| t.mapChildrenM pure fun dd c => pure (substProjFields k c (d + dd))

/-- The method functions of a class `C` (from its structure declaration):
`C.f : {Δ} → [self : C Δ] → F`, the field `f` of `self`, where earlier fields in `F`
become projections of `self`. With `selfBi := .default`, the projection functions of a
structure `S`: `S.f : {Δ} → (self : S Δ) → F` (`Signal.map BitVec.toNat s`). Erased
fields get none. -/
def classMethods (sDecl : Decl R) (levelParams : List Name)
    (selfBi : BinderInfo := .instImplicit) : List (Decl R) := Id.run do
  let C := sDecl.name
  let us := levelParams.map Level.param
  let (Δ, _) := peelPis sDecl.type
  let nΔ := Δ.length
  let rec stripLams : Nat → Term R → Term R
    | 0, t => t
    | n + 1, .lam _ b => stripLams n b
    | _, t => t
  let rec fieldsOf : Term R → List (Name × Term R × Term R)
    | .sigma x q A rest _ => (x, q, A) :: fieldsOf rest
    | _ => []
  let fields := fieldsOf (stripLams nΔ (sDecl.value.getD .tt))
  -- `t.2…2.1`: the `i`-th field of a right-nested Σ (`projField 0` is `.1`)
  let proj := projField (R := R)
  let implicitΔ := Δ.map fun (x, _, _, A) => (x, BinderInfo.implicit, (.qlit 0 : Term R), A)
  let Capp : Term R := ((List.range nΔ).map fun j => Term.var (nΔ - 1 - j)).foldl .app (.const C us)
  let w : Term R := .qlit QuantitySyntax.explicitDefault
  let mut out : Array (Decl R) := #[]
  for (x, q, A) in fields, k in [0:fields.length] do
    if q == .qlit 0 then continue
    let A' := substProjFields (R := R) k A
    let type := implicitΔ.foldr (fun (y, bi, q, B) acc => .pi y bi q B acc .hole) (.pi "self" selfBi w Capp A' .hole)
    let value := Δ.foldr (fun (y, _, _, _) acc => .lam y acc) (.lam "self" (proj k (.var 0)))
    let d : Decl R := { name := C ++ "." ++ x, levelParams, type, value := some value }
    out := out.push d
  pure out.toList

/-- `notation` and `infixl`/`infixr`/`infix`: register a syntax rule and a macro rule.
Returns the new tables and the macro rule. -/
def notationRule (tables : ParserTables) (cmd : Syntax) :
    Except String (ParserTables × MacroRule) := do
  let antiquot (v : Name) : Syntax := .node {} "antiquot" #[.atom {} "$", .ident {} v]
  -- items: `.inl op` for an atom, `.inr (name, prec?)` for an argument
  let (prec, items, rhs) ← if cmd.isOfKind "command.infix" then do
      let kw := match cmd.getArg 0 with
        | .atom _ v => v
        | _ => "infix"
      let p := ((cmd.getArg 2).getNat?).getD 0
      let some op := (cmd.getArg 3).getStr? | throw "infix needs an operator string"
      let (lp, rp) := if kw == "infixl" then (p, p + 1) else if kw == "infixr" then (p + 1, p) else (p + 1, p + 1)
      let f := cmd.getArg 5
      let rhs : Syntax := .node {} "term.app" #[f, .node {} "null"
        #[.node {} "term.ident" #[.ident {} "a"], .node {} "term.ident" #[.ident {} "b"]]]
      pure (p, [Sum.inr ("a", some lp), Sum.inl op, Sum.inr ("b", some rp)], rhs)
    else do
      let precOpt := cmd.getArg 1
      let p ← if precOpt.isNone then pure maxPrec else precValue (precOpt.getArg 1)
      let items ← (cmd.getArg 2).args.toList.mapM fun it => do
        let x := it.getArg 0
        match x.getStr? with
        | some s => pure (Sum.inl s)
        | none =>
          let v := (x.getId?).getD "_"
          let po := it.getArg 1
          if po.isNone then pure (Sum.inr (v, none))
          else pure (Sum.inr (v, some (← precValue (po.getArg 1))))
      pure (p, items, cmd.getArg 4)
  let descr (it : String ⊕ (Name × Option Nat)) : ParserDescr := match it with
    | .inl s => .atom s.trimAscii.toString
    | .inr (_, p?) => .cat "term" (p?.getD 0)
  let pat (it : String ⊕ (Name × Option Nat)) : Syntax := match it with
    | .inl s => .atom {} s.trimAscii.toString
    | .inr (v, _) => antiquot v
  let vars := items.filterMap fun | .inr (v, _) => some v | _ => none
  match items with
  | .inr (_, lp?) :: rest =>
    let ps := rest.map descr
    let p := if h : ps.length = 1 then ps[0] else .seq ps.toArray
    let kind := mkKindName tables "term" p
    let tables := tables.addTrailing "term" { kind, prec, lhsPrec := lp?.getD prec, p }
    pure (tables, { kind, pattern := .node {} kind (items.map pat).toArray, template := rhs, vars, site := cmd.info })
  | _ =>
    let ps := items.map descr
    let p := if h : ps.length = 1 then ps[0] else .seq ps.toArray
    let kind := mkKindName tables "term" p
    let tables := tables.addLeading "term" { kind, prec, p }
    pure (tables, { kind, pattern := .node {} kind (items.map pat).toArray, template := rhs, vars, site := cmd.info })

/-- Is a `builtin key := d` registration well formed? Numerals and the native operations
need the shapes they assume: `nat` a type, `nat.zero : N`, `nat.succ : N → N`, the
operations `N → N → N` (or `N → N → B` for the comparisons), each a definition (when an
argument isn't a literal, the definition computes). Otherwise the kernel's numerals
would be ill-typed or stuck (`builtin nat := E` for an empty `E` crashed the checker). -/
def builtinShapeError (g : Globals R) (key : Name) (d : Decl R) : Option String :=
  let rec doms : Term R → List (Term R) × Term R
    | .pi _ _ _ a b _ => let (as, r) := doms b; (a :: as, r)
    | t => ([], t)
  -- the result of a type former after its parameters: `List (A : Type)` is a `Π` whose
  -- body is the sort
  let rec peelPis : Term R → Term R
    | .pi _ _ _ _ b _ => peelPis b
    | t => t
  -- the body of a type former after its parameters: `List`'s value is `fun A => μ …`
  let rec peelLams : Term R → Term R
    | .lam _ b => peelLams b
    | t => t
  let isN (N : Name) : Term R → Bool
    | .const c [] => c == N
    | _ => false
  if key == "nat" || key == "string" || key == "int" then
    match d.type, d.value.map (eval g []) with
    | .sort _, some (.mu _ _ _ _ _ (some (T, _, _)) _) => if T == d.name then none else some "it must be an inductive type"
    | _, _ => some "it must be an inductive type"
  else if key == "memo" then none
  else if key == "char" || key == "list" then
    -- (B1) a string literal's character and list types: both are inductive types (with
    -- parameters, as `List` has), and a list type has the constructors the literal is
    -- built with
    match peelPis d.type, d.value.map peelLams with
    | .sort _, some (.mu _ _ _ _ _ (some (T, _, _)) _) =>
      if T != d.name then some "it must be an inductive type"
      else if key == "char" && !(g.contains (d.name ++ ".mk")) then
        some "it must have a constructor `mk`"
      else if key == "list" &&
          (!(g.contains (d.name ++ ".nil")) || !(g.contains (d.name ++ ".cons"))) then
        some "it must have constructors `nil` and `cons`"
      else none
    | _, _ => some "it must be an inductive type"
  else match g.builtinOf? "nat" with
    | none => some "register `builtin nat := …` first"
    | some N =>
      let (as, r) := doms d.type
      let arity := natOpArity key
      -- numerals unfold through `nat.zero` and `nat.succ`: they must be `N`'s own
      -- constructors, not definitions that only have their types
      let rec isCtor : Term R → Bool
        | .lam _ b => isCtor b
        | .con _ => true
        | _ => false
      if d.value.isNone then some "it must be a definition"
      else if as.length != arity || !as.all (isN N) then
        some s!"it must take {arity} argument{if arity == 1 then "" else "s"} of type {N}"
      else if (key == "nat.zero" || key == "nat.succ") && !(d.inline && (d.value.map isCtor).getD false) then
        some s!"it must be a constructor of {N}"
      else if !(key == "nat.beq" || key == "nat.blt") && !isN N r then some s!"its result must have type {N}"
      else none

/-- A helper for building synthetic syntax in `mutualInductive`. -/
private def mutIdentTerm (info : SourceInfo) (n : Name) : Syntax :=
  .node info "term.ident" #[.ident info n]

private def mutNull (info : SourceInfo := {}) (args : Array Syntax := #[]) : Syntax :=
  .node info "null" args

private def mutApp (info : SourceInfo) (f : Syntax) (args : Array Syntax) : Syntax :=
  if args.isEmpty then f else .node info "term.app" #[f, mutNull info args]

private def mutBinder (info : SourceInfo) (implicit : Bool) (qty : Syntax)
    (names : Array Syntax) (ty : Syntax) : Syntax :=
  let kind : Name := if implicit then "binder.implicit" else "binder.explicit"
  let qty := if qty.isNone then mutNull info else qty
  .node info kind
    #[.atom info (if implicit then "{" else "("), qty, mutNull info names,
      mutNull info #[.atom info ":", ty], .atom info (if implicit then "}" else ")")]

private def mutBinderType (b : Syntax) : Option Syntax :=
  if b.isOfKind "binder.explicit" || b.isOfKind "binder.implicit" then
    (b.getArg 3).args[1]?
  else if b.isOfKind "binder.inst" then some (b.getArg 2)
  else none

private structure MutMember where
  name : Name
  tag : Name
  idxBinders : Array (Syntax × Syntax × List Name)
  result : Syntax

/-- Mutual inductive types (stage 13) as one family indexed by an index type:

    mutual inductive A … inductive B … end   ↦   inductive A_B.Index | A | B
                                                 inductive A_B (params) : A_B.Index params → Type
                                                 def A (params) (indices) := A_B params (.Index.A indices)
                                                 (and B)

Inside the constructors, `A` and `B` stand for their family members. Each constructor
is named by its member, `A.c` (the family's tag for it is `A.c`, `ctorConst`), so two
members may have constructors of the same name, and `.c` at an expected `A` is `A.c`
(`dotCtor?`). Matching works on the family's constructors (at a concrete index).
`deriving C` on a member derives `C` for the family.

Parameters (shared by all members, as in the selfhost) and per-member indices are
supported. The joint family's index is an auxiliary inductive `A_B.Index (params)` whose
constructors carry each member's index telescope; member applications `A ps is` are
translated to `A_B ps (.Index.A is)`. Parameters on a member constructor are the joint
family's parameters; a recursive occurrence must use the parameter variables, as for
a single inductive family. -/
partial def mutualInductive (tables : ParserTables) (defs : Array Syntax) : Except String (List Syntax) := do
  let names := defs.map fun d => ((d.getArg 1).getId?).getD "_"
  let first := defs[0]!
  let paramBinders := (first.getArg 3).args
  for d in defs do
    unless (d.getArg 2).args.isEmpty do
      throw "mutual inductive types may not have universe parameters (yet)"
    let pb := d.getArg 3
    unless pb.args.size == paramBinders.size &&
        (pb.args.zip paramBinders).all fun (a, b) => a.toSExpr == b.toSExpr do
      throw "mutual inductive types must share the same parameters"
  let paramNames : Array Name := paramBinders.flatMap fun b =>
    if b.isOfKind "binder.explicit" || b.isOfKind "binder.implicit" then
      (b.getArg 2).args.map fun n => match n with | .ident _ x => x | _ => "_"
    else if b.isOfKind "binder.inst" then
      #[(((b.getArg 1).args[0]?).bind Syntax.getId?).getD "inst✝"]
    else #[]
  if paramNames.any (· == "_") then
    throw "mutual inductive parameters must be named"
  -- (13t) in a namespace the members are `N.A`, `N.B`: one family `N.A_B` (the
  -- namespace before the underscore, so that `N.A_B.Index` parses as a name)
  let last (n : Name) : Name := (n.splitOn ".").getLast!
  let nsParts : List String :=
    match names[0]? with
    | some n => (n.splitOn ".").dropLast
    | none => []
  let shorts := names.toList.map last
  let fam := if nsParts.isEmpty then "_".intercalate shorts
    else ".".intercalate nsParts ++ "." ++ "_".intercalate shorts
  -- (issue #252) a block of inductive propositions is one propositional family
  let isPropCmd (d : Syntax) : Bool := (d.getArg 4).args.any (·.isOfKind "term.prop")
  let anyProp := defs.any isPropCmd
  let allProp := defs.all isPropCmd
  if anyProp && !allProp then
    throw "mutual inductive types must be all Prop or all Type (they share one family)"
  let parse (text : String) : Except String Syntax := match parseCommand text.toList.toArray tables 0 with
    | .ok (stx, _) => pure stx
    | .error _ => throw s!"internal error: could not parse {text}"
  let parseTerm (text : String) : Except String Syntax := parseCategory tables "term" text
  let typeTerm ← match parseTerm "Type" with
    | .ok t => pure t
    | .error e => throw s!"internal error: {e}"
  let propTerm ← match parseTerm "Prop" with
    | .ok t => pure t
    | .error e => throw s!"internal error: {e}"
  -- the tags name the members without dots (a private member is `_private.M._0.A`)
  let tagOf (n : Name) : Name := (Globals.privateBase n).replace "." "_"
  -- Peel a member signature into its index binders. `wb` binds in the member wrapper
  -- lambda (preserving binder kind/quantity); `fb` is the explicit field binder of
  -- the auxiliary index constructor; `names` are the bound variables in order.
  let rec peelIndex (mi k : Nat) (t : Syntax) :
      Array (Syntax × Syntax × List Name) × Syntax :=
    if t.isOfKind "term.arrow" then
      let ty := t.getArg 0
      let nm := s!"__idx{mi}_{k}"
      let id := Syntax.ident t.info nm
      let wb := mutBinder t.info false (mutNull t.info) #[id] ty
      let fb := mutBinder t.info false (mutNull t.info) #[id] ty
      let (rest, res) := peelIndex mi (k + 1) (t.getArg 2)
      (#[(wb, fb, [nm])] ++ rest, res)
    else if t.isOfKind "term.depArrow" then
      let b := t.getArg 0
      let ty := (mutBinderType b).getD (.node t.info "term.hole" #[.atom t.info "_"])
      let rawNames : Array Syntax :=
        if b.isOfKind "binder.inst" then
          let nm := (((b.getArg 1).args[0]?).bind Syntax.getId?).getD (s!"__idx{mi}_{k}")
          #[Syntax.ident b.info nm]
        else (b.getArg 2).args
      let ns := rawNames.toList.mapIdx fun j n =>
        match n with
        | Syntax.ident _ x => x
        | _ => s!"__idx{mi}_{k}_{j}"
      let ids := ns.toArray.map fun nm => Syntax.ident b.info nm
      let wb :=
        if b.isOfKind "binder.inst" then
          mutBinder b.info false (mutNull b.info) ids ty
        else
          mutBinder b.info (b.isOfKind "binder.implicit") (b.getArg 1) ids ty
      let fb := mutBinder b.info false (mutNull b.info) ids ty
      let (rest, res) := peelIndex mi (k + 1) (t.getArg 2)
      (#[(wb, fb, ns)] ++ rest, res)
    else (#[], t)
  let members : Array MutMember := defs.mapIdx fun mi d =>
    let name := ((d.getArg 1).getId?).getD "_"
    let tag := tagOf name
    let sig := (d.getArg 4).args[1]?
    let (idx, res) := match sig with
      | some t => peelIndex mi 0 t
      | none => (#[], typeTerm)
    { name, tag, idxBinders := idx, result := res }
  let paramTerms := paramNames.map fun n => mutIdentTerm {} n
  let paramNull := mutNull {} paramBinders
  let sortTerm := if allProp then propTerm else typeTerm
  -- Rewrite member type applications `A ps is` into `fam ps (.Index.A is)` and bare
  -- nullary members `A` into `fam (.Index.A)`. Local variables (bare `ident` nodes in
  -- binder names) are not touched; term references are `term.ident` nodes.
  let rec rw (stx : Syntax) : Syntax :=
    match stx with
    | .node info "term.app" as =>
      let head := as[0]?.getD Syntax.missing
      let argArr := (as[1]?.getD Syntax.missing).args
      let memberName? : Option Name :=
        match head with
        | .node _ "term.ident" hargs =>
          match hargs[0]? with
          | some (Syntax.ident _ n) => some n
          | _ => none
        | _ => none
      match memberName?.bind (fun n => members.find? (fun m => m.name == n)) with
      | some m =>
        let args := argArr.map rw
        let np := min paramNames.size args.size
        let ps := args.extract 0 np
        let is := args.extract np args.size
        let tagApp := mutApp info (mutIdentTerm info (fam ++ ".Index." ++ m.tag)) is
        mutApp info (mutIdentTerm info fam) (ps.push tagApp)
      | none => .node info "term.app" #[rw head, mutNull {} (argArr.map rw)]
    | .node info "term.ident" as =>
      match as[0]? with
      | some (Syntax.ident _ n) =>
        match members.find? (fun m => m.name == n) with
        | some m =>
          if paramNames.isEmpty && m.idxBinders.isEmpty then
            mutApp info (mutIdentTerm info fam)
              #[mutIdentTerm info (fam ++ ".Index." ++ m.tag)]
          else stx
        | none => stx
      | _ => stx
    | .node info k as => .node info k (as.map rw)
    | s => s
  let mkInductive (name : Name) (binders : Syntax) (sig? : Option Syntax)
      (ctors : Array Syntax) : Syntax :=
    let sig := match sig? with
      | some t => mutNull {} #[.atom {} ":", t]
      | none => mutNull {}
    .node {} "command.inductive" #[
      .atom {} "inductive",
      .ident {} name,
      mutNull {},
      binders,
      sig,
      .atom {} "where",
      mutNull {} ctors,
      mutNull {}
    ]
  -- the auxiliary index type `fam.Index`
  let idxTypeName : Name := fam ++ ".Index"
  let idxTypeApp := mutApp {} (mutIdentTerm {} idxTypeName) paramTerms
  let idxCommand :=
    let ctors := members.map fun m =>
      let fs := m.idxBinders.flatMap fun (_, fb, _) => #[fb]
      .node {} "inductive.ctor" #[
        .atom {} "|",
        mutNull {},
        .ident {} m.tag,
        mutNull {} fs,
        mutNull {}
      ]
    mkInductive idxTypeName paramNull (some typeTerm) ctors
  -- the joint family `fam (params) : .Index params → Type where ...`
  let famSig := .node {} "term.arrow" #[idxTypeApp, .atom {} "→", sortTerm]
  let famCtors := (defs.zip members).flatMap fun (d, m) =>
    (d.getArg 6).args.map fun c =>
      let short := ((c.getArg 2).getId?).getD "_"
      let binders := rw (c.getArg 3)
      let result := match (c.getArg 4).args[1]? with
        | some t => rw t
        | none =>
          let base := mutApp c.info (mutIdentTerm c.info m.name) paramTerms
          rw base
      let sig := mutNull c.info #[.atom c.info ":", result]
      .node c.info "inductive.ctor" #[
        c.getArg 0,
        c.getArg 1,
        .ident c.info (m.name ++ "." ++ short),
        binders,
        sig
      ]
  let famCommand := mkInductive fam paramNull (some famSig) famCtors
  -- each member `A` is the wrapper `fun params indices => fam params (.Index.A indices)`
  let typeDefs := (defs.zip members).map fun (d, m) =>
    let tagName : Name := fam ++ ".Index." ++ m.tag
    let idxVars := m.idxBinders.flatMap fun (_, _, ns) =>
      ns.toArray.map fun n => mutIdentTerm {} n
    let tagApp := mutApp {} (mutIdentTerm {} tagName) idxVars
    let body := mutApp {} (mutIdentTerm {} fam) (paramTerms.push tagApp)
    let body := if m.idxBinders.isEmpty then body else
      .node {} "term.fun" #[
        .atom {} "fun",
        mutNull {} (m.idxBinders.map fun (wb, _, _) => wb),
        .atom {} "=>",
        body
      ]
    let typeSpec :=
      let s := d.getArg 4
      if s.args.isEmpty then mutNull {} #[.atom {} ":", sortTerm] else s
    .node d.info "command.def" #[
      .atom d.info "def",
      .ident d.info m.name,
      mutNull d.info,
      .node d.info "null" paramBinders,
      typeSpec,
      .atom d.info ":=",
      body
    ]
  -- `deriving C` on a member: for the family (one instance `C (A_B t)` covers every
  -- member, and its methods recurse through all of them)
  let classes := defs.foldl (init := ([] : List Name)) fun acc d =>
    let stx := d.child "deriving"
    if stx.isNone then acc else
    (stx.getArg 1).args.foldl (fun acc c => match c.getId? with
      | some C => if acc.contains C then acc else acc ++ [C]
      | none => acc) acc
  let derivs ← if classes.isEmpty then pure [] else
    pure [← parse s!"deriving instance {", ".intercalate classes} for {fam}"]
  pure ([idxCommand, famCommand] ++ typeDefs.toList ++ derivs)

/-- (13b) Does a `structure` command say `private mk ::` after `where`? -/
def structurePrivateMk (cmd : Syntax) : Bool :=
  let spec := (cmd.child "where").child "ctor"
  !spec.args.isEmpty && !(spec.getArg 0).args.isEmpty

/-- (13b) The fields (observations) of a `structure` or `coinductive` command marked
`private`. -/
def privateFields (cmd : Syntax) : List Name :=
  (cmd.child "fields").args.toList.filterMap fun f =>
    if (f.child "private").args.isEmpty then none else (f.child "name").getId?

/-- The result of `runElabH`, for a command that keeps no info tree (`#check`, `#eval`,
`instance`, …): the `trace`s of its tactics and macros still become info messages. -/
def withTraces (r : Except (ElabError R) α × Array (Info R)) : StateM (CommandState R) (Except (ElabError R) α) := do
  for i in r.2 do
    match i with
    | .trace info text => modify fun s => { s with messages := s.messages.push { info, severity := .info, text } }
    -- (11q) the rest of the tree too (hovers in `#check`, an inductive type's binders)
    | .warning .. => pure ()
    | i => modify fun s => { s with infos := s.infos.push i }
  pure r.1

/-- (13t/13v) `__root__` (Lean's `_root_`): the leading segment that resets the
namespace prefix to the empty one. `__root__` on its own is the root namespace
(`namespace __root__`); `__root__.Shared` is the root-level namespace `Shared`. -/
def rootEscape : Name := "__root__"

/-- (13v) Where a written namespace name opens, relative to `p`: `__root__` and
`__root__.X` are absolute, anything else is `p`-relative. -/
def namespaceTarget (p : Name) (n : Name) : Name :=
  if n == rootEscape then ""
  else if n.startsWith (rootEscape ++ ".") then (n.drop (rootEscape.length + 1)).toString
  else if p.isEmpty then n else p ++ "." ++ n

/-- (13v) A declaration name written with the `__root__.` escape: the true-global
name it declares (`__root__.f` is `f`). Other names are unchanged. -/
def stripRootEscape (n : Name) : Name :=
  if n.startsWith (rootEscape ++ ".") then (n.drop (rootEscape.length + 1)).toString else n

namespace HostRef

/-- A host-issued universe level, scoped to the context declaring its rigid variables. -/
structure LevelRef where
  level : Level
  /-- the context declaring the level's rigid universe variables (exact context) -/
  ctxId : Nat := 0

/-- The Wiz-visible quantity of a context binder. -/
inductive QtyRef where
  | zero
  | one
  | many
  | var (ix : Nat)
  deriving Repr, Inhabited

/-- A host-issued opaque local context (binders, let-definitions and their metadata, plus
the rigid universe level variables declared in the context). -/
structure CtxRef (R : Type) where
  ctx : LocalCtx R
  /-- identity of this persistent context snapshot (0 = closed, usable anywhere) -/
  id : Nat
  /-- ids of the context snapshots this one extends (newest first) -/
  ancestors : List Nat := []
  /-- rigid universe level variables in scope in this context -/
  levels : List Name := []
  /-- Wiz quantities of the binders, innermost first (aligned with `ctx.names`) -/
  qtys : List QtyRef := []

/-- A host-issued elaborated type: `Sort u` or a fully elaborated type term. -/
structure TyRef (R : Type) where
  term : Term R
  sort? : Option Level := none
  /-- the context this type belongs to (0 = closed) -/
  ctxId : Nat := 0

/-- A host-issued fully elaborated term, retaining its type and sort. -/
structure TmRef (R : Type) where
  term : Term R
  ty : Term R
  sort? : Option Level := none
  /-- the context this term belongs to (0 = closed) -/
  ctxId : Nat := 0

/-- A host-issued evaluated value. -/
structure ValRef (R : Type) where
  term : Term R
  ty : Term R
  sort? : Option Level := none
  /-- the context this value belongs to (0 = closed) -/
  ctxId : Nat := 0

/-- A host-issued typed hole: a metavariable `meta` in context `ctxId` at type `ty`. -/
structure HoleRef (R : Type) where
  index : Nat
  /-- the context this hole belongs to -/
  ctxId : Nat := 0
  /-- the hole's type in that context -/
  ty : TyRef R

/-- One fully elaborated core declaration emitted by command elaboration, together with
the HostEnv base snapshot after declaring it (so `declareCore` commits one step at a
time). Its terms are closed. -/
structure CoreDeclRef (R : Type) where
  decl : Decl R
  afterBase : CommandEnv R

/-- A snapshot of the persistent base and continuation-local metavariable state. -/
structure SnapshotRef (R : Type) where
  base : CommandEnv R
  metaState : MetaState R

end HostRef

namespace HostM

/-- The name and number of fields of each `HostM` request constructor (before the
`HostMRes` result-index field). One table so the diagnostic name and the arity cannot
drift apart. -/
def requestInfo : Nat → Option (String × Nat)
  | 0 => some ("pure", 1)
  | 1 => some ("formats", 1)
  | 2 => some ("source", 1)
  | 3 => some ("lookup", 2)
  | 4 => some ("declareCore", 2)
  | 5 => some ("freshMeta", 2)
  | 6 => some ("unify", 5)
  | 7 => some ("option", 2)
  | 8 => some ("report", 3)
  | 9 => some ("elabTm", 4)
  | 10 => some ("evalTm", 4)
  | 11 => some ("checkTm", 3)
  | 12 => some ("call", 5)
  | 13 => some ("freshLevel", 2)
  | 14 => some ("sortAt", 3)
  | 15 => some ("tmType", 4)
  | 16 => some ("valExpr", 4)
  | 17 => some ("elabCommandStx", 2)
  | 18 => some ("emptyCtx", 1)
  | 19 => some ("bindCtx", 5)
  | 20 => some ("defineCtx", 6)
  | 21 => some ("weakenTy", 4)
  | 22 => some ("weakenTm", 6)
  | 23 => some ("weakenVal", 6)
  | 24 => some ("checkType", 3)
  | 25 => some ("declareAxiom", 4)
  | 26 => some ("declareDef", 6)
  | 27 => some ("tmExpr", 4)
  | 28 => some ("lookupInductive", 2)
  | 29 => some ("tyExpr", 3)
  | 30 => some ("lookupTypeSyntax", 2)
  | 31 => some ("namedLevel", 3)
  | 32 => some ("lookupValueSyntax", 2)
  | 33 => some ("ctxBinders", 2)
  | 34 => some ("lookupBuiltin", 2)
  | 35 => some ("elabTmOpt", 4)
  | 36 => some ("tyLevel", 3)
  | 37 => some ("checkTypeOpt", 3)
  | 38 => some ("checkTmOpt", 3)
  | 39 => some ("lookupMacroRules", 2)
  | 40 => some ("unifyTy", 4)
  | 41 => some ("ctxLevels", 2)
  | 42 => some ("lookupHandlers", 2)
  | 43 => some ("namespacePrefix", 1)
  | 44 => some ("resolveName", 2)
  | 45 => some ("namespaceEnter", 2)
  | 46 => some ("namespaceExit", 2)
  | 47 => some ("openNamespace", 3)
  | 48 => some ("lookupClasses", 1)
  | 49 => some ("lookupInstances", 1)
  | 50 => some ("tmWhnf", 4)
  | 51 => some ("lookupSimpLemmas", 1)
  | 52 => some ("freshHole", 4)
  | 53 => some ("solveHole", 5)
  | 54 => some ("instantiateHole", 4)
  | 55 => some ("prettyTy", 4)
  | 56 => some ("prettyTm", 4)
  | 57 => some ("tmNf", 4)
  | 58 => some ("lookupAxioms", 2)
  | 59 => some ("registerAttribute", 3)
  | 60 => some ("registerOption", 5)
  | 61 => some ("lookupDeclTerms", 2)
  | 62 => some ("registerBuiltin", 3)
  | 63 => some ("eraseDeclText", 2)
  | 64 => some ("checkTypeResult", 3)
  | 65 => some ("checkTmResult", 3)
  | 66 => some ("resolveNameResult", 2)
  | 67 => some ("lookupAttribute", 2)
  | 68 => some ("applyNoopAttribute", 4)
  | 69 => some ("runTermText", 4)
  | 70 => some ("runTermString", 4)
  | 71 => some ("setOptionResult", 3)
  | 72 => some ("runTermIrText", 4)
  | 73 => some ("declIrText", 2)
  | 74 => some ("linkCFile", 2)
  | 75 => some ("linkLibrary", 2)
  | 76 => some ("checkHasType", 3)
  | 77 => some ("registerHandler", 5)
  | 78 => some ("builtinKeysOf", 2)
  | 79 => some ("installInline", 2)
  | 80 => some ("hasSyntaxKind", 2)
  | 81 => some ("lookupMatchPattern", 2)
  | 82 => some ("installMatchPattern", 2)
  | 83 => some ("markDefaultInstance", 3)
  | 84 => some ("markBinop", 2)
  | 85 => some ("isConstructor", 2)
  | 86 => some ("registerSimpLemma", 6)
  | 87 => some ("ffiCallSig", 3)
  | 88 => some ("builtinKeys", 1)
  | 89 => some ("addBuiltinEntry", 3)
  | 90 => some ("installUnexpanderRule", 6)
  | 91 => some ("installUnexpanderFn", 4)
  | 92 => some ("sortLit", 3)
  | 93 => some ("declareAxiomResult", 4)
  | 94 => some ("installForeignType", 4)
  | 95 => some ("typeEqShape", 3)
  | 96 => some ("lintKeyValid", 3)
  | 97 => some ("installLintSetHeader", 4)
  | 98 => some ("installLintRule", 8)
  | 99 => some ("lookupDeclTyAtLevels", 3)
  | 100 => some ("typeShape", 3)
  | 101 => some ("installImplementation", 3)
  | 102 => some ("markPrivateDecls", 2)
  | 103 => some ("tyPiView", 3)
  | 104 => some ("tyHead", 3)
  | 105 => some ("tyTypeArg", 4)
  | 106 => some ("lookupForeignType", 2)
  | 107 => some ("installMacroRule", 3)
  | 108 => some ("lookupSyntaxCat", 2)
  | 109 => some ("installSyntaxCat", 5)
  | 110 => some ("installSyntaxRule", 11)
  | 111 => some ("syntaxProtected", 3)
  | 112 => some ("syntaxPrecedence", 2)
  | 113 => some ("installMacroRuleVars", 6)
  | 114 => some ("installLocalSyntaxCat", 5)
  | 115 => some ("installLocalSyntaxRule", 11)
  | 116 => some ("installLocalMacroRule", 3)
  | 117 => some ("installLocalMacroRuleVars", 6)
  | 118 => some ("sealNames", 2)
  | 119 => some ("markPrivateOnly", 2)
  | 120 => some ("tyWhnf", 3)
  | 121 => some ("ctorErasedShape", 2)
  | 122 => some ("privateOwner", 2)
  | 123 => some ("moduleName", 1)
  | 124 => some ("installInstance", 4)
  | 125 => some ("recordLocalInstance", 1)
  | 126 => some ("declNames", 1)
  | 127 => some ("addMatchPatCandidate", 4)
  | 128 => some ("freshScope", 1)
  | 129 => some ("ffiCName", 2)
  | 130 => some ("ffiKindCType", 2)
  | 131 => some ("addCCode", 2)
  | 132 => some ("ffiCheckGlue", 5)
  | 133 => some ("addCFunc", 4)
  | 134 => some ("lookupCHeader", 2)
  | 135 => some ("parseCHeader", 2)
  | 136 => some ("addCFuncG", 4)
  | 137 => some ("addCStructHeader", 4)
  | 138 => some ("tySortLevel", 3)
  | 139 => some ("runMetaString", 7)
  | 140 => some ("runMetaStx", 7)
  | 141 => some ("setNextScope", 2)
  | 142 => some ("parseCommandsText", 2)
  | 143 => some ("declarePartialDef", 7)
  | 144 => some ("errorCount", 1)
  | 145 => some ("elabTmChecked", 4)
  | 146 => some ("inferTmChecked", 3)
  | 147 => some ("trustNative", 1)
  | 148 => some ("registerClass", 4)
  | 149 => some ("markOpaque", 2)
  | 150 => some ("tySortLevelView", 3)
  | 151 => some ("saveState", 1)
  | 152 => some ("restoreState", 2)
  | 153 => some ("declarePartialSig", 6)
  | 154 => some ("declarePartialImpl", 5)
  | 155 => some ("lookupCandidates", 2)
  | 156 => some ("tySigmaView", 3)
  | 157 => some ("registerCoinductive", 4)
  | 158 => some ("addRecursor", 8)
  | 159 => some ("dropDecl", 2)
  | 160 => some ("inferTmOpen", 3)
  | 161 => some ("listAttributes", 1)
  | 162 => some ("declareDefResult", 6)
  | _ => none

/-- The HostM environment: a persistent snapshot of the command/kernel environment
(`base`) plus the continuation-local state of one `HostM` run (metavariables, request
counters, reported messages and staged declarations). It is deliberately separate from
`CommandState`: terms and metavariables elaborated in HostM live here and disappear
when the run ends unless a declaration stores them; open metavariables never enter a
declaration. -/
structure HostEnv (R : Type) where
  /-- persistent command/kernel environment snapshot (never mutated by HostM) -/
  base : CommandEnv R := {}
  /-- continuation-local metavariable state -/
  metaState : MetaState R := {}
  /-- the messages `report`/command elaboration produced, in order (`severity`, text) -/
  messages : List (String × String) := []

/-- Convert an FFI kind to its C glue type category. -/
def ffiGTyOfFKind : RVal.FKind → FFI.GTy
  | .k 'f' => .dbl
  | .k 's' => .str
  | .k 'v' => .void
  | .k 'p' => .ptr
  | .struct c _ _ => .struct c
  | _ => .int

def ffiGTyOfKey (key : String) : Except String FFI.GTy :=
  match RVal.FKind.parseOne key.toList with
  | some (k, []) => .ok (ffiGTyOfFKind k)
  | _ => .error s!"unknown FFI kind key '{key}'"

/-- Decode a GTy name from an `importC` header function/struct field. -/
def decodeGTyName (s : String) : Except String FFI.GTy :=
  match s with
  | "int" => .ok .int
  | "dbl" => .ok .dbl
  | "str" => .ok .str
  | "void" => .ok .void
  | "ptr" => .ok .ptr
  | _ => match s.splitOn ":" with
    | ["struct", sp] => .ok (.struct sp)
    | ["sptr", sp] => .ok (.sptr sp)
    | ["addr", sp] => .ok (.addr sp)
    | _ => .error s!"unknown GTy name '{s}'"

partial def encodeCTypeView : FFI.CType → RVal
  | .void => Wiz.Elab.mkCon 0 []
  | .int n => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString n]
  | .float n => Wiz.Elab.mkCon 2 [Wiz.Elab.encodeString n]
  | .ptr t => Wiz.Elab.mkCon 3 [encodeCTypeView t]
  | .const t => Wiz.Elab.mkCon 4 [encodeCTypeView t]
  | .struct sp => Wiz.Elab.mkCon 5 [Wiz.Elab.encodeString sp]
  | .array t len =>
    let lenR := match len with
      | some n => Wiz.Elab.mkCon 1 [.nat n]
      | none => Wiz.Elab.mkCon 0 []
    Wiz.Elab.mkCon 6 [encodeCTypeView t, lenR]
  | .other w => Wiz.Elab.mkCon 7 [Wiz.Elab.encodeString w]

def encodeCFuncView (f : FFI.CFunc) : RVal :=
  HostMFfi.mkStruct [
    Wiz.Elab.encodeString f.name,
    encodeCTypeView f.ret,
    Elab.encodeList (f.params.map encodeCTypeView),
    HostMFfi.encBool f.variadic,
    Elab.encodeList (f.paramNames.map Wiz.Elab.encodeString)
  ]

def encodeCFieldView (f : String × FFI.CType) : RVal :=
  HostMFfi.mkStruct [Wiz.Elab.encodeString f.1, encodeCTypeView f.2]

def encodeCStructView (st : FFI.CStruct) : RVal :=
  let fieldsR := match st.fields with
    | some fs => Wiz.Elab.mkCon 1 [Elab.encodeList (fs.map encodeCFieldView)]
    | none => Wiz.Elab.mkCon 0 []
  HostMFfi.mkStruct [
    Wiz.Elab.encodeString st.spelling,
    fieldsR,
    Elab.encodeList (st.aliases.map Wiz.Elab.encodeString)
  ]

def encodeCHeaderView (funcs : Array FFI.CFunc) (structs : Array FFI.CStruct) : RVal :=
  HostMFfi.mkStruct [
    Elab.encodeList (funcs.toList.map encodeCFuncView),
    Elab.encodeList (structs.toList.map encodeCStructView)
  ]

def encodeMetaOutcome : Except String (List Syntax × Nat) → RVal
  | .ok (cmds, next) =>
    Wiz.Elab.mkCon 0 [Elab.encodeList (cmds.map HostMFfi.encodeStx), .nat next]
  | .error e => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString e]

def encodeMetaResult (traces : Array String) (outcome : Except String (List Syntax × Nat)) : RVal :=
  HostMFfi.mkStruct [
    Elab.encodeList (traces.toList.map Wiz.Elab.encodeString),
    encodeMetaOutcome outcome
  ]

def encodeLevel (l : HostRef.LevelRef) : RVal := RVal.mkHost "Elab.Level" l
def encodeTy (t : HostRef.TyRef R) : RVal := RVal.mkHost "Elab.Ty" t
def encodeTm (t : HostRef.TmRef R) : RVal := RVal.mkHost "Elab.Tm" t
def encodeVal (v : HostRef.ValRef R) : RVal := RVal.mkHost "Elab.Val" v
def encodeHole (h : HostRef.HoleRef R) : RVal := RVal.mkHost "Elab.Hole" h

def decodeLevel (v : RVal) : Except String HostRef.LevelRef :=
  match RVal.asHost "Elab.Level" HostRef.LevelRef v with
  | some l => .ok l
  | none => .error "expected an Elab.Level host reference"

def decodeTy (v : RVal) : Except String (HostRef.TyRef R) :=
  match RVal.asHost "Elab.Ty" (HostRef.TyRef R) v with
  | some t => .ok t
  | none => .error "expected an Elab.Ty host reference"

def decodeTm (v : RVal) : Except String (HostRef.TmRef R) :=
  match RVal.asHost "Elab.Tm" (HostRef.TmRef R) v with
  | some t => .ok t
  | none => .error "expected an Elab.Tm host reference"

def decodeVal (v : RVal) : Except String (HostRef.ValRef R) :=
  match RVal.asHost "Elab.Val" (HostRef.ValRef R) v with
  | some t => .ok t
  | none => .error "expected an Elab.Val host reference"

def decodeHole (v : RVal) : Except String (HostRef.HoleRef R) :=
  match RVal.asHost "Elab.Hole" (HostRef.HoleRef R) v with
  | some h => .ok h
  | none => .error "expected an Elab.Hole host reference"

/-- Decode an `Option Nat` argument (the `#check` keep-from index). -/
def decodeOptNat (v : RVal) : Except String (Option Nat) :=
  match v with
  | .obj 0 fs =>
    if fs.isEmpty then .ok none else .error "Option.none has fields"
  | .obj 1 fs =>
    if fs.size != 1 then .error "Option.some: field count" else
    match fs[0]! with
    | .nat n => .ok (some n)
    | _ => .error "Option.some: expected a Nat"
  | _ => .error "expected an Option Nat"

/-- Decode a Wiz `Bool` request argument. -/
def decodeBoolArg (v : RVal) : Except String Bool :=
  match v with
  | .obj 0 fs => if fs.isEmpty then .ok false else .error "Bool.false has fields"
  | .obj 1 fs => if fs.isEmpty then .ok true else .error "Bool.true has fields"
  | _ => .error "expected a Bool"

/-- Drop a request-name prefix from an internal error message. -/
def stripErrorPrefix (pre s : String) : String :=
  if s.startsWith pre then (s.drop pre.length).toString else s

/-- Message text for an elaboration error, with the host's did-you-mean hint for an
unknown identifier (using the locals recorded in the error's info tree). -/
def elabErrorText (g : Globals R) (e : ElabError R) : String :=
  let hint := if e.code != "unknown-identifier" then "" else
    match e.state?.bind fun st => st.infos.findRev? (· matches .done (.unknownIdent ..)) with
    | some (.done (.unknownIdent _ x locals)) => didYouMean g x locals
    | _ => ""
  e.msg ++ hint

def encodeCtx (c : HostRef.CtxRef R) : RVal := RVal.mkHost "Elab.Ctx" c
def encodeCoreDecl (d : HostRef.CoreDeclRef R) : RVal := RVal.mkHost "Elab.CoreDecl" d
def encodeState (s : HostRef.SnapshotRef R) : RVal := RVal.mkHost "Elab.State" s
def decodeCtx (v : RVal) : Except String (HostRef.CtxRef R) :=
  match RVal.asHost "Elab.Ctx" (HostRef.CtxRef R) v with
  | some c => .ok c
  | none => .error "expected an Elab.Ctx host reference"

def decodeCoreDecl (v : RVal) : Except String (HostRef.CoreDeclRef R) :=
  match RVal.asHost "Elab.CoreDecl" (HostRef.CoreDeclRef R) v with
  | some d => .ok d
  | none => .error "expected an Elab.CoreDecl host reference"

def decodeState (v : RVal) : Except String (HostRef.SnapshotRef R) :=
  match RVal.asHost "Elab.State" (HostRef.SnapshotRef R) v with
  | some s => .ok s
  | none => .error "expected an Elab.State host reference"

/-- Run an `ElabM` action with the HostM environment's base registrations and
continuation-local metavariable state. The updated HostM environment (including any
holes and level holes the action made) is returned to the caller/continuation. -/
def runSt (h : HostEnv R) (c : HostRef.CtxRef R) (x : ElabM R α) :
    Except (ElabError R) (α × HostEnv R) :=
  let (res, infos) := runElabS h.base.globals x (levelParams := c.levels)
    (macros := h.base.macros) (builtins := h.base.builtins)
    (procMacros := h.base.procMacros) (tactics := h.base.tactics)
    (termElabs := h.base.termElabs) (simpLemmas := h.base.simpLemmas)
    (matchPats := h.base.matchPats) (metaCode := h.base.metaCode)
    (classes := h.base.classes) (instances := h.base.instances)
    (termInfo := h.base.termInfo) (metaState := h.metaState)
  match res with
  | .error e => .error e
  | .ok (a, _sides, metaState) =>
    let traces := infos.toList.filterMap fun i =>
      match i with
      | .trace _ text => some ("info", text)
      | _ => none
    .ok (a, { h with metaState := metaState, messages := List.append h.messages traces })

/-- Run an `ElabM` action and return the side declarations it produced as well
(`TacticM.define` values and tactic axioms). -/
def runStSides (h : HostEnv R) (c : HostRef.CtxRef R) (x : ElabM R α) :
    Except (ElabError R) (α × Array (Decl R) × HostEnv R) :=
  let (res, infos) := runElabS h.base.globals x (levelParams := c.levels)
    (macros := h.base.macros) (builtins := h.base.builtins)
    (procMacros := h.base.procMacros) (tactics := h.base.tactics)
    (termElabs := h.base.termElabs) (simpLemmas := h.base.simpLemmas)
    (matchPats := h.base.matchPats) (metaCode := h.base.metaCode)
    (classes := h.base.classes) (instances := h.base.instances)
    (termInfo := h.base.termInfo) (metaState := h.metaState)
  match res with
  | .error e => .error e
  | .ok (a, sides, metaState) =>
    let traces := infos.toList.filterMap fun i =>
      match i with
      | .trace _ text => some ("info", text)
      | _ => none
    .ok (a, sides, { h with metaState := metaState, messages := List.append h.messages traces })

/-- Whether a host reference's context identity is valid in `c` (0 = closed, usable in
any context). -/
def ctxValid (c : HostRef.CtxRef R) (ctxId : Nat) : Bool := ctxId == 0 || ctxId == c.id

/-- Decode a binder quantity from the Wiz-side `Elab.Qty` value. A quantity variable is
validated as a de Bruijn index of a `Qty`-typed context binder. Returns the Wiz-visible
quantity and the constant rig value if the quantity is a literal (`none` for symbolic). -/
def decodeQty (ctx : LocalCtx R) (v : RVal) : Except String (HostRef.QtyRef × Option R) := do
  let (t, fs) ← HostMFfi.tagOf "Elab.Qty" v
  match t with
  | 0 => if fs.isEmpty then pure (.zero, some (0 : R)) else throw s!"Elab.Qty.zero: {fs.size} fields, expected 0"
  | 1 => if fs.isEmpty then pure (.one, some (1 : R)) else throw s!"Elab.Qty.one: {fs.size} fields, expected 0"
  | 2 =>
    if !fs.isEmpty then throw s!"Elab.Qty.many: {fs.size} fields, expected 0"
    match QRig.many? (R := R) with
    | some r => pure (.many, some r)
    | none => throw "Elab.Qty.many: this rig has no unrestricted quantity"
  | 3 =>
    if fs.size != 1 then throw s!"Elab.Qty.var: {fs.size} fields, expected 1"
    match fs[0]! with
    | .nat ix =>
      if ix ≥ ctx.lvl then
        throw s!"Elab.Qty.var: de Bruijn index {ix} is out of scope (context length {ctx.lvl})"
      let ty ← match ctx.types[ix]? with
        | some ty => pure ty
        | none => throw s!"Elab.Qty.var: no binder at de Bruijn index {ix}"
      match whnf ty with
      | .qty => pure (.var ix, none)
      | _ => throw s!"Elab.Qty.var: binder at de Bruijn index {ix} does not have type Qty"
    | _ => throw "Elab.Qty.var: expected a Nat index"
  | _ => throw s!"Elab.Qty: unknown constructor tag {t}"

/-- Extend a `LocalCtx` with a binder and its declared quantity's elaboration metadata. -/
def bindCtxQty (ctx : LocalCtx R) (x : Name) (ty : VTy R) (q : Option R) : LocalCtx R :=
  let c := ctx.bind x ty
  match q with
  | some r =>
    if r == 0 then { c with erasedLvls := ctx.lvl :: c.erasedLvls }
    else if QRig.many? != some r then { c with linearLvls := ctx.lvl :: c.linearLvls }
    else c
  | none => c

/-- Extend a `LocalCtx` with a let-binding and its declared quantity's metadata. -/
def defineCtxQty (ctx : LocalCtx R) (x : Name) (ty : VTy R) (val : Val R) (q : Option R) : LocalCtx R :=
  let c := ctx.define x ty val
  match q with
  | some r =>
    if r != 0 && QRig.many? != some r then { c with linearLvls := ctx.lvl :: c.linearLvls }
    else c
  | none => c

/-- A fully elaborated term: no term/level metavariables and no sort holes. -/
def termClosed (t : Term R) : Bool := t.mvars.isEmpty && !t.hasLevelMVar && !t.hasHole

/-- A level whose rigid universe variables are all in `ps`, with no unsolved/hole level. -/
def levelClosedIn (ps : List Name) (l : Level) : Bool :=
  !l.hasMVar && !l.hasHole && l.params.all ps.contains

/-- A closed term whose rigid universe variables are all in `ps`. -/
def termClosedIn (ps : List Name) (t : Term R) : Bool :=
  termClosed t && t.levelParamsUsed.all ps.contains

/-- A reflected type is closed in metavariables and uses only `ps`'s universe levels. -/
def tyClosedIn (ps : List Name) (ty : HostRef.TyRef R) : Bool :=
  termClosedIn ps ty.term && ty.sort?.all (levelClosedIn ps)

def tmClosedIn (ps : List Name) (t : HostRef.TmRef R) : Bool :=
  termClosedIn ps t.term && termClosedIn ps t.ty && t.sort?.all (levelClosedIn ps)

/-- Like `termClosedIn` but permits unsolved metavariables and
elaboration-time sort holes (for `#check` display); level parameters still
have to belong to the context. -/
def levelInspectClosedIn (ps : List Name) (l : Level) : Bool :=
  l.params.all ps.contains

def termInspectClosedIn (ps : List Name) (t : Term R) : Bool :=
  t.levelParamsUsed.all ps.contains

def tyInspectClosedIn (ps : List Name) (ty : HostRef.TyRef R) : Bool :=
  termInspectClosedIn ps ty.term && ty.sort?.all (levelInspectClosedIn ps)

def tmInspectClosedIn (ps : List Name) (t : HostRef.TmRef R) : Bool :=
  termInspectClosedIn ps t.term && termInspectClosedIn ps t.ty &&
    t.sort?.all (levelInspectClosedIn ps)

def valClosedIn (ps : List Name) (v : HostRef.ValRef R) : Bool :=
  termClosedIn ps v.term && termClosedIn ps v.ty && v.sort?.all (levelClosedIn ps)

/-- A closed level normalised to the concrete numeral it denotes. -/
def concreteLevel (l : Level) : Level :=
  match l.toNat? with
  | some n => Level.ofNat n
  | none => l

/-- Whether `ctx` is `src` or an extension of it (a descendant snapshot). -/
def ctxExtends (ctx src : HostRef.CtxRef R) : Bool :=
  src.ctx.lvl ≤ ctx.ctx.lvl && src.levels.all ctx.levels.contains &&
    (ctx.id == src.id || (src.id == 0 && src.ctx.lvl == 0 && src.levels.isEmpty) ||
      ctx.ancestors.contains src.id)

def weakenTyAt (h : HostEnv R) (c src : HostRef.CtxRef R) (ty : HostRef.TyRef R) :
    Except String (HostRef.TyRef R × HostEnv R) := do
  unless ctxExtends c src do
    throw "weakenTy: the target context does not extend the source context"
  unless ctxValid src ty.ctxId do
    throw "weakenTy: the type belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw "weakenTy: open metavariables or universe variables outside the context"
  let n := c.ctx.lvl - src.ctx.lvl
  pure ({ term := ty.term.lift n, sort? := ty.sort?.map concreteLevel, ctxId := c.id }, h)

def weakenTmAt (h : HostEnv R) (c src : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (ty' : HostRef.TyRef R) (t : HostRef.TmRef R) : Except String (HostRef.TmRef R × HostEnv R) := do
  unless ctxExtends c src do
    throw "weakenTm: the target context does not extend the source context"
  unless ctxValid src ty.ctxId && ctxValid src t.ctxId && ctxValid c ty'.ctxId do
    throw "weakenTm: the type or term belongs to a different context"
  unless tyClosedIn c.levels ty && tyClosedIn c.levels ty' && tmClosedIn c.levels t do
    throw "weakenTm: open metavariables or universe variables outside the context"
  let n := c.ctx.lvl - src.ctx.lvl
  let term := t.term.lift n
  let h' ← match runSt h c do
      let tv ← evalIn src.ctx ty.term
      let aty ← evalIn src.ctx t.ty
      Wiz.unify src.ctx.lvl tv aty
      let tv' ← evalIn c.ctx ty'.term
      let lty ← evalIn c.ctx (ty.term.lift n)
      Wiz.unify c.ctx.lvl tv' lty
      pure ()
    with
    | .error e => throw s!"weakenTm: {e.msg}"
    | .ok p => pure p.2
  pure ({ term := term, ty := ty'.term, sort? := ty'.sort?.map concreteLevel, ctxId := c.id }, h')

def weakenValAt (h : HostEnv R) (c src : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (ty' : HostRef.TyRef R) (v : HostRef.ValRef R) : Except String (HostRef.ValRef R × HostEnv R) := do
  unless ctxExtends c src do
    throw "weakenVal: the target context does not extend the source context"
  unless ctxValid src ty.ctxId && ctxValid src v.ctxId && ctxValid c ty'.ctxId do
    throw "weakenVal: the type or value belongs to a different context"
  unless tyClosedIn c.levels ty && tyClosedIn c.levels ty' && valClosedIn c.levels v do
    throw "weakenVal: open metavariables or universe variables outside the context"
  let n := c.ctx.lvl - src.ctx.lvl
  let term := v.term.lift n
  let h' ← match runSt h c do
      let tv ← evalIn src.ctx ty.term
      let vty ← evalIn src.ctx v.ty
      Wiz.unify src.ctx.lvl tv vty
      let tv' ← evalIn c.ctx ty'.term
      let lty ← evalIn c.ctx (ty.term.lift n)
      Wiz.unify c.ctx.lvl tv' lty
      pure ()
    with
    | .error e => throw s!"weakenVal: {e.msg}"
    | .ok p => pure p.2
  pure ({ term := term, ty := ty'.term, sort? := ty'.sort?.map concreteLevel, ctxId := c.id }, h')

/-- Elaborate a type syntax in context `c` and return its host type reference and the
updated HostM environment. -/
def checkTypeAt (h : HostEnv R) (c : HostRef.CtxRef R) (stx : Syntax) :
    Except String (HostRef.TyRef R × HostEnv R) := do
  let ((ty, l), h') ← match runSt h c do
    let (ty, l) ← Elab.checkType c.ctx stx
    solveSortConstraints
    let ty ← zonk c.ctx.lvl ty
    ensureNoMVars ty stx.info
    let l ← instLevel l
    pure (ty, l)
  with
  | .error e => throw s!"checkType: {elabErrorText h.base.globals e}"
  | .ok p => pure p
  let tyRef : HostRef.TyRef R := { term := ty, sort? := some (concreteLevel l), ctxId := c.id }
  unless tyClosedIn c.levels tyRef do
    throw "checkType: open metavariables or universe variables outside the context"
  pure (tyRef, h')

/-- Elaborate `stx` in context `c`, returning its fully elaborated type and typed term
references and the updated HostM environment. -/
def inferTerm (h : HostEnv R) (c : HostRef.CtxRef R) (stx : Syntax) :
    Except String (HostRef.TyRef R × HostRef.TmRef R × HostEnv R) := do
  let ((t, tyTerm, tySort?), h') ← match runSt h c do
    let (t, vty) ← Elab.infer c.ctx stx
    solveSortConstraints
    let t ← zonk c.ctx.lvl t
    let t := match t with
      | .ann tm _ => tm
      | t => t
    ensureNoMVars t stx.info
    let g ← getGlobals
    let vty ← forceMeta vty
    let tyTerm ← zonk c.ctx.lvl (quote g c.ctx.lvl vty)
    ensureNoMVars tyTerm stx.info
    let tySort? := typeSort? g c.ctx.types.reverse.toArray vty
    pure (t, tyTerm, tySort?)
  with
  | .error e => throw s!"inferTm: {elabErrorText h.base.globals e}"
  | .ok p => pure p
  let sort? := tySort?.map concreteLevel
  let ty : HostRef.TyRef R := { term := tyTerm, sort?, ctxId := c.id }
  let tm : HostRef.TmRef R := { term := t, ty := tyTerm, sort?, ctxId := c.id }
  unless tyClosedIn c.levels ty && tmClosedIn c.levels tm do
    throw "inferTm: open metavariables or universe variables outside the context"
  pure (ty, tm, h')

/-- Infer a term for `#check`, preserving unsolved metavariables in its type and term. -/
def inferTermOpen (h : HostEnv R) (c : HostRef.CtxRef R) (stx : Syntax) :
    Except String (HostRef.TyRef R × HostRef.TmRef R × HostEnv R) := do
  let ((t, tyTerm, tySort?), h') ← match runSt h c do
    let (t, vty) ← Elab.infer c.ctx stx
    solveSortConstraints
    let t ← zonk c.ctx.lvl t
    let t := match t with
      | .ann tm _ => tm
      | t => t
    let g ← getGlobals
    let vty ← forceMeta vty
    let tyTerm ← zonk c.ctx.lvl (quote g c.ctx.lvl vty)
    let tySort? := typeSort? g c.ctx.types.reverse.toArray vty
    pure (t, tyTerm, tySort?)
  with
  | .error e => throw s!"inferTm: {elabErrorText h.base.globals e}"
  | .ok p => pure p
  let sort? := tySort?.map concreteLevel
  let ty : HostRef.TyRef R := { term := tyTerm, sort?, ctxId := c.id }
  let tm : HostRef.TmRef R := { term := t, ty := tyTerm, sort?, ctxId := c.id }
  pure (ty, tm, h')

/-- Elaborate `stx` at a host type in context `c` and return its fully elaborated term
record and the updated HostM environment. The term and type contain no metavariables;
open variables of `c` are allowed. -/
def elaborateAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R) (stx : Syntax) :
    Except String (HostRef.TmRef R × HostEnv R) := do
  unless ctxValid c ty.ctxId do
    throw "elabTm: the type belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw "elabTm: open metavariables or universe variables outside the context"
  let (t, h') ← match runSt h c do
    let tyVal ← evalIn c.ctx ty.term
    let t ← Elab.check c.ctx stx tyVal
    solveSortConstraints
    let t ← zonk c.ctx.lvl t
    ensureNoMVars t stx.info
    pure t
  with
  | .error e => throw s!"elabTm: {elabErrorText h.base.globals e}"
  | .ok p => pure p
  let tm : HostRef.TmRef R := { term := t, ty := ty.term, sort? := ty.sort?.map concreteLevel, ctxId := c.id }
  unless tmClosedIn c.levels tm do
    throw "elabTm: open metavariables or universe variables outside the context"
  pure (tm, h')

/-- Elaborate `stx` against `ty`; `none` means side declarations were produced (the
host fallback should handle the command), `some` carries the result or error. -/
def elaborateAtChecked (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (stx : Syntax) :
    Except String (Option (HostRef.TmRef R × HostEnv R)) := do
  unless ctxValid c ty.ctxId do
    throw "elabTm: the type belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw "elabTm: open metavariables or universe variables outside the context"
  let (t, sides, h') ← match runStSides h c do
    let tyVal ← evalIn c.ctx ty.term
    let t ← Elab.check c.ctx stx tyVal
    solveSortConstraints
    let t ← zonk c.ctx.lvl t
    ensureNoMVars t stx.info
    pure t
  with
  | .error e => throw s!"elabTm: {elabErrorText h.base.globals e}"
  | .ok p => pure p
  if !sides.isEmpty then pure none
  else
    let tm : HostRef.TmRef R :=
      { term := t, ty := ty.term, sort? := ty.sort?.map concreteLevel, ctxId := c.id }
    unless tmClosedIn c.levels tm do
      throw "elabTm: open metavariables or universe variables outside the context"
    pure (some (tm, h'))

private partial def isDirectBySyntax (stx : Syntax) : Bool :=
  stx.isOfKind "term.by" ||
    (stx.isOfKind "term.paren" && isDirectBySyntax (stx.getArg 1))

/-- Elaborate `stx` in context `c`; `none` means side declarations were produced
(the host fallback should handle the command), `some` carries the inferred type, term,
and updated environment or an error. -/
def inferTermChecked (h : HostEnv R) (c : HostRef.CtxRef R) (stx : Syntax) :
    Except String (Option (HostRef.TyRef R × HostRef.TmRef R × HostEnv R)) := do
  let ((t, tyTerm, tySort?), sides, h') ← match runStSides h c do
    let (t, vty) ← if stx.isOfKind "term.fun" && isDirectBySyntax (stx.getArg 3) then do
        let (ty, valOpt) ← elabDeclTerms (stx.getArg 1).args none (some (stx.getArg 3)) stx.info
        let g ← getGlobals
        let ty := Sorts.term g #[] [] ty
        match valOpt with
        | some val => pure (val, eval g [] ty)
        | none => throwAt stx.info "internal error: inferred definition has no value"
      else if isDirectBySyntax stx then do
        let ty ← freshTypeMeta c.ctx "the type of this definition"
        let t ← Elab.check c.ctx stx (← evalIn c.ctx ty)
        pure (t, ← forceMeta (← evalIn c.ctx ty))
      else Elab.infer c.ctx stx
    solveSortConstraints
    let t ← zonk c.ctx.lvl t
    let t := match t with
      | .ann tm _ => tm
      | t => t
    ensureNoMVars t stx.info
    let g ← getGlobals
    let vty ← forceMeta vty
    let tyTerm ← zonk c.ctx.lvl (quote g c.ctx.lvl vty)
    ensureNoMVars tyTerm stx.info
    let tySort? := typeSort? g c.ctx.types.reverse.toArray vty
    pure (t, tyTerm, tySort?)
  with
  | .error e => throw s!"inferTm: {elabErrorText h.base.globals e}"
  | .ok p => pure p
  if !sides.isEmpty then pure none
  else
    let sort? := tySort?.map concreteLevel
    let ty : HostRef.TyRef R := { term := tyTerm, sort?, ctxId := c.id }
    let tm : HostRef.TmRef R := { term := t, ty := tyTerm, sort?, ctxId := c.id }
    unless tyClosedIn c.levels ty && tmClosedIn c.levels tm do
      throw "inferTm: open metavariables or universe variables outside the context"
    pure (some (ty, tm, h'))

/-- Evaluate a fully elaborated term in its context (after checking it has the expected
type) and return the updated HostM environment. -/
def evaluateAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (tm : HostRef.TmRef R) : Except String (HostRef.ValRef R × HostEnv R) := do
  unless ctxValid c ty.ctxId && ctxValid c tm.ctxId do
    throw "evalTm: the type or term belongs to a different context"
  unless tyClosedIn c.levels ty && tmClosedIn c.levels tm do
    throw "evalTm: open metavariables or universe variables outside the context"
  let (t, h') ← match runSt h c do
    let tv ← evalIn c.ctx ty.term
    let aty ← evalIn c.ctx tm.ty
    Wiz.unify c.ctx.lvl tv aty
    let t ← Elab.whnfTerm c.ctx tm.term
    pure t
  with
  | .error e => throw s!"evalTm: {e.msg}"
  | .ok p => pure p
  let v : HostRef.ValRef R := { term := t, ty := ty.term, sort? := ty.sort?.map concreteLevel, ctxId := c.id }
  unless valClosedIn c.levels v do
    throw "evalTm: open metavariables or universe variables outside the context"
  pure (v, h')

/-- Reflect an evaluated value on demand (the only place a deep `Expr` is built) in its
context and return the updated HostM environment. -/
def valExprAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (v : HostRef.ValRef R) : Except String (RVal × HostEnv R) := do
  unless ctxValid c ty.ctxId && ctxValid c v.ctxId do
    throw "valExpr: the type or value belongs to a different context"
  unless tyClosedIn c.levels ty && valClosedIn c.levels v do
    throw "valExpr: open metavariables or universe variables outside the context"
  let (r, h') ← match runSt h c do
    let tyVal ← evalIn c.ctx ty.term
    let vty ← evalIn c.ctx v.ty
    Wiz.unify c.ctx.lvl tyVal vty
    let (r, _hs) ← (Elab.reflectT (Elab.RCtx.ofLocal c.ctx) v.term (some tyVal)).run #[]
    pure r
  with
  | .error e => throw s!"valExpr: {e.msg}"
  | .ok p => pure p
  pure (r, h')

/-- Reflect an elaborated term into the shallow `Expr` view (without evaluating it), in
its context and return the updated HostM environment. -/
def tmExprAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (t : HostRef.TmRef R) : Except String (RVal × HostEnv R) := do
  unless ctxValid c ty.ctxId && ctxValid c t.ctxId do
    throw "tmExpr: the type or term belongs to a different context"
  unless tyInspectClosedIn c.levels ty && tmInspectClosedIn c.levels t do
    throw "tmExpr: open metavariables or universe variables outside the context"
  let (r, h') ← match runSt h c do
    let tyVal ← evalIn c.ctx ty.term
    let tty ← evalIn c.ctx t.ty
    Wiz.unify c.ctx.lvl tyVal tty
    let (r, _hs) ← (Elab.reflectT (Elab.RCtx.ofLocal c.ctx) t.term (some tyVal)).run #[]
    pure r
  with
  | .error e => throw s!"tmExpr: {e.msg}"
  | .ok p => pure p
  pure (r, h')

/-- The concrete closed universe level of a type, if it has one. -/
def tyLevelAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R) :
    Except String (Option Nat) := do
  unless ctxValid c ty.ctxId do
    throw "tyLevel: the type belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw "tyLevel: open metavariables or universe variables outside the context"
  let lvl? := match ty.sort? with
    | some l => some l
    | none =>
      let tys := c.ctx.types.reverse.toArray
      let v := eval h.base.globals c.ctx.env ty.term
      typeSort? h.base.globals tys v
  pure (lvl?.bind Level.toNat?)

/-- Reduce an elaborated term in its context to weak head normal form. -/
def tmWhnfAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (t : HostRef.TmRef R) : Except String (HostRef.TmRef R × HostEnv R) := do
  unless ctxValid c ty.ctxId && ctxValid c t.ctxId do
    throw "tmWhnf: the type or term belongs to a different context"
  unless tyClosedIn c.levels ty && tmClosedIn c.levels t do
    throw "tmWhnf: open metavariables or universe variables outside the context"
  let (t', h') ← match runSt h c do
    let t' ← Elab.whnfTerm c.ctx t.term
    ensureNoMVars t'
    pure t'
  with
  | .error e => throw s!"tmWhnf: {e.msg}"
  | .ok p => pure p
  let tm : HostRef.TmRef R :=
    { term := t', ty := ty.term, sort? := ty.sort?.map concreteLevel, ctxId := c.id }
  unless tmClosedIn c.levels tm do
    throw "tmWhnf: open metavariables or universe variables outside the context"
  pure (tm, h')

/-- Reflect an elaborated type into the shallow `Expr` view in its context. -/
def tyExprAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R) :
    Except String (RVal × HostEnv R) := do
  unless ctxValid c ty.ctxId do
    throw "tyExpr: the type belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw "tyExpr: open metavariables or universe variables outside the context"
  let (r, h') ← match runSt h c do
    let (r, _hs) ← (Elab.reflectT (Elab.RCtx.ofLocal c.ctx) ty.term none).run #[]
    pure r
  with
  | .error e => throw s!"tyExpr: {e.msg}"
  | .ok p => pure p
  pure (r, h')

/-- One continuation frame: the caller's continuation and the chain kind it returns to
(0 = `HostM`, 1 = `HostMRes`). The `call` request pushes a frame and switches to the
callee's `HostMRes` chain; `pure` pops a frame and applies the continuation. -/
structure Frame where
  k : RVal
  mode : Nat

/-- A kernel declaration's kind, as the upper layer sees it: a value is a `def` (or a
`partial def`, which has a witness instead), and a constant with neither is an axiom at
the kernel level (the inductive types' constants are among these). -/
def declKind (d : Decl R) : String :=
  if d.value.isSome then "def" else if d.witness.isSome then "partial" else "axiom"

/-- One `Elab.Decl` (a structure: `mkStruct`) as the `lookup` answer's payload. -/
def encodeDecl (name kind : String) (ty : Option String) (levelParams : List String)
    (typeWritten : Bool) (valueLambdas : Option Nat) : RVal :=
  let tyR := match ty with
    | some s => .obj 1 #[Wiz.Elab.encodeString s]
    | none => .obj 0 #[]
  let lamR := match valueLambdas with
    | some n => .obj 1 #[.nat n]
    | none => .obj 0 #[]
  Wiz.Elab.mkCon 1
    [HostMFfi.mkStruct [Wiz.Elab.encodeString name, Wiz.Elab.encodeString kind, tyR,
      Elab.encodeList (levelParams.map Wiz.Elab.encodeString),
      HostMFfi.encBool typeWritten, lamR]]

/-- The `Elab.DeclTerms` structure: context, type and optional value. -/
def encodeDeclTermsStruct (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (val? : Option (HostRef.TmRef R)) : RVal :=
  let valR := match val? with
    | some tm => Wiz.Elab.mkCon 1 [encodeTm tm]
    | none => Wiz.Elab.mkCon 0 []
  HostMFfi.mkStruct [encodeCtx c, encodeTy ty, valR]

/-- A `Elab.Severity`'s name, as the `report` message's severity. -/
def severityName : RVal → Except String String
  | .obj 0 fs => if fs.isEmpty then .ok "info" else .error "Elab.Severity.info: malformed"
  | .obj 1 fs => if fs.isEmpty then .ok "warning" else .error "Elab.Severity.warning: malformed"
  | .obj 2 fs => if fs.isEmpty then .ok "error" else .error "Elab.Severity.error: malformed"
  | _ => .error "Elab.Severity: malformed"

/-- A core declaration with no open metavariables in its type, value, implementation or
witness. `declareCore` refuses anything else, so declarations never carry open holes. -/
def declClosed (d : Decl R) : Bool :=
  termClosed d.type && d.value.all termClosed && d.impl.all termClosed && d.witness.all termClosed

/-- Encode a `HostRef.QtyRef` as the Wiz `Elab.Qty` constructor value. -/
def encodeQtyRef : HostRef.QtyRef → RVal
  | .zero => Wiz.Elab.mkCon 0 []
  | .one => Wiz.Elab.mkCon 1 []
  | .many => Wiz.Elab.mkCon 2 []
  | .var ix => Wiz.Elab.mkCon 3 [.nat ix]

/-- The binders of a context, outermost first, as `Elab.Binder` structure values. Each
type is quoted and printed in the scope of the binders outside it. -/
def ctxBindersAt (g : Globals R) (c : HostRef.CtxRef R) : Except String RVal := do
  let n := c.ctx.lvl
  let idxs := (List.range n).map fun j => n - 1 - j
  let views ← idxs.mapM fun i => do
    let name ← match c.ctx.names[i]? with
      | some x => pure x
      | none => throw "ctxBinders: no binder name at this level"
    let tyVal ← match c.ctx.types[i]? with
      | some t => pure t
      | none => throw "ctxBinders: no binder type at this level"
    let isLet := match c.ctx.bound[i]? with
      | some b => !b
      | none => false
    let lvl := n - 1 - i
    let names := c.ctx.names.drop (i + 1)
    let tySyn := Elab.termSyntax names (quote g lvl tyVal)
    let qty := match c.qtys[i]? with
      | some q => q
      | none => .many
    pure (HostMFfi.mkStruct [
      Wiz.Elab.encodeString name, encodeQtyRef qty, HostMFfi.encBool isLet,
      Elab.encodeSyntax tySyn])
  pure (Elab.encodeList views)

/-- Allocate a fresh typed hole in context `c`. -/
def freshHoleAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R) (hint : String) :
    Except String (HostRef.HoleRef R × HostEnv R) := do
  unless ctxValid c ty.ctxId do
    throw "freshHole: the type belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw "freshHole: open metavariables or universe variables outside the context"
  let (m, h') ← match runSt h c do
    let vty ← evalIn c.ctx ty.term
    let before := (← get).metas.size
    let _ ← freshMeta c.ctx hint (some vty)
    let after := (← get).metas.size
    unless after == before + 1 do
      throwAt {} "freshHole: the host did not allocate a metavariable"
    pure before
  with
  | .error e => throw s!"freshHole: {e.msg}"
  | .ok p => pure p
  pure ({ index := m, ctxId := c.id, ty := ty }, h')

/-- Solve a typed hole with a closed term of its type; returns `false` (leaving the
environment unchanged) when the term does not fit or the hole is already solved. -/
def solveHoleAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (hole : HostRef.HoleRef R) (t : HostRef.TmRef R) : Except String (Bool × HostEnv R) := do
  unless ctxValid c ty.ctxId && ctxValid c t.ctxId && hole.ctxId == c.id do
    throw "solveHole: the type, term or hole belongs to a different context"
  unless tyClosedIn c.levels ty && tmClosedIn c.levels t do
    throw "solveHole: open metavariables or universe variables outside the context"
  let some entry := h.metaState.metas[hole.index]? | throw "solveHole: unknown hole"
  if entry.solution.isSome then
    return (false, h)
  match runSt h c do
    let entry ← lookupMeta hole.index
    let some (ctx0, vty) := entry.type? | throwAt {} "solveHole: the hole has no recorded type"
    unless ctx0.lvl == c.ctx.lvl do
      throwAt {} "solveHole: the hole's recorded context does not match"
    let tv ← evalIn c.ctx ty.term
    let tty ← evalIn c.ctx t.ty
    Wiz.unify c.ctx.lvl tv tty
    Wiz.unify c.ctx.lvl tv vty
    let rhs ← evalIn c.ctx t.term
    let (_, args) := Term.spine (metaApp c.ctx hole.index)
    let g ← getGlobals
    let sp := args.toArray.map fun a => Elim.app (eval g c.ctx.env a)
    solve c.ctx.lvl hole.index sp rhs
    pure true
  with
  | .error _ => pure (false, h)
  | .ok (r, h') => pure (r, h')

/-- Read a solved hole back as an elaborated term in its context. -/
def instantiateHoleAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (hole : HostRef.HoleRef R) : Except String (Option (HostRef.TmRef R) × HostEnv R) := do
  unless ctxValid c ty.ctxId && hole.ctxId == c.id do
    throw "instantiateHole: the type or hole belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw "instantiateHole: open metavariables or universe variables outside the context"
  let some entry := h.metaState.metas[hole.index]? | throw "instantiateHole: unknown hole"
  if entry.solution.isNone then
    return (none, h)
  match runSt h c do
    let v ← evalIn c.ctx (metaApp c.ctx hole.index)
    let g ← getGlobals
    let t ← zonk c.ctx.lvl (quote g c.ctx.lvl v)
    ensureNoMVars t
    pure t
  with
  | .error e => throw s!"instantiateHole: {e.msg}"
  | .ok (t, h') =>
    let tm : HostRef.TmRef R :=
      { term := t, ty := ty.term, sort? := ty.sort?.map concreteLevel, ctxId := c.id }
    unless tmClosedIn c.levels tm do
      throw "instantiateHole: open metavariables or universe variables outside the context"
    pure (some tm, h')

/-- Pretty-print a type in its context. -/
def prettyTyAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (keepFrom : Option Nat) : Except String (String × HostEnv R) := do
  unless ctxValid c ty.ctxId do
    throw "prettyTy: the type belongs to a different context"
  unless tyInspectClosedIn c.levels ty do
    throw "prettyTy: open metavariables or universe variables outside the context"
  match runSt h c do
    let g ← getGlobals
    pure (ty.term.pretty c.ctx.names (some g) keepFrom)
  with
  | .error e => throw s!"prettyTy: {e.msg}"
  | .ok p => pure p

/-- Pretty-print a term in its context. -/
def prettyTmAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (t : HostRef.TmRef R) : Except String (String × HostEnv R) := do
  unless ctxValid c ty.ctxId && ctxValid c t.ctxId do
    throw "prettyTm: the type or term belongs to a different context"
  unless tyInspectClosedIn c.levels ty && tmInspectClosedIn c.levels t do
    throw "prettyTm: open metavariables or universe variables outside the context"
  match runSt h c do
    let tv ← evalIn c.ctx ty.term
    let tty ← evalIn c.ctx t.ty
    Wiz.unify c.ctx.lvl tv tty
    let g ← getGlobals
    pure (t.term.pretty c.ctx.names (some g))
  with
  | .error e => throw s!"prettyTm: {e.msg}"
  | .ok p => pure p

/-- Normalize an elaborated term in its context to full normal form (the term's
proofs marked, every definition unfolded, under binders too). -/
def tmNfAt (h : HostEnv R) (c : HostRef.CtxRef R) (ty : HostRef.TyRef R)
    (t : HostRef.TmRef R) : Except String (HostRef.TmRef R × HostEnv R) := do
  unless ctxValid c ty.ctxId && ctxValid c t.ctxId do
    throw "tmNf: the type or term belongs to a different context"
  unless tyClosedIn c.levels ty && tmClosedIn c.levels t do
    throw "tmNf: open metavariables or universe variables outside the context"
  let (n, h') ← match runSt h c do
    let tv ← evalIn c.ctx ty.term
    let tty ← evalIn c.ctx t.ty
    Wiz.unify c.ctx.lvl tv tty
    ensureNoMVars t.term
    let g ← getGlobals
    let kctx : Ctx R :=
      { globals := g, env := c.ctx.env,
        names := c.ctx.names.reverse.toArray,
        qtys := (c.ctx.names.map fun _ => QPoly.const QuantitySyntax.explicitDefault).reverse.toArray,
        types := c.ctx.types.reverse.toArray, lvl := c.ctx.lvl, erased := true }
    let marked := (Mark.infer kctx t.term).1
    let g' := { g with eager := true, quoteEqs := false }
    let n := quote g' c.ctx.lvl (eval g' c.ctx.env marked)
    ensureNoMVars n
    pure n
  with
  | .error e => throw s!"tmNf: {e.msg}"
  | .ok p => pure p
  let tm : HostRef.TmRef R :=
    { term := n, ty := ty.term, sort? := ty.sort?.map concreteLevel, ctxId := c.id }
  unless tmClosedIn c.levels tm do
    throw "tmNf: open metavariables or universe variables outside the context"
  pure (tm, h')

/-- Register a user no-op attribute; returns an error message if the name is missing or
already registered. -/
def registerAttributeAt (h : HostEnv R) (name : String) (isLocal : Bool) :
    Except String (Option String × HostEnv R) := do
  if name == "_" || name.isEmpty then
    pure (some "register_attribute needs a name", h)
  else if let some d := h.base.attrDecls.find? (·.name == name) then
    pure (some s!"attribute '{d.name}' is already registered", h)
  else
    let idx := h.base.attrDecls.length
    let decl : AttributeDecl := { name := name, payload := .flag, action := .noop }
    let locs := if isLocal then idx :: h.base.localAttrDecls else h.base.localAttrDecls
    let base := { h.base with attrDecls := decl :: h.base.attrDecls }
    let base := { base with localAttrDecls := locs }
    pure (none, { h with base := base })

/-- Register a typed user option from its raw kind and value text; returns an error
message if the kind/value is invalid or the option is already registered. -/
def registerOptionAt (h : HostEnv R) (name kindName valueText : String) (isLocal : Bool) :
    Except String (Option String × HostEnv R) := do
  let kind? : Option OptKind := match kindName with
    | "Bool" => some .boolean
    | "Nat" => some .natural
    | "String" => some .string
    | "Name" => some .name
    | _ => none
  match kind? with
  | none => pure (some s!"unknown option type '{kindName}' (use Bool, Nat, String or Name)", h)
  | some kind =>
    match parseOptText kind valueText with
    | none => pure (some s!"option '{name}' {kind.expects}", h)
    | some v =>
      if name == "_" || name.isEmpty then
        pure (some "register_option needs a name", h)
      else if let some d := h.base.optDecl? name then
        pure (some s!"option '{d.name}' is already registered", h)
      else
        let idx := h.base.optDecls.length
        let locs := if isLocal then idx :: h.base.localOptDecls else h.base.localOptDecls
        let base := { h.base with optDecls := { name := name, kind := kind, default := v } :: h.base.optDecls }
        let base := { base with localOptDecls := locs }
        let added : HostEnv R := { h with base := base }
        match h.base.cliOptions.find? (fun kv => kv.1 == name) with
        | some (_, text) =>
          match parseOptText kind text with
          | some _ => pure (none, added)
          | none => pure (some s!"--set-option {name}={text}: {kind.expects}", h)
        | none => pure (none, added)

/-- Register a builtin key to declaration `name`; returns an error message if invalid and
appends a trust warning to the environment when the registration is unchecked. -/
def registerBuiltinAt (h : HostEnv R) (key name : String) :
    Except String (Option String × HostEnv R) := do
  let known : List Name := ["nat", "nat.zero", "nat.succ", "nat.pred", "nat.add", "nat.sub",
    "nat.mul", "nat.beq", "nat.blt", "string", "memo", "int", "nat.div", "nat.mod",
    "nat.pow", "nat.land", "nat.lor", "nat.xor", "nat.shiftLeft", "nat.shiftRight",
    "nat.log2", "unit", "empty", "qty", "size", "char", "list"]
  let formerSpellings : List Name := ["unit", "empty", "qty", "size"]
  let spellings : List Name := formerSpellings ++ ["char", "list"]
  if !known.contains key then
    pure (some s!"unknown builtin {key}; known: {known}", h)
  else if let some m := h.base.globals.builtinOf? key then
    pure (some s!"builtin {key} is already registered (as {m}); a builtin can be registered only once", h)
  else if let some (k, _) := h.base.globals.builtins.find? fun (k, m) => m == name && known.contains k then
    pure (some s!"{name} is already registered as builtin {k}", h)
  else if formerSpellings.contains key then
    let g := h.base.globals.addBuiltin key name
    let base := { h.base with builtins := (key, name) :: h.base.builtins }
    let base := { base with globals := g }
    pure (none, { h with base := base })
  else match h.base.globals.find? name with
  | none => pure (some s!"unknown declaration '{name}'", h)
  | some d =>
    match builtinShapeError h.base.globals key d with
    | some e => pure (some s!"builtin {key} := {name}: {e}", h)
    | none =>
      let trusted := h.base.trustedModule h.base.module || key == "int" || spellings.contains key
      let g := h.base.globals.addBuiltin key name
      let g := { g with assumed := if trusted then h.base.globals.assumed
                                     else (key, name) :: h.base.globals.assumed }
      let base := { h.base with builtins := (key, name) :: h.base.builtins }
      let base := { base with globals := g }
      let h' := { h with base }
      if trusted then pure (none, h')
      else
        let warning := s!"builtin {key} := {name} is not checked: it is an axiom of every declaration that depends on {name} (see `#print axioms`)"
        pure (none, { h' with messages := List.append h'.messages [("warning", warning)] })

/-- How a foreign function's parameter or result is marshalled (stage 9a, `ExternSig`). -/
def ffiKindOf (g : Globals R) (foreignTypes : List (Name × String)) (t : Term R) : Option Char :=
  match t with
  | .unit _ => some 'v'
  | .var _ => some 'w'
  | t => match (Term.spine t).1 with
    | .const "Nat" _ => some 'n'
    | .const "UInt64" _ => some 'u'
    | .const "Float64" _ => some 'f'
    | .const "IO.UInt64" _ => some 'u'
    | .const "IO.Float64" _ => some 'f'
    | .const "String" _ => some 's'
    | .const "Bool" _ => some 'b'
    | .const "IO.Bytes" _ | .const "Std.Array" _ | .const "Std.Str" _ | .const "Std.StrMap" _ => some 'w'
    | .var _ => some 'w'
    | .const n _ =>
      if foreignTypes.any (·.1 == n) then some 'p'
      else if (g.find? n).any (·.value.isSome) then some 'w' else none
    | _ => none

/-- (9g) A function that C calls: Wiz values come in (`n u f s b p w`) and go out
(`n u f s b v w`); none erased, none a callback. -/
def ffiCallSigOf (g : Globals R) (foreignTypes : List (Name × String)) (ty : Term R) :
    Option RVal.CallbackSig := do
  let rec params : Term R → List (Term R × Term R) × Term R
    | .pi _ _ q A B _ => let (ps, r) := params B; ((q, A) :: ps, r)
    | t => ([], t)
  let ioOf (res : Term R) : Bool × Term R := match Term.spine res with
    | (.const "IO" _, [A]) => (true, A)
    | _ => (false, res)
  let (ps, res) := params ty
  let (io, res) := ioOf res
  let ks ← ps.mapM fun (q, A) => if q == .qlit 0 then none else
    match ffiKindOf g foreignTypes A with
    | some 'v' => none
    | k => k
  let rk ← match ffiKindOf g foreignTypes res with
    | some 'p' => none
    | k => k
  pure { params := ks, result := rk, io }

/-- The `Elab.FfiSig` structure: marshalling kind letters, result, and IO flag. -/
def encodeFfiSig (c : RVal.CallbackSig) : RVal :=
  HostMFfi.mkStruct [
    Wiz.Elab.encodeString (String.ofList c.params),
    Wiz.Elab.encodeString c.result.toString,
    HostMFfi.encBool c.io
  ]

/-- The `Elab.AttrPayload` mirror for an attribute declaration. -/
def encodeAttrPayload : AttrPayload → RVal
  | .flag => Wiz.Elab.mkCon 0 []
  | .name => Wiz.Elab.mkCon 1 []
  | .nameOptName => Wiz.Elab.mkCon 2 []
  | .nameOptNat => Wiz.Elab.mkCon 3 []

/-- The `Elab.AttrAction` mirror for an attribute declaration. -/
def encodeAttrAction : AttrAction → RVal
  | .noop => Wiz.Elab.mkCon 0 []
  | .inline => Wiz.Elab.mkCon 1 []
  | .termElab => Wiz.Elab.mkCon 2 []
  | _ => Wiz.Elab.mkCon 3 []

/-- One attribute declaration as the `Elab.AttrView` structure. -/
def encodeAttrView (d : AttributeDecl) : RVal :=
  HostMFfi.mkStruct [
    Wiz.Elab.encodeString d.name,
    encodeAttrPayload d.payload,
    encodeAttrAction d.action
  ]

/-- One `[simp]` lemma as the `Elab.SimpLemmaView` structure. -/
def encodeSimpLemmaView (l : SimpLemma) : RVal :=
  HostMFfi.mkStruct [
    Wiz.Elab.encodeString l.name,
    .nat l.priority,
    HostMFfi.encBool l.rtl,
    HostMFfi.encBool l.hint,
    Wiz.Elab.encodeString l.kind
  ]

/-- The head constant of the conclusion of a declaration's type. -/
private def declResultHead : Term R → Option Name
  | .pi _ _ _ _ b _ => declResultHead b
  | t => match t.spine.1 with
    | .const n _ => some n
    | _ => none

/-- Encode a universe level as an `Elab.LevelView` (none on level metavariables/holes). -/
partial def encodeLevelView? : Level → Option RVal
  | .zero => some (Wiz.Elab.mkCon 0 [])
  | .succ l => (encodeLevelView? l).map fun v => Wiz.Elab.mkCon 1 [v]
  | .max a b => do
    let va ← encodeLevelView? a
    let vb ← encodeLevelView? b
    return Wiz.Elab.mkCon 2 [va, vb]
  | .imax a b => do
    let va ← encodeLevelView? a
    let vb ← encodeLevelView? b
    return Wiz.Elab.mkCon 3 [va, vb]
  | .param n => some (Wiz.Elab.mkCon 4 [Wiz.Elab.encodeString n])
  | _ => none

/-- One type class as the `Elab.ClassView` structure. -/
def encodeClassView (c : ClassInfo) : RVal :=
  HostMFfi.mkStruct [
    Wiz.Elab.encodeString c.name,
    Elab.encodeList (c.outParams.map HostMFfi.encBool),
    Elab.encodeList (c.fields.map Wiz.Elab.encodeString),
    HostMFfi.encBool c.binop
  ]

/-- One type-class instance as the `Elab.InstanceView` structure. -/
def encodeInstanceView (i : InstanceInfo) : RVal :=
  HostMFfi.mkStruct [
    Wiz.Elab.encodeString i.name,
    Wiz.Elab.encodeString i.cls,
    .nat i.priority,
    HostMFfi.encBool i.isDefault
  ]

/-- One Wiz-function handler as the `Elab.Handler` structure. -/
def encodeHandler (p : Name × Name) : RVal :=
  HostMFfi.mkStruct [Wiz.Elab.encodeString p.1, Wiz.Elab.encodeString p.2]

/-- One syntax-rule macro as the Wiz `Elab.MacroView` structure. -/
def encodeMacroView (r : MacroRule) : RVal :=
  HostMFfi.mkStruct [
    Wiz.Elab.encodeString r.kind,
    HostMFfi.encodeStx r.pattern,
    HostMFfi.encodeStx r.template,
    Elab.encodeList (r.vars.map Wiz.Elab.encodeString)
  ]

def encodeOptString : Option String → RVal
  | none => Wiz.Elab.mkCon 0 []
  | some s => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString s]

/-- Enter a namespace, pushing the enclosing namespace/opens onto the namespace stack. -/
def namespaceEnterAt (h : HostEnv R) (name : String) : HostEnv R :=
  let full := namespaceTarget h.base.globals.namespacePrefix name
  { h with base := { h.base with
      nsStack := (full, {}, h.base.globals.opens, h.base.globals.aliases) :: h.base.nsStack,
      globals := { h.base.globals with namespacePrefix := full } } }

/-- Close the innermost namespace; returns an error message on failure. -/
def namespaceExitAt (h : HostEnv R) (want : Option String) : Option String × HostEnv R :=
  match h.base.nsStack with
  | [] => (some "`end` without an open `namespace`", h)
  | (full, _, savedOpens, savedAliases) :: rest =>
    let short := if full.isEmpty then rootEscape else (full.splitOn ".").getLast!
    let closes (g : String) : Bool := g == short || g == full || (full.isEmpty && g == rootEscape)
    match want with
    | some g => if !closes g then
        (some s!"`end {g}` does not close the namespace `{full}` (write `end` or `end {short}`)", h)
      else
        let outerNs := match rest with
          | (p, _, _, _) :: _ => p
          | [] => h.base.module
        let g1 := { h.base.globals with namespacePrefix := outerNs, opens := savedOpens, aliases := savedAliases }
        (none, { h with base := { h.base with nsStack := rest, globals := g1 } })
    | none =>
      let outerNs := match rest with
        | (p, _, _, _) :: _ => p
        | [] => h.base.module
      let g1 := { h.base.globals with namespacePrefix := outerNs, opens := savedOpens, aliases := savedAliases }
      (none, { h with base := { h.base with nsStack := rest, globals := g1 } })

/-- Open or alias a namespace; returns an error message on failure. -/
def openNamespaceAt (h : HostEnv R) (name0 : String) (alias? : Option String) :
    Option String × HostEnv R :=
  let n := stripRootEscape name0
  if n.isEmpty then (none, h)
  else
    let privPrefix := if h.base.module.isEmpty then "" else "_private." ++ h.base.module ++ "._0."
    let declares := h.base.globals.order.any fun d =>
      d.startsWith (n ++ ".") || (privPrefix != "" && d.startsWith (privPrefix ++ n ++ "."))
    if !declares then
      (some s!"unknown namespace '{n}': there is no declaration `{n}.…`", h)
    else match alias? with
      | some a =>
        (none, { h with base := { h.base with
          globals := { h.base.globals with aliases := (a, n) :: h.base.globals.aliases } } })
      | none =>
        (none, { h with base := { h.base with
          globals := { h.base.globals with opens := h.base.globals.opens ++ [n] } } })

/-- Set an option in the persistent HostM environment, applying its registry action. -/
def setOptionAt (h : HostEnv R) (key value : String) : Except String (HostEnv R) := do
  match h.base.optDecl? key with
  | none => throw s!"setOption: unknown option '{key}'"
  | some d =>
    match parseOptText d.kind value with
    | none => throw s!"setOption: option '{key}' {d.kind.expects}, not '{value}'"
    | some v =>
      match d.validate v with
      | .error e => throw s!"setOption: option '{key}' {e}"
      | .ok () =>
        let base := { h.base with optValues := h.base.optValues.insert d.name v }
        let base := match d.action, v with
          | .ppNotation, .bool b =>
            { base with globals := { base.globals with pp := { base.globals.pp with useNotation := b } } }
          | .ppAll, .bool b =>
            { base with globals := { base.globals with pp := { base.globals.pp with useNotation := !b } } }
          | .elabTrace, .bool b =>
            { base with globals := { base.globals with traceElab := b } }
          | _, _ => base
        pure { h with base }

/-- Set an option, returning a user-facing error message on failure (host command
text) instead of aborting the HostM run. -/
def setOptionTryAt (h : HostEnv R) (key value : String) : Option String × HostEnv R :=
  match h.base.optDecl? key with
  | none =>
    let names := ", ".intercalate (h.base.optDecls.map (·.name))
    (some s!"unknown option '{key}' (registered: {names})", h)
  | some d =>
    match parseOptText d.kind value with
    | none => (some s!"option '{key}' {d.kind.expects}", h)
    | some v =>
      match d.validate v with
      | .error e => (some s!"option '{key}' {e}", h)
      | .ok () =>
        let base := { h.base with optValues := h.base.optValues.insert d.name v }
        let base := match d.action, v with
          | .ppNotation, .bool b =>
            { base with globals := { base.globals with pp := { base.globals.pp with useNotation := b } } }
          | .ppAll, .bool b =>
            { base with globals := { base.globals with pp := { base.globals.pp with useNotation := !b } } }
          | .elabTrace, .bool b =>
            { base with globals := { base.globals with traceElab := b } }
          | _, _ => base
        (none, { h with base })

/-- De Bruijn variables of a binder telescope of depth `d`, outermost first. -/
private def telescopeTermVars (d : Nat) : List (Term R) :=
  (List.range d).map fun j => .var (d - 1 - j)

/-- Give a directly built `μ`/`ν` value in a closed definition its nominal display
provider `(name, universe params, binder args)`. A Wiz-elaborated nominal type is a
definition whose value is lambdas over `μ`/`ν`; without this hint pattern matching,
`out`, and copatterns cannot recover the type's name and parameters. Existing hints are
left alone. -/
private def deriveNominalHint (name : String) (us : List Level) : Nat → Term R → Term R
  | d, .lam x b => .lam x (deriveNominalHint name us (d + 1) b)
  | d, .mu l I D i s none prop =>
    .mu l I D i s (some (name, us, telescopeTermVars d)) prop
  | d, .nu l I D i s none =>
    .nu l I D i s (some (name, us, telescopeTermVars d))
  | _, t => t

private partial def declBodyAfterLams : Nat → Term R → Term R
  | d, .lam _ b => declBodyAfterLams (d + 1) b
  | _, t => t

/-- Add a Wiz-constructed closed core declaration (`declareAxiom`/`declareDef`) to the
HostM environment's persistent command environment. The declaration's term context must
have no local binders; its `levels` become the declaration's universe parameters. -/
def declareClosed (h : HostEnv R) (c : HostRef.CtxRef R) (name : String)
    (ty : HostRef.TyRef R) (val? : Option (HostRef.TmRef R)) (typeWritten : Bool) (what : String) :
    Except String (HostEnv R) := do
  unless c.ctx.lvl == 0 do
    throw s!"{what}: the context has local variables; a core declaration must be closed"
  unless ctxValid c ty.ctxId do
    throw s!"{what}: the type belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw s!"{what}: open metavariables or universe variables outside the context"
  let valTerm ← match val? with
    | some val =>
      unless ctxValid c val.ctxId do
        throw s!"{what}: the value belongs to a different context"
      unless tmClosedIn c.levels val do
        throw s!"{what}: open metavariables or universe variables outside the context"
      pure (some (deriveNominalHint name (c.levels.map Level.param) 0 val.term))
    | none => pure none
  let inline := match valTerm with
    | some v => match declBodyAfterLams 0 v with
      | .con _ | .cocon _ => true
      | _ => false
    | none => false
  let d : Decl R := { name, levelParams := c.levels, type := ty.term, value := valTerm,
                      typeWritten := typeWritten, inline := inline }
  match addDeclSorted h.base.globals d with
  | .error e => throw s!"{what}: {kernelRejected name e}"
  | .ok g' => pure { h with base := { h.base with globals := g' } }

/-- Add a Wiz-constructed closed partial definition: its declared signature and witness
are checked by the kernel (`addPartialDecl`), then its body is checked as the compiled
implementation (`addPartialImpl`). -/
def declarePartialClosed (h : HostEnv R) (c : HostRef.CtxRef R) (name : String)
    (ty : HostRef.TyRef R) (witness : HostRef.TmRef R) (body : HostRef.TmRef R)
    (typeWritten : Bool) (what : String) : Except String (HostEnv R) := do
  unless c.ctx.lvl == 0 do
    throw s!"{what}: the context has local variables; a core declaration must be closed"
  unless ctxValid c ty.ctxId do
    throw s!"{what}: the type belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw s!"{what}: open metavariables or universe variables outside the context"
  unless ctxValid c witness.ctxId do
    throw s!"{what}: the witness belongs to a different context"
  unless tmClosedIn c.levels witness do
    throw s!"{what}: the witness has open metavariables or universe variables outside the context"
  unless ctxValid c body.ctxId do
    throw s!"{what}: the body belongs to a different context"
  unless tmClosedIn c.levels body do
    throw s!"{what}: the body has open metavariables or universe variables outside the context"
  let g := h.base.globals
  let d := ({ name, levelParams := c.levels, type := ty.term, value := none,
              witness := some witness.term, typeWritten := typeWritten } : Decl R).withSorts g
  if d.type.hasHole || d.value.any (·.hasHole) || d.impl.any (·.hasHole) ||
      d.witness.any (·.hasHole) then
    throw s!"{what}: a Π/Σ/ULift sort could not be inferred: the sorts pass left it a hole (add a type annotation to the term that contains it)"
  let addP := fun (g' : Globals R) (d' : Decl R) =>
    withMarksOnDemand g' d' (addPartialDecl g')
  let g1 ← match addP g d with
    | .error e => throw s!"{what}: {kernelRejected name e}"
    | .ok g' => pure g'
  match privacyCheck g d addP with
  | .error e => throw s!"{what}: {kernelRejected name e}"
  | .ok () =>
    let v := if body.term.hasHole then
      Mark.check { globals := g1, sortsOnly := true } body.term (eval g1 [] d.type)
    else body.term
    let r := match addPartialImpl g1 name v with
      | .error (.unmarkedProof ..) => match g1.find? name with
        | some dd => addPartialImpl g1 name (Mark.check { globals := g1 } v (eval g1 [] dd.type))
        | none => addPartialImpl g1 name v
      | r => r
    match r with
    | .error e => throw s!"{what}: {kernelRejected name e}"
    | .ok g2 => pure { h with base := { h.base with globals := g2 } }

/-- Add a closed partial definition's signature and witness, leaving the implementation
for a later `declarePartialImplClosed` step. -/
def declarePartialSigClosed (h : HostEnv R) (c : HostRef.CtxRef R) (name : String)
    (ty : HostRef.TyRef R) (witness : HostRef.TmRef R)
    (typeWritten : Bool) (what : String) : Except String (HostEnv R) := do
  unless c.ctx.lvl == 0 do
    throw s!"{what}: the context has local variables; a core declaration must be closed"
  unless ctxValid c ty.ctxId do
    throw s!"{what}: the type belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw s!"{what}: open metavariables or universe variables outside the context"
  unless ctxValid c witness.ctxId do
    throw s!"{what}: the witness belongs to a different context"
  unless tmClosedIn c.levels witness do
    throw s!"{what}: the witness has open metavariables or universe variables outside the context"
  let g := h.base.globals
  let d := ({ name, levelParams := c.levels, type := ty.term, value := none,
              witness := some witness.term, typeWritten := typeWritten } : Decl R).withSorts g
  if d.type.hasHole || d.value.any (·.hasHole) || d.impl.any (·.hasHole) ||
      d.witness.any (·.hasHole) then
    throw s!"{what}: a Π/Σ/ULift sort could not be inferred: the sorts pass left it a hole (add a type annotation to the term that contains it)"
  let addP := fun (g' : Globals R) (d' : Decl R) =>
    withMarksOnDemand g' d' (addPartialDecl g')
  let g1 ← match addP g d with
    | .error e => throw s!"{what}: {kernelRejected name e}"
    | .ok g' => pure g'
  match privacyCheck g d addP with
  | .error e => throw s!"{what}: {kernelRejected name e}"
  | .ok () => pure { h with base := { h.base with globals := g1 } }

/-- Attach a closed implementation body to a declared partial definition. -/
def declarePartialImplClosed (h : HostEnv R) (c : HostRef.CtxRef R) (name : String)
    (ty : HostRef.TyRef R) (body : HostRef.TmRef R) (what : String) :
    Except String (HostEnv R) := do
  unless c.ctx.lvl == 0 do
    throw s!"{what}: the context has local variables; a core declaration must be closed"
  unless ctxValid c ty.ctxId do
    throw s!"{what}: the type belongs to a different context"
  unless tyClosedIn c.levels ty do
    throw s!"{what}: open metavariables or universe variables outside the context"
  unless ctxValid c body.ctxId do
    throw s!"{what}: the body belongs to a different context"
  unless tmClosedIn c.levels body do
    throw s!"{what}: the body has open metavariables or universe variables outside the context"
  let g := h.base.globals
  let some d := g.find? name
    | throw s!"{what}: unknown declaration '{name}'"
  let v := if body.term.hasHole then
    Mark.check { globals := g, sortsOnly := true } body.term (eval g [] d.type)
  else body.term
  let r := match addPartialImpl g name v with
    | .error (.unmarkedProof ..) => match g.find? name with
      | some dd => addPartialImpl g name (Mark.check { globals := g } v (eval g [] dd.type))
      | none => addPartialImpl g name v
    | r => r
  match r with
  | .error e => throw s!"{what}: {kernelRejected name e}"
  | .ok g2 => pure { h with base := { h.base with globals := g2 } }

/-- The Lean host callbacks for command elaboration, supplied by the public runner
after `elabCommand` is defined. -/
structure HostCallbacks (R : Type) where
  /-- elaborate one concrete command syntax into its core declarations -/
  command : HostEnv R → Syntax → Except String (RVal × HostEnv R)

/-- Decode a Wiz `List String` runtime value. -/
partial def decodeStringListVal (v : RVal) : Except String (List String) :=
  match v with
  | .obj 0 fs =>
    if fs.isEmpty then .ok [] else .error "expected a List String: nil has fields"
  | .obj 1 fs =>
    if fs.size != 2 then .error "expected a List String: cons field count"
    else do
      let h ← HostMFfi.decodeString fs[0]!
      let t ← decodeStringListVal fs[1]!
      pure (h :: t)
  | _ => .error "expected a List String"

partial def decodeBoolListVal (v : RVal) : Except String (List Bool) :=
  match v with
  | .obj 0 fs =>
    if fs.isEmpty then .ok [] else .error "expected a List Bool: nil has fields"
  | .obj 1 fs =>
    if fs.size != 2 then .error "expected a List Bool: cons field count"
    else do
      let h ← decodeBoolArg fs[0]!
      let t ← decodeBoolListVal fs[1]!
      pure (h :: t)
  | _ => .error "expected a List Bool"

/-- The work loop. `mode` is the current chain's kind (0 = `HostM`, 1 = `HostMRes`); the
requests are the same tags in both, and a `call` always switches to the callee's
`HostMRes` (mode 1). `formats`/`source`, the typed witness and the command-level state
requests are shared. -/
partial def runGo (cb : HostCallbacks R)
    (ctx : HostEnv R) (code : Code) (formats source : RVal) (mode : Nat)
    (frames : List Frame) (v : RVal) : Except String (RVal × HostEnv R) :=
  match v with
  | .obj t fs =>
    let info := requestInfo t
    let base := match info with | some (_, n) => n | none => 0
    let name := match info with | some (n, _) => n | none => s!"request {t}"
    -- a `HostMRes` constructor carries the result index as field 0 (the `HostM`
    -- parameter is erased); its `call` carries `r1 r2 r` before `f a k`.
    let modeOff := if mode == 1 then 1 else 0
    let callOff := if mode == 1 then 3 else 2
    let arity := base + modeOff
    if base == 0 then .error s!"Elab.HostM: unknown request tag {t}"
    else if fs.size != arity then
      .error s!"Elab.HostM.{name}: {fs.size} fields, expected {arity}"
    else match t with
      | 0 =>
        -- the chain returned: pop the caller's continuation (or finish)
        match frames with
        | [] => .ok (fs[modeOff]!, ctx)
        | fr :: rest => runGo cb ctx code formats source fr.mode rest (apply code fr.k fs[modeOff]!)
      | 1 => runGo cb ctx code formats source mode frames (apply code fs[modeOff]! formats)
      | 2 => runGo cb ctx code formats source mode frames (apply code fs[modeOff]! source)
      | 3 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let answer := match ctx.base.globals.find? n with
          | some d =>
            let ty := d.type.pretty [] (some ctx.base.globals)
            encodeDecl d.name (declKind d) (some ty) d.levelParams d.typeWritten
              (d.value.map declLeadingLambdas)
          | none => .obj 0 #[]
        runGo cb ctx code formats source mode frames (apply code fs[modeOff + 1]! answer)
      | 4 => do
        let d ← decodeCoreDecl fs[modeOff]!
        unless declClosed d.decl do
          .error "Elab.HostM.declareCore: the core declaration has open metavariables"
        runGo cb { ctx with base := d.afterBase } code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 6 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let a ← decodeTm fs[modeOff + 2]!
        let b ← decodeTm fs[modeOff + 3]!
        unless ctxValid c ty.ctxId && ctxValid c a.ctxId && ctxValid c b.ctxId do
          .error "Elab.HostM.unify: a type or term belongs to a different context"
        unless tyClosedIn c.levels ty && tmClosedIn c.levels a && tmClosedIn c.levels b do
          .error "Elab.HostM.unify: open metavariables or universe variables outside the context"
        let (eq, ctx') ← match runSt ctx c do
          ensureNoMVars ty.term
          ensureNoMVars a.ty
          ensureNoMVars a.term
          ensureNoMVars b.ty
          ensureNoMVars b.term
          let tv ← evalIn c.ctx ty.term
          let aty ← evalIn c.ctx a.ty
          let bty ← evalIn c.ctx b.ty
          Wiz.unify c.ctx.lvl tv aty
          Wiz.unify c.ctx.lvl tv bty
          let av ← evalIn c.ctx a.term
          let bv ← evalIn c.ctx b.term
          Wiz.unify c.ctx.lvl av bv
          pure true
        with
        | .error _ => pure (false, ctx)
        | .ok (r, ctx') => pure (r, ctx')
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 4]! (HostMFfi.encBool eq))
      | 5 => do
        let hint ← HostMFfi.decodeString fs[modeOff]!
        let n := ctx.metaState.metas.size
        let metaState :=
          { ctx.metaState with
            metas := ctx.metaState.metas.push ({ desc := hint } : MetaEntry R) }
        runGo cb { ctx with metaState := metaState } code formats source mode frames
          (apply code fs[modeOff + 1]! (.nat n))
      | 7 => do
        let key ← HostMFfi.decodeString fs[modeOff]!
        let val := match ctx.base.optValue? key with
          | some v => .obj 1 #[Wiz.Elab.encodeString v.asString]
          | none => .obj 0 #[]
        runGo cb ctx code formats source mode frames (apply code fs[modeOff + 1]! val)
      | 8 => do
        let sev ← severityName fs[modeOff]!
        let msg ← HostMFfi.decodeString fs[modeOff + 1]!
        runGo cb { ctx with messages := List.append ctx.messages (.cons (sev, msg) .nil) }
          code formats source mode frames (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
      | 9 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let (tm, ctx') ← elaborateAt ctx c ty stx
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (encodeTm tm))
      | 10 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let t ← decodeTm fs[modeOff + 2]!
        let (v, ctx') ← evaluateAt ctx c ty t
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (encodeVal v))
      | 11 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        let (ty, tm, ctx') ← inferTerm ctx c stx
        let pair := Wiz.Elab.mkCon 0 [encodeTy ty, encodeTm tm]
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 2]! pair)
      | 12 =>
        -- the trampoline: run the callee `HostMRes` chain, then the caller's continuation
        let callee := apply code fs[callOff]! fs[callOff + 1]!
        runGo cb ctx code formats source 1 (Frame.mk fs[callOff + 2]! mode :: frames) callee
      | 13 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let n := ctx.metaState.nextHostLevel
        let name := s!"__hostLevel{n}"
        let id := ctx.metaState.nextCtxId + 1
        let metaState := { ctx.metaState with nextHostLevel := Nat.succ n, nextCtxId := id }
        let c' : HostRef.CtxRef R :=
          { c with id := id, ancestors := c.id :: c.ancestors, levels := c.levels ++ [name] }
        let lvl : HostRef.LevelRef := { level := .param name, ctxId := id }
        let fl := HostMFfi.mkStruct [encodeCtx c', encodeLevel lvl]
        runGo cb { ctx with metaState := metaState } code formats source mode frames
          (apply code fs[modeOff + 1]! fl)
      | 14 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let u ← decodeLevel fs[modeOff + 1]!
        unless u.ctxId == c.id do
          .error "Elab.HostM.sortAt: the level belongs to a different context"
        unless levelClosedIn c.levels u.level do
          .error "Elab.HostM.sortAt: the level has open metavariables or universe variables outside the context"
        let ty : HostRef.TyRef R :=
          { term := .sort u.level, sort? := some (concreteLevel (.succ u.level)), ctxId := c.id }
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! (encodeTy ty))
      | 15 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy (R := R) fs[modeOff + 1]!
        let t ← decodeTm fs[modeOff + 2]!
        unless ctxValid c ty.ctxId && ctxValid c t.ctxId do
          .error "Elab.HostM.tmType: a type or term belongs to a different context"
        unless tyClosedIn c.levels ty && tmClosedIn c.levels t do
          .error "Elab.HostM.tmType: open metavariables or universe variables outside the context"
        let (ok, ctx') ← match runSt ctx c do
          ensureNoMVars ty.term
          ensureNoMVars t.ty
          let tv ← evalIn c.ctx ty.term
          let tty ← evalIn c.ctx t.ty
          Wiz.unify c.ctx.lvl tv tty
          pure true
        with
        | .error _ => pure (false, ctx)
        | .ok (r, ctx') => pure (r, ctx')
        unless ok do
          .error "Elab.HostM.tmType: the term does not have the requested type"
        let ty' : HostRef.TyRef R := { term := t.ty, sort? := t.sort?.map concreteLevel, ctxId := c.id }
        unless tyClosedIn c.levels ty' do
          .error "Elab.HostM.tmType: the term's type has universe variables outside the context"
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (encodeTy ty'))
      | 16 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let v ← decodeVal fs[modeOff + 2]!
        let (e, ctx') ← valExprAt ctx c ty v
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! e)
      | 17 => do
        let stx ← HostMFfi.decodeStx fs[modeOff]!
        let (answer, ctx') ← cb.command ctx stx
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 18 => do
        let id := ctx.metaState.nextCtxId + 1
        let metaState := { ctx.metaState with nextCtxId := id }
        let c : HostRef.CtxRef R := { ctx := {}, id := id }
        runGo cb { ctx with metaState := metaState } code formats source mode frames
          (apply code fs[modeOff]! (encodeCtx c))
      | 19 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let (qView, q) ← decodeQty c.ctx fs[modeOff + 2]!
        let ty ← decodeTy fs[modeOff + 3]!
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.bindCtx: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.bindCtx: open metavariables or universe variables outside the context"
        let tyVal := eval ctx.base.globals c.ctx.env ty.term
        let id := ctx.metaState.nextCtxId + 1
        let metaState := { ctx.metaState with nextCtxId := id }
        let c' : HostRef.CtxRef R :=
          { ctx := bindCtxQty c.ctx name tyVal q, id := id, ancestors := c.id :: c.ancestors,
            levels := c.levels, qtys := qView :: c.qtys }
        runGo cb { ctx with metaState := metaState } code formats source mode frames
          (apply code fs[modeOff + 4]! (encodeCtx c'))
      | 20 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let (qView, q) ← decodeQty c.ctx fs[modeOff + 2]!
        let ty ← decodeTy fs[modeOff + 3]!
        let val ← decodeTm fs[modeOff + 4]!
        unless ctxValid c ty.ctxId && ctxValid c val.ctxId do
          .error "Elab.HostM.defineCtx: the type or value belongs to a different context"
        unless tyClosedIn c.levels ty && tmClosedIn c.levels val do
          .error "Elab.HostM.defineCtx: open metavariables or universe variables outside the context"
        let id := ctx.metaState.nextCtxId + 1
        let (tyVal, valVal, ctx') ← match runSt ctx c do
            let tv ← evalIn c.ctx ty.term
            let vty ← evalIn c.ctx val.ty
            Wiz.unify c.ctx.lvl tv vty
            let vv ← evalIn c.ctx val.term
            pure (tv, vv)
          with
          | .error e => throw s!"Elab.HostM.defineCtx: {e.msg}"
          | .ok ((tv, vv), h') =>
            let metaState := { h'.metaState with nextCtxId := id }
            pure (tv, vv, { h' with metaState := metaState })
        let c' : HostRef.CtxRef R :=
          { ctx := defineCtxQty c.ctx name tyVal valVal q, id := id, ancestors := c.id :: c.ancestors,
            levels := c.levels, qtys := qView :: c.qtys }
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 5]! (encodeCtx c'))
      | 21 => do
        let target ← decodeCtx (R := R) fs[modeOff]!
        let src ← decodeCtx (R := R) fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let (ty', ctx') ← weakenTyAt ctx target src ty
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (encodeTy ty'))
      | 22 => do
        let target ← decodeCtx (R := R) fs[modeOff]!
        let src ← decodeCtx (R := R) fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let ty' ← decodeTy fs[modeOff + 3]!
        let t ← decodeTm fs[modeOff + 4]!
        let (t', ctx') ← weakenTmAt ctx target src ty ty' t
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 5]! (encodeTm t'))
      | 23 => do
        let target ← decodeCtx (R := R) fs[modeOff]!
        let src ← decodeCtx (R := R) fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let ty' ← decodeTy fs[modeOff + 3]!
        let v ← decodeVal fs[modeOff + 4]!
        let (v', ctx') ← weakenValAt ctx target src ty ty' v
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 5]! (encodeVal v'))
      | 24 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        let (ty, ctx') ← checkTypeAt ctx c stx
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 2]! (encodeTy ty))
      | 25 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let ctx' ← declareClosed ctx c name ty none true "declareAxiom"
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 26 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let val ← decodeTm fs[modeOff + 3]!
        let typeWritten ← decodeBoolArg fs[modeOff + 4]!
        let ctx' ← declareClosed ctx c name ty (some val) typeWritten "declareDef"
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 5]! (Wiz.Elab.mkCon 0 []))
      | 27 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let t ← decodeTm fs[modeOff + 2]!
        let (e, ctx') ← tmExprAt ctx c ty t
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! e)
      | 28 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let answer := match Elab.inductiveView ctx.base.globals n with
          | some v => Wiz.Elab.mkCon 1 [v]
          | none => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 29 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let (e, ctx') ← tyExprAt ctx c ty
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 2]! e)
      | 30 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let answer := match Elab.declTypeSyntax ctx.base.globals n with
          | some s => Wiz.Elab.mkCon 1 [s]
          | none => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 31 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        if name.isEmpty then
          .error "Elab.HostM.namedLevel: empty universe level name"
        else if c.levels.contains name then
          .error s!"Elab.HostM.namedLevel: universe level '{name}' is already in the context"
        else
          let id := ctx.metaState.nextCtxId + 1
          let metaState := { ctx.metaState with nextCtxId := id }
          let c' : HostRef.CtxRef R :=
            { c with id := id, ancestors := c.id :: c.ancestors, levels := c.levels ++ [name] }
          let lvl : HostRef.LevelRef := { level := .param name, ctxId := id }
          let fl := HostMFfi.mkStruct [encodeCtx c', encodeLevel lvl]
          runGo cb { ctx with metaState := metaState } code formats source mode frames
            (apply code fs[modeOff + 2]! fl)
      | 32 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let answer := match Elab.declValueSyntax ctx.base.globals n with
          | some s => Wiz.Elab.mkCon 1 [s]
          | none => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 33 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let answer ← ctxBindersAt ctx.base.globals c
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 34 => do
        let key ← HostMFfi.decodeString fs[modeOff]!
        let answer := match ctx.base.globals.builtinOf? key with
          | some n => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString n]
          | none => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 35 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        match elaborateAt ctx c ty stx with
        | .ok (tm, ctx') =>
          runGo cb ctx' code formats source mode frames
            (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 1 [encodeTm tm]))
        | .error _ =>
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 36 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let lvl? ← tyLevelAt ctx c ty
        let answer := match lvl? with
          | some n => Wiz.Elab.mkCon 1 [.nat n]
          | none => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! answer)
      | 37 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        match checkTypeAt ctx c stx with
        | .ok (ty, ctx') =>
          runGo cb ctx' code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 1 [encodeTy ty]))
        | .error _ =>
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
      | 38 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        match inferTerm ctx c stx with
        | .ok (ty, tm, ctx') =>
          let pair := Wiz.Elab.mkCon 0 [encodeTy ty, encodeTm tm]
          runGo cb ctx' code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 1 [pair]))
        | .error _ =>
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
      | 39 => do
        let kind ← HostMFfi.decodeString fs[modeOff]!
        let rules := ctx.base.macros.filter fun r => r.kind == kind
        let answer := Elab.encodeList (rules.map encodeMacroView)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 40 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let a ← decodeTy fs[modeOff + 1]!
        let b ← decodeTy fs[modeOff + 2]!
        unless ctxValid c a.ctxId && ctxValid c b.ctxId do
          .error "Elab.HostM.unifyTy: a type belongs to a different context"
        unless tyClosedIn c.levels a && tyClosedIn c.levels b do
          .error "Elab.HostM.unifyTy: open metavariables or universe variables outside the context"
        let eq := convTy ctx.base.globals c.ctx.types.reverse.toArray
          (eval ctx.base.globals c.ctx.env a.term)
          (eval ctx.base.globals c.ctx.env b.term)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 3]! (HostMFfi.encBool eq))
      | 41 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let answer := Elab.encodeList (c.levels.map Wiz.Elab.encodeString)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 42 => do
        let (tag, rfs) ← HostMFfi.tagOf "Elab.Registry" fs[modeOff]!
        unless rfs.isEmpty do
          .error s!"Elab.Registry: constructor {tag} has {rfs.size} fields, expected 0"
        let pairs ← match tag with
          | 0 => pure ctx.base.procMacros
          | 1 => pure ctx.base.cmdMacros
          | 2 => pure ctx.base.derivers
          | 3 => pure ctx.base.tactics
          | 4 => pure ctx.base.termElabs
          | _ => .error s!"Elab.Registry: unknown constructor tag {tag}"
        let answer := Elab.encodeList (pairs.map encodeHandler)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 43 => do
        let answer := Wiz.Elab.encodeString ctx.base.globals.namespacePrefix
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! answer)
      | 44 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let answer := match ctx.base.globals.resolveName n with
          | .ok r => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString r]
          | .error _ => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 45 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let ctx' := namespaceEnterAt ctx name
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 46 => do
        let given ← HostMFfi.decodeOptString fs[modeOff]!
        let (err, ctx') := namespaceExitAt ctx given
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 1]! (encodeOptString err))
      | 47 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let alias? ← HostMFfi.decodeOptString fs[modeOff + 1]!
        let (err, ctx') := openNamespaceAt ctx name alias?
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 2]! (encodeOptString err))
      | 48 => do
        let answer := Elab.encodeList (ctx.base.classes.map encodeClassView)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! answer)
      | 49 => do
        let answer := Elab.encodeList (ctx.base.instances.toList.map encodeInstanceView)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! answer)
      | 50 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let t ← decodeTm fs[modeOff + 2]!
        let (t', ctx') ← tmWhnfAt ctx c ty t
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (encodeTm t'))
      | 51 => do
        let answer := Elab.encodeList (ctx.base.simpLemmas.map encodeSimpLemmaView)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! answer)
      | 52 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let hint ← HostMFfi.decodeString fs[modeOff + 2]!
        let (hole, ctx') ← freshHoleAt ctx c ty hint
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (encodeHole hole))
      | 53 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let hole ← decodeHole fs[modeOff + 2]!
        let t ← decodeTm fs[modeOff + 3]!
        let (ok, ctx') ← solveHoleAt ctx c ty hole t
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 4]! (HostMFfi.encBool ok))
      | 54 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let hole ← decodeHole fs[modeOff + 2]!
        let (res, ctx') ← instantiateHoleAt ctx c ty hole
        let answer := match res with
          | some tm => Wiz.Elab.mkCon 1 [encodeTm tm]
          | none => Wiz.Elab.mkCon 0 []
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! answer)
      | 55 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let keepFrom ← decodeOptNat fs[modeOff + 2]!
        let (s, ctx') ← prettyTyAt ctx c ty keepFrom
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.encodeString s))
      | 56 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let t ← decodeTm fs[modeOff + 2]!
        let (s, ctx') ← prettyTmAt ctx c ty t
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.encodeString s))
      | 57 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        let t ← decodeTm fs[modeOff + 2]!
        let (n, ctx') ← tmNfAt ctx c ty t
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (encodeTm n))
      | 58 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let as := ctx.base.globals.axiomsOf n
        let answer := Elab.encodeList (as.map Wiz.Elab.encodeString)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 59 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let isLocal ← decodeBoolArg fs[modeOff + 1]!
        let (err?, ctx') ← registerAttributeAt ctx name isLocal
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 2]! (encodeOptString err?))
      | 60 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let kind ← HostMFfi.decodeString fs[modeOff + 1]!
        let value ← HostMFfi.decodeString fs[modeOff + 2]!
        let isLocal ← decodeBoolArg fs[modeOff + 3]!
        let (err?, ctx') ← registerOptionAt ctx name kind value isLocal
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 4]! (encodeOptString err?))
      | 61 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        match ctx.base.globals.find? n with
        | none =>
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
        | some d =>
          let id := ctx.metaState.nextCtxId + 1
          let c : HostRef.CtxRef R := { ctx := {}, id := id, levels := d.levelParams }
          let ty : HostRef.TyRef R := { term := d.type, sort? := none, ctxId := id }
          let val? : Option (HostRef.TmRef R) := d.value.map fun v =>
            { term := v, ty := d.type, sort? := none, ctxId := id }
          unless tyClosedIn c.levels ty do
            .error "Elab.HostM.lookupDeclTerms: the declaration's type has open metavariables or universe variables outside its levels"
          unless val?.all (tmClosedIn c.levels) do
            .error "Elab.HostM.lookupDeclTerms: the declaration's value has open metavariables or universe variables outside its levels"
          let ctx' := { ctx with metaState := { ctx.metaState with nextCtxId := id } }
          let answer := Wiz.Elab.mkCon 1 [encodeDeclTermsStruct c ty val?]
          runGo cb ctx' code formats source mode frames
            (apply code fs[modeOff + 1]! answer)
      | 62 => do
        let key ← HostMFfi.decodeString fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let (err?, ctx') ← registerBuiltinAt ctx key name
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 2]! (encodeOptString err?))
      | 63 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let answer := match ctx.base.globals.find? n with
          | none => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString s!"unknown declaration '{n}'"]
          | some d =>
            match eraseDecl ctx.base.globals d with
            | .ok e => Wiz.Elab.mkCon 0 [Wiz.Elab.encodeString (toString e)]
            | .error err => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString s!"cannot erase {n}: {err}"]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 64 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        match checkTypeAt ctx c stx with
        | .ok (ty, ctx') =>
          runGo cb ctx' code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 [encodeTy ty]))
        | .error e =>
          let msg := stripErrorPrefix "checkType: " e
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString msg]))
      | 65 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        match inferTerm ctx c stx with
        | .ok (ty, tm, ctx') =>
          let pair := Wiz.Elab.mkCon 0 [encodeTy ty, encodeTm tm]
          runGo cb ctx' code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 [pair]))
        | .error e =>
          let msg := stripErrorPrefix "inferTm: " e
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString msg]))
      | 66 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let answer := match ctx.base.globals.resolveName n with
          | .ok r => Wiz.Elab.mkCon 0 [Wiz.Elab.encodeString r]
          | .error msg => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString msg]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 67 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let answer := match ctx.base.attrDecls.find? (·.name == name) with
          | some d => Wiz.Elab.mkCon 1 [encodeAttrView d]
          | none => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 68 => do
        let attr ← HostMFfi.decodeString fs[modeOff]!
        let target ← HostMFfi.decodeString fs[modeOff + 1]!
        let isLocal ← decodeBoolArg fs[modeOff + 2]!
        let f := ctx.base.globals.resolve target
        let (err?, ctx') := match ctx.base.globals.find? f with
          | none => (some s!"unknown declaration '{f}'", ctx)
          | some _ =>
            let idx := ctx.base.attrUses.length
            let locs := if isLocal then idx :: ctx.base.localAttrUses else ctx.base.localAttrUses
            let base := { ctx.base with attrUses := (attr, f, #[]) :: ctx.base.attrUses }
            let base := { base with localAttrUses := locs }
            (none, { ctx with base })
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (encodeOptString err?))
      | 69 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        let t : HostRef.TmRef R ← decodeTm fs[modeOff + 2]!
        unless c.ctx.lvl == 0 do
          .error "Elab.HostM.runTermText: only closed terms are supported"
        unless ctxValid c ty.ctxId && ctxValid c t.ctxId do
          .error "Elab.HostM.runTermText: the type or term belongs to a different context"
        unless tyClosedIn c.levels ty && tmClosedIn c.levels t do
          .error "Elab.HostM.runTermText: open metavariables or universe variables outside the context"
        let g := ctx.base.globals
        let tm := if t.term.hasHole then
            (Mark.infer ({ globals := g, sortsOnly := true } : Ctx R) t.term).1
          else t.term
        let result : Except String String := do
          let ctxK : Ctx R := { globals := g, proof := true }
          let tyK ← match inferTermType ctxK tm with
            | .ok ty => pure ty
            | .error e => throw e
          let e ← match eraseTop ctxK tm tyK with
            | .ok e => pure e
            | .error err => throw s!"{err}"
          let (code, failed) ← match compileReachableE g ctx.base.builtins (e.globals.toList) (externImpls := false) with
            | .ok r => pure r
            | .error err => throw s!"{err}"
          match failed with
          | (n, err) :: _ => throw s!"cannot erase {n}: {err}"
          | [] =>
            match run code [] e with
            | .stuck m => throw m
            | v => pure ((readback g ctx.base.builtins tyK v).pretty [] (some g))
        let answer := match result with
          | .ok text => Wiz.Elab.mkCon 0 [Wiz.Elab.encodeString text]
          | .error msg => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString s!"cannot run this: {msg}"]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 3]! answer)
      | 70 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        let t : HostRef.TmRef R ← decodeTm fs[modeOff + 2]!
        unless c.ctx.lvl == 0 do
          .error "Elab.HostM.runTermString: only closed terms are supported"
        unless ctxValid c ty.ctxId && ctxValid c t.ctxId do
          .error "Elab.HostM.runTermString: the type or term belongs to a different context"
        unless tyClosedIn c.levels ty && tmClosedIn c.levels t do
          .error "Elab.HostM.runTermString: open metavariables or universe variables outside the context"
        let g := ctx.base.globals
        let tm := if t.term.hasHole then
            (Mark.infer ({ globals := g, sortsOnly := true } : Ctx R) t.term).1
          else t.term
        let result : Except String String := do
          let ctxK : Ctx R := { globals := g, proof := true }
          let tyK ← match inferTermType ctxK tm with
            | .ok ty => pure ty
            | .error e => throw e
          let e ← match eraseTop ctxK tm tyK with
            | .ok e => pure e
            | .error err => throw s!"{err}"
          let (code, failed) ← match compileReachableE g ctx.base.builtins (e.globals.toList) (externImpls := false) with
            | .ok r => pure r
            | .error err => throw s!"{err}"
          match failed with
          | (n, err) :: _ => throw s!"cannot erase {n}: {err}"
          | [] =>
            match (run code [] e).toString? with
            | some text => pure text
            | none => throw "the Repr instance's result is not a string"
        let answer := match result with
          | .ok text => Wiz.Elab.mkCon 0 [Wiz.Elab.encodeString text]
          | .error msg => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString s!"cannot run this: {msg}"]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 3]! answer)
      | 71 => do
        let key ← HostMFfi.decodeString fs[modeOff]!
        let value ← HostMFfi.decodeString fs[modeOff + 1]!
        let (err?, ctx') := setOptionTryAt ctx key value
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 2]! (encodeOptString err?))
      | 72 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        let t : HostRef.TmRef R ← decodeTm fs[modeOff + 2]!
        unless c.ctx.lvl == 0 do
          .error "Elab.HostM.runTermIrText: only closed terms are supported"
        unless ctxValid c ty.ctxId && ctxValid c t.ctxId do
          .error "Elab.HostM.runTermIrText: the type or term belongs to a different context"
        unless tyClosedIn c.levels ty && tmClosedIn c.levels t do
          .error "Elab.HostM.runTermIrText: open metavariables or universe variables outside the context"
        let g := ctx.base.globals
        let tm := if t.term.hasHole then
            (Mark.infer ({ globals := g, sortsOnly := true } : Ctx R) t.term).1
          else t.term
        let result : Except String String := do
          let ctxK : Ctx R := { globals := g, proof := true }
          let tyK ← inferTermType ctxK tm
          let e ← match eraseTop ctxK tm tyK with
            | .ok e => pure e
            | .error err => throw s!"{err}"
          let code ← match compileReachable g ctx.base.builtins e.globals.toList (externImpls := false) with
            | .ok r => pure r
            | .error err => throw s!"{err}"
          let decls ← IR.lowerProgram code e
          let (v, _) ← IR.runProgram (IR.optimizeProgram decls)
          pure ((readback g ctx.base.builtins tyK v).pretty [] (some g))
        let answer := match result with
          | .ok text => Wiz.Elab.mkCon 0 [Wiz.Elab.encodeString text]
          | .error msg => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString msg]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 3]! answer)
      | 73 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let g := ctx.base.globals
        let result : Except String String := do
          let code ← match compileReachable g ctx.base.builtins [n] with
            | .ok c => pure c
            | .error err => throw s!"{err}"
          let decls ← IR.lowerProgram code (.global n)
          let mine := (IR.optimizeProgram decls).filter fun d =>
            d.name == n || (d.name.startsWith (n ++ ".") && !d.name.endsWith "._owned")
          pure ("\n".intercalate (mine.toList.map (·.toString)))
        let answer := match result with
          | .ok text => Wiz.Elab.mkCon 0 [Wiz.Elab.encodeString text]
          | .error msg => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString msg]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 74 => do
        let rel ← HostMFfi.decodeString fs[modeOff]!
        let resolved := match ctx.base.cSources with
          | none => some rel
          | some resolve => resolve ctx.base.module rel
        let ctx' := match resolved with
          | none => ctx
          | some path =>
            if ctx.base.linkC.contains path then ctx
            else { ctx with base := { ctx.base with linkC := ctx.base.linkC.push path } }
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 1]! (encodeOptString resolved))
      | 75 => do
        let lib ← HostMFfi.decodeString fs[modeOff]!
        let ctx' := if ctx.base.linkLibs.contains lib then ctx
          else { ctx with base := { ctx.base with linkLibs := ctx.base.linkLibs.push lib } }
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 76 => do
        let stx ← HostMFfi.decodeStx fs[modeOff]!
        let tyName ← HostMFfi.decodeString fs[modeOff + 1]!
        let c : HostRef.CtxRef R := { ctx := {}, id := 0 }
        let answer : Option String := match runSt ctx c do
          let (_, ty) ← Elab.infer c.ctx stx
          let expected ← evalIn c.ctx (.const tyName [])
          unifyAt c.ctx stx expected ty
          pure ()
        with
        | .ok _ => none
        | .error e => some e.msg
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! (encodeOptString answer))
      | 77 => do
        let (tag, rfs) ← HostMFfi.tagOf "Elab.Registry" fs[modeOff]!
        unless rfs.isEmpty do
          .error s!"Elab.Registry: constructor {tag} has {rfs.size} fields, expected 0"
        let kind ← HostMFfi.decodeString fs[modeOff + 1]!
        let fn ← HostMFfi.decodeString fs[modeOff + 2]!
        let isLocal ← decodeBoolArg fs[modeOff + 3]!
        let base := ctx.base
        let base' ← match tag with
          | 0 =>
            let idx := base.procMacros.length
            let locs := if isLocal then idx :: base.localProcs else base.localProcs
            pure { base with procMacros := (kind, fn) :: base.procMacros, localProcs := locs }
          | 1 => pure { base with cmdMacros := (kind, fn) :: base.cmdMacros }
          | 2 => pure { base with derivers := (kind, fn) :: base.derivers }
          | 3 =>
            let idx := base.tactics.length
            let locs := if isLocal then idx :: base.localTactics else base.localTactics
            pure { base with tactics := (kind, fn) :: base.tactics, localTactics := locs }
          | 4 =>
            let idx := base.termElabs.length
            let locs := if isLocal then idx :: base.localTermElabs else base.localTermElabs
            pure { base with termElabs := (kind, fn) :: base.termElabs, localTermElabs := locs }
          | _ => .error s!"Elab.Registry: unknown constructor tag {tag}"
        let more := base'.termElabs.map (·.2) ++
          (if base'.cmdMacros.isEmpty && base'.derivers.isEmpty then []
           else "CommandMacro.run" :: (base'.cmdMacros ++ base'.derivers).map (·.2))
        let metaCode := mkMetaCode base'.globals base'.builtins base'.procMacros base'.tactics more
        let base2 := { base' with metaCode := metaCode }
        runGo cb { ctx with base := base2 } code formats source mode frames
          (apply code fs[modeOff + 4]! (Wiz.Elab.mkCon 0 []))
      | 78 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let keys := (ctx.base.builtins.filter fun (_, x) => x == n).map (·.1)
        let answer := Elab.encodeList (keys.map Wiz.Elab.encodeString)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 79 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let g := ctx.base.globals.addBuiltinBack inlineKey n
        let base := { ctx.base with
          builtins := ctx.base.builtins ++ [(inlineKey, n)], globals := g }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 80 => do
        let kind ← HostMFfi.decodeString fs[modeOff]!
        let answer := HostMFfi.encBool (ctx.base.tables.kinds.contains kind)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 81 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let answer := match ctx.base.matchPatDefs.find? (·.1 == n) with
          | none => Wiz.Elab.mkCon 0 []
          | some _ =>
            Wiz.Elab.mkCon 1
              [HostMFfi.encBool (ctx.base.matchPats.any (·.1 == n))]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 82 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let ctx' ← match ctx.base.matchPatDefs.find? (·.1 == n) with
          | none => .error s!"installMatchPattern: '{n}' is not a candidate"
          | some mp =>
            pure { ctx with base := { ctx.base with
              matchPats := mp :: ctx.base.matchPats } }
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 83 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let prio ← match fs[modeOff + 1]! with
          | .nat n => pure n
          | _ => .error "markDefaultInstance: expected a Nat priority"
        match ctx.base.instances.findIdx? (fun j => j.name == name && !j.isDefault) with
        | none => .error s!"markDefaultInstance: '{name}' is not an instance"
        | some idx =>
          let j := ctx.base.instances[idx]!
          let instances := ctx.base.instances.push { j with priority := prio, isDefault := true }
          let ctx' := { ctx with base := { ctx.base with instances := instances } }
          runGo cb ctx' code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
      | 84 => do
        let cname ← HostMFfi.decodeString fs[modeOff]!
        let classes := ctx.base.classes.map fun c =>
          if c.name == cname then { c with binop := true } else c
        runGo cb { ctx with base := { ctx.base with classes := classes } }
          code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 85 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let answer := HostMFfi.encBool ((ctorInfo? ctx.base.globals n).isSome)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 86 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let prio ← match fs[modeOff + 1]! with
          | .nat n => pure n
          | _ => .error "registerSimpLemma: expected a Nat priority"
        let hint ← decodeBoolArg fs[modeOff + 2]!
        let kind ← HostMFfi.decodeString fs[modeOff + 3]!
        let isLocal ← decodeBoolArg fs[modeOff + 4]!
        let idx := ctx.base.simpLemmas.length
        let locs := if isLocal then idx :: ctx.base.localSimps else ctx.base.localSimps
        let lemma : SimpLemma :=
          { name := name, priority := prio, rtl := false, hint := hint, kind := kind }
        let base := { ctx.base with
          simpLemmas := lemma :: ctx.base.simpLemmas, localSimps := locs }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 5]! (Wiz.Elab.mkCon 0 []))
      | 87 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty ← decodeTy fs[modeOff + 1]!
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.ffiCallSig: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.ffiCallSig: open metavariables or universe variables outside the context"
        let answer := match ffiCallSigOf ctx.base.globals ctx.base.foreignTypes ty.term with
          | none => Wiz.Elab.mkCon 0 []
          | some sig => Wiz.Elab.mkCon 1 [encodeFfiSig sig]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! answer)
      | 88 => do
        let answer := Elab.encodeList
          (ctx.base.builtins.map fun (k, _) => Wiz.Elab.encodeString k)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! answer)
      | 89 => do
        let key ← HostMFfi.decodeString fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let g := ctx.base.globals.addBuiltin key name
        let base := { ctx.base with builtins := (key, name) :: ctx.base.builtins, globals := g }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
      | 90 => do
        let head ← HostMFfi.decodeString fs[modeOff]!
        let arity ← match fs[modeOff + 1]! with
          | .nat n => pure n
          | _ => .error "installUnexpanderRule: expected a Nat arity"
        let pat ← HostMFfi.decodeStx fs[modeOff + 2]!
        let tmpl ← HostMFfi.decodeStx fs[modeOff + 3]!
        let isLocal ← decodeBoolArg fs[modeOff + 4]!
        let idx := ctx.base.ppUser.length
        let locs := if isLocal then idx :: ctx.base.localPP else ctx.base.localPP
        let entry : UnexpanderEntry := { head := head, arity := arity, how := .rule pat tmpl }
        let base := { ctx.base with
          ppUser := entry :: ctx.base.ppUser, localPP := locs }
        runGo cb { ctx with base := base.refreshPP } code formats source mode frames
          (apply code fs[modeOff + 5]! (Wiz.Elab.mkCon 0 []))
      | 91 => do
        let head ← HostMFfi.decodeString fs[modeOff]!
        let fn ← HostMFfi.decodeString fs[modeOff + 1]!
        let isLocal ← decodeBoolArg fs[modeOff + 2]!
        let idx := ctx.base.ppUser.length
        let locs := if isLocal then idx :: ctx.base.localPP else ctx.base.localPP
        let entry : UnexpanderEntry := { head := head, arity := 0, how := .fn fn }
        let base := { ctx.base with
          ppUser := entry :: ctx.base.ppUser, localPP := locs }
        runGo cb { ctx with base := base.refreshPP } code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 92 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let n ← match fs[modeOff + 1]! with
          | .nat n => pure n
          | _ => .error "sortLit: expected a Nat sort level"
        let lvl := Level.ofNat n
        let ty : HostRef.TyRef R :=
          { term := .sort lvl, sort? := some (concreteLevel (.succ lvl)), ctxId := c.id }
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! (encodeTy ty))
      | 93 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let (err?, ctx') := match declareClosed ctx c name ty none true "declareAxiom" with
          | .ok h => (none, h)
          | .error msg => (some (stripErrorPrefix "declareAxiom: " msg), ctx)
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 3]! (encodeOptString err?))
      | 94 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let fin ← HostMFfi.decodeString fs[modeOff + 1]!
        let ctype ← HostMFfi.decodeString fs[modeOff + 2]!
        let cty := if ctype.isEmpty then [] else [("ctype:" ++ ctype, name)]
        let g := ctx.base.globals.setBuiltins (cty ++ ctx.base.globals.builtins)
        let base := { ctx.base with
          builtins := cty ++ ctx.base.builtins, globals := g,
          foreignTypes := (name, fin) :: ctx.base.foreignTypes }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 95 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.typeEqShape: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.typeEqShape: open metavariables or universe variables outside the context"
        let (binders, body) := peelPis ty.term
        let conditional := binders.any fun (x, _, _, _) => x == "_"
        let answer := match body with
          | .eq _ lhs rhs =>
            if conditional then Wiz.Elab.mkCon 1 []
            else Wiz.Elab.mkCon 2
              [HostMFfi.encBool (lhs == rhs),
               HostMFfi.encBool ((subtermsPre rhs).any (· == lhs))]
          | _ => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! answer)
      | 96 => do
        let kind ← HostMFfi.decodeString fs[modeOff]!
        let key ← HostMFfi.decodeString fs[modeOff + 1]!
        let ok := match kind with
          | "category" => (Lint.Category.ofKey? key).isSome
          | "severity" => (Lint.Severity.ofKey? key).isSome
          | "scope" => (Lint.Scope.ofKey? key).isSome
          | "capability" => (Lint.Capability.ofKey? key).isSome
          | _ => false
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! (HostMFfi.encBool ok))
      | 97 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let abi ← HostMFfi.decodeString fs[modeOff + 1]!
        let capKeys ← decodeStringListVal fs[modeOff + 2]!
        let caps ← capKeys.mapM fun k =>
          match Lint.Capability.ofKey? k with
          | some c => pure c
          | none => .error s!"installLintSetHeader: unknown capability '{k}'"
        let base := { ctx.base with
          lintSetDecl := { ctx.base.lintSetDecl with name, abi, capabilities := caps } }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 98 => do
        let ruleCode ← HostMFfi.decodeString fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let cat ← HostMFfi.decodeString fs[modeOff + 2]!
        let sev ← HostMFfi.decodeString fs[modeOff + 3]!
        let scope ← HostMFfi.decodeString fs[modeOff + 4]!
        let runner ← HostMFfi.decodeString fs[modeOff + 5]!
        let capKeys ← decodeStringListVal fs[modeOff + 6]!
        let caps ← capKeys.mapM fun k =>
          match Lint.Capability.ofKey? k with
          | some c => pure c
          | none => .error s!"installLintRule: unknown capability '{k}'"
        let rule : LintRuleDecl :=
          { code := ruleCode, name, category := (Lint.Category.ofKey? cat).getD .api,
            defaultSeverity := (Lint.Severity.ofKey? sev).getD .warning,
            scope := (Lint.Scope.ofKey? scope).getD .declaration,
            requires := caps, runner }
        let base := { ctx.base with
          lintSetDecl := { ctx.base.lintSetDecl with
            rules := ctx.base.lintSetDecl.rules.push rule } }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 7]! (Wiz.Elab.mkCon 0 []))
      | 99 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let c ← decodeCtx (R := R) fs[modeOff + 1]!
        match ctx.base.globals.find? n with
        | none =>
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
        | some d =>
          if d.levelParams.length != c.levels.length then
            .error s!"Elab.HostM.lookupDeclTyAtLevels: {n} has {d.levelParams.length} universe parameters, the context has {c.levels.length}"
          else
            let us := c.levels.map Level.param
            let ty : HostRef.TyRef R :=
              { term := d.type.instLevels d.levelParams us, sort? := none, ctxId := c.id }
            unless tyClosedIn c.levels ty do
              .error "Elab.HostM.lookupDeclTyAtLevels: open metavariables or universe variables outside the context"
            runGo cb ctx code formats source mode frames
              (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 1 [encodeTy ty]))
      | 100 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.typeShape: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.typeShape: open metavariables or universe variables outside the context"
        let v := eval ctx.base.globals c.ctx.env ty.term
        let contentless := resultContentless ctx.base.globals v
        let prop := resultProp ctx.base.globals v
        let answer := HostMFfi.mkStruct [HostMFfi.encBool contentless, HostMFfi.encBool prop]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! answer)
      | 101 => do
        let f ← HostMFfi.decodeString fs[modeOff]!
        let impl ← HostMFfi.decodeString fs[modeOff + 1]!
        let (err?, ctx') := match ctx.base.globals.find? f with
          | none => (some s!"unknown declaration '{f}'", ctx)
          | some df =>
            match ctx.base.globals.find? impl with
            | none => (some s!"unknown declaration '{impl}'", ctx)
            | some _ =>
              let us := df.levelParams.map Level.param
              match setImpl ctx.base.globals f (.const impl us) with
              | .ok g' =>
                (none, { ctx with base := { ctx.base with globals := g' } })
              | .error e => (some s!"{e}", ctx)
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 2]! (encodeOptString err?))
      | 102 => do
        let ns ← decodeStringListVal fs[modeOff]!
        let present := ns.filter fun n => (ctx.base.globals.find? n).isSome
        let base := if ctx.base.module.isEmpty then
          let privs := present.foldl (fun m n => m.insert n ctx.base.module) ctx.base.globals.privates
          { ctx.base with globals := { ctx.base.globals with privates := privs } }
        else
          let f (n : Name) : Name :=
            if present.contains n then Globals.privateName ctx.base.module n else n
          let renamed := present.map f
          let rn (t : Term R) := t.renameConsts f
          let g := ctx.base.globals
          let decls := present.foldl (fun m n => match m[n]? with
            | some d => (m.erase n).insert (f n) { d with name := f n, type := rn d.type,
                                                           value := d.value.map rn,
                                                           impl := d.impl.map rn,
                                                           witness := d.witness.map rn }
            | none => m) g.decls
          let order := g.order.map f
          let heights := Std.HashMap.ofList (order.toList.zipIdx)
          let rb (bs : List (Name × Name)) := bs.map fun (k, n) => (k, f n)
          let instCache := present.foldl (fun c n => match decls[f n]? with
            | some d => { g with instCache := c.erase n }.cacheInst d
            | none => c.erase n) g.instCache
          let g' := { g with decls, order, heights, instCache, assumed := rb g.assumed }.setBuiltins (rb g.builtins)
          let privs := renamed.foldl (fun m n => m.insert n ctx.base.module) g'.privates
          { ctx.base with builtins := rb ctx.base.builtins, globals := { g' with privates := privs } }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 103 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.tyPiView: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.tyPiView: open metavariables or universe variables outside the context"
        match ty.term with
        | .pi x _bi q A B _ =>
          let tyVal := eval ctx.base.globals c.ctx.env A
          let qOpt : Option R := match q with
            | .qlit r => some r
            | _ => none
          let qView : HostRef.QtyRef := match q with
            | .qlit r => if r == 0 then .zero else if r == 1 then .one else .many
            | .var i => .var i
            | _ => .many
          let erased := match q with
            | .qlit r => r == 0
            | _ => false
          let id := ctx.metaState.nextCtxId + 1
          let metaState := { ctx.metaState with nextCtxId := id }
          let c' : HostRef.CtxRef R :=
            { ctx := bindCtxQty c.ctx x tyVal qOpt, id := id, ancestors := c.id :: c.ancestors,
              levels := c.levels, qtys := qView :: c.qtys }
          let dom : HostRef.TyRef R := { term := A, sort? := none, ctxId := c.id }
          let cod : HostRef.TyRef R := { term := B, sort? := none, ctxId := id }
          let view := HostMFfi.mkStruct
            [encodeCtx c, encodeTy dom, Wiz.Elab.encodeString x,
             HostMFfi.encBool erased, encodeCtx c', encodeTy cod]
          runGo cb { ctx with metaState := metaState } code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 1 [view]))
        | _ =>
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
      | 104 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.tyHead: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.tyHead: open metavariables or universe variables outside the context"
        let (head, args) := Term.spine ty.term
        let answer := match ty.term with
          | .unit _ => Wiz.Elab.mkCon 0 []
          | .var _ => Wiz.Elab.mkCon 1 []
          | .pi .. => Wiz.Elab.mkCon 2 []
          | .mu _ _ _ _ _ (some (T, _, _)) _ => Wiz.Elab.mkCon 5 [Wiz.Elab.encodeString T]
          | _ => match head with
            | .var _ => Wiz.Elab.mkCon 1 []
            | .const n _ => Wiz.Elab.mkCon 3 [Wiz.Elab.encodeString n, .nat args.length]
            | _ => Wiz.Elab.mkCon 4 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! answer)
      | 105 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        let i ← match fs[modeOff + 2]! with
          | .nat n => pure n
          | _ => .error "tyTypeArg: expected a Nat index"
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.tyTypeArg: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.tyTypeArg: open metavariables or universe variables outside the context"
        let (_, args) := Term.spine ty.term
        let answer := match args[i]? with
          | some a =>
            let argTy : HostRef.TyRef R := { term := a, sort? := none, ctxId := c.id }
            Wiz.Elab.mkCon 1 [encodeTy argTy]
          | none => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 3]! answer)
      | 106 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let fin := (ctx.base.foreignTypes.find? (·.1 == n)).map (·.2)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! (encodeOptString fin))
      | 107 => do
        let pat ← HostMFfi.decodeStx fs[modeOff]!
        let tmpl ← HostMFfi.decodeStx fs[modeOff + 1]!
        let rule : MacroRule :=
          { kind := pat.kind, pattern := pat, template := tmpl,
            site := pat.info, module := ctx.base.module }
        let base := { ctx.base with macros := rule :: ctx.base.macros }
        let base := base.refreshPP
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
      | 108 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let answer := match ctx.base.tables.cats[name]? with
          | none => Wiz.Elab.mkCon 0 []
          | some cat => match cat.scope with
            | none => Wiz.Elab.mkCon 1 []
            | some sc => Wiz.Elab.mkCon 2 [Wiz.Elab.encodeString sc]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 109 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let scopeOpt ← HostMFfi.decodeOptString fs[modeOff + 1]!
        let start ← HostMFfi.checkNat fs[modeOff + 2]!
        let stop ← HostMFfi.checkNat fs[modeOff + 3]!
        let old := ctx.base.tables
        let t0 := Builtin.addMetaParsers (old.declareCategory name) name
        let t := match scopeOpt with
          | some sc => t0.setScope name sc
          | none => t0
        let info : SourceInfo := { start, stop }
        let catSites := if old.cats.contains name then ctx.base.catSites
          else ctx.base.catSites.insert name (info, ctx.base.module)
        let base := { ctx.base with tables := t, catSites := catSites }
        let base := base.refreshPP
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 4]! (Wiz.Elab.mkCon 0 []))
      | 110 => do
        let cat ← HostMFfi.decodeString fs[modeOff]!
        let kind ← HostMFfi.decodeString fs[modeOff + 1]!
        let leading ← decodeBoolArg fs[modeOff + 2]!
        let prec ← HostMFfi.checkNat fs[modeOff + 3]!
        let lhsPrec ← HostMFfi.checkNat fs[modeOff + 4]!
        let priority ← HostMFfi.checkNat fs[modeOff + 5]!
        let pd ← HostMFfi.decodePD fs[modeOff + 6]!
        let rawKeys ← decodeStringListVal fs[modeOff + 7]!
        let start ← HostMFfi.checkNat fs[modeOff + 8]!
        let stop ← HostMFfi.checkNat fs[modeOff + 9]!
        let old := ctx.base.tables
        let t := if leading then
            old.addLeading cat { kind := kind, prec := prec, priority := priority, p := pd }
          else
            old.addTrailing cat
              { kind := kind, prec := prec, lhsPrec := lhsPrec, priority := priority, p := pd }
        let raw := rawKeys.toArray
        let rawAtoms := if old.kinds.contains kind || raw.isEmpty then ctx.base.rawAtoms
          else ctx.base.rawAtoms.insert kind raw
        let info : SourceInfo := { start, stop }
        let kindSites := if old.kinds.contains kind then ctx.base.kindSites
          else ctx.base.kindSites.insert kind (info, ctx.base.module)
        let base := { ctx.base with tables := t, rawAtoms := rawAtoms, kindSites := kindSites }
        let base := base.refreshPP
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 10]! (Wiz.Elab.mkCon 0 []))
      | 111 => do
        let kind ← HostMFfi.decodeString fs[modeOff]!
        let token ← HostMFfi.decodeString fs[modeOff + 1]!
        let pv := HostMFfi.mkStruct [
          HostMFfi.encBool (ctx.base.tables.protectedKinds.contains kind),
          HostMFfi.encBool (ctx.base.tables.protectedTokens.contains token)
        ]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! pv)
      | 112 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let v? : Option Nat := match name with
          | "max" => some maxPrec
          | "arg" => some argPrec
          | "lead" => some leadPrec
          | "min" => some minPrec
          | _ => none
        let answer := match v? with
          | none => Wiz.Elab.mkCon 0 []
          | some n => Wiz.Elab.mkCon 1 [.nat n]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 113 => do
        let pat ← HostMFfi.decodeStx fs[modeOff]!
        let tmpl ← HostMFfi.decodeStx fs[modeOff + 1]!
        let vars ← decodeStringListVal fs[modeOff + 2]!
        let start ← HostMFfi.checkNat fs[modeOff + 3]!
        let stop ← HostMFfi.checkNat fs[modeOff + 4]!
        let info : SourceInfo := { start, stop }
        let rule : MacroRule :=
          { kind := pat.kind, pattern := pat, template := tmpl, vars := vars,
            site := info, module := ctx.base.module }
        let base := { ctx.base with macros := rule :: ctx.base.macros }
        let base := base.refreshPP
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 5]! (Wiz.Elab.mkCon 0 []))
      | 114 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let scopeOpt ← HostMFfi.decodeOptString fs[modeOff + 1]!
        let start ← HostMFfi.checkNat fs[modeOff + 2]!
        let stop ← HostMFfi.checkNat fs[modeOff + 3]!
        let old := ctx.base.tables
        let t0 := Builtin.addMetaParsers (old.declareCategory name) name
        let t := match scopeOpt with
          | some sc => t0.setScope name sc
          | none => t0
        let info : SourceInfo := { start, stop }
        let isNew := !old.cats.contains name
        let catSites := if isNew then ctx.base.catSites.insert name (info, ctx.base.module)
          else ctx.base.catSites
        let localCats := if isNew then name :: ctx.base.localCats else ctx.base.localCats
        let base := { ctx.base with tables := t, catSites := catSites, localCats := localCats }
        let base := base.refreshPP
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 4]! (Wiz.Elab.mkCon 0 []))
      | 115 => do
        let cat ← HostMFfi.decodeString fs[modeOff]!
        let kind ← HostMFfi.decodeString fs[modeOff + 1]!
        let leading ← decodeBoolArg fs[modeOff + 2]!
        let prec ← HostMFfi.checkNat fs[modeOff + 3]!
        let lhsPrec ← HostMFfi.checkNat fs[modeOff + 4]!
        let priority ← HostMFfi.checkNat fs[modeOff + 5]!
        let pd ← HostMFfi.decodePD fs[modeOff + 6]!
        let rawKeys ← decodeStringListVal fs[modeOff + 7]!
        let start ← HostMFfi.checkNat fs[modeOff + 8]!
        let stop ← HostMFfi.checkNat fs[modeOff + 9]!
        let old := ctx.base.tables
        let t := if leading then
            old.addLeading cat { kind := kind, prec := prec, priority := priority, p := pd }
          else
            old.addTrailing cat
              { kind := kind, prec := prec, lhsPrec := lhsPrec, priority := priority, p := pd }
        let raw := rawKeys.toArray
        let rawAtoms := if old.kinds.contains kind || raw.isEmpty then ctx.base.rawAtoms
          else ctx.base.rawAtoms.insert kind raw
        let info : SourceInfo := { start, stop }
        let isNew := !old.kinds.contains kind
        let kindSites := if isNew then ctx.base.kindSites.insert kind (info, ctx.base.module)
          else ctx.base.kindSites
        let localKinds := if isNew then kind :: ctx.base.localKinds else ctx.base.localKinds
        let base := { ctx.base with tables := t, rawAtoms := rawAtoms,
                                      kindSites := kindSites, localKinds := localKinds }
        let base := base.refreshPP
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 10]! (Wiz.Elab.mkCon 0 []))
      | 116 => do
        let pat ← HostMFfi.decodeStx fs[modeOff]!
        let tmpl ← HostMFfi.decodeStx fs[modeOff + 1]!
        let idx := ctx.base.macros.length
        let rule : MacroRule :=
          { kind := pat.kind, pattern := pat, template := tmpl,
            site := pat.info, module := ctx.base.module }
        let base := { ctx.base with macros := rule :: ctx.base.macros,
                                      localRules := idx :: ctx.base.localRules }
        let base := base.refreshPP
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
      | 117 => do
        let pat ← HostMFfi.decodeStx fs[modeOff]!
        let tmpl ← HostMFfi.decodeStx fs[modeOff + 1]!
        let vars ← decodeStringListVal fs[modeOff + 2]!
        let start ← HostMFfi.checkNat fs[modeOff + 3]!
        let stop ← HostMFfi.checkNat fs[modeOff + 4]!
        let info : SourceInfo := { start, stop }
        let idx := ctx.base.macros.length
        let rule : MacroRule :=
          { kind := pat.kind, pattern := pat, template := tmpl, vars := vars,
            site := info, module := ctx.base.module }
        let base := { ctx.base with macros := rule :: ctx.base.macros,
                                      localRules := idx :: ctx.base.localRules }
        let base := base.refreshPP
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 5]! (Wiz.Elab.mkCon 0 []))
      | 118 => do
        let ty ← HostMFfi.decodeString fs[modeOff]!
        let sn := HostMFfi.mkStruct
          [Wiz.Elab.encodeString (sealName ty), Wiz.Elab.encodeString (sealKey ty)]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! sn)
      | 119 => do
        let names ← decodeStringListVal fs[modeOff]!
        let g := ctx.base.globals
        let privs := names.foldl (fun m n => m.insert n ctx.base.module) g.privates
        let base := { ctx.base with globals := { g with privates := privs } }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 120 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.tyWhnf: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.tyWhnf: open metavariables or universe variables outside the context"
        let (t, ctx') ← match runSt ctx c do
            let t ← Elab.whnfTerm c.ctx ty.term
            ensureNoMVars t
            pure t
          with
          | .error e => throw s!"Elab.HostM.tyWhnf: {e.msg}"
          | .ok p => pure p
        let ty' : HostRef.TyRef R :=
          { term := t, sort? := ty.sort?.map concreteLevel, ctxId := c.id }
        unless tyClosedIn c.levels ty' do
          .error "Elab.HostM.tyWhnf: open metavariables or universe variables outside the context"
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 2]! (encodeTy ty'))
      | 121 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let answer := match ctx.base.globals.find? n with
          | none => Wiz.Elab.mkCon 0 []
          | some d =>
            let shape? : Option (Nat × Nat × Nat × Nat × Nat) := do
              let .ok e := eraseDecl ctx.base.globals d | none
              let rec peel : ETerm → Nat × ETerm
                | .lam _ b => let (k, b) := peel b; (k + 1, b)
                | t => (0, t)
              let (k, .obj t fs) := peel e | none
              let live := (List.range fs.size).filter fun j => !(fs[j]! matches .erased)
              let [r] := live | none
              let .var j := fs[r]! | none
              pure (t, fs.size, r, k, k - 1 - j)
            match shape? with
            | none => Wiz.Elab.mkCon 0 []
            | some (tag, nfields, r, mkArity, p) =>
              Wiz.Elab.mkCon 1 [HostMFfi.mkStruct
                [.nat tag, .nat nfields, .nat r, .nat mkArity, .nat p]]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 122 => do
        let n ← HostMFfi.decodeString fs[modeOff]!
        let owner := ctx.base.globals.privates.get? n
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! (encodeOptString owner))
      | 123 => do
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! (Wiz.Elab.encodeString ctx.base.module))
      | 124 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let cls ← HostMFfi.decodeString fs[modeOff + 1]!
        let priority ← HostMFfi.checkNat fs[modeOff + 2]!
        let base := { ctx.base with
          instances := ctx.base.instances.push { name := name, cls := cls, priority := priority } }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 125 => do
        unless !ctx.base.instances.isEmpty do
          .error "Elab.HostM.recordLocalInstance: no instance has been installed"
        let base := { ctx.base with
          localInsts := (ctx.base.instances.size - 1) :: ctx.base.localInsts }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff]! (Wiz.Elab.mkCon 0 []))
      | 126 => do
        let answer := Elab.encodeList
          (ctx.base.globals.order.toList.map Wiz.Elab.encodeString)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! answer)
      | 127 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let binders ← HostMFfi.decodeStx fs[modeOff + 1]!
        let body ← HostMFfi.decodeStx fs[modeOff + 2]!
        let params := (binders.args.flatMap binderViews).toList.map (·.name)
        let base := { ctx.base with
          matchPatDefs := (name, params, body) :: ctx.base.matchPatDefs }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 128 => do
        let scope := ctx.base.nextScope
        let base := { ctx.base with nextScope := scope + 1 }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff]! (.nat scope))
      | 129 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.encodeString (C.mangle name)))
      | 130 => do
        let kind ← HostMFfi.decodeString fs[modeOff]!
        let answer := match RVal.FKind.parseOne kind.toList with
          | some (k, []) => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString (C.ftype k)]
          | _ => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 131 => do
        let text ← HostMFfi.decodeString fs[modeOff]!
        let base := { ctx.base with
          cCode := if ctx.base.cCode.contains text then ctx.base.cCode else ctx.base.cCode.push text }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 132 => do
        let body ← HostMFfi.decodeString fs[modeOff]!
        let names ← decodeStringListVal fs[modeOff + 1]!
        let kinds ← decodeStringListVal fs[modeOff + 2]!
        let resultKey ← HostMFfi.decodeString fs[modeOff + 3]!
        if names.length != kinds.length then
          .error "ffiCheckGlue: parameter name/kind count mismatch"
        else
          let paramGtys ← kinds.mapM ffiGTyOfKey
          let resGty ← ffiGTyOfKey resultKey
          let declared := ctx.base.builtins.filterMap fun (key, _) =>
            if !key.startsWith "cstruct:" then none else
            match RVal.FKind.parseOne (key.drop 8).toString.toList with
            | some (.struct c _ fs, _) => some (c, fs.filterMap fun (f, k) => match k with
                | .k 'e' | .k 'y' => none
                | k => some (f, ffiGTyOfFKind k))
            | _ => none
          let answer := match FFI.checkGlue body (names.zip paramGtys) ctx.base.cFuncs resGty
              (ctx.base.cStructs ++ declared) with
            | .ok () => Wiz.Elab.mkCon 0 []
            | .error e => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString e]
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 4]! answer)
      | 133 => do
        let cname ← HostMFfi.decodeString fs[modeOff]!
        let kinds ← decodeStringListVal fs[modeOff + 1]!
        let resultKey ← HostMFfi.decodeString fs[modeOff + 2]!
        let paramGtys ← kinds.mapM ffiGTyOfKey
        let resGty ← ffiGTyOfKey resultKey
        let base := { ctx.base with
          cFuncs := (cname, paramGtys, resGty) :: ctx.base.cFuncs }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 134 => do
        let header ← HostMFfi.decodeString fs[modeOff]!
        let answer := match ctx.base.cHeaders header with
          | some src => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString src]
          | none => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 135 => do
        let src ← HostMFfi.decodeString fs[modeOff]!
        let (funcs, structs) := FFI.parseHeaderFull src
        let view := encodeCHeaderView funcs structs
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! view)
      | 136 => do
        let cname ← HostMFfi.decodeString fs[modeOff]!
        let params ← decodeStringListVal fs[modeOff + 1]!
        let result ← HostMFfi.decodeString fs[modeOff + 2]!
        let ps ← params.mapM decodeGTyName
        let r ← decodeGTyName result
        let base := { ctx.base with cFuncs := (cname, ps, r) :: ctx.base.cFuncs }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 137 => do
        let spelling ← HostMFfi.decodeString fs[modeOff]!
        let names ← decodeStringListVal fs[modeOff + 1]!
        let types ← decodeStringListVal fs[modeOff + 2]!
        if names.length != types.length then
          .error "addCStructHeader: field name/type count mismatch"
        else
          let ts ← types.mapM decodeGTyName
          let base := { ctx.base with
            cStructs := (spelling, names.zip ts) :: ctx.base.cStructs }
          runGo cb { ctx with base := base } code formats source mode frames
            (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 138 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.tySortLevel: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.tySortLevel: open metavariables or universe variables outside the context"
        let answer := match ty.term with
          | .sort l => match Level.toNat? l with
            | some n => Wiz.Elab.mkCon 1 [.nat n]
            | none => Wiz.Elab.mkCon 0 []
          | _ => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! answer)
      | 139 => do
        let what ← HostMFfi.decodeString fs[modeOff]!
        let runner ← HostMFfi.decodeString fs[modeOff + 1]!
        let fn ← HostMFfi.decodeString fs[modeOff + 2]!
        let arg ← HostMFfi.decodeString fs[modeOff + 3]!
        let start ← HostMFfi.checkNat fs[modeOff + 4]!
        let stop ← HostMFfi.checkNat fs[modeOff + 5]!
        let code? : Except String Code :=
          match ctx.base.metaCode.get with
          | .ok c =>
            if c.contains fn && c.contains runner then .ok c
            else (compileReachable ctx.base.globals ctx.base.builtins [fn, runner]
              (externImpls := false)).mapError (s!"cannot compile {fn}: {·}")
          | .error e => .error e
        match code? with
        | .error e =>
          let answer := encodeMetaResult #[] (.error e)
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 6]! answer)
        | .ok mcode =>
          let scope := ctx.base.nextScope
          let m := Wiz.apply mcode (Wiz.run mcode [] (.global fn)) (Wiz.Elab.encodeString arg)
          let info : SourceInfo := { start := start, stop := stop }
          let (tr, r) := Elab.runMacroTac mcode (Elab.macroEnv ctx.base.globals) what info scope
            (Wiz.apply mcode (Wiz.run mcode [] (.global runner)) m) (scope + 1)
          let rlist : Except String (List Syntax × Nat) :=
            r.map fun (out, next) => (out.args.toList, next)
          let answer := encodeMetaResult tr rlist
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 6]! answer)
      | 140 => do
        let what ← HostMFfi.decodeString fs[modeOff]!
        let runner ← HostMFfi.decodeString fs[modeOff + 1]!
        let fn ← HostMFfi.decodeString fs[modeOff + 2]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 3]!
        let start ← HostMFfi.checkNat fs[modeOff + 4]!
        let stop ← HostMFfi.checkNat fs[modeOff + 5]!
        let code? : Except String Code :=
          match ctx.base.metaCode.get with
          | .ok c =>
            if c.contains fn && c.contains runner then .ok c
            else (compileReachable ctx.base.globals ctx.base.builtins [fn, runner]
              (externImpls := false)).mapError (s!"cannot compile {fn}: {·}")
          | .error e => .error e
        match code? with
        | .error e =>
          let answer := encodeMetaResult #[] (.error e)
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 6]! answer)
        | .ok mcode =>
          let scope := ctx.base.nextScope
          let m := Wiz.apply mcode (Wiz.run mcode [] (.global fn)) (Elab.encodeSyntax stx)
          let info : SourceInfo := { start := start, stop := stop }
          let (tr, r) := Elab.runMacroTac mcode (Elab.macroEnv ctx.base.globals) what info scope
            (Wiz.apply mcode (Wiz.run mcode [] (.global runner)) m) (scope + 1)
          let rlist : Except String (List Syntax × Nat) :=
            r.map fun (out, next) =>
              if runner == "Macro.run" then ([out], next) else (out.args.toList, next)
          let answer := encodeMetaResult tr rlist
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 6]! answer)
      | 141 => do
        let scope ← HostMFfi.checkNat fs[modeOff]!
        let base := { ctx.base with nextScope := scope }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 142 => do
        let text ← HostMFfi.decodeString fs[modeOff]!
        let chars := text.toList.toArray
        let rec go (fuel pos : Nat) (acc : List Syntax) :
            Except String (List Syntax) :=
          match fuel with
          | 0 => .ok acc.reverse
          | n + 1 =>
            if skipWs chars pos >= chars.size then .ok acc.reverse
            else match parseCommand chars ctx.base.tables pos with
            | .ok (stx, stop) => go n stop (stx :: acc)
            | .error e => .error s!"{e.render text}\n{text}"
        let answer := match go (chars.size + 1) 0 [] with
          | .ok cmds =>
            Wiz.Elab.mkCon 0 [Elab.encodeList (cmds.map HostMFfi.encodeStx)]
          | .error msg => Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString msg]
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 143 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let witness ← decodeTm fs[modeOff + 3]!
        let body ← decodeTm fs[modeOff + 4]!
        let typeWritten ← decodeBoolArg fs[modeOff + 5]!
        let (err?, ctx') :=
          match declarePartialClosed ctx c name ty witness body typeWritten "declarePartialDef" with
          | .ok h => (none, h)
          | .error msg => (some (stripErrorPrefix "declarePartialDef: " msg), ctx)
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 6]! (encodeOptString err?))
      | 144 => do
        let n := ctx.messages.foldl (fun n p => if p.1 == "error" then n + 1 else n) 0
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! (.nat n))
      | 145 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        match elaborateAtChecked ctx c ty stx with
        | .ok none =>
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
        | .ok (some (tm, ctx')) =>
          let answer := Wiz.Elab.mkCon 1 [Wiz.Elab.mkCon 0 [encodeTm tm]]
          runGo cb ctx' code formats source mode frames
            (apply code fs[modeOff + 3]! answer)
        | .error e =>
          let msg := stripErrorPrefix "elabTm: " e
          let answer := Wiz.Elab.mkCon 1 [Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString msg]]
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 3]! answer)
      | 146 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        match inferTermChecked ctx c stx with
        | .ok none =>
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
        | .ok (some (ty, tm, ctx')) =>
          let pair := Wiz.Elab.mkCon 0 [encodeTy ty, encodeTm tm]
          let answer := Wiz.Elab.mkCon 1 [Wiz.Elab.mkCon 0 [pair]]
          runGo cb ctx' code formats source mode frames
            (apply code fs[modeOff + 2]! answer)
        | .error e =>
          let msg := stripErrorPrefix "inferTm: " e
          let answer := Wiz.Elab.mkCon 1 [Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString msg]]
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 2]! answer)
      | 147 =>
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! (HostMFfi.encBool ctx.base.trustNative))
      | 148 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let outParams ← decodeBoolListVal fs[modeOff + 1]!
        let fields ← decodeStringListVal fs[modeOff + 2]!
        let base := { ctx.base with classes := { name, outParams, fields } :: ctx.base.classes }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 149 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let g := ctx.base.globals
        let base := { ctx.base with globals := { g with opaques := g.opaques.insert name ctx.base.module } }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 150 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.tySortLevelView: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.tySortLevelView: open metavariables or universe variables outside the context"
        let lvl? : Option Level := match ty.sort? with
          | some l => some l
          | none =>
            let tys := c.ctx.types.reverse.toArray
            let v := eval ctx.base.globals c.ctx.env ty.term
            typeSort? ctx.base.globals tys v
        let answer := match lvl? with
          | some l => match encodeLevelView? l with
            | some v => Wiz.Elab.mkCon 1 [v]
            | none => Wiz.Elab.mkCon 0 []
          | none => Wiz.Elab.mkCon 0 []
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 2]! answer)
      | 151 =>
        let snap : HostRef.SnapshotRef R :=
          { base := ctx.base, metaState := ctx.metaState }
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! (encodeState snap))
      | 152 => do
        let snap ← decodeState (R := R) fs[modeOff]!
        let ctx' := { ctx with base := snap.base, metaState := snap.metaState }
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 153 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let witness ← decodeTm fs[modeOff + 3]!
        let typeWritten ← decodeBoolArg fs[modeOff + 4]!
        let (err?, ctx') :=
          match declarePartialSigClosed ctx c name ty witness typeWritten "declarePartialSig" with
          | .ok h => (none, h)
          | .error msg => (some (stripErrorPrefix "declarePartialSig: " msg), ctx)
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 5]! (encodeOptString err?))
      | 154 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let body ← decodeTm fs[modeOff + 3]!
        let (err?, ctx') :=
          match declarePartialImplClosed ctx c name ty body "declarePartialImpl" with
          | .ok h => (none, h)
          | .error msg => (some (stripErrorPrefix "declarePartialImpl: " msg), ctx)
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 4]! (encodeOptString err?))
      | 155 => do
        let head ← HostMFfi.decodeString fs[modeOff]!
        let g := ctx.base.globals
        let mut ctors : List String := []
        let mut others : List String := []
        for n in g.order do
          match g.find? n with
          | some d =>
            match declResultHead d.type with
            | some h =>
              if h == head && h != n then
                if d.inline then ctors := List.append ctors [n]
                else others := List.append others [n]
            | none => pure ()
          | none => pure ()
        let names := List.append ctors others
        let answer := Elab.encodeList (names.map Wiz.Elab.encodeString)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff + 1]! answer)
      | 156 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let ty : HostRef.TyRef R ← decodeTy fs[modeOff + 1]!
        unless ctxValid c ty.ctxId do
          .error "Elab.HostM.tySigmaView: the type belongs to a different context"
        unless tyClosedIn c.levels ty do
          .error "Elab.HostM.tySigmaView: open metavariables or universe variables outside the context"
        match ty.term with
        | .sigma x q A B _ =>
          let tyVal := eval ctx.base.globals c.ctx.env A
          let qOpt : Option R := match q with
            | .qlit r => some r
            | _ => none
          let qView : HostRef.QtyRef := match q with
            | .qlit r => if r == 0 then .zero else if r == 1 then .one else .many
            | .var i => .var i
            | _ => .many
          let erased := match q with
            | .qlit r => r == 0
            | _ => false
          let id := ctx.metaState.nextCtxId + 1
          let metaState := { ctx.metaState with nextCtxId := id }
          let c' : HostRef.CtxRef R :=
            { ctx := bindCtxQty c.ctx x tyVal qOpt, id := id, ancestors := c.id :: c.ancestors,
              levels := c.levels, qtys := qView :: c.qtys }
          let dom : HostRef.TyRef R := { term := A, sort? := none, ctxId := c.id }
          let cod : HostRef.TyRef R := { term := B, sort? := none, ctxId := id }
          let view := HostMFfi.mkStruct
            [encodeCtx c, encodeTy dom, Wiz.Elab.encodeString x,
             HostMFfi.encBool erased, encodeCtx c', encodeTy cod]
          runGo cb { ctx with metaState := metaState } code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 1 [view]))
        | _ =>
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 []))
      | 157 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let names ← decodeStringListVal fs[modeOff + 1]!
        let recs ← decodeBoolListVal fs[modeOff + 2]!
        if names.length != recs.length then
          .error "Elab.HostM.registerCoinductive: observation names and flags differ in length"
        else
          let base := { ctx.base with
            coinductives := ctx.base.coinductives ++ [(name, names.zip recs)] }
          runGo cb { ctx with base := base } code formats source mode frames
            (apply code fs[modeOff + 3]! (Wiz.Elab.mkCon 0 []))
      | 158 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let ctors ← decodeStringListVal fs[modeOff + 1]!
        let withIH ← decodeBoolArg fs[modeOff + 2]!
        let sized ← decodeBoolArg fs[modeOff + 3]!
        let nondep ← decodeBoolArg fs[modeOff + 4]!
        let additive ← decodeBoolArg fs[modeOff + 5]!
        let linear ← decodeBoolArg fs[modeOff + 6]!
        let (err?, g') : Option String × Globals R :=
          match mkRecursor ctx.base.globals name ctors withIH sized nondep additive linear with
          | .error msg => (some s!"could not generate the recursor: {msg}", ctx.base.globals)
          | .ok d =>
            match addDeclSorted ctx.base.globals d with
            | .error e =>
              let detail := d.type.pretty [] (some ctx.base.globals)
              if additive then
                (some s!"kernel rejected {d.name}: {e}\n  {detail}", ctx.base.globals)
              else
                (some s!"{kernelRejected d.name e}\n  {detail}", ctx.base.globals)
            | .ok g1 => (none, g1)
        let base := { ctx.base with globals := g' }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 7]! (encodeOptString err?))
      | 159 => do
        let name ← HostMFfi.decodeString fs[modeOff]!
        let base := { ctx.base with globals := dropDecl ctx.base.globals name }
        runGo cb { ctx with base := base } code formats source mode frames
          (apply code fs[modeOff + 1]! (Wiz.Elab.mkCon 0 []))
      | 160 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let stx ← HostMFfi.decodeStx fs[modeOff + 1]!
        match inferTermOpen ctx c stx with
        | .ok (ty, tm, ctx') =>
          let pair := Wiz.Elab.mkCon 0 [encodeTy ty, encodeTm tm]
          runGo cb ctx' code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 0 [pair]))
        | .error e =>
          let msg := stripErrorPrefix "inferTm: " e
          runGo cb ctx code formats source mode frames
            (apply code fs[modeOff + 2]! (Wiz.Elab.mkCon 1 [Wiz.Elab.encodeString msg]))
      | 161 => do
        let answer := Elab.encodeList
          (ctx.base.attrDecls.map fun d => Wiz.Elab.encodeString d.name)
        runGo cb ctx code formats source mode frames
          (apply code fs[modeOff]! answer)
      | 162 => do
        let c ← decodeCtx (R := R) fs[modeOff]!
        let name ← HostMFfi.decodeString fs[modeOff + 1]!
        let ty ← decodeTy fs[modeOff + 2]!
        let val ← decodeTm fs[modeOff + 3]!
        let typeWritten ← decodeBoolArg fs[modeOff + 4]!
        let (err?, ctx') := match declareClosed ctx c name ty (some val) typeWritten "declareDef" with
          | .ok h => (none, h)
          | .error msg => (some (stripErrorPrefix "declareDef: " msg), ctx)
        runGo cb ctx' code formats source mode frames
          (apply code fs[modeOff + 5]! (encodeOptString err?))
      | _ => .error s!"Elab.HostM: unknown request tag {t}"
  | .stuck m => .error s!"Elab.HostM: {m}"
  | _ => .error "Elab.HostM: malformed request chain (not a constructor value)"

/-- The work-loop entry with explicit command callbacks. -/
def runHostMInWith (cb : HostCallbacks R) (ctx : HostEnv R)
    (code : Code) (formats source : RVal) (v : RVal) :
    Except String (RVal × HostEnv R) :=
  runGo cb ctx code formats source 0 [] v

/-- Interpret a `HostMRes` value on the work loop (mode 1); the callee entry. -/
def runHostMResWith (cb : HostCallbacks R) (ctx : HostEnv R)
    (code : Code) (formats source : RVal) (v : RVal) :
    Except String (RVal × HostEnv R) :=
  runGo cb ctx code formats source 1 [] v

/-- The runner for a context that does not supply command elaboration (the test DSL's
expectation handlers): typed command requests fail with named errors. -/
def unavailableCallbacks (R : Type) : HostCallbacks R :=
  { command := fun _ _ => .error "Elab.HostM.elabCommandStx is unavailable in this host context" }

/-- Interpret a `HostM` value from `ctx` on the work loop (mode 0). -/
def runHostMInForTest (ctx : HostEnv R) (code : Code) (formats source : RVal) (v : RVal) :
    Except String (RVal × HostEnv R) :=
  runHostMInWith (unavailableCallbacks R) ctx code formats source v

/-- Interpret a `HostMRes` value on the work loop (mode 1); the callee entry. -/
def runHostMResForTest (ctx : HostEnv R) (code : Code) (formats source : RVal) (v : RVal) :
    Except String (RVal × HostEnv R) :=
  runHostMResWith (unavailableCallbacks R) ctx code formats source v

/-- Interpret a `HostM` value with no elaborator state: the formatter's requests
(`formats`/`source`) and `pure`. A typed request in this mode says it needs the host
state rather than inventing one. -/
def runHostM (R : Type) [QRig R] [DecidableEq R] [ToString R] [QuantitySyntax R]
    (code : Code) (formats source : RVal) (v : RVal) : Except String RVal :=
  match runHostMInWith (unavailableCallbacks R) ({} : HostEnv R) code formats source v with
  | .error e => .error e
  | .ok (r, _) => .ok r

/-- The checked `Option String` a formatter returns. -/
def decodeOptionString (v : RVal) : Except String (Option String) :=
  match v with
  | .obj 0 fs =>
    if fs.isEmpty then .ok none
    else .error s!"Elab.HostM result: Option.none has {fs.size} fields"
  | .obj 1 fs =>
    if fs.size != 1 then .error s!"Elab.HostM result: Option.some has {fs.size} fields"
    else do
      Wiz.HostMFfi.checkString fs[0]!
      match fs[0]!.toString? with
      | some s => .ok (some s)
      | none => .error "Elab.HostM result: Option.some does not hold a String"
  | _ => .error "Elab.HostM result: not an Option"

end HostM

/-- Encode a Wiz `String` as the interpreter's runtime value. -/
def encodeTestString (s : String) : RVal := Wiz.Elab.encodeString s

/-- Encode a `List` as the interpreter's runtime value (nil tag 0, cons tag 1). -/
private def encodeTestList (xs : List RVal) : RVal :=
  xs.foldr (fun x tail => Wiz.RVal.obj 1 #[x, tail]) (Wiz.RVal.obj 0 #[])

/-- The output of a test body, as the `Test.Output` value its expectation receives:
the messages (with `Elab.Severity`) and the `Elab.Decl`s it added. -/
def encodeTestOutput (source : String) (globals : Globals R) (msgs : Array Msg)
    (added : Array Name) : RVal :=
  let sevVal : Severity → RVal
    | .info => Wiz.Elab.mkCon 0 []
    | .warning => Wiz.Elab.mkCon 1 []
    | .error => Wiz.Elab.mkCon 2 []
  let msgVal (m : Msg) : RVal :=
    Wiz.Elab.mkCon 0 [sevVal m.severity, encodeTestString m.text,
      encodeTestString m.code, encodeTestString (m.render source)]
  let declVal (d : Decl R) : RVal :=
    let tyR := Wiz.Elab.mkCon 1 [encodeTestString (d.type.pretty [] (some globals))]
    let lamR := match d.value.map declLeadingLambdas with
      | some n => .obj 1 #[.nat n]
      | none => .obj 0 #[]
    HostMFfi.mkStruct [encodeTestString d.name, encodeTestString (HostM.declKind d), tyR,
      Elab.encodeList (d.levelParams.map encodeTestString),
      HostMFfi.encBool d.typeWritten, lamR]
  let decls := added.toList.filterMap fun n => (globals.find? n).map declVal
  Wiz.Elab.mkCon 0 [encodeTestList (msgs.toList.map msgVal), encodeTestList decls]

/-- Decode a `Test.Result` value: `(verdict, detail)` — `passed`, `failed` or `skipped`. -/
def decodeTestResult (v : RVal) : Except String (String × String) :=
  match v with
  | .obj 0 fs =>
    if fs.isEmpty then .ok ("passed", "") else .error "Test.Result.passed: malformed"
  | .obj 1 fs =>
    if fs.size != 1 then .error "Test.Result.failed: malformed"
    else do
      let d ← HostMFfi.decodeString fs[0]!
      pure ("failed", d)
  | .obj 2 fs =>
    if fs.size != 1 then .error "Test.Result.skipped: malformed"
    else do
      let d ← HostMFfi.decodeString fs[0]!
      pure ("skipped", d)
  | .stuck m => .ok ("failed", s!"the test handler did not finish: {m}")
  | _ => .error "test handler returned a malformed Test.Result"

/-- Elaborate the expectation term (a `Test.Output → Elab.HostM Test.Result`
function), erase and run it, apply it to the captured output, and interpret the
resulting `Elab.HostM` action with the existing host query interface. The term is
elaborated in the environment after the test body, so it can name declarations the
body made. -/
def runTestHandler (s : CommandState R) (handlerStx : Syntax) (output : RVal) :
    Except String (String × String) :=
  let elaborated := (runElabH (macros := s.macros) (builtins := s.builtins)
    (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs)
    (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode)
    (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals do
      let (t, _) ← Elab.infer {} handlerStx
      solveSortConstraints
      let t ← zonk 0 t
      ensureNoMVars t handlerStx.info
      pure t).1
  match elaborated with
  | .error e => .error e.msg
  | .ok t =>
    let t := if t.hasHole then (Mark.infer { globals := s.globals, sortsOnly := true } t).1 else t
    let ctx : Ctx R := { globals := s.globals, proof := true }
    let compiled : TCM (Code × ETerm × List (Name × String)) := do
      let ty ← (inferTermType ctx t).mapError TypeError.other
      let e ← eraseTop ctx t ty
      let (code, failed) ← compileReachableE s.globals s.builtins (e.globals.toList) (externImpls := false)
      pure (code, e, failed)
    match compiled with
    | .error err => .error s!"cannot run the test handler: {err}"
    | .ok (_, _, (n, err) :: _) => .error s!"cannot erase {n}: {err}"
    | .ok (code, e, []) =>
      let fn := run code [] e
      let hostM := apply code fn output
      match HostM.runHostMInForTest (R := R) { base := s.toCommandEnv } code (Wiz.Elab.mkCon 0 [])
          (HostMFfi.encodeSource s.source) hostM with
      | .error e => .error e
      | .ok (res, _) => decodeTestResult res

/-- (13m) The end of an imported module: `inner` is the state after it, `outer` the
importer's before the `import`. The module's `local` notation is dropped: its parsers
(and categories), the macro rules and macros of its kinds, and its `local` macro rules
and registrations; tokens no remaining parser mentions are no longer reserved. Kind
names stay taken, so a later notation gets a new kind and none of the dropped rules. -/
def CommandState.endModule (inner outer : CommandState R) : CommandState R :=
  let kinds := inner.localKinds.take (inner.localKinds.length - outer.localKinds.length)
  let cats := inner.localCats.take (inner.localCats.length - outer.localCats.length)
  let rules := inner.localRules.take (inner.localRules.length - outer.localRules.length)
  let procs := inner.localProcs.take (inner.localProcs.length - outer.localProcs.length)
  let insts := inner.localInsts.take (inner.localInsts.length - outer.localInsts.length)
  let simps := inner.localSimps.take (inner.localSimps.length - outer.localSimps.length)
  let telabs := inner.localTermElabs.take (inner.localTermElabs.length - outer.localTermElabs.length)
  let tacs := inner.localTactics.take (inner.localTactics.length - outer.localTactics.length)
  let pps := inner.localPP.take (inner.localPP.length - outer.localPP.length)
  let useIxs := inner.localAttrUses.take (inner.localAttrUses.length - outer.localAttrUses.length)
  let regAttrs := inner.localAttrDecls.take (inner.localAttrDecls.length - outer.localAttrDecls.length)
  let regOpts := inner.localOptDecls.take (inner.localOptDecls.length - outer.localOptDecls.length)
  -- (positions are numbered from the oldest, as `local` recorded them)
  let atFromOldest {α : Type} (xs : List α) (i : Nat) : Option α := (xs.reverse.drop i).head?
  let dropAt {α : Type} (xs : List α) (dropped : List Nat) : List α :=
    let n := xs.length
    (xs.zipIdx.filter fun (_, i) => !dropped.contains (n - 1 - i)).map (·.1)
  -- (an application of a locally registered attribute ends with the registration)
  let localAttrNames := regAttrs.filterMap fun i => (atFromOldest inner.attrDecls i).map (·.name)
  -- (11r) `set_option pp.…` is the module's own; (13t) so are its namespaces and opens;
  -- (TT-04) so is anything `local` registered
  let g2 : PPTable := { inner.globals.pp with useNotation := outer.globals.pp.useNotation }
  let g1 : Globals R := { inner.globals with pp := g2, namespacePrefix := outer.globals.namespacePrefix, opens := outer.globals.opens, aliases := outer.globals.aliases }
  let reset := { inner with source := outer.source,
                            localKinds := outer.localKinds, localCats := outer.localCats,
                            localRules := outer.localRules, localProcs := outer.localProcs,
                            localInsts := outer.localInsts, localSimps := outer.localSimps,
                            localTermElabs := outer.localTermElabs, localTactics := outer.localTactics,
                            localPP := outer.localPP,
                            localAttrUses := outer.localAttrUses,
                            localAttrDecls := outer.localAttrDecls,
                            localOptDecls := outer.localOptDecls,
                            attrDecls := dropAt inner.attrDecls regAttrs,
                            optDecls := dropAt inner.optDecls regOpts,
                            attrUses := (dropAt inner.attrUses useIxs).filter
                              fun (a, _, _) => !localAttrNames.contains a,
                            optValues := outer.optValues,
                            -- (test) a module's test cases are the module's (`test.runner`
                            -- is off there unless it sets it); not the importer's summary
                            testPassed := outer.testPassed,
                            testFailed := outer.testFailed,
                            testSkipped := outer.testSkipped,
                            -- (import header) the importer's header is not the module's
                            headerDone := outer.headerDone,
                            nsStack := outer.nsStack,
                            -- (lint) the driver's configuration and its import facts belong
                            -- to the importer, not the module: an isolated (cached) module
                            -- state must not clear the consumer's enabled sets, sources or
                            -- accumulated imports/effects
                            lintEnabled := outer.lintEnabled,
                            lintPath := outer.lintPath,
                            lintPublicRoots := outer.lintPublicRoots,
                            lintRules := outer.lintRules,
                            lintImports := outer.lintImports,
                            lintEffectful := outer.lintEffectful,
                            lintPackageSets := outer.lintPackageSets,
                            lintSets := outer.lintSets,
                            lintSetDecl := outer.lintSetDecl,
                            globals := g1 }
  -- (11w) a `local instance` is found only in its module (its definition stays: a name)
  let reset := if insts.isEmpty then reset else
    { reset with instances := (reset.instances.zipIdx.filter fun (_, i) => !insts.contains i).map (·.1) }
  if kinds.isEmpty && cats.isEmpty && rules.isEmpty && procs.isEmpty && pps.isEmpty && simps.isEmpty &&
      telabs.isEmpty && tacs.isEmpty &&
      useIxs.isEmpty && regAttrs.isEmpty && regOpts.isEmpty then reset else
  let t := inner.tables
  let cats' := t.cats.fold (init := ({} : Std.HashMap Name Category)) fun acc c cat =>
    if cats.contains c then acc else
    acc.insert c { leading := cat.leading.filter (!kinds.contains ·.kind),
                   trailing := cat.trailing.filter (!kinds.contains ·.kind) }
  let used : Std.HashSet String := cats'.fold (init := {}) fun acc _ cat =>
    let acc := cat.leading.foldl (fun acc lp => lp.p.tokens.foldl (·.insert ·) acc) acc
    cat.trailing.foldl (fun acc tp => tp.p.tokens.foldl (·.insert ·) acc) acc
  -- (entries numbered from the oldest, as `local` recorded them)
  let keep {α : Type} (key : α → Name) (xs : List α) (dropped : List Nat) : List α :=
    let n := xs.length
    (xs.zipIdx.filter fun (x, i) => !kinds.contains (key x) && !dropped.contains (n - 1 - i)).map (·.1)
  -- (the same drop, by position only: `termElabs` and `tactics` have no kind to key on that
  -- would not also drop a global registration of the same kind)
  let keepPos {α : Type} (xs : List α) (dropped : List Nat) : List α :=
    let n := xs.length
    (xs.zipIdx.filter fun (_, i) => !dropped.contains (n - 1 - i)).map (·.1)
  -- `tokenMap` is `tokens`' membership index; filtering one without rebuilding the other
  -- leaves a dropped token "known" to `addTokens`, which then never re-adds it to
  -- `tokens`. The importer of a module with a `local` notation then cannot use its own
  -- `infixr " & "` (`unexpected character '&'`, `=language`).
  let tokens := t.tokens.filter used.contains
  let tokenMap := tokens.foldl (fun (m : Std.HashMap String Unit) tok => m.insert tok ()) {}
  let s' := { reset with
    tables := { t with cats := cats', tokens, tokenMap }
    macros := keep (·.kind) inner.macros rules
    procMacros := keep (·.1) inner.procMacros procs
    tactics := (keepPos inner.tactics tacs).filter (!kinds.contains ·.1)
    termElabs := keepPos inner.termElabs telabs
    simpLemmas := keep (·.name) inner.simpLemmas simps
    cmdMacros := inner.cmdMacros.filter (!kinds.contains ·.1)
    ppUser := keep (·.head) inner.ppUser pps }
  s'.refreshPP

/-- (include-str) Replace every `include_str "rel"` in `cmd` by the string literal of the
file's contents (`s.includes`, filled by the command line), so that elaboration never
reads a file and macros stay pure. A file that can't be used becomes an empty literal and
an error at the include, in the command's messages. A path a macro makes during
elaboration is not found here: only paths written literally in the source (at a command
boundary) are resolved. -/
partial def resolveIncludes (s : CommandState R) (cmd : Syntax) : Syntax × Array Msg :=
  go cmd #[]
where
  go (stx : Syntax) (msgs : Array Msg) : Syntax × Array Msg :=
    if stx.isOfKind "term.includeStr" then
      let pathStx := stx.getArg 1
      let rel := (pathStx.getStr?).getD ""
      let lit (text : String) : Syntax :=
        Syntax.node stx.info "term.str" #[Syntax.node pathStx.info "str" #[Syntax.atom pathStx.info text]]
      match s.includes with
      | none =>
        let msg : Msg := { info := pathStx.info, severity := .error,
                           text := "include_str: the file was not read (this frontend has no include table; the wiz command line reads it relative to the .wiz file)" }
        (lit "", msgs.push msg)
      | some resolve =>
        match resolve s.module rel with
        | .ok text => (lit text, msgs)
        | .error e =>
          let msg : Msg := { info := pathStx.info, severity := .error, text := e }
          (lit "", msgs.push msg)
    else match stx with
      | .node info k args =>
        let (args', msgs) := args.foldl (init := (#[], msgs)) fun (acc : Array Syntax × Array Msg) a =>
          let (a', msgs) := go a acc.2
          (acc.1.push a', msgs)
        (.node info k args', msgs)
      | stx => (stx, msgs)

/-- (13v) The declaration name a command writes in its name position (the first one for
`mutual`, whose members are checked when each is elaborated). -/
partial def cmdDeclName? (cmd : Syntax) : Option Name :=
  match cmd.kind with
  | "command.def" | "command.defEqns" | "command.axiom" | "command.glue"
  | "command.foreignType" | "command.inductive" | "command.structure"
  | "command.class" | "command.coinductive" => (cmd.getArg 1).getId?
  | "command.extern" | "command.cStruct" => (cmd.getArg 3).getId?
  | "command.instance" =>
    let stx := cmd.getArg 2
    match stx.getId? with
    | some n => some n
    | none => (stx.args[0]?).bind fun x => x.getId?
  | "command.private" | "command.sealed" | "command.local" => cmdDeclName? (cmd.getArg 1)
  | "command.partial" => cmdDeclName? (cmd.getArg 2)
  | _ => none

/-- (13t) Prefix the name a declaration command declares with the current namespace, so
that `def bar` in `namespace Foo` is the global `Foo.bar`. The command's syntax is
rewritten once, where the command is elaborated (`Frontend.step`, `elabExpansion`); the
recursive `elabCommand` calls of `private`, `partial`, `mutual`, … then see the full name,
and references to `bar` in the body resolve through `Globals.namespacePrefix`
(`Globals.resolveName`). A written `__root__.` escape resets the prefix (13v). Commands
that declare no name (`open`, `end`, `#check`, …) are unchanged; a command that declares
several names has one in the position handled here (`mutual` recurses into its members). -/
partial def prefixDeclName (p : Name) (cmd : Syntax) : Syntax :=
  let prefixed (n : Name) : Name :=
    if n == rootEscape then n
    else if n.startsWith (rootEscape ++ ".") then
      (n.drop (rootEscape.length + 1)).toString
    else if (n.splitOn rootEscape).length > 1 then n
    -- A written name already under this module's prefix is the prefixed name: `def
    -- Args.Flag` in module `Args` must stay `Args.Flag`, not become `Args.Args.Flag`.
    else if n.startsWith (p ++ ".") then n
    -- the driver's entry names stay bare: `main` is the program entry (looked up
    -- unqualified in the target file) and `package` is a grail build file's entry; no
    -- module path applies to either (see `wizdecls.ENTRY_NAMES` for the scanner's half)
    else if n == "main" || n == "package" then n
    -- a module's *principal* declaration keeps the bare name: a type named like the
    -- module's leaf (`lib/BitVec.wiz`'s `BitVec`, `lib/Data/PMap.wiz`'s `PMap`) or like the
    -- whole module path (`Scry.CstStore`) would otherwise become `M.M`; renaming `Int` to
    -- `Int.Int` is not a migration, so the name is the rule (the plan's principal class)
    else if n == p || (match (p.splitOn ".").reverse with | last :: _ => n == last | [] => false) then n
    else if p.isEmpty then n else p ++ "." ++ n
  let namedAt (i : Nat) : Syntax :=
    match (cmd.getArg i).getId? with
    | some n => Syntax.ident (cmd.getArg i).info (prefixed n)
    | none => cmd.getArg i
  -- an optional name: the `null` node `optional ident` makes, bare ident, or nothing
  let optIdent (stx : Syntax) : Syntax :=
    match stx.getId? with
    | some n => Syntax.ident stx.info (prefixed n)
    | none => match stx.args[0]? with
      | some x => match x.getId? with
        | some n => stx.setArg 0 (Syntax.ident x.info (prefixed n))
        | none => stx
      | none => stx
  match cmd.kind with
  | "command.def" | "command.defEqns" | "command.axiom" | "command.glue"
  | "command.foreignType" => cmd.setArg 1 (namedAt 1)
  | "command.inductive" | "command.structure" | "command.class" | "command.coinductive" =>
    -- the type's own name, written unqualified in its fields (`| mk : T → T`), is the
    -- prefixed one: the elaborator binds `N.T`, not `T`, while checking them. A
    -- root-escaped type (`inductive __root__.Bool`) keeps the root name in them too:
    -- `short?` has the escape stripped, so `prefixed` alone would put the module back.
    let written? := (cmd.getArg 1).getId?
    let rooted := written?.any fun n => n.startsWith (rootEscape ++ ".")
    let short? := written?.map stripRootEscape
    let atRoot (n : Name) : Name := if rooted then n else prefixed n
    let cmd := cmd.setArg 1 (namedAt 1)
    match short? with
    | some sh => cmd.renameIdents fun n =>
        if n == sh then some (atRoot sh)
        else if n.startsWith (sh ++ ".") then some (atRoot n)
        else none
    | none => cmd
  | "command.extern" | "command.cStruct" => cmd.setArg 3 (namedAt 3)
  | "command.instance" => cmd.setArg 2 (optIdent (cmd.getArg 2))
  | "command.partial" => cmd.setArg 2 (prefixDeclName p (cmd.getArg 2))
  | "command.private" | "command.sealed" | "command.local" =>
    cmd.setArg 1 (prefixDeclName p (cmd.getArg 1))
  | "command.mutual" =>
    let body := cmd.getArg 1
    let members := body.args.map (prefixDeclName p)
    -- the block's type names, as written (`A`, `B`): a member refers to the others
    -- unqualified (`| mk : B → A`), and the elaborator binds them as `N.A`, `N.B`
    -- a root-escaped member's references stay root too (see the inductive branch)
    let typeShorts := body.args.filterMap fun d =>
      let d := if d.isOfKind "command.private" then d.getArg 1 else d
      if ["command.inductive", "command.structure", "command.class", "command.coinductive"].contains d.kind then
        (d.getArg 1).getId?.map fun n => (stripRootEscape n, n.startsWith (rootEscape ++ ".")) else none
    let rewrite (c : Syntax) : Syntax := c.renameIdents fun n =>
      typeShorts.findSome? fun (sh, rooted) =>
        if n == sh then some (if rooted then sh else prefixed sh)
        else if n.startsWith (sh ++ ".") then some (if rooted then n else prefixed n)
        else none
    cmd.setArg 1 (.node body.info body.kind (members.map rewrite))
  | _ => cmd

/-- (13t) Start elaborating a module: its `namespace`s and `open`s are its own (a file's
`open` does not reach the modules it imports). -/
def CommandState.atModuleStart (s : CommandState R) : CommandState R :=
  -- (13t) stage 3: a module's default namespace is its path (`Module.nameOf`). The
  -- model is total: every elaboration of a named module uses it, so the in-process
  -- frontend, the CLI and the cache cannot disagree (the `""` main file has no path).
  let p := s.module
  { s with globals := { s.globals with namespacePrefix := p, opens := [], aliases := [] },
           nsStack := [] }

/-- (13t) A file must close every `namespace` it opens: report each unclosed one at the
line of its `namespace` (the error belongs there, not at the end of the file). -/
def CommandState.checkUnclosedNamespaces (s : CommandState R) : CommandState R :=
  if s.nsStack.isEmpty then s else
  { s with nsStack := [], messages := s.messages ++ s.nsStack.reverse.toArray.map fun (n, info, _, _) =>
      let shown := if n.isEmpty then rootEscape else n
      let short := if n.isEmpty then rootEscape else (n.splitOn ".").getLast!
      { info, severity := .error, code := ErrorCode.unclosedNamespace
        text := s!"namespace {shown} is not closed: add `end` (or `end {short}`)" } }

/-! ## (mutual) The group structural check -/

/-- (mutual) The outcome of the first version of the group structural check.
`notApplicable`: the group's shape is outside this version (not equation-style, a
column other than the first, an `@` call, …); the caller keeps the current partial
path. -/
private inductive MutualCheck where
  | notApplicable
  | ok
  | failed (msg : String)

/-- (mutual) The number of leading explicit `→`s in a type written with arrows. Any
other leading form (a `∀`/implicit binder, a plain type) gives `none`, so that the
call's argument positions are known exactly. -/
private partial def arrowCount : Syntax → Option Nat
  | .node _ "term.arrow" as => match as[2]? with
    | some b => (arrowCount b).map (· + 1)
    | none => none
  | .node _ "term.paren" as => match as[1]? with
    | some b => arrowCount b
    | none => none
  | _ => some 0

/-- (mutual) The variables of a right-hand side that are structurally smaller than the
clause's matched structural argument: the clause pattern's fields, plus the fields of a
`match` whose scrutinee is already one of them (a nested match on a smaller value). -/
private partial def smallerVars (g : Globals R) (small : List Name) (stx : Syntax) : List Name :=
  match stx with
  | .node _ k as =>
    let small :=
      if k == "term.match" && as.size >= 4 then
        let scruts := (as[1]!).args.filter (!· matches .atom ..)
        let onSmall := scruts.size == 1 &&
          (scruts[0]!.isOfKind "term.ident" &&
            (match (scruts[0]!.getArg 0).getId? with
             | some x => small.contains x
             | none => false))
        if onSmall then
          (as[3]!).args.toList.flatMap (fun a =>
            (a.getArg 1).args.toList.flatMap (fun p => patBoundNames g p)) ++ small
        else small
      else small
    as.foldl (fun acc s => smallerVars g acc s) small
  | _ => small

/-- (mutual) The calls to a member of `group` in a right-hand side: the member and the
application's explicit arguments. `none` for an `@f` call to a member: the check does
not know which arguments are implicit there, so the group is left to the partial path
rather than accepting an unchecked call. -/
private partial def memberCallsIn (group : List Name) (stx : Syntax) :
    Option (List (Name × Array Syntax)) :=
  match stx with
  | .node _ k as =>
    let here : Option (List (Name × Array Syntax)) :=
      if k == "term.app" && as.size == 2 then
        if as[0]!.isOfKind "term.ident" then
          match (as[0]!.getArg 0).getId? with
          | some n => some (if group.contains n then [(n, (as[1]!).args)] else [])
          | none => some []
        else if as[0]!.isOfKind "term.explicit" && (as[0]!.getArg 1).isOfKind "term.ident" then
          let n := (as[0]!.getArg 1).getId?.getD ""
          if group.contains n then none else some []
        else some []
      else some []
    match here with
    | none => none
    | some hs => do
      let rest ← as.toList.mapM (fun s => memberCallsIn group s)
      pure (hs ++ rest.flatten)
  | _ => some []

/-- (mutual) The head constant of a type syntax: `Nat` from `Nat`, `Nat` from
`Nat → Nat` and `List` from `List α`; `none` for anything else. It qualifies a dotted
constructor in a recursive call's argument (`.succ n` is `Nat.succ`). -/
private partial def typeHead : Syntax → Option Name
  | .node _ "term.paren" as => match as[1]? with
    | some b => typeHead b
    | none => none
  | .node _ "term.arrow" as => match as[0]? with
    | some b => typeHead b
    | none => none
  | .node _ "term.app" as => match as[0]? with
    | some b => typeHead b
    | none => none
  | .node _ "term.ident" as => (as[0]?).bind Syntax.getId?
  | _ => none

/-- (mutual) The first version of the mutual termination check. It applies when every
plain member is an equation-style definition (`def f : … | …`) whose matched arguments
are the type's leading explicit arrows and whose structural column is the first; then
every call to a plain member must pass, at the callee's first matched argument, a
variable that is structurally smaller in the caller (a field of the caller's first
pattern, or a field of a nested `match` on one). A group that passes is structurally
terminating. `notApplicable` for any other shape; the caller keeps the current partial
path, so this version can only reject groups it fully understands. -/
private def checkMutualGroup (g : Globals R) (defs : Array Syntax) : MutualCheck := Id.run do
  let patsOf (a : Syntax) : List Syntax :=
    (a.getArg 1).args.filter (!· matches .atom ..) |>.toList
  let mut infos : List (Name × Nat × Option Name × List (List Syntax × Syntax)) := []
  for d in defs do
    if !d.isOfKind "command.defEqns" then return .notApplicable
    let name := ((d.getArg 1).getId?).getD "_"
    let binders := (d.getArg 3).args.flatMap binderViews
    unless binders.all (·.bi == .default) do return .notApplicable
    let some nArrows := arrowCount ((d.getArg 4).getArg 1) | return .notApplicable
    let alts := (d.getArg 5).args
    if alts.isEmpty then return .notApplicable
    let cls := alts.toList.map (fun a => (patsOf a, a.getArg 3))
    if cls.any (fun (ps, _) => ps.length != nArrows) then return .notApplicable
    let some first := cls.head? | return .notApplicable
    -- the structural column is the first argument the first clause matches
    let pos := (first.1.findIdx? (patIsCtor g)).getD 0
    if pos != 0 then return .notApplicable
    -- the structural argument's type head, for qualifying a dotted constructor
    let domHead := typeHead ((d.getArg 4).getArg 1)
    infos := infos ++ [(name, binders.size, domHead, cls)]  -- complexity: ok (one entry per clause)
  let group := infos.map (·.1)
  for (name, nParams, _, cls) in infos do
    for (pats, rhs) in cls do
      let some p0 := pats[0]? | return .notApplicable
      let small := smallerVars g (patBoundNames g p0) rhs
      let some calls ← memberCallsIn group rhs | return .notApplicable
      for (m, args) in calls do
        let some (_, mParams, mDom, _) := infos.find? (fun i => i.1 == m) | continue
        let some a := args[mParams]? | return .failed s!"mutual structural recursion: the call to {m} in {name} does not pass its first argument"
        let a := if a.isOfKind "term.paren" then a.getArg 1 else a
        let isSmall := a.isOfKind "term.ident" && (match (a.getArg 0).getId? with
          | some y => small.contains y
          | none => false)
        if !isSmall then
          -- an application the check cannot see through (`kid s 0`, `spList ks`: a
          -- function of a field) is not a proof of non-decrease: leave the group to the
          -- partial path, which the comment on this function promises. A constructor
          -- application (`N.s m`) is provably not smaller, and stays an error.
          let head? : Option Name :=
            if a.isOfKind "term.app" then
              if (a.getArg 0).isOfKind "term.ident" then ((a.getArg 0).getArg 0).getId?
              else if (a.getArg 0).isOfKind "term.dotIdent" then ((a.getArg 0).getArg 1).getId?
              else none
            else none
          match head? with
          | some h =>
            -- `.succ n` at a `Nat` column is `Nat.succ`: qualify a dotted head with
            -- the callee's structural type
            let h := if (a.getArg 0).isOfKind "term.dotIdent" then
                match mDom with
                | some T => T ++ "." ++ h
                | none => h
              else h
            if (ctorInfo? g h).isSome then
              return .failed s!"mutual structural recursion: the call to {m} in {name} passes {a.reprint}, which is a constructor applied to a field, not a smaller field\n  (a mutual block is checked like a `def`: a recursive call must be on a field of the matched constructor; for any other recursion, mark the member `partial def`)"
            else return .notApplicable
          | none =>
            if a.isOfKind "term.app" then return .notApplicable
            else return .failed s!"mutual structural recursion: the call to {m} in {name} passes {a.reprint}, which is not a field of the matched argument\n  (a mutual block is checked like a `def`: a recursive call must be on a field of the matched constructor; for any other recursion, mark the member `partial def`)"
  return .ok

/-- Elaborate one command, updating the state and adding messages. -/
partial def elabCommand (cmd : Syntax) : StateM (CommandState R) Unit := do
  -- (13v) `__root__` is a leading segment only: a declaration named exactly `__root__`,
  -- or one with `__root__` anywhere else in the name, is an error
  if let some n := cmdDeclName? cmd then
    if n == rootEscape || ((n.splitOn ".").drop 1).contains rootEscape then
      let text := s!"`__root__` is only meaningful as the first segment of a name ('{n}')"
      modify fun s => { s with messages := s.messages.push { info := cmd.info, severity := .error, code := ErrorCode.rootName, text } }
      return
  -- (13b) privacy is per module: the globals know which one is being elaborated
  modify fun s => if s.globals.module == s.module then s else { s with globals := { s.globals with module := s.module } }
  let s ← get
  -- (include-str) the driver read the `include_str` files: substitute their contents here,
  -- at the command boundary, so that no elaborator or macro ever reads a file
  let (cmd, includeMsgs) := resolveIncludes s cmd
  unless includeMsgs.isEmpty do
    modify fun s => { s with messages := s.messages ++ includeMsgs }
  let report (sev : Severity) (info : SourceInfo) (text : String) : StateM (CommandState R) Unit :=
    modify fun s => { s with messages := s.messages.push { info, severity := sev, text } }
  -- an error with a code (`ErrorCode`)
  let reportC (info : SourceInfo) (text code : String) : StateM (CommandState R) Unit :=
    modify fun s => { s with messages := s.messages.push { info, severity := .error, text, code } }
  -- the kernel's error, for the declaration `name`
  let reportKernel (info : SourceInfo) (name : Name) (e : TypeError) (extra : String := "") : StateM (CommandState R) Unit :=
    reportC info (kernelRejected name e ++ extra) (kernelRejectedCode e)
  -- a second declaration of a name (code `duplicate-declaration`: an import reports it as it is)
  let reportDup (info : SourceInfo) (n : Name) : StateM (CommandState R) Unit :=
    modify fun s => { s with messages := s.messages.push { info, severity := .error, text := s.alreadyDeclared n,
                                                           code := "duplicate-declaration" } }
  let reportErr (e : ElabError R) : StateM (CommandState R) Unit :=
    modify fun s =>
      -- an unknown identifier: the names close to it (computed here, not where it is
      -- thrown: elaboration may throw and catch many on its way)
      let hint := if e.code != "unknown-identifier" then "" else
        match e.state?.bind fun st => st.infos.findRev? (· matches .done (.unknownIdent ..)) with
        | some (.done (.unknownIdent _ x locals)) =>
          let h := didYouMean s.globals x locals
          -- a name of the Prelude, which this file doesn't import
          let inPrelude := !s.imported.contains "Prelude" && s.module != "Prelude" &&
            match s.loader "Prelude" with
            | some src => ["def", "inductive", "structure", "class", "axiom"].any fun k =>
                (src.splitOn s!"\n{k} {x} ").length > 1 || (src.splitOn s!"\n{k} {x}.\{").length > 1 ||
                (src.splitOn s!"\n{k} {x}\n").length > 1
            -- (`wiz check` loads only the modules the file imports: the best-known names)
            | none => ["Nat", "Bool", "List", "Option", "String", "Char", "Except", "Monad",
                       "Add", "Sub", "Mul", "OfNat", "Syntax", "Tactic"].contains x
          if h.isEmpty && inPrelude then s!"; {x} is defined in the Prelude: add `import Prelude`"
          else h
        | _ => ""
      { s with messages := s.messages.push { info := e.info, severity := .error, text := e.msg ++ hint,
                                             code := ErrorCode.reported e.code } }
  -- the info tree of a declaration; its `trace`s become info messages
  let addInfos (is : Array (Info R)) : StateM (CommandState R) Unit :=
    unless is.isEmpty do modify fun s =>
      -- (`trace`s become info messages, and (7e) `warning`s warnings; the warnings stay in
      -- the tree too)
      let msgs := is.filterMap fun
        | .trace info text => some { info, severity := .info, text }
        | .warning info text => some { info, severity := .warning, text }
        | _ => none
      if msgs.isEmpty then { s with infos := s.infos ++ is }
      else { s with infos := s.infos ++ is.filter (!· matches .trace ..), messages := s.messages ++ msgs }
  -- the finalizer of a foreign pointer type (for a foreign function's result)
  let finOf (t : Term R) : String := match (Term.spine t).1 with
    | .const n _ => ((s.foreignTypes.find? (·.1 == n)).map (·.2)).getD ""
    | _ => ""
  let ffiCallSig (ty : Term R) : Option RVal.CallbackSig :=
    HostM.ffiCallSigOf s.globals s.foreignTypes ty
  -- (9i) the C struct a Wiz structure stands for (`c_struct`), as a marshalling kind
  let structKind? (n : Name) : Option RVal.FKind :=
    (s.builtins.find? fun (k, x) => x == n && k.startsWith "cstruct:").bind fun (k, _) =>
      (RVal.FKind.parseOne (k.drop 8).toString.toList).map (·.1)
  -- (HD8) the code of the registered macros, tactics, derivers and term elaborators
  let remakeMetaCode : StateM (CommandState R) Unit := modify fun s =>
    let more := s.termElabs.map (·.2) ++
      (if s.cmdMacros.isEmpty && s.derivers.isEmpty then []
       else "CommandMacro.run" :: (s.cmdMacros ++ s.derivers).map (·.2))
    { s with metaCode := mkMetaCode s.globals s.builtins s.procMacros s.tactics more }
  let metaCodeFor (f : Name) (runner : Name := "CommandMacro.run") : Except String Code := match s.metaCode.get with
    | .ok c => if c.contains f && c.contains runner then .ok c
      else (compileReachable s.globals s.builtins [f, runner] (externImpls := false)).mapError (s!"cannot compile {f}: {·}")
    | .error e => .error e
  -- elaborate the commands a command macro or deriver produced
  let elabExpansion (what : String) (r : Array String × Except String (Array Syntax × Nat)) (info : SourceInfo) :
      StateM (CommandState R) Unit := do
    for t in r.1 do report .info info t
    match r.2 with
    | .error e => report .error info s!"{what}: {e}"
    | .ok (cmds, next) =>
      modify fun s => { s with nextScope := next }
      let st ← get
      for c in cmds do
        elabCommand (prefixDeclName st.globals.namespacePrefix c)
  -- `deriving C` for the type `T`: run `C`'s deriver
  let derive (C T : Name) (info : SourceInfo) : StateM (CommandState R) Unit := do
    let s ← get
    -- (issue #252) a proposition is not data: proofs are erased and all proofs of it are
    -- equal, so equality and printing would be meaningless
    let isProp := match (s.globals.find? T).map (fun d => (peelPis d.type).2) with
      | some (.sort l) => l.isZero
      | _ => false
    if isProp && (C == "Text.BEq" || C == "Text.Repr") then
      report .error info s!"cannot derive {C} for the inductive proposition {T}: \
a proposition is not data (proofs are erased and all its proofs are definitionally equal)"
    else match s.derivers.lookup C with
    | none => report .error info s!"no deriver for {C} (register one with `attribute [deriver {C}] f`)"
    | some f =>
      let r := match metaCodeFor f with
        | .ok code => Elab.runDeriver code f T info s.nextScope (macroEnv s.globals)
        | .error e => (#[], .error e)
      elabExpansion s!"deriving {C} for {T}" r info
  let derivingClause (stx : Syntax) (T : Name) : StateM (CommandState R) Unit := do
    unless stx.isNone do
      for c in (stx.getArg 1).args do
        if let some C := c.getId? then derive C T c.info
  let addDeclChecked (name : Name) (levelParams : List Name) (ty : Term R) (val : Option (Term R))
      (impl : Option (Term R) := none) (typeWritten : Bool := false) := do
    match addDeclSorted s.globals { name, levelParams, type := ty, value := val, impl, typeWritten } with
    | .ok g => modify fun s => { s with globals := g }
    | .error e =>
      -- the implementation (a recursive definition's equations compiled a second time,
      -- `elabDefEqns`) is the elaborator's own: if only it fails, the bug is ours
      let ours := impl.isSome &&
        (addDeclSorted s.globals { name, levelParams, type := ty, value := val, typeWritten }) matches .ok _
      -- ...except a quantity error. The definition is checked through the eliminator, whose
      -- recursive results need none of the arguments, while the implementation calls
      -- itself, passing them: a parameter at ω (a data implicit's default, rule (b)) given a
      -- variable the match binds at 0 (an erased constructor field) is the user's error,
      -- reported at that parameter's binder.
      let qtyErr := kernelRejectedCode e == ErrorCode.quantity
      if ours && qtyErr then
        let cands := dataImplicits ty
        let bv? := (implicitBinderViews cmd).find? fun b => b.qty.isNone && cands.contains b.name
        let hint := match bv? with
          | some b =>
            s!"\n  in a recursive call of {name}: its implicit parameter {b.name} has the default quantity ω " ++
            s!"of a data implicit, but the call passes it a value the match binds at quantity 0 (an erased " ++
            s!"constructor field such as `\{0 n : Nat}`); write `\{0 {b.name} : …}` if {b.name} is only needed in types"
          | none =>
            s!"\n  in a recursive call of {name}: an argument is passed at a higher quantity than the match binds " ++
            "it at (an erased constructor field is bound at quantity 0)"
        reportC ((bv?.map (·.info)).getD cmd.info) (kernelRejected name e ++ hint) (kernelRejectedCode e)
      else
        reportKernel cmd.info name e (if ours then
          "\n(the definition itself checks: this is a bug in Wiz's compilation of recursive definitions, not in your code; please report it)" else "")
  -- (import header) `import` is parsed only at the top level, before every other command
  -- (`Wiz.Frontend.Parse.parseCommand`, `Builtin.importDescr`); it is not a rule of the
  -- extensible `command` category, so `syntax`/`macro_rules` cannot write it. A node of
  -- this kind that still reaches the elaborator was built by a command macro (`Macro`
  -- output) or hand-built: reject it here, the second half of the extension-proofing.
  if cmd.isOfKind "command.import" || cmd.isOfKind "command.openImport" then
    reportC cmd.info "`import` is only allowed at the top level of a file, before every other command (a command macro cannot produce one)" ErrorCode.importOrder
    return
  -- the wrapper commands parse an `import` only to report which one contains it
  let rejectImportIn (what : String) (inner : Syntax) : StateM (CommandState R) Bool := do
    if inner.isOfKind "command.import" || inner.isOfKind "command.openImport" then
      reportC inner.info s!"`import` is not allowed inside {what}: imports go at the top level of a file, before every other command" ErrorCode.importOrder
      pure true
    else pure false
  match cmd.kind with
  | "command.namespace" =>
    -- (13t) `namespace Foo`: declarations from here to the matching `end` are `Foo.x`
    -- (nested: `A.B.x`). A namespace is only a prefix, not a privacy boundary.
    -- (13v) `namespace __root__` opens the root (an empty prefix) and
    -- `namespace __root__.X` opens the root-level `X`, for a file that must stay global.
    let n := ((cmd.getArg 1).getId?).getD "_"
    let p := s.globals.namespacePrefix
    let full := namespaceTarget p n
    -- (13t) the block's `open`s start from what the enclosing block has: `end` restores
    -- them, so an `open` inside the body does not outlive it
    modify fun s => { s with nsStack := (full, cmd.info, s.globals.opens, s.globals.aliases) :: s.nsStack,
                             globals := { s.globals with namespacePrefix := full } }
  | "command.end" =>
    -- (13t) `end` closes the innermost `namespace`; `end Foo` must name it (its last
    -- component, or its full name)
    let given? := (cmd.getArg 1).args.filterMap Syntax.getId? |>.toList.head?
    match s.nsStack with
    | [] => reportC cmd.info "`end` without an open `namespace`" ""
    | (full, _, savedOpens, savedAliases) :: rest =>
      let short := if full.isEmpty then rootEscape else (full.splitOn ".").getLast!
      let closes (g : Name) : Bool := g == short || g == full || (full.isEmpty && g == rootEscape)
      if let some g := given? then
        unless closes g do
          report .error cmd.info s!"`end {g}` does not close the namespace `{full}` (write `end` or `end {short}`)"
      -- (13t) at a module's top level the enclosing prefix is the module path (the
      -- `""` main file has none); restoring `""` would make a declaration after the
      -- block root (`end` dropped the module path).
      let outerNs := match rest with
        | (p, _, _, _) :: _ => p
        | [] => s.module
      -- (13t) `open` is block-scoped: the enclosing block's opens and aliases come back
      let g1 : Globals R := { s.globals with namespacePrefix := outerNs,
                                             opens := savedOpens, aliases := savedAliases }
      modify fun s => { s with nsStack := rest, globals := g1 }
  | "command.open" =>
    -- (13t) `open M`: M's names are visible unqualified from here to the end of the
    -- enclosing block (at file top, to the end of the file: `nsStack` saves the opens).
    -- `open M as A` only makes `A.x` a spelling of `M.x`: it opens nothing unqualified.
    let n0 := ((cmd.getArg 1).getId?).getD "_"
    -- (13v) `open __root__.X` opens the root-level `X`; `open __root__` is a no-op (the
    -- root's names are always candidates)
    let n := stripRootEscape n0
    let asAlias? := (cmd.getArg 2).args.filterMap Syntax.getId? |>.toList.head?
    -- (13t) the namespace must have a declaration visible here: a public one (named
    -- `N.x`), or this module's own private one (`_private.m._0.N.x`, which only this
    -- module can name). Another module's private names open nothing.
    let privPrefix := if s.module.isEmpty then "" else "_private." ++ s.module ++ "._0."
    let declares := s.globals.order.any fun d =>
      d.startsWith (n ++ ".") || (privPrefix != "" && d.startsWith (privPrefix ++ n ++ "."))
    if n.isEmpty then pure ()
    else if !declares then
      report .error (cmd.getArg 1).info s!"unknown namespace '{n}': there is no declaration `{n}.…`"
    else match asAlias? with
    | some a =>
      modify fun s => { s with globals := { s.globals with aliases := (a, n) :: s.globals.aliases } }
    | none =>
      modify fun s => { s with globals := { s.globals with opens := s.globals.opens ++ [n] } }
  | "command.private" =>
    -- (13b) every name the command declares is private to this module
    let before := s.globals.order.size
    if ← rejectImportIn "`private`" (cmd.getArg 1) then return
    -- In a module, a private type (`inductive`, `structure`, `class`, `coinductive`, or a
    -- `mutual` block of inductives) is declared under its private kernel name
    -- (`Globals.privateName`) from the start, so that its constructors, fields,
    -- recursors and the side tables about them are all under that name: the command is
    -- elaborated with the type's name rewritten, wherever it occurs in it (`T`, `T.f`)
    let typeKinds := ["command.inductive", "command.structure", "command.class", "command.coinductive"]
    let inner := cmd.getArg 1
    let typeNames : Array Name :=
      if s.module.isEmpty then #[] else
      if typeKinds.contains inner.kind then ((inner.getArg 1).getId?).toArray
      else if inner.isOfKind "command.mutual" && (inner.getArg 1).args.all (·.isOfKind "command.inductive") then
        (inner.getArg 1).args.filterMap (·.getArg 1 |>.getId?)
      else #[]
    let inner := if typeNames.isEmpty then inner else
      let nsPrefix := s.globals.namespacePrefix
      -- (13t) inside a namespace a declaration writes `T` for `Foo.T`: rename that
      -- spelling too, so a private recursive type's fields still refer to the type
      let shortOf (T : Name) : Option Name :=
        if !nsPrefix.isEmpty && T.startsWith (nsPrefix ++ ".") then
          some ((T.drop (nsPrefix.length + 1)).toString) else none
      let renameOf (T : Name) : Name → Option Name := fun n =>
        let kernel := Globals.privateName s.module T
        if n == T then some kernel
        else if n.startsWith (T ++ ".") then some (kernel ++ (n.drop T.length).toString)
        else match shortOf T with
          | some sh => if n == sh then some kernel
            else if n.startsWith (sh ++ ".") then some (kernel ++ (n.drop sh.length).toString)
            else none
          | none => none
      inner.renameIdents fun n => typeNames.findSome? fun T => renameOf T n
    elabCommand inner
    modify fun s =>
      let added := s.globals.order.extract before s.globals.order.size
      -- In a module, a private function, axiom or foreign function gets a kernel name of
      -- its own (`Globals.privateName`), so that another module's private declaration of
      -- the same name is a different constant (no clash at the import); in the module,
      -- the source name resolves to it (`Globals.resolve`). (Types: above.)
      let inner := cmd.getArg 1
      let inner := if inner.isOfKind "command.partial" then inner.getArg 2 else inner
      let renamed := !s.module.isEmpty &&
        (["command.def", "command.defEqns", "command.axiom", "command.extern"].contains inner.kind ||
         (inner.isOfKind "command.mutual" && (inner.getArg 1).args.all (!·.isOfKind "command.inductive")))
      let s := if renamed then renamePrivate s added else s
      let added := s.globals.order.extract before s.globals.order.size
      { s with globals := { s.globals with
          privates := added.foldl (fun m n => m.insert n s.module) s.globals.privates } }
  | "command.sealed" =>
    -- (22k) `sealed inductive T …`: declare the seal, an axiom `T.seal✝ : Type` private to
    -- this module; `elabInductive` then puts it in `T`'s index tail. Only this
    -- declaration can write the name, and a constant is compared by name, so no other
    -- declaration is convertible to `T`.
    let inner := cmd.getArg 1
    if ← rejectImportIn "`sealed`" inner then return
    if !inner.isOfKind "command.inductive" then
      report .error cmd.info "`sealed` applies to an `inductive` declaration"
    else
      let T := ((inner.getArg 1).getId?).getD "_"
      if s.globals.contains T then
        report .error (inner.getArg 1).info s!"'{T}' has already been declared"
      else
        match addDeclSorted s.globals { name := sealName T, levelParams := [], type := .sort 1, value := none } with
        | .error e => reportKernel cmd.info (sealName T) e
        | .ok g =>
          let g := g.addBuiltin (sealKey T) (sealName T)
          let g := { g with privates := g.privates.insert (sealName T) s.module }
          modify fun s => { s with globals := g, builtins := (sealKey T, sealName T) :: s.builtins }
          -- (`T.desc` is private when a constructor is, 13b: a native type's always is, so
          -- `μ (T.desc …) i` written out elsewhere can't hand the seal to unification; a
          -- sealed type with public constructors unfolds anyway)
          elabCommand inner
  | "command.local" =>
    -- (13m) grammar that stays in this module: remember what the command adds
    let inner := cmd.getArg 1
    if ← rejectImportIn "`local`" inner then return
    unless ["command.syntax", "command.declareSyntaxCat", "command.notation", "command.infix",
            "command.macroRules", "command.attrMacro", "command.attrSimp", "command.attrHint",
            "command.attrHintKind", "command.attr", "command.attrTactic", "command.instance",
            "command.appUnexpander", "command.attrUnexpander",
            "command.registerAttribute", "command.registerOption", "command.setOption"].contains inner.kind do
      report .error cmd.info "only `syntax`, `declare_syntax_cat`, `notation`, `infixl`/`infixr`/`infix`, `macro_rules`, `attribute [macro …]`/`[simp]`/`[hint]`/a no-op attribute, `register_attribute`/`register_option`, `set_option`, `instance` and unexpanders can be `local`"
      return
    -- (TT-04) a semantic attribute (`[inline]`, `[macro]`, …) cannot be undone by
    -- `endModule`; a no-op registration records data that can be dropped — and so does a
    -- registration whose registry has a `local*` list to truncate. Lean's `term_elab`
    -- extension is a `ScopedEnvExtension`, so `local attribute [term_elab k] f` is legal there.
    if inner.isOfKind "command.attr" then
      match s.attrDecl? ((inner.getArg 2).getId?.getD "_") with
      | some d =>
        unless d.action == .noop || d.action == .termElab || d.action == .tactic do
          report .error inner.info s!"only a no-op attribute can be `local`; '{d.name}' has an effect that outlives its module"
          return
      | none => pure ()
    let before ← get
    elabCommand inner
    modify fun s =>
      let kinds := s.tables.kinds.toList.filterMap fun (k, _) => if before.tables.kinds.contains k then none else some k
      let cats := s.tables.cats.toList.filterMap fun (c, _) => if before.tables.cats.contains c then none else some c
      { s with localKinds := kinds ++ s.localKinds, localCats := cats ++ s.localCats
               localRules := (List.range' before.macros.length (s.macros.length - before.macros.length)).reverse ++ s.localRules
               localProcs := (List.range' before.procMacros.length (s.procMacros.length - before.procMacros.length)).reverse ++ s.localProcs
               localInsts := (List.range' before.instances.size (s.instances.size - before.instances.size)).reverse ++ s.localInsts
               localSimps := (List.range' before.simpLemmas.length (s.simpLemmas.length - before.simpLemmas.length)).reverse ++ s.localSimps
               localTermElabs := (List.range' before.termElabs.length (s.termElabs.length - before.termElabs.length)).reverse ++ s.localTermElabs
               localTactics := (List.range' before.tactics.length (s.tactics.length - before.tactics.length)).reverse ++ s.localTactics
               localPP := (List.range' before.ppUser.length (s.ppUser.length - before.ppUser.length)).reverse ++ s.localPP
               localAttrUses := (List.range' before.attrUses.length (s.attrUses.length - before.attrUses.length)).reverse ++ s.localAttrUses
               localAttrDecls := (List.range' before.attrDecls.length (s.attrDecls.length - before.attrDecls.length)).reverse ++ s.localAttrDecls
               localOptDecls := (List.range' before.optDecls.length (s.optDecls.length - before.optDecls.length)).reverse ++ s.localOptDecls }
  | "command.def" | "command.axiom" =>
    let name := ((cmd.getArg 1).getId?).getD "_"
    let written := writtenName s.globals.namespacePrefix name
    let levelParams := ((cmd.getArg 2).getArg 1).args.toList.filterMap Syntax.getId?
    let binders := (cmd.getArg 3).args
    let typeStx := (cmd.getArg 4).args[1]?
    let valStx := if cmd.isOfKind "command.def" then some (cmd.getArg 6) else none
    -- (`[match_pattern]`: keep a def whose body is syntactically a constructor application;
    -- `attribute [match_pattern] f` activates it, and `expandPattern` then reads `f p…` as
    -- the body with `p…` for the parameters)
    if let some v := valStx then
      if isCtorShapedStx v then
        let params := ((cmd.getArg 3).args.flatMap binderViews).toList.map (·.name)
        modify fun s => { s with matchPatDefs := (name, params, v) :: s.matchPatDefs }
    -- a recursive `:= match` on the parameters: the equations it means
    if let some eqns := (if cmd.isOfKind "command.def" && !s.globals.contains name then defMatchAsEqns? name written cmd else none) then
      elabCommand eqns
      return
    if s.globals.contains name then
      reportDup (cmd.getArg 1).info name
    else if let some nr := valStx.filter (·.isOfKind "term.nativeRefl") then
      -- (27a) `def X : a = b := native_refl`: decided by running `a` and `b`
      if !s.trustNative then
        report .error nr.info "native evaluation is not enabled: `native_refl` decides an equation by running compiled code, which the kernel does not check; run with --trust-native to allow it"
      else if !binders.isEmpty || !levelParams.isEmpty || typeStx.isNone then
        report .error nr.info "native_refl proves a closed equation: `def X : a = b := native_refl`, with a type and without parameters or universe parameters"
      else match runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals (elabDeclTerms binders typeStx none cmd.info (declName? := some (name, (cmd.getArg 1).info, declInsertAt cmd))) [] with
      | (.error e, hv) => addInfos hv; reportErr e
      | (.ok (ty, _), hv) =>
        addInfos hv
        let g := s.globals
        -- (as written: the kernel's equality computes, observationally, at data types)
        match ty with
        | .eq A a b =>
          match Native.decideNative g s.builtins A a b s.nativeFuel with
          | .error e => report .error nr.info s!"native_refl: {e}"
          | .ok v =>
            let ax := name ++ ".native✝"
            -- (`addDeclSorted` without `withSorts`' evaluation of the type, which is for
            -- checking a value against it: evaluating an equation computes both sides, F5)
            -- (nor `Sorts.type`'s: an equation's sort is `Prop`; its sides get their sorts)
            -- (P2: and the proof markers of its sides, `Mark.type`, which does not evaluate it
            -- either; `Decl.withMarks` would, for checking a value)
            let axD : Decl R := { name := ax, type := (Mark.type { globals := g } (Sorts.term g #[] [] ty)).1, value := none }
            match (do let g' ← addDecl g axD; privacyCheck g axD; pure g' : TCM (Globals R)) with
            | .error e => report .error cmd.info s!"kernel rejected {ax}: {e}"
            | .ok g' =>
              -- the value mentions the native implementations the run can reach (erased
              -- `let`s), so that `#print axioms` walks what they reach too
              let one := Level.succ .zero
              let val := v.natives.foldr (fun m body => match g'.find? m with
                | some d => .letE "_" (.qlit 0) (d.type.instLevels d.levelParams (d.levelParams.map fun _ => one))
                    (.const m (d.levelParams.map fun _ => one)) body
                | none => body) (Term.const ax [])
              -- Added without the kernel's check: checking `val` against the type evaluates
              -- the equation, and the kernel's `vEq` computes both sides (F5 of
              -- wiz-notes/kernel-eval.md), which is what native evaluation is for. The
              -- check is the constant rule: `X.native✝` was declared (just above, by the
              -- kernel) at this very type, and each `let` binds a constant at its own
              -- declared type, erased, which the body does not mention.
              -- (The header is the kernel's: the type is checked to be a well-formed type,
              -- `a b : T`, which does not evaluate the equation.)
              let axTy := ((g'.find? ax).map (·.type)).getD ty
              let d : Decl R := { name, type := axTy, value := some val }
              match checkHeader g' d with
              | .error e => report .error cmd.info s!"kernel rejected {name}: {e}"
              | .ok () =>
                modify fun s => { s with globals := g'.insert d }
                report .warning nr.info s!"{name} is accepted on the strength of native evaluation (--trust-native, {v.steps} steps), not checked by the kernel: its proof is the axiom {ax}, which `#print axioms` lists for everything that uses {name}"
        | _ => report .error nr.info "native_refl proves an equation `a = b`; this type is not one"
    else match runElabS (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) (smt := { s.smt with trustNative := s.trustNative, nativeFuel := s.nativeFuel }) (smtDecl := name) s.globals (elabDeclTerms binders typeStx valStx cmd.info (declName? := some (name, (cmd.getArg 1).info, declInsertAt cmd))) levelParams with
      | (.ok ((ty, val), sides, _), hv) =>
        addInfos hv
        if sides.isEmpty then addDeclChecked name levelParams ty val (typeWritten := typeStx.isSome)
        else
          -- (28) declarations a tactic added: definitions (28c, `TacticM.define`), checked
          -- by the kernel like any other, and axioms, checked as types (an axiom's
          -- statement is what was trusted); then the definition, which uses them
          let mut g := s.globals
          let mut ok := true
          for d in sides do
            -- (28e) an axiom `….native✝` a tactic asked for is decided here, by running it
            if d.value.isNone && d.name.endsWith ".native✝" then
              let eqn : Option (Term R × Term R × Term R) := match d.type with
                | .eq A a b => some (A, a, b)
                | .app (.const "Sat.IsTrue" _) e => some (.const "Bool" [], e, .const "Bool.true" [])
                | _ => none
              match eqn with
              | some (A, a, b) =>
                match Native.decideNative g s.builtins A a b s.nativeFuel with
                | .ok _ => pure ()
                | .error e => report .error cmd.info s!"{d.name}: native evaluation: {e}"; ok := false; break
              | none => report .error cmd.info s!"{d.name}: not an equation"; ok := false; break
            let r : Except String (Globals R) := if d.value.isSome then
                (addDeclSorted g d).mapError toString
              else
                let d := { d with type := Sorts.term g #[] [] d.type }
                (do let g' ← addDecl g d; privacyCheck g d; pure g' : TCM (Globals R)).mapError toString
            match r with
            | .ok g' => g := g'
            | .error e => report .error cmd.info s!"kernel rejected {d.name}: {e}"; ok := false; break
          if ok then
            match addDeclSorted g { name, levelParams, type := ty, value := val, typeWritten := typeStx.isSome } with
            | .ok g' =>
              modify fun s => { s with globals := g' }
              let axs := sides.filter (·.value.isNone)
              let names := ", ".intercalate (axs.toList.map (·.name))
              let pl := if axs.size == 1 then "" else "s"
              if axs.isEmpty then pure ()
              else if axs.all (fun d => (d.name.splitOn ".smt✝").length > 1) then
                report .warning cmd.info s!"{name} is accepted on the word of an SMT solver (--trust-smt), not checked by the kernel: its proof uses the axiom{pl} {names}, which `#print axioms` lists for everything that uses {name}"
              else
                report .warning cmd.info s!"{name} is accepted on the strength of the axiom{pl} {names} that its tactics added, not checked by the kernel; `#print axioms` lists {if axs.size == 1 then "it" else "them"} for everything that uses {name}"
            | .error e => report .error cmd.info s!"kernel rejected {name}: {e}"
      | (.error e, hv) => addInfos hv; reportErr e
  | "command.partial" | "command.mutual" =>
    -- each definition, with the witness written for it (`partial (default := w) def …`)
    let unwrap (d : Syntax) : Syntax × Option Syntax :=
      if d.isOfKind "command.partial" then
        (d.getArg 2, if (d.getArg 1).isNone then none else some ((d.getArg 1).getArg 3))
      else (d, none)
    let members := if cmd.isOfKind "command.partial" then #[unwrap cmd] else (cmd.getArg 1).args.map unwrap
    let defs := members.map (·.1)
    -- an `import` is not a definition: say which wrapper contains it
    let container := if cmd.isOfKind "command.mutual" then "a `mutual` block" else "`partial`"
    for (d, _) in members do
      if ← rejectImportIn container d then return
    if cmd.isOfKind "command.mutual" && defs.all (·.isOfKind "command.inductive") then
      match mutualInductive s.tables defs with
      | .ok cmds =>
        modify fun s => { s with mutualCtors := true }
        for c in cmds do elabCommand c
        modify fun s => { s with mutualCtors := false }
      | .error e => report .error cmd.info e
      return
    -- A mutual block mixing opaque types (`axiom`) with `inductive` members (or a block
    -- of opaque types): declare each member's signature as a temporary axiom first so
    -- the other signatures/fields can mention it, then replace each inductive member's
    -- placeholder with its real inductive declaration. This lets `Ty : Ctxt → Type` and
    -- the inductive `Ctxt` mention one another.
    if cmd.isOfKind "command.mutual" &&
        defs.all (fun d => d.isOfKind "command.inductive" || d.isOfKind "command.axiom") &&
        defs.any (·.isOfKind "command.axiom") then
      let typeDefault ← match parseCategory s.tables "term" "Type" with
        | .ok t => pure t
        | .error e => report .error cmd.info s!"internal error: {e}"; return
      let sigOf (d : Syntax) : Option Syntax :=
        match (d.getArg 4).args[1]? with
        | some t => some t
        | none => if d.isOfKind "command.inductive" then some typeDefault else none
      for d in defs do
        let name := ((d.getArg 1).getId?).getD "_"
        if s.globals.contains name then reportDup (d.getArg 1).info name; return
        unless (d.getArg 2).args.isEmpty do
          report .error d.info "mutual opaque/inductive declarations may not have universe parameters (yet)"
          return
        if (sigOf d).isNone then
          report .error d.info "an axiom in a mutual block needs a type"
          return
      let mut g := s.globals
      let mut pending : List Syntax := defs.toList
      let mut lastErr : Option (SourceInfo × String) := none
      let mut rounds := 0
      while !pending.isEmpty && rounds ≤ defs.size do
        rounds := rounds + 1
        let mut rest : List Syntax := []
        let mut progressed := false
        for d in pending do
          let name := ((d.getArg 1).getId?).getD "_"
          let binders := (d.getArg 3).args
          let typeStx := sigOf d
          match runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros)
              (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas)
              (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes)
              (instances := s.instances) g (elabDeclTerms binders typeStx none d.info) [] with
          | (.ok (ty, _), _) =>
            let decl : Decl R := { name, levelParams := [], type := ty, value := none,
                                   typeWritten := typeStx.isSome }
            match addDeclSorted g decl with
            | .ok g' => g := g'; progressed := true
            | .error e => reportKernel (d.getArg 1).info name e; return
          | (.error e, _) =>
            rest := rest ++ [d]
            lastErr := some (e.info, e.msg)
        pending := rest
        if !progressed then break
      unless pending.isEmpty do
        match lastErr with
        | some (info, msg) => report .error info msg
        | none => report .error cmd.info "could not elaborate the mutual signatures"
        return
      for d in defs do
        if d.isOfKind "command.inductive" then
          let name := ((d.getArg 1).getId?).getD "_"
          let before ← get
          modify fun st => { st with globals := dropDecl g name }
          elabCommand d
          let after ← get
          let fresh := after.messages.extract before.messages.size after.messages.size
          if fresh.any (·.severity == .error) then
            -- keep the reported error, but leave declarations as they were before this
            -- member (no half-declared placeholder/inductive in the environment)
            modify fun st => { st with globals := before.globals }
            return
          g := after.globals
      modify fun st => { st with globals := g }
      return
    -- a plain `mutual` block is checked structurally (the first version: every member
    -- equation-style, first column); `partial` members are exempt, and any shape the
    -- check does not cover keeps the partial path below
    if cmd.isOfKind "command.mutual" then
      let plain := (cmd.getArg 1).args.filterMap fun d =>
        if d.isOfKind "command.partial" then none else some d
      if !plain.isEmpty then
        match checkMutualGroup s.globals plain with
        | .failed msg => report .error cmd.info msg; return
        | _ => pure ()
    let typeOf (d : Syntax) : Option Syntax :=
      if d.isOfKind "command.defEqns" then some ((d.getArg 4).getArg 1) else (d.getArg 4).args[1]?
    -- the signatures first, as axioms (so the bodies can call each other)
    let mut g := s.globals
    let mut sigs : Array (Syntax × Name × List Name) := #[]
    for (d, wStx) in members do
      unless d.isOfKind "command.def" || d.isOfKind "command.defEqns" do
        report .error d.info "only definitions can be partial"
        return
      let name := ((d.getArg 1).getId?).getD "_"
      let levelParams := ((d.getArg 2).getArg 1).args.toList.filterMap Syntax.getId?
      if g.contains name then
        reportDup (d.getArg 1).info name
        return
      let some tyStx := typeOf d | report .error d.info "a partial definition needs a type"; return
      match runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) g (elabDeclTerms (d.getArg 3).args (some tyStx) none d.info) levelParams with
      | (.ok (ty, _), _) =>
        -- the kernel takes `name : ty` only with a witness of `ty`: the one written, or
        -- one the elaborator finds
        let findW : ElabM R (Option (Term R)) := match wStx with
          | some w => do
            let t ← Elab.check {} w (← evalIn {} ty)
            solveSortConstraints
            let t ← zonk 0 t
            ensureNoMVars t w.info
            pure (some t)
          | none => findWitness ty
        let w ← match runElab (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) g findW levelParams with
          | .ok (some w) => pure w
          | .ok none =>
            report .error (d.getArg 1).info s!"partial definition {name}: no witness found for its type {ty.pretty [] (some s.globals)}; give one with `partial (default := w) def {name} …` (the kernel takes {name} only if its type is inhabited)"
            return
          | .error e => reportErr e; return
        let pd := Decl.withSorts g { name, levelParams, type := ty, value := none, witness := some w }
        let addP := fun (g' : Globals R) (d' : Decl R) => withMarksOnDemand g' d' (addPartialDecl g')
        match (do
            unless g.hidden.isEmpty do throw (.other s!"internal error: {pd.name} checked against the elaborator's view")
            let g' ← addP g pd; privacyCheck g pd addP; pure g' : TCM (Globals R)) with
        | .ok g' => g := g'
        | .error e => reportKernel (d.getArg 1).info name e; return
        sigs := sigs.push (d, name, levelParams)
      | (.error e, _) => reportErr e; return
    -- then the bodies, checked by the kernel and kept as the implementations
    for (d, name, levelParams) in sigs do
      let body : ElabM R (Term R) :=
        if d.isOfKind "command.defEqns" then do
          let (_, v, _) ← elabDefEqns name (writtenName (s.globals.namespacePrefix) name) d (isPartial := true)
          pure v
        else do
          let (_, v) ← elabDeclTerms (d.getArg 3).args (typeOf d) (some (d.getArg 6)) d.info
          pure (v.getD (.const name []))
      match runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) g body levelParams with
      | (.ok v, hv) =>
        addInfos hv
        let v := match g.find? name with
          | some d => if v.hasHole then Mark.check { globals := g, sortsOnly := true } v (eval g [] d.type) else v
          | none => v
        -- (the proof markers, if the kernel asks for them: `withMarksOnDemand`)
        let r := match addPartialImpl g name v with
          | .error (.unmarkedProof ..) => match g.find? name with
            | some d => addPartialImpl g name (Mark.check { globals := g } v (eval g [] d.type))
            | none => addPartialImpl g name v
          | r => r
        match r with
        | .ok g' => g := g'
        | .error e => reportKernel d.info name e; return
      | (.error e, hv) =>
        addInfos hv
        -- a `partial` has no forward references: its body is elaborated where it is
        -- written, so a call to another `partial` declared *below* is an unknown
        -- identifier, and the bare message hides the fix (a `mutual` block)
        if e.code == "unknown-identifier" then
          report .error e.info s!"{e.msg}\n  (a `partial` definition has no forward references: if it calls another `partial` below, put both in a `mutual … end` block)"
        else reportErr e
        return
    modify fun s => { s with globals := g }
  | "command.check" =>
    let r ← withTraces <| runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals do
      let (t, ty) ← Elab.infer {} (cmd.getArg 1)
      solveSortConstraints
      let t ← zonk 0 t
      let ty ← zonk 0 (quote (← getGlobals) 0 ty)
      -- an inferred `fun` carries its type as an annotation; don't print it twice
      let t := match t with
        | .ann tm _ => tm
        | t => t
      let g ← getGlobals
      -- A declaration's type as written keeps the names of the Π binders of its type
      -- ascription, not only its parameters': the value's leading λs (its parameters)
      -- print as arrows when unused, as before, but a Π beyond them was written in the
      -- type (`def f (n : Nat) : (m : Nat) → … := by …`), so `#check` keeps their names.
      let keepFrom : Option Nat := match t with
        | .const n _ => (g.find? n).bind fun d =>
          if d.typeWritten then d.value.map declLeadingLambdas else none
        | _ => none
      pure s!"{t.pretty [] (some g)} : {ty.pretty [] (some g) keepFrom}"
    match r with
    | .ok text => report .info cmd.info text
    | .error e => reportErr e
  | "command.reduce" =>
    let r ← withTraces <| runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals do
      let (t, _) ← Elab.infer {} (cmd.getArg 1)
      solveSortConstraints
      let t ← zonk 0 t
      ensureNoMVars t
      -- (P2) with its proofs marked: `nf` suspends them, and reads each back within the
      -- step budget (a proof need not have a normal form)
      let g ← getGlobals
      pure ((nf g (Mark.infer { globals := g } t).1).pretty [] (some g))
    match r with
    | .ok text => report .info cmd.info text
    | .error e => reportErr e
  | "command.defEqns" =>
    let name := ((cmd.getArg 1).getId?).getD "_"
    let written := writtenName s.globals.namespacePrefix name
    let levelParams := ((cmd.getArg 2).getArg 1).args.toList.filterMap Syntax.getId?
    if s.globals.contains name then
      reportDup (cmd.getArg 1).info name
    else
      let pats := (cmd.getArg 5).args.toList.filterMap fun a => (a.getArg 1).args[0]?
      -- the coinductive type named by the result type, if it is one (two types may have
      -- the same observations: another module's private one, say); else the first whose
      -- observations the copatterns are
      let rec resultHead (stx : Syntax) : Option Name :=
        match stx.kind with
        | "term.ident" => (stx.getArg 0).getId?
        | "term.app" => resultHead (stx.getArg 0)
        | "term.paren" => resultHead (stx.getArg 1)
        | "term.sized" => resultHead (stx.getArg 0)
        | "term.arrow" | "term.depArrow" => resultHead (stx.getArg 2)
        | _ => none
      let declared := (resultHead ((cmd.getArg 4).getArg 1)).map s.globals.resolve
      let coinductiveOf? : Option (Name × List (Name × Bool)) :=
        if pats.all (·.isOfKind "term.dotIdent") then
          let fits := fun (T, obs) =>
            if pats.all (fun p => obs.any (·.1 == ((p.getArg 1).getId?).getD "_")) then some (T, obs) else none
          match s.coinductives.find? (some ·.1 == declared) with
          | some c => fits c
          | none => s.coinductives.findSome? fits
        else none
      -- (13b) copatterns define every observation: not outside the module of a private one
      if let some (T, obs) := coinductiveOf? then
        if let some (o, m) := obs.findSome? fun (o, _) => (s.globals.privateTo? (T ++ "." ++ o)).map (o, ·) then
          let T := Globals.privateBase T
          report .error cmd.info (s!"'{T}.{o}' is private to module {m}: a {T} can't be defined by " ++
            "copatterns outside it")
          return
      let r := match coinductiveOf?.map (·.2) with
        | some obs => runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals (do let (t, v) ← elabCopatterns name cmd obs; pure (t, v, none)) levelParams
        | none => runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals (elabDefEqns name written cmd) levelParams
      match r with
      | (.ok (ty, val, impl), hv) =>
        addInfos hv
        addDeclChecked name levelParams ty (some val) impl (typeWritten := true)
      | (.error e, hv) => addInfos hv; reportErr e
  | "command.coinductive" =>
    let name := ((cmd.getArg 1).getId?).getD "_"
    let levelParams := ((cmd.getArg 2).getArg 1).args.toList.filterMap Syntax.getId?
    if s.globals.contains name then
      reportDup (cmd.getArg 1).info name
    else
      match ← withTraces (runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) s.globals (elabCoinductive cmd levelParams) levelParams) with
      | .error e => reportErr e
      | .ok (decls, obs) =>
        let mut g := s.globals
        for d in decls do
          match addDeclSorted g d with
          | .ok g' => g := g'
          | .error e =>
            reportKernel cmd.info (d.name) e
            return
        -- (13b) private observations: private to this module with the coconstructor
        -- `T.mk`, and elsewhere `T` is opaque (`Globals.elabView`), so a value of it is
        -- neither observed nor built except through the module's own definitions
        let privObs := privateFields cmd
        unless privObs.isEmpty do
          -- (and the description: `ν T.desc i` written out is the type with nothing hidden)
          let names := privObs.map (name ++ "." ++ ·) ++ [name ++ ".mk", name ++ ".desc"]
          g := { g with privates := names.foldl (fun m n => m.insert n s.module) g.privates,
                        opaques := g.opaques.insert name s.module }
        modify fun s => { s with globals := g, coinductives := s.coinductives ++ [(name, obs)] }
  | "command.class" =>
    let name := ((cmd.getArg 1).getId?).getD "_"
    let levelParams := ((cmd.getArg 2).getArg 1).args.toList.filterMap Syntax.getId?
    if s.globals.contains name then
      reportDup (cmd.getArg 1).info name
    else if let some f := (cmd.getArg 6).args.find? fun f => !(f.getArg 0).args.isEmpty then
      report .error f.info "a class's methods can't be private (make the class private instead)"
    else
      match runElab (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) s.globals
          (elabStructure cmd levelParams) levelParams with
      | .error e => reportErr e
      | .ok decls =>
        let decls := decls ++ classMethods (decls[0]!) levelParams
        let mut g := s.globals
        for d in decls do
          match addDeclSorted g d with
          | .ok g' => g := g'
          | .error e =>
            reportKernel cmd.info (d.name) e
            return
        let (Δ, _) := peelPis (decls[0]!).type
        let outParams := Δ.map fun (_, _, _, A) => match (Term.spine A).1 with
          | .const n _ => n == "outParam"
          | _ => false
        let fields := (cmd.getArg 6).args.toList.filterMap fun f => (f.getArg 2).getId?
        modify fun s => { s with globals := g, classes := { name, outParams, fields } :: s.classes }
  | "command.instance" =>
    let prioOpt := cmd.getArg 1
    let priority := if prioOpt.isNone then 1000 else ((prioOpt.getArg 3).getNat?).getD 1000
    -- (7f) an optional name
    let nameOpt := cmd.getArg 2
    let binders := (cmd.getArg 3).args
    let typeStx := cmd.getArg 5
    -- `:= v` or `where fields` (the branch's items are inline: `cmd[6]` is the keyword)
    let isWhere := (cmd.getArg 6) matches .atom _ "where"
    let body := cmd.getArg 7
    -- `instAddNat` from the identifiers of the type
    let rec idents (stx : Syntax) : List Name := match stx with
      | .ident _ n => [n]
      | .node _ _ as => as.toList.flatMap idents
      | _ => []
    -- (HD8) named after the conclusion of a Π-type (as derivers write them), without macro scopes
    let rec concl (stx : Syntax) : Syntax :=
      if stx.isOfKind "term.depArrow" then concl (stx.getArg 2) else stx
    -- ((13b) this module's private types and classes by their kernel names, so that two
    -- modules' instances for their private `Color`s have different names)
    let base := "inst" ++ String.join ((idents (concl typeStx)).map fun n =>
      (((s.globals.resolveName (stripScope n)).toOption.getD (stripScope n)).replace "." "").capitalize)
    -- (13t) an anonymous instance declared in a namespace is `Foo.inst…` too
    let base := if s.globals.namespacePrefix.isEmpty then base else s.globals.namespacePrefix ++ "." ++ base
    let given? : Option Name := if nameOpt.isNone then none else
      (if nameOpt.isOfKind "null" then nameOpt.getArg 0 else nameOpt).getId?
    let name := match given? with
      | some n => n
      | none => if !s.globals.contains base then base else
        ((List.range 1000).map (s!"{base}_{·}")).find? (!s.globals.contains ·) |>.getD base
    -- `where f := v …` builds the class's constructor applied to the fields, in order
    let rec headIdent (stx : Syntax) : Option Name :=
      match stx.kind with
      | "term.ident" => (stx.getArg 0).getId?
      | "term.app" => headIdent (stx.getArg 0)
      | "term.paren" => headIdent (stx.getArg 1)
      | _ => none
    -- (an error: its message and code)
    let valStx : Except (String × String × SourceInfo) Syntax :=
      if !isWhere then pure body else do
        let some C := headIdent typeStx | throw ("an instance's type must be an application of a class", ErrorCode.unknownClass, cmd.info)
        let C := (s.globals.resolveName C).toOption.getD C
        let some info := s.classes.find? (·.name == C)
          | throw (if s.globals.contains C then s!"{C} is not a class" else s!"unknown class '{C}'", ErrorCode.unknownClass, cmd.info)
        let given := body.args.toList.map fun f => (((f.getArg 0).getId?).getD "_", f, f.getArg 2)
        let mut seen : Std.HashSet Name := {}
        for (x, f, _) in given do
          unless info.fields.contains x do throw (s!"{C} has no field {x}", ErrorCode.noSuchField, cmd.info)
          if seen.contains x then throw (s!"field '{x}' was already given", ErrorCode.namedArgument, f.info)
          seen := seen.insert x
        let args ← info.fields.mapM fun x => match given.find? (·.1 == x) with
          | some (_, _, v) => pure (Syntax.node v.info "term.paren" #[.atom {} "(", v, .atom {} ")"])
          | none => throw (s!"missing field {x}", ErrorCode.missingField, cmd.info)
        let head := Syntax.node cmd.info "term.ident" #[.ident cmd.info (C ++ ".mk")]
        pure (if args.isEmpty then head else .node cmd.info "term.app" #[head, .node {} "null" args.toArray])
    -- the universe names in the binders and the type are the instance's universe
    -- parameters (an instance has no `.{u}` of its own; derivers write `Type u`)
    let rec levelNames (stx : Syntax) : List Name := match stx with
      | .node _ k as =>
        if k == "level.param" then ((stx.getArg 0).getId?).toList
        else as.toList.flatMap levelNames
      | _ => []
    let levelParams := (binders.toList.flatMap levelNames ++ levelNames typeStx).eraseDups
    match valStx with
    | .error (e, code, i) => reportC i e code
    | .ok _ => if given?.isSome && s.globals.contains name then reportDup nameOpt.info name else
    match valStx with
    | .error (e, code, i) => reportC i e code
    | .ok valStx =>
      match ← withTraces (runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats)
          (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) s.globals
          (elabDeclTerms binders (some typeStx) (some valStx) cmd.info (checkName? := some name)) levelParams) with
      | .error e => reportErr e
      | .ok (ty, val) =>
        let (_, concl) := peelPis ty
        match (Term.spine concl).1 with
        | .const C _ =>
          if s.classes.any (·.name == C) then
            addDeclChecked name levelParams ty val (typeWritten := true)
            modify fun s => { s with instances := s.instances.push { name, cls := C, priority } }
          else reportC cmd.info s!"{C} is not a class" ErrorCode.unknownClass
        | _ => report .error cmd.info "an instance's type must be an application of a class"
  | "command.inductive" | "command.structure" =>
    -- (children by name, `childNames`: positions shift when the grammar grows)
    let name := ((cmd.child "name").getId?).getD "_"
    let levelParams := ((cmd.child "univParams").getArg 1).args.toList.filterMap Syntax.getId?
    let ctorSpec := if cmd.isOfKind "command.structure" then (cmd.child "where").child "ctor" else .missing
    -- a constructor's name is one identifier (only a `mutual` block's are qualified by
    -- their member, `ctorConst`)
    let dotted := if cmd.isOfKind "command.inductive" && !s.mutualCtors then
      (cmd.child "ctors").args.find? fun c => ((c.child "name").getId?).any (·.contains '.') else none
    if s.globals.contains name then
      reportDup (cmd.child "name").info name
    else if let some c := dotted then
      report .error (c.child "name").info s!"a constructor's name is a single identifier, not {((c.child "name").getId?).getD "_"}"
    else if cmd.isOfKind "command.structure" && !ctorSpec.args.isEmpty &&
        (ctorSpec.getArg 1).getId? != some "mk" then
      report .error (ctorSpec.getArg 1).info s!"a structure's constructor is `mk` (only `private mk ::` can be written)"
    else
      let elabCmd := if cmd.isOfKind "command.inductive" then elabInductive cmd levelParams
        else elabStructure cmd levelParams
      match ← withTraces (runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals elabCmd levelParams) with
      | .error e => reportErr e
      | .ok decls =>
        -- a structure's projection functions `S.f` (unless the name is taken, as `S.mk`)
        let decls := if cmd.isOfKind "command.structure" then
            decls ++ (classMethods (decls[0]!) levelParams .default).filter fun d =>
              !s.globals.contains d.name && !decls.any (·.name == d.name)
          else decls
        let mut g := s.globals
        for d in decls do
          match addDeclSorted g d with
          | .ok g' => g := g'
          | .error e =>
            reportKernel cmd.info (d.name) e
            return
        -- the recursors need the declarations above
        if cmd.isOfKind "command.inductive" then
          let ctors := (cmd.child "ctors").args.toList.filterMap fun c => (c.child "name").getId?
          -- (indexed families also get `recN`/`casesOnN`, for motives that don't depend
          -- on the scrutinee)
          let indexed := isIndexed g name
          -- (issue #252) an inductive proposition has no sized or linear eliminators
          let prop := match (g.find? name).map (fun d => (peelPis d.type).2) with
            | some (.sort l) => l.isZero
            | _ => false
          let mut recNames : List Name := []
          let shapes := [(false, false, false), (true, false, false)] ++
              (if prop then [] else [(false, true, false)]) ++
              (if indexed then [(false, false, true), (true, false, true)] else [])
          for (withIH, sized, nondep) in shapes do
            match mkRecursor g name ctors withIH sized nondep with
            | .error e => report .error cmd.info s!"could not generate the recursor: {e}"; return
            | .ok d =>
              recNames := recNames ++ [d.name]
              match addDeclSorted g d with
              | .ok g' => g := g'
              | .error e =>
                reportKernel cmd.info d.name e s!"\n  {d.type.pretty [] (some s.globals)}"
                return
          -- (21v) the additive case `T.casesOnA`, for a `match` whose branches share a
          -- linear variable (none for a type without constructors: its bundle would be
          -- a linear argument nothing uses)
          -- (linear-case stage 2) and `T.casesOn1`, the case on a scrutinee held at 1
          unless ctors.isEmpty || prop do
            for linear in [false, true] do
              match mkRecursor g name ctors false (additive := true) (linear := linear) with
              | .error e => report .error cmd.info s!"could not generate the recursor: {e}"; return
              | .ok d =>
                recNames := recNames ++ [d.name]
                match addDeclSorted g d with
                | .ok g' => g := g'
                | .error e =>
                  report .error cmd.info s!"kernel rejected {d.name}: {e}\n  {d.type.pretty}"
                  return
          -- (13b) `| private c`: the constructor is private to this module, and so are the
          -- recursors (their cases would hand out a private constructor's fields, and
          -- they are what a `match` compiles to); elsewhere `T` is opaque
          -- (`Globals.elabView`): it isn't matched there, and nothing else converts to it
          let privCtors := (cmd.child "ctors").args.toList.filterMap fun c =>
            if (c.child "private").args.isEmpty then none else (c.child "name").getId?
          unless privCtors.isEmpty do
            -- (and the description: `μ T.desc i` written out is the type with nothing
            -- hidden; a raw `con` builds a value of it, and it lists the private fields)
            let names := privCtors.map (ctorConst name ·) ++ recNames ++ [name ++ ".desc"]
            g := { g with privates := names.foldl (fun m n => m.insert n s.module) g.privates,
                          opaques := g.opaques.insert name s.module }
        -- (13b) `private mk ::`: the constructor is private to this module, and elsewhere
        -- the type is opaque (`Globals.elabView`): only its projections read it
        if cmd.isOfKind "command.structure" && structurePrivateMk cmd then
          g := { g with privates := g.privates.insert (name ++ ".mk") s.module,
                        opaques := g.opaques.insert name s.module }
        -- (13b) `private f : A`: the projection `S.f` is private, and elsewhere `S` is
        -- opaque, so the field isn't read through the Σ (`p.1`) either
        let privFields := if cmd.isOfKind "command.structure" then privateFields cmd else []
        unless privFields.isEmpty do
          g := { g with privates := privFields.foldl (fun m f => m.insert (name ++ "." ++ f) s.module) g.privates,
                        opaques := g.opaques.insert name s.module }
        modify fun s => { s with globals := g }
        derivingClause (cmd.child "deriving") name
  | "command.builtin" =>
    let key := ((cmd.getArg 1).getId?).getD "_"
    let n0 := ((cmd.getArg 3).getId?).getD "_"
    let n := (s.globals.resolveName n0).toOption.getD n0
    let known := ["nat", "nat.zero", "nat.succ", "nat.pred", "nat.add", "nat.sub", "nat.mul", "nat.beq", "nat.blt", "string", "memo", "int",
      "nat.div", "nat.mod", "nat.pow", "nat.land", "nat.lor", "nat.xor", "nat.shiftLeft", "nat.shiftRight", "nat.log2",
      -- (B1) the data-primitive spellings: what the elaborator writes for a kernel former
      -- (`unit`, `empty`, `qty`, `size`) or for a string literal (`char`, `list`)
      "unit", "empty", "qty", "size", "char", "list"]
    -- (B1) a kernel former's spelling: the name need not be a declaration (there is none
    -- for `Unit`); it is what the elaborator accepts in place of the former, and a
    -- declaration of the same name shadows it. `char` and `list` do name declarations.
    let formerSpellings := ["unit", "empty", "qty", "size"]
    let spellings := formerSpellings ++ ["char", "list"]
    if !known.contains key then report .error cmd.info s!"unknown builtin {key}; known: {known}"
    -- one registration per key, and one key per constant: a second `builtin nat.add := K`
    -- would redirect how the first one's constant unfolds (the kernel finds the definition
    -- by key), an assumption that no declaration using it would show
    else if let some m := s.globals.builtinOf? key then
      report .error cmd.info s!"builtin {key} is already registered (as {m}); a builtin can be registered only once"
    else if let some (k, _) := s.globals.builtins.find? fun (k, m) => m == n && known.contains k then
      report .error cmd.info s!"{n} is already registered as builtin {k}"
    else if formerSpellings.contains key then
      -- the spelling of a kernel former: no declaration is needed, and there is nothing
      -- to compute, so it is not an axiom
      modify fun s => { s with builtins := (key, n) :: s.builtins,
                               globals := s.globals.addBuiltin key n }
    else match s.globals.find? n with
    | none => reportC cmd.info s!"unknown declaration '{n}'" ErrorCode.unknownDeclaration
    | some d =>
      match builtinShapeError s.globals key d with
      | some e => report .error cmd.info s!"builtin {key} := {n}: {e}"
      | none =>
        -- the toolchain's library is trusted (its registrations are reviewed: README,
        -- "Trusted base"); anywhere else, nothing checks that `n` computes like the native
        -- operation, so the registration is an axiom of whatever depends on `n`
        -- (`builtin int` only says how values print: nothing to trust; the data-primitive
        -- spellings `char`/`list` only name a type the literal is checked against)
        let trusted := s.trustedModule s.module || key == "int" || spellings.contains key
        let g := s.globals.addBuiltin key n
        modify fun s => { s with builtins := (key, n) :: s.builtins,
                                 globals := { g with assumed := if trusted then s.globals.assumed
                                                                else (key, n) :: s.globals.assumed } }
        unless trusted do
          report .warning cmd.info s!"builtin {key} := {n} is not checked: it is an axiom of every declaration that depends on {n} (see `#print axioms`)"
  | "command.lintSet" =>
    -- (P1) the header of a package lint set: `lint-set "scry" "wiz-lint/1" [decl, spans]`
    let name := ((cmd.getArg 1).getStr?).getD ""
    let abi := ((cmd.getArg 2).getStr?).getD ""
    let mut caps : List Lint.Capability := []
    for stx in ((cmd.getArg 3).getArg 1).args do
      match stx.getId? with
      | none => pure ()
      | some n =>
        match Lint.Capability.ofKey? n with
        | some c => caps := c :: caps
        | none => report .error stx.info s!"unknown lint capability '{n}'"
    modify fun s => { s with lintSetDecl := { s.lintSetDecl with name, abi, capabilities := caps.reverse } }
  | "command.lint" =>
    -- (P1) one rule of a package lint set:
    -- `lint W501 "no-raw-path" api warning declaration [decl, spans] noRawPath`
    let code := ((cmd.getArg 1).getId?).getD "_"
    let name := ((cmd.getArg 2).getStr?).getD ""
    let catText := ((cmd.getArg 3).getId?).getD "_"
    let sevText := ((cmd.getArg 4).getId?).getD "_"
    let scopeText := ((cmd.getArg 5).getId?).getD "_"
    let category ← match Lint.Category.ofKey? catText with
      | some c => pure c
      | none => report .error cmd.info s!"unknown lint category '{catText}'"; pure .api
    let defaultSeverity ← match Lint.Severity.ofKey? sevText with
      | some s => pure s
      | none => report .error cmd.info s!"unknown lint severity '{sevText}'"; pure .warning
    let scope ← match Lint.Scope.ofKey? scopeText with
      | some sc => pure sc
      | none => report .error cmd.info s!"unknown lint scope '{scopeText}'"; pure .declaration
    let mut caps : List Lint.Capability := []
    for stx in ((cmd.getArg 6).getArg 1).args do
      match stx.getId? with
      | none => pure ()
      | some n =>
        match Lint.Capability.ofKey? n with
        | some c => caps := c :: caps
        | none => report .error stx.info s!"unknown lint capability '{n}'"
    -- the runner must be declared before the `lint` command (the loader looks it up in
    -- this module's globals; a later definition would not be found)
    let runnerStx := cmd.getArg 7
    let runnerName := (runnerStx.getId?).getD "_"
    let runner := (s.globals.resolveName runnerName).toOption.getD runnerName
    if s.globals.find? runner |>.isNone then
      report .error runnerStx.info s!"the lint rule {code} names '{runnerName}', which is not declared above it"
    let rule : LintRuleDecl := { code, name, category, defaultSeverity, scope,
                                 requires := caps.reverse, runner }
    modify fun s => { s with lintSetDecl := { s.lintSetDecl with rules := s.lintSetDecl.rules.push rule } }
  | "command.printAxioms" =>
    let nStx := cmd.getArg 2
    match s.globals.resolveName ((nStx.getId?).getD "_") with
    | .error e => reportC nStx.info e ErrorCode.ambiguousName
    | .ok n =>
      if !s.globals.contains n then reportC nStx.info s!"unknown declaration '{n}'" ErrorCode.unknownDeclaration
      else match s.globals.axiomsOf n with
        | [] => report .info cmd.info s!"'{n}' does not depend on any axioms"
        | as =>
          -- (a native implementation is trusted to agree with its definition; proofs
          -- never run it, compiled code does)
          let note := if as.any (·.startsWith "native ") then
            "\n(native: an implementation that compiled code runs, trusted to agree with its definition)" else ""
          -- (27a) a `native_refl` axiom
          let note := note ++ if as.any (·.endsWith ".native✝") then
            "\n(.native✝: a closed proposition decided by running it (native_refl, --trust-native, sat_decide_native): trusted are erasure, the interpreter and the native implementations listed)" else ""
          let note := note ++ if as.any (fun a => (a.splitOn ".smt✝").length > 1) then
            "\n(.smt✝N⟨solver⟩: a goal closed by an SMT solver (the smt tactic, --trust-smt): trusted are the solver named in the axiom, Wiz's translation to SMT-LIB (Wiz/Smt/Translate.lean) and the answer cache)" else ""
          report .info cmd.info s!"'{n}' depends on axioms: [{", ".intercalate as}]{note}"
  | "command.foreignType" =>
    -- an opaque C pointer type; values are released with the finalizer
    let name := ((cmd.getArg 1).getId?).getD "_"
    let fin := if (cmd.getArg 2).isNone then "" else (((cmd.getArg 2).getArg 3).getStr?).getD ""
    -- (9i) `(c := "T")`: `T *` in an imported header is this type
    let cty := if (cmd.getArg 3).isNone then [] else [(s!"ctype:{(((cmd.getArg 3).getArg 3).getStr?).getD ""}", name)]
    match addDeclSorted s.globals { name, type := .sort 1, value := none } with
    | .ok g => modify fun s => { s with globals := g.setBuiltins (cty ++ g.builtins), builtins := cty ++ s.builtins,
                                        foreignTypes := (name, fin) :: s.foreignTypes }
    | .error e => reportKernel cmd.info (name) e
  | "command.importC" =>
    -- bind every function of a C header whose types we can marshal
    let header := ((cmd.getArg 1).getStr?).getD "_"
    let isPure := !(cmd.getArg 2).isNone
    -- (9i) opt-outs: `(no_auto)`, `(skip := "names")`
    let opts := (cmd.getArg 3).args
    let noAuto := opts.any (·.args.size == 3)
    let skips := opts.toList.flatMap fun o => match (o.getArg 3).getStr? with
      | some str => (str.splitOn " ").filter (· ≠ "")
      | none => []
    match s.cHeaders header with
    | none => report .error cmd.info s!"{header} was not preprocessed (run through `wiz check` or `wiz run`)"
    | some src =>
      let tyOf (k : RVal.FKind) (st : CommandState R) : Term R := match k with
        | .k 'n' => .const "Nat" []
        | .k 'f' => .const "IO.Float64" []
        | .k 's' => .const "String" []
        | .k 'b' => .const "Bool" []
        | .k 'y' => .const "IO.Bytes" []
        | .k 'Y' => .const "IO.Bytes" []
        | .k 'p' => .const "_" []
        | .struct c h fs =>
          let key := s!"cstruct:{(RVal.FKind.struct c h fs).toKey}"
          .const (((st.builtins.find? (·.1 == key)).map (·.2)).getD "_") []
        | _ => .unit 1
      let w : Term R := .qlit QuantitySyntax.explicitDefault
      let (funcs, structs) := FFI.parseHeaderFull src
      -- glue code may call these, and needs the header
      let usable := funcs.toList.filterMap fun f => do
        if f.variadic then none
        let ps ← f.params.mapM FFI.GTy.ofC
        pure (f.name, ps, ← FFI.GTy.ofC f.ret)
      -- (a field glue can't use is `void`: it can't be read, and a local of the struct must be initialised)
      let hstructs := structs.toList.filterMap fun st => st.fields.map fun fs =>
        (st.spelling, fs.map fun (f, t) => (f, (FFI.GTy.ofC t).getD .void))
      let hstructs := hstructs.flatMap fun (sp, fs) => (sp, fs) :: (((structs.find? (·.spelling == sp)).map (·.aliases)).getD []).map (·, fs)
      modify fun s => { s with cFuncs := usable ++ s.cFuncs, cCode := s.cCode.push s!"#include <{header}>",
                               cStructs := hstructs ++ s.cStructs }
      let structOf (sp : String) : Option FFI.CStruct := structs.find? (·.spelling == sp)
      let spellings (sp : String) : List String := sp :: ((structOf sp).map (·.aliases)).getD []
      let skipped (sp : String) : Bool := (spellings sp).any skips.contains
      -- the Wiz name of a C struct: its typedef name if it has one
      let wizName (sp : String) : Name :=
        "C." ++ (match ((structOf sp).map (·.aliases)).getD [] with
          | a :: _ => a
          | [] => sp.replace "struct " "struct_")
      -- (9i) a C struct by value, as a Wiz structure: a `c_struct` declared for it, or one
      -- made here (`C.div_t`, `C.struct_timespec`) when every field can be marshalled
      let rec structFor (sp : String) (fuel : Nat) : StateM (CommandState R) (Option RVal.FKind) := do
        if fuel == 0 || noAuto || skipped (sp) then return none
        let st ← get
        let mine := st.builtins.find? fun (k, _) => k.startsWith "cstruct:" &&
          match RVal.FKind.parseOne (k.drop 8).toString.toList with
          | some (.struct c _ _, _) => (spellings sp).contains c
          | _ => false
        if let some (k, _) := mine then return (RVal.FKind.parseOne (k.drop 8).toString.toList).map (·.1)
        let some { fields := some fs, .. } := structOf sp | return none
        let mut lines : Array String := #[]
        for (f, t) in fs do
          let t := match t with | .const t => t | t => t
          let fty ← match t with
            | .int "_Bool" => pure (some "Bool")
            | .int _ => pure (some "Nat")
            | .float _ => pure (some "IO.Float64")
            | .ptr (.int "char") | .ptr (.const (.int "char")) => pure (some "String")
            | .array (.int c) (some _) | .array (.const (.int c)) (some _) =>
              pure (if c == "char" || c == "unsigned char" || c == "signed char" then some "IO.Bytes" else none)
            | .struct sp' => do
              match ← structFor sp' (fuel - 1) with
              | some k => pure ((← get).builtins.find? (·.1 == s!"cstruct:{k.toKey}") |>.map (·.2))
              | none => pure none
            | _ => pure none
          let some fty := fty | return none
          lines := lines.push s!"  {f} : {fty}"
        let text := s!"c_struct \"{sp}\" (header := \"{header}\") {wizName sp} where\n{"\n".intercalate lines.toList}\n"
        let st ← get
        let some (stx, _) := (parseCommand text.toList.toArray st.tables 0).toOption | return none
        let n0 := st.messages.size
        elabCommand stx
        let st' ← get
        if (st'.messages.extract n0 st'.messages.size).any (·.severity == .error) then
          -- (a field name Wiz can't take, say): leave the struct out
          set { st' with messages := st'.messages.extract 0 n0 }
          return none
        let k := st'.builtins.find? fun (k, x) => x == wizName sp && k.startsWith "cstruct:"
        return k.bind fun (k, _) => (RVal.FKind.parseOne (k.drop 8).toString.toList).map (·.1)
      -- (9i) a pointer to a struct (or to an opaque typedef): a foreign type, the user's
      -- (`foreign_type T (c := "FILE")`) or one made here (no finalizer)
      let ptrFor (sp : String) : StateM (CommandState R) (Option Name) := do
        if noAuto || skipped sp then return none
        let st ← get
        if let some (_, n) := st.builtins.find? fun (k, _) => k.startsWith "ctype:" && (spellings sp).contains (k.drop 6).toString then
          return some n
        let n := wizName sp
        if st.foreignTypes.any (·.1 == n) then return some n
        if st.globals.contains n then return none
        match addDeclSorted st.globals { name := n, type := .sort 1, value := none } with
        | .ok g =>
          let key := s!"ctype:{sp}"
          modify fun s => { s with globals := g.addBuiltin key n, builtins := (key, n) :: s.builtins,
                                   foreignTypes := (n, "") :: s.foreignTypes }
          return some n
        | .error _ => return none
      let rec kindOf (t : FFI.CType) (isResult : Bool) : StateM (CommandState R) (Option (RVal.FKind × Option Name)) := match t with
        | .const t => kindOf t isResult
        | .int "_Bool" => pure (some (.k 'b', none))
        | .int _ => pure (some (.k 'n', none))
        | .float _ => pure (some (.k 'f', none))
        | .void => pure (if isResult then some (.k 'v', none) else none)
        | .struct sp => do pure ((← structFor sp 8).map (·, none))
        | .ptr t => match t with
          | .int "char" | .const (.int "char") => pure (some (.k 's', none))
          | .struct sp | .const (.struct sp) => do pure ((← ptrFor sp).map fun n => (RVal.FKind.k 'p', some n))
          | _ => pure none
        | _ => pure none
      -- (9i) a read-only buffer and its length (`const void *buf, size_t n`): `Bytes`
      let lenNames := ["n", "__n", "len", "__len", "nbytes", "__nbytes", "length", "__length"]
      -- (21ag) a `char *`, `unsigned char *` or `signed char *` (and `uint8_t *`, a
      -- typedef for `unsigned char`) with a length is a buffer too; without one a
      -- `char *` is still the NUL-terminated `String`
      let isChar (t : FFI.CType) : Bool := match t with
        | .int n | .const (.int n) => n == "char" || n == "unsigned char" || n == "signed char"
        | _ => false
      let isBuf (t : FFI.CType) : Bool := match t with
        | .ptr (.const .void) => true
        | .ptr t => isChar t
        | _ => false
      -- (21ag) a `const` pointer is borrowed for the call (`y`); a writable one (`Y`) is
      -- copied, so C never changes a Wiz `Bytes` value (it is functional)
      let isConstPtr (t : FFI.CType) : Bool := match t with
        | .ptr (.const _) => true
        | _ => false
      for f in funcs do
        let name : Name := "C." ++ f.name
        if f.variadic || (← get).globals.contains name || skips.contains f.name then continue
        -- the parameters, with buffers and their lengths as one
        let names := f.paramNames ++ List.replicate (f.params.length - f.paramNames.length) ""
        let arr := (f.params.zip names).toArray
        let mut ps : Array (FFI.CType × Bool × Bool) := #[] -- (type, is a buffer, writable)
        let mut i := 0
        while i < arr.size do
          let t := arr[i]!.1
          let isLen := match arr[i + 1]? with
            | some (l, ln) => (match l with | .int _ | .const (.int _) => true | _ => false) && lenNames.contains ln
            | none => false
          if !noAuto && isBuf t && isLen then
            ps := ps.push (t, true, !isConstPtr t); i := i + 2
          else
            ps := ps.push (t, false, false); i := i + 1
        let mut ks : Array (RVal.FKind × Option Name) := #[]
        let mut ok := true
        for (t, isb, wr) in ps do
          if isb then ks := ks.push (.k (if wr then 'Y' else 'y'), none)
          else match ← kindOf t false with
            | some k => ks := ks.push k
            | none => ok := false; break
        if !ok then continue
        let some (rk, rn) ← kindOf f.ret true | continue
        let st ← get
        let ty1 (k : RVal.FKind × Option Name) : Term R := match k.2 with
          | some n => .const n []
          | none => tyOf k.1 st
        let res := if isPure then ty1 (rk, rn) else .app (.const "IO" []) (ty1 (rk, rn))
        -- (9i) a foreign pointer result gets its type's finalizer (`foreign_type … (c := …)`)
        let fin := match rn with
          | some n => (List.lookup n (st.foreignTypes : List (Name × String))).getD ""
          | none => ""
        let ty := ks.toList.foldr (fun k acc => .pi "_" .default w (ty1 k) acc .hole) res
        let key : Name := s!"extern:{f.name}:{String.join (ks.toList.map (·.1.toKey))}:{rk.toKey}:{if isPure then "pure" else "io"}:{header}:{fin}"
        match addDeclSorted st.globals { name, type := ty, value := none } with
        | .ok g => modify fun s => { s with builtins := (key, name) :: s.builtins,
                                            globals := g.addBuiltin key name }
        | .error e => reportKernel cmd.info (name) e
  | "command.glue" =>
    -- a foreign function defined by checked C code
    let name := ((cmd.getArg 1).getId?).getD "_"
    let binders := (cmd.getArg 2).args
    let body := ((cmd.getArg 6).getStr?).getD ""
    if s.globals.contains name then reportDup (cmd.getArg 1).info name
    else
      let elabTy := runElab (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) s.globals
        (elabDeclTerms binders (some (cmd.getArg 4)) none cmd.info) []
      match elabTy with
      | .error e => reportErr e
      | .ok (ty, _) =>
        let names := (binders.flatMap Elab.binderViews).toList.map (·.name)
        let kind (t : Term R) : Option RVal.FKind := match t with
          | .unit _ => some (.k 'v')
          | t => match (Term.spine t).1 with
            | .const "Nat" _ => some (.k 'n') | .const "UInt64" _ => some (.k 'u') | .const "Float64" _ => some (.k 'f')
            | .const "IO.UInt64" _ => some (.k 'u') | .const "IO.Float64" _ => some (.k 'f')
            | .const "String" _ => some (.k 's') | .const "Bool" _ => some (.k 'b')
            | .const n _ => if s.foreignTypes.any (·.1 == n) then some (.k 'p') else structKind? n
            | _ => none
        let rec gparams : Term R → List (Term R) × Term R
          | .pi _ _ _ A B _ => let (ps, r) := gparams B; (A :: ps, r)
          | t => ([], t)
        let (ps, res) := gparams ty
        let (io, res) := match Term.spine res with
          | (.const "IO" _, [A]) => (true, A)
          | _ => (false, res)
        match ps.mapM kind, kind res with
        | some ks, some rk =>
          if names.length != ks.length then report .error cmd.info "glue: every parameter needs a name" else
          let gty (k : RVal.FKind) : FFI.GTy := match k with
            | .k 'f' => .dbl | .k 's' => .str | .k 'v' => .void | .k 'p' => .ptr | .struct c _ _ => .struct c | _ => .int
          let cty (k : RVal.FKind) : String := match k with
            | .k 'f' => "double" | .k 's' => "const char *" | .k 'v' => "void" | .k 'b' => "int" | .k 'p' => "void *"
            | .struct c _ _ => c | _ => "uint64_t"
          let pairs := (names.zip ks).filter (·.2 != .k 'v')
          -- (9i) the structs in scope: the `c_struct`s (their declared fields), and the headers'
          let declared := s.builtins.filterMap fun (key, _) =>
            if !key.startsWith "cstruct:" then none else
            match RVal.FKind.parseOne (key.drop 8).toString.toList with
            | some (.struct c _ fs, _) => some (c, fs.filterMap fun (f, k) => match k with
                | .k 'e' | .k 'y' => none
                | k => some (f, gty k))
            | _ => none
          match FFI.checkGlue body (pairs.map fun (x, k) => (x, gty k)) s.cFuncs (gty rk) (s.cStructs ++ declared) with
          | .error e => report .error (cmd.getArg 6).info s!"glue: {e}"
          | .ok () =>
            let cname := "wiz_glue_" ++ ((C.mangle name).drop 2).toString
            let cparams := ", ".intercalate (pairs.map fun (x, k) => s!"{cty k} {x}")
            let code := s!"static {cty rk} {cname}({if cparams.isEmpty then "void" else cparams}) \{
{body}
}"
            let key : Name := s!"extern:{cname}:{String.join (ks.map (·.toKey))}:{rk.toKey}:{if io then "io" else "pure"}::{finOf res}"
            match addDeclSorted s.globals { name, type := ty, value := none } with
            | .ok g =>
              modify fun s => { s with builtins := (key, name) :: s.builtins,
                                       globals := g.addBuiltin key name,
                                       cCode := s.cCode.push code,
                                       cFuncs := (cname, pairs.map (gty ·.2), gty rk) :: s.cFuncs }
            | .error e => reportKernel cmd.info (name) e
        | _, _ =>
          let msg := "a glue function's arguments and result must be Nat, UInt64, Float64, String, Bool, Unit, a foreign type or a c_struct (the result may be in IO)"
          report .error cmd.info msg
  | "command.cStruct" =>
    -- (9i) a Wiz structure standing for a C struct, passed to and from C by value
    let name := ((cmd.getArg 3).getId?).getD "_"
    let header := if (cmd.getArg 2).isNone then "" else (((cmd.getArg 2).getArg 3).getStr?).getD ""
    let ctype := if (cmd.getArg 1).isNone then "wiz_s" ++ ((C.mangle name).drop 1).toString
      else (((cmd.getArg 1).getArg 0).getStr?).getD "_"
    let fields := (cmd.getArg 5).args
    if s.globals.contains name then reportDup (cmd.getArg 3).info name
    else if fields.isEmpty then report .error cmd.info "a c_struct needs at least one field"
    else if ctype.contains ':' || ctype.contains '|' || ctype.contains '<' || header.contains ':' || header.contains '|' then
      report .error cmd.info "c_struct: unexpected characters in the C type or header"
    else
      -- each field's type, on its own (fields may not depend on each other)
      let fieldKind (f : Syntax) : Except (SourceInfo × String) (String × RVal.FKind) := do
        let fname := ((f.getArg 2).getId?).getD "_"
        let q0 := !(f.getArg 1).isNone && ((f.getArg 1).getArg 0 |>.getArg 0).getNat? == some 0
        if q0 then return (fname, .k 'e')
        match runElab (macros := s.macros) (builtins := s.builtins) (termElabs := s.termElabs) (classes := s.classes) (instances := s.instances) s.globals
            (elabDeclTerms #[] (some (f.getArg 4)) none f.info) [] with
        | .error e => throw (e.info, s!"c_struct field {fname}: {e.msg} (fields may not depend on other fields)")
        | .ok (ty, _) =>
          let k : Option RVal.FKind := match (Term.spine ty).1 with
            | .const "Nat" _ => some (.k 'n')
            | .const "UInt64" _ => some (.k 'u')
            | .const "Float64" _ => some (.k 'f')
            | .const "IO.UInt64" _ => some (.k 'u')
            | .const "IO.Float64" _ => some (.k 'f')
            | .const "String" _ => some (.k 's')
            | .const "Bool" _ => some (.k 'b')
            -- a byte array `char f[N]`: its size comes from the header
            | .const "IO.Bytes" _ => if header != "" then some (.k 'y') else none
            | .const n _ => if s.foreignTypes.any (·.1 == n) then some (.k 'p') else structKind? n
            | _ => none
          match k with
          | some k => pure (fname, k)
          | none => throw (f.info, s!"c_struct field {fname}: a field must be Nat, UInt64, Float64, String, Bool, a foreign type, another c_struct or (with a header) Bytes")
      match fields.toList.mapM fieldKind with
      | .error (info, e) => report .error info e
      | .ok kinds =>
        let parse (text : String) : Option Syntax := match parseCommand text.toList.toArray s.tables 0 with
          | .ok (stx, _) => some stx
          | .error _ => none
        match parse s!"structure {name} where" with
        | none => report .error cmd.info "internal error: c_struct"
        | some frame =>
          let n0 := (← get).messages.size
          elabCommand ((frame.setArg 6 (Syntax.mkNull fields)).setArg 7 (cmd.getArg 6))
          if (← get).messages.extract n0 (← get).messages.size |>.any (·.severity == .error) then return
          let k : RVal.FKind := .struct ctype header kinds
          let code := if header == "" then C.structDefinition ctype kinds else s!"#include <{header}>"
          modify fun s => { s with builtins := (s!"cstruct:{k.toKey}", name) :: s.builtins,
                                   globals := s.globals.addBuiltin (s!"cstruct:{k.toKey}") name,
                                   cCode := if s.cCode.contains code then s.cCode else s.cCode.push code }
  | "command.linkC" =>
    -- (9f) an unchecked C source file, compiled and linked with the program
    let rel := ((cmd.getArg 1).getStr?).getD ""
    let file ← match s.cSources with
      | none => pure (some rel)
      | some resolve => pure (resolve s.module rel)
    match file with
    | none => report .error (cmd.getArg 1).info s!"link_c: no file {rel} (paths are relative to the .wiz file)"
    | some f => unless s.linkC.contains f do modify fun s => { s with linkC := s.linkC.push f }
  | "command.linkLib" =>
    -- (9f) a library to link with (`-lNAME`)
    let lib := ((cmd.getArg 1).getStr?).getD ""
    if lib.isEmpty || lib.startsWith "-" || lib.any Char.isWhitespace then
      report .error (cmd.getArg 1).info s!"link_lib: give the library's name, as in link_lib \"m\" for -lm"
    else unless s.linkLibs.contains lib do modify fun s => { s with linkLibs := s.linkLibs.push lib }
  | "command.extern" =>
    -- an axiom, bound to a C function: the marshalling follows the Wiz type
    let cname := ((cmd.getArg 1).getStr?).getD "_"
    let header := if (cmd.getArg 2).isNone then "" else (((cmd.getArg 2).getArg 3).getStr?).getD ""
    let name := ((cmd.getArg 3).getId?).getD "_"
    if s.globals.contains name then reportDup (cmd.getArg 3).info name
    else
      let elabTy := runElab (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) s.globals
        (elabDeclTerms #[] (some (cmd.getArg 5)) none cmd.info) []
      match elabTy with
      | .error e => reportErr e
      | .ok (ty, _) =>
        let kind (t : Term R) : Option RVal.FKind := match t with
          | .unit _ => some (.k 'v')
          -- a type variable: any Wiz value, passed as it is
          | .var _ => some (.k 'w')
          | t => match (Term.spine t).1 with
            | .const "Nat" _ => some (.k 'n')
            | .const "UInt64" _ => some (.k 'u')
            | .const "Float64" _ => some (.k 'f')
            | .const "String" _ => some (.k 's')
            | .const "Bool" _ => some (.k 'b')
            | .const "IO.UInt64" _ => some (.k 'u') | .const "IO.Float64" _ => some (.k 'f')
            | .const "IO.Bytes" _ | .const "Std.Array" _ | .const "Std.Str" _ | .const "Std.StrMap" _ => some (.k 'w')
            | .var _ => some (.k 'w')
            | .const n _ =>
              if s.foreignTypes.any (·.1 == n) then some (.k 'p')
              -- (9i) a structure declared with `c_struct`: the C struct, by value
              else if let some k := structKind? n then some k
              -- a Wiz data type (`UIntN w`): the value as it is, for runtime natives
              else if (s.globals.find? n).any (·.value.isSome) then some (.k 'w') else none
            | _ => none
        let rec params : Term R → List (Term R × Term R) × Term R
          | .pi _ _ q A B _ => let (ps, r) := params B; ((q, A) :: ps, r)
          | t => ([], t)
        let (ps, res) := params ty
        let (io, res) := match Term.spine res with
          | (.const "IO" _, [A]) => (true, A)
          | _ => (false, res)
        -- erased parameters (`{A : Type}`) are passed as ◾ and ignored
        -- a runtime native (`wiz_…`, runtime/) takes and returns any other Wiz value
        -- as it is: an opaque type's (`Chan p`, `MVar A`), a closure, a Σ pair (25a)
        let kind (t : Term R) : Option RVal.FKind :=
          match kind t with
          | some k => some k
          | none => if cname.startsWith "wiz_" then some (.k 'w') else none
        -- (9g) a function is passed as a callback: borrowed for the call, or, as a
        -- `Callback T`, owned by the C side (runtime natives take closures as they are)
        let native := cname.startsWith "wiz_"
        let callback? (A : Term R) : Option (Option RVal.FKind) :=
          if native then none else
          match A with
          | .pi .. => some ((ffiCallSig A).map (.callback false ·))
          | A => match Term.spine A with
            | (.const "IO.Callback" _, [T]) => some ((ffiCallSig T).map (.callback true ·))
            | _ => none
        let pkind (qa : Term R × Term R) : Option RVal.FKind :=
          if qa.1 == .qlit 0 then some (.k 'e') else
          match callback? qa.2 with
          | some k => k
          | none => kind qa.2
        match ps.mapM pkind, kind res with
        | some ks, some rk =>
          if !io && ks.any (fun k => match k with | .callback _ c => c.io | _ => false) then
            report .error cmd.info "a foreign function that takes a callback in IO must be in IO itself"
          -- (linear-case stage 2) side effects live in `IO` (the world), never in an
          -- erasable or contentless result: a pure `… → Unit` call has nothing to keep, so
          -- erasure may drop it (inside an erased position, an erased closure, a dead `let`)
          else if resultContentless s.globals (eval s.globals [] ty) then
            report .error cmd.info ("a foreign function's result must carry something at run time: this one returns " ++
              "Unit, a proposition, a type or another value with no runtime content (outside IO), so compiled code " ++
              "may drop the call. A pure extern returns data; an effect belongs in IO (`… → IO Unit`)")
          else
          let key : Name := s!"extern:{cname}:{String.join (ks.map (·.toKey))}:{rk.toKey}:{if io then "io" else "pure"}:{header}:{finOf res}"
          match addDeclSorted s.globals { name, type := ty, value := none } with
          | .ok g => modify fun s => { s with builtins := (key, name) :: s.builtins,
                                              globals := g.addBuiltin key name }
          | .error e => reportKernel cmd.info (name) e
        | _, _ =>
          let msg := "a foreign function's arguments and result must be Nat, UInt64, Float64, String, Bool, Unit, a c_struct, a Wiz data type or a function of those (a callback; the result may be in IO)"
          report .error cmd.info msg
  | "command.export" =>
    -- (9g) a C symbol for a Wiz function: the inverse of `extern`
    let cname := ((cmd.getArg 1).getStr?).getD "_"
    let fStx := cmd.getArg 2
    let f0 := (fStx.getId?).getD "_"
    let f := (s.globals.resolveName f0).toOption.getD f0
    match s.globals.find? f with
    | none => reportC fStx.info s!"unknown declaration '{f}'" ErrorCode.unknownDeclaration
    | some d =>
      -- an optional type, which must be the definition's
      let ty? : Except (ElabError R) (Term R) :=
        if (cmd.getArg 3).isNone then pure d.type else do
          let (ty, _) ← runElab (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) s.globals
            (elabDeclTerms #[] (some ((cmd.getArg 3).getArg 1)) none cmd.info) []
          pure ty
      match ty? with
      | .error e => reportErr e
      | .ok ty =>
        if !d.levelParams.isEmpty then report .error fStx.info s!"{f} has universe parameters: only closed functions can be exported"
        else if !convTy s.globals #[] (eval s.globals [] d.type) (eval s.globals [] ty) then
          report .error (cmd.getArg 3).info s!"{f} has type {d.type.pretty [] (some s.globals)}, not {ty.pretty [] (some s.globals)}"
        else if !C.isCIdent cname then report .error (cmd.getArg 1).info s!"{cname} is not a C identifier"
        else if s.builtins.any (fun (k, _) => (RVal.ExternSig.ofExportKey? k).any (·.cname == cname)) then
          report .error (cmd.getArg 1).info s!"{cname} is exported already"
        else match ffiCallSig ty with
          | none =>
            report .error cmd.info "an exported function's arguments must be Nat, UInt64, Float64, String, Bool, a foreign pointer or a Wiz data type, and its result one of those (not a foreign pointer) or Unit, maybe in IO"
          | some c =>
            let key : Name := s!"export:{cname}:{String.ofList c.params}:{c.result}:{if c.io then "io" else "pure"}"
            modify fun s => { s with builtins := (key, f) :: s.builtins }
  | "command.attrMacro" =>
    let k := ((cmd.getArg 3).getId?).getD "_"
    let f := ((cmd.getArg 5).getId?).getD "_"
    let hasType (T : Name) := runElab s.globals do
      let (_, ty) ← Elab.infer {} (.node cmd.info "term.ident" #[cmd.getArg 5])
      let macroTy ← evalIn {} (.const T [])
      unifyAt {} cmd macroTy ty
    -- (HD8) a command macro expands one command into several
    let isCommandMacro := k.startsWith "command." && s.globals.contains "CommandMacro" &&
      (hasType "CommandMacro" matches .ok ())
    if isCommandMacro then
      modify fun s => { s with cmdMacros := (k, f) :: s.cmdMacros }
      remakeMetaCode
    else match hasType "Macro" with
    | .error e => report .error e.info s!"{f} is not a macro: {e.msg}"
    | .ok () =>
      modify fun s => { s with procMacros := (k, f) :: s.procMacros }
      remakeMetaCode
  | "command.appUnexpander" =>
    -- (11r) `app_unexpander c | `(term| $_ $x …) => `(term| …)`: printing notation for `c`
    let c0 := ((cmd.getArg 1).getId?).getD "_"
    let c := (s.globals.resolveName c0).toOption.getD c0
    let mut entries := #[]
    for alt in (cmd.getArg 2).args do
      let lhs := (alt.getArg 1).args[0]?.getD .missing
      let rhs := alt.getArg 3
      unless lhs.kind == "quote.term" && rhs.kind == "quote.term" do
        report .error alt.info "an unexpander rule is `| `(term| pattern) => `(term| notation)`"
        return
      let pat := ppNormalize [] (lhs.getArg 3)
      let arity ← match ppAppPattern? pat with
        | some (_, n) => pure n
        | none =>
          report .error alt.info "an unexpander's pattern is an application `$_ $x …` (or `$_`)"
          return
      -- the head is the constant, whatever the pattern calls it
      let pat := match pat with
        | .node i "term.app" #[_, args] => .node i "term.app" #[Tagged.identStx c, args]
        | _ => Tagged.identStx c
      entries := entries.push ({ head := c, arity, how := .rule pat (ppNormalize [] (rhs.getArg 3)) } : UnexpanderEntry)
    -- the first alternative is tried first
    modify fun s => CommandState.refreshPP { s with ppUser := entries.toList ++ s.ppUser }
  | "command.attrUnexpander" =>
    -- (11r) `attribute [app_unexpander c] f` with `f : Unexpander` (a `Macro`)
    let c0 := ((cmd.getArg 3).getId?).getD "_"
    let c := (s.globals.resolveName c0).toOption.getD c0
    let f := ((cmd.getArg 5).getId?).getD "_"
    let ok := runElab s.globals do
      let (_, ty) ← Elab.infer {} (.node cmd.info "term.ident" #[cmd.getArg 5])
      let macroTy ← evalIn {} (.const "Macro" [])
      unifyAt {} cmd macroTy ty
    match ok with
    | .error e => report .error e.info s!"{f} is not an unexpander (a `Syntax → MacroM Syntax`): {e.msg}"
    | .ok () =>
      unless s.globals.contains c do
        report .error (cmd.getArg 3).info s!"unknown constant {c}"
        return
      modify fun s => CommandState.refreshPP { s with ppUser := { head := c, arity := 0, how := .fn f } :: s.ppUser }
  | "command.setOption" =>
    -- (11r, TT-04) every option is looked up in the registry (`optDecls`) and parsed by
    -- its declared type; `pp.notation`/`pp.all` keep their effect on the pretty printer
    let optStx := cmd.getArg 1
    let opt := (optStx.getId?).getD ""
    let valueOf (kind : OptKind) (stx : Syntax) : Except String OptValue :=
      match kind with
      | .boolean => match stx with
        | .ident _ "true" => .ok (.bool true)
        | .ident _ "false" => .ok (.bool false)
        | _ => .error kind.expects
      | .natural => match stx.getNat? with
        | some n => .ok (.nat n)
        | none => .error kind.expects
      | .string => match stx.getStr? with
        | some s => .ok (.str s)
        | none => .error kind.expects
      | .name => match stx.getId? with
        | some n => .ok (.name n)
        | none => .error kind.expects
    match s.optDecl? opt with
    | none =>
      report .error optStx.info
        s!"unknown option '{opt}' (registered: {", ".intercalate (s.optDecls.map (·.name))})"
    | some d =>
      match valueOf d.kind (cmd.getArg 2) with
      | .error e => report .error (cmd.getArg 2).info s!"option '{opt}' {e}"
      | .ok v =>
        match d.validate v with
        | .error e => report .error (cmd.getArg 2).info s!"option '{opt}' {e}"
        | .ok () => modify fun s => s.setOptValue d v
  | "command.registerAttribute" =>
    -- (TT-04) a user attribute: a no-op with a flag payload. Its applications are data
    -- in the state, so `local` can drop them with the module.
    let nameStx := cmd.getArg 1
    let n := (nameStx.getId?).getD "_"
    if n == "_" || n.isEmpty then
      report .error nameStx.info "register_attribute needs a name"
    else if let some d := s.attrDecl? n then
      report .error nameStx.info s!"attribute '{d.name}' is already registered"
    else
      modify fun s => { s with attrDecls := { name := n, payload := .flag, action := .noop } :: s.attrDecls }
  | "command.registerOption" =>
    -- (TT-04) a user option: typed (Bool/Nat/String/Name) and a no-op unless it is one
    -- of the printing options above.
    let nameStx := cmd.getArg 1
    let n := (nameStx.getId?).getD "_"
    let kindStx := cmd.getArg 3
    let kindName := (kindStx.getId?).getD ""
    let kind? : Option OptKind := match kindName with
      | "Bool" => some .boolean
      | "Nat" => some .natural
      | "String" => some .string
      | "Name" => some .name
      | _ => none
    match kind? with
    | none => report .error kindStx.info s!"unknown option type '{kindName}' (use Bool, Nat, String or Name)"
    | some kind =>
      let valueOf (stx : Syntax) : Except String OptValue :=
        match kind with
        | .boolean => match stx with
          | .ident _ "true" => .ok (.bool true)
          | .ident _ "false" => .ok (.bool false)
          | _ => .error kind.expects
        | .natural => match stx.getNat? with
          | some m => .ok (.nat m)
          | none => .error kind.expects
        | .string => match stx.getStr? with
          | some str => .ok (.str str)
          | none => .error kind.expects
        | .name => match stx.getId? with
          | some name => .ok (.name name)
          | none => .error kind.expects
      match valueOf (cmd.getArg 5) with
      | .error e => report .error (cmd.getArg 5).info s!"option '{n}' {e}"
      | .ok v =>
        if n == "_" || n.isEmpty then report .error nameStx.info "register_option needs a name"
        else if let some d := s.optDecl? n then
          report .error nameStx.info s!"option '{d.name}' is already registered"
        else
          -- a `--set-option NAME=VALUE` for this option is validated here, where its
          -- declared type is known (the CLI carries the text, not a typed value)
          match s.cliOptions.find? (fun kv => kv.1 == n) with
          | some (_, text) =>
            match parseOptText kind text with
            | some _ => modify fun s => { s with optDecls := { name := n, kind, default := v } :: s.optDecls }
            | none => report .error nameStx.info s!"--set-option {n}={text}: {kind.expects}"
          | none => modify fun s => { s with optDecls := { name := n, kind, default := v } :: s.optDecls }
  | "command.attr" =>
    -- (TT-04) `attribute [foo args] x`: the registry says what `foo` takes and does
    let aStx := cmd.getArg 2
    let a := (aStx.getId?).getD "_"
    let targetStx := cmd.getArg 5
    let args := (cmd.getArg 3).args
    let argText (x : Syntax) : String := match x with
      | .ident _ n => n
      | .atom _ v => v
      | .node _ _ #[a] => match a.getStr? with
        | some s => s
        | none => (a.getNat?.map toString).getD (toString (repr x))
      | _ => toString (repr x)
    match s.attrDecl? a with
    | none =>
      report .error aStx.info
        s!"unknown attribute '{a}' (registered: {", ".intercalate (s.attrDecls.map (·.name))})"
    | some d =>
      let parsed : Except String (Array Syntax) := match d.payload with
        | .flag => if args.isEmpty then .ok #[] else .error s!"attribute '[{d.name}]' {d.payload.expects}"
        | .name =>
          if args.size == 1 && args[0]!.getId?.isSome then .ok args
          else .error s!"attribute '[{d.name}]' {d.payload.expects}"
        | .nameOptName =>
          if args.size ≤ 2 && args.all (fun x => x.getId?.isSome) then .ok args
          else .error s!"attribute '[{d.name}]' {d.payload.expects}"
        | .nameOptNat =>
          if args.isEmpty then .ok #[] else
          if args.size == 1 && args[0]!.getNat?.isSome then .ok args
          else .error s!"attribute '[{d.name}]' {d.payload.expects}"
      match parsed with
      | .error e => report .error cmd.info e
      | .ok args =>
        match d.action with
        | .noop =>
          let f := s.globals.resolve ((targetStx.getId?).getD "_")
          match s.globals.find? f with
          | none => reportC targetStx.info s!"unknown declaration '{f}'" ErrorCode.unknownDeclaration
          | some _ =>
            modify fun s => { s with attrUses := (d.name, f, args.map argText) :: s.attrUses }
        | .inline =>
          -- `attribute [inline] f` (22i): compiled code substitutes `f`'s body where `f`
          -- is applied to all its arguments. Registered as the builtin key `inline`; the
          -- kernel doesn't see it.
          let f := s.globals.resolve ((targetStx.getId?).getD "_")
          match s.globals.find? f with
          | none => reportC targetStx.info s!"unknown declaration '{f}'" ErrorCode.unknownDeclaration
          | some decl =>
            if decl.value.isNone then report .error targetStx.info s!"{f} has no definition to inline"
            else if s.builtins.any (fun (k, x) => x == f && !k.startsWith RVal.exportPrefix) then
              report .error targetStx.info s!"{f} is a builtin, foreign or inline function already"
            else
              modify fun s => { s with builtins := s.builtins ++ [(inlineKey, f)],
                                       globals := s.globals.addBuiltinBack inlineKey f }
        | .termElab =>
          -- (B1) `attribute [term_elab k] f`: `f : TermElab` (Syntax → TacticM Unit)
          -- elaborates the term syntax `k`, in `check` against the expected type and in
          -- `infer` against a fresh type metavariable. The kind must be a syntax kind
          -- declared already (`syntax "τ" : term` is `term.τ`); a registration changes
          -- how every later term of that kind elaborates, so it is not a `local`
          -- attribute (the `local` check above refuses it, like `[tactic]`/`[deriver]`).
          let kindStx := args[0]!
          let k := (kindStx.getId?).getD "_"
          let f0 := ((targetStx.getId?).getD "_")
          -- the kernel name (a namespace or `open` may be needed; a private one keeps
          -- its private name, which is what the interpreter's `.global` looks up)
          let f := (s.globals.resolveName f0).toOption.getD (s.globals.resolve f0)
          if !s.tables.kinds.contains k then
            reportC kindStx.info
              s!"attribute [term_elab {k}]: unknown syntax kind '{k}' (declare it with `syntax … : term`)" ErrorCode.unknownSyntax
          else
            let ok := runElab s.globals do
              let (_, ty) ← Elab.infer {} (.node cmd.info "term.ident" #[cmd.getArg 5])
              let termElabTy ← evalIn {} (.const "TermElab" [])
              unifyAt {} cmd termElabTy ty
            match ok with
            | .error e => reportC e.info s!"{f} is not a term elaborator: {e.msg}" e.code
            | .ok () =>
              modify fun s => { s with termElabs := (k, f) :: s.termElabs }
              remakeMetaCode
        | _ =>
          report .error cmd.info s!"attribute '[{d.name}]' has no generic form"

  | "command.attrTactic" =>
    let k := ((cmd.getArg 3).getId?).getD "_"
    let f := ((cmd.getArg 5).getId?).getD "_"
    let ok := runElab s.globals do
      let (_, ty) ← Elab.infer {} (.node cmd.info "term.ident" #[cmd.getArg 5])
      let tacticTy ← evalIn {} (.const "Tactic" [])
      unifyAt {} cmd tacticTy ty
    match ok with
    | .error e => report .error e.info s!"{f} is not a tactic: {e.msg}"
    | .ok () =>
      modify fun s => { s with tactics := (k, f) :: s.tactics }
      remakeMetaCode
  | "command.attrMatchPattern" =>
    -- a definition in pattern position: its body is a constructor application, and
    -- `expandPattern` puts it in place of `f p…`. The candidate was recorded when the `def`
    -- was elaborated (`isCtorShapedStx`); a def whose body is not one cannot be a pattern.
    -- (the rule is `attribute [match_pattern] f`, five slots: the target is 4, unlike
    -- `[hint …]` which has an optional slot before it)
    let nStx := cmd.getArg 4
    let n := (nStx.getId?).getD "_"
    match s.matchPatDefs.find? (·.1 == n) with
    | some mp =>
      if s.matchPats.any (·.1 == n) then
        report .warning nStx.info s!"duplicate `[match_pattern]` registration for '{n}'"
      else
        modify fun s => { s with matchPats := mp :: s.matchPats }
    | none =>
      report .error nStx.info s!"'{n}' cannot be used as a pattern: its body is not a constructor application"
  | "command.attrSimp" =>
    -- (6h S2) `attribute [simp] f` / `[simp 500] f`: `f`'s type, after its `∀` binders,
    -- must be an equation; it goes into the default set `simp` reads. The set is data in
    -- the state (not the kernel environment), so `local` can drop it with its module and
    -- a cached import replays it.
    let prio := if (cmd.getArg 3).isNone then 1000 else
      (((if (cmd.getArg 3).isOfKind "null" then (cmd.getArg 3).getArg 0 else cmd.getArg 3).getNat?).getD 1000)
    let nStx := cmd.getArg 5
    let n := (s.globals.resolveName ((nStx.getId?).getD "_")).toOption.getD ((nStx.getId?).getD "_")
    match s.globals.find? n with
    | none => reportC nStx.info s!"unknown declaration '{n}'" ErrorCode.unknownDeclaration
    | some d =>
      if (ctorInfo? s.globals n).isSome then
        reportC nStx.info s!"'{n}' is a constructor, not an equation: a simp lemma must be an equation after its binders" ErrorCode.simpLemmaNotEquation
      else if d.value.isNone && d.witness.isNone then
        reportC nStx.info s!"'{n}' has no definition: a simp lemma must be a theorem, not an axiom" ErrorCode.simpLemmaNotEquation
      else
        let (binders, body) := peelPis d.type
        -- (an arrow before the equation is a premise: conditional rules are S3)
        let conditional := binders.any fun (x, _, _, _) => x == "_"
        match body with
        | .eq _ lhs rhs =>
          if conditional then
            reportC nStx.info s!"'{n}' is a conditional simp lemma (it has a premise before the equation); dischargers are S3, so it cannot be registered yet" ErrorCode.simpLemmaConditional
          else if s.simpLemmas.any fun e => !e.hint && e.name == n then
            report .warning nStx.info s!"duplicate `[simp]` registration for '{n}': it is already in the simp set (kept once, at its first priority)"
          else do
            if lhs == rhs then
              report .warning nStx.info s!"`[simp]` lemma '{n}' does not simplify: its two sides are the same"
            else if (subtermsPre rhs).any (· == lhs) then
              report .warning nStx.info s!"possibly looping simp theorem '{n}': its right side contains its left side as a proper subterm"
            modify fun s => { s with simpLemmas := { name := n, priority := prio, rtl := false } :: s.simpLemmas }
        | _ =>
          reportC nStx.info s!"'{n}' is not an equation: a simp lemma must have the form `∀ x₁ … xₙ, lhs = rhs`" ErrorCode.simpLemmaNotEquation
  | "command.attrHint" | "command.attrHintKind" =>
    -- (P0) `attribute [hint] f`, `[hint 500] f`, `[hint intro] f`: a theorem that
    -- `auto` may apply. It shares the registration array with `[simp]` but not the set.
    let kindRule := cmd.isOfKind "command.attrHintKind"
    let prio := if kindRule then 1000 else
      if (cmd.getArg 3).isNone then 1000 else
      (((if (cmd.getArg 3).isOfKind "null" then (cmd.getArg 3).getArg 0 else cmd.getArg 3).getNat?).getD 1000)
    let kind := if kindRule then ((cmd.getArg 3).getId?).getD "apply" else "apply"
    if !["apply", "intro", "elim"].contains kind then
      reportC (cmd.getArg 3).info s!"'{kind}' is not a hint kind: use `apply`, `intro` or `elim`" ErrorCode.unknownDeclaration
    let nStx := cmd.getArg 5
    let n := (s.globals.resolveName ((nStx.getId?).getD "_")).toOption.getD ((nStx.getId?).getD "_")
    match s.globals.find? n with
    | none => reportC nStx.info s!"unknown declaration '{n}'" ErrorCode.unknownDeclaration
    | some d =>
      if (ctorInfo? s.globals n).isSome then
        reportC nStx.info s!"'{n}' is a constructor, not a theorem: a hint must have a proof" ErrorCode.simpLemmaNotEquation
      else if d.value.isNone && d.witness.isNone then
        reportC nStx.info s!"'{n}' has no definition: a hint must be a theorem, not an axiom" ErrorCode.simpLemmaNotEquation
      else if s.simpLemmas.any fun e => e.hint && e.name == n then
        report .warning nStx.info s!"duplicate `[hint]` registration for '{n}': it is already in the hint set (kept once, at its first priority)"
      else
        modify fun s => { s with simpLemmas := { name := n, priority := prio, rtl := false, hint := true, kind := kind } :: s.simpLemmas }
  | "command.attrImplementedBy" =>
    -- `attribute [implemented_by g] f`: compiled code runs `g` wherever it would run `f`
    -- (erasure takes `g`'s code for `f`); the kernel and proofs keep `f`'s definition. So
    -- `g` must have `f`'s type (up to conversion), at the same universe levels.
    let impl := ((cmd.getArg 3).getId?).getD "_"
    let getStx? := (cmd.getArg 4).args[0]?
    let fStx := cmd.getArg 6
    let f := (fStx.getId?).getD "_"
    -- the constructor's erased code `λ…. ⟨t f₀ … fₙ₋₁⟩`, with one runtime field `var j`
    let ctorShape? (d : Decl R) : Option (Nat × Nat × Nat × Nat × Nat) := do
      let .ok e := eraseDecl s.globals d | none
      let rec peel : ETerm → Nat × ETerm
        | .lam _ b => let (n, b) := peel b; (n + 1, b)
        | t => (0, t)
      let (n, .obj t fs) := peel e | none
      let live := (List.range fs.size).filter fun k => !(fs[k]! matches .erased)
      let [r] := live | none
      let .var j := fs[r]! | none
      pure (t, fs.size, r, n, n - 1 - j)
    -- the name of the `μ` type at the end of a Π type, and the number of its binders
    let rec target (g : Globals R) (lvl : Nat) : Val R → Nat → Option Name × Nat
      | ty, fuel + 1 => match whnf ty with
        | .pi _ _ _ _ cod _ => let (T, n) := target g (lvl + 1) (Closure.inst g cod (.var lvl)) fuel; (T, n + 1)
        | .mu _ _ _ _ _ (some (T, _, _)) _ => (some T, 0)
        | _ => (none, 0)
      | _, 0 => (none, 0)
    let rec lastDom (g : Globals R) (lvl : Nat) : Val R → Nat → Option Name
      | ty, fuel + 1 => match whnf ty with
        | .pi _ _ _ dom cod _ => match whnf (Closure.inst g cod (.var lvl)) with
          | .pi .. => lastDom g (lvl + 1) (Closure.inst g cod (.var lvl)) fuel
          | _ => match whnf dom with
            | .mu _ _ _ _ _ (some (T, _, _)) _ => some T
            | _ => none
        | _ => none
      | _, 0 => none
    match s.globals.find? f, s.globals.find? impl with
    | none, _ => reportC fStx.info s!"unknown declaration '{f}'" ErrorCode.unknownDeclaration
    | _, none => reportC (cmd.getArg 3).info s!"unknown declaration '{impl}'" ErrorCode.unknownDeclaration
    | some df, some di =>
      if let some getStx := getStx? then
        -- `attribute [implemented_by mk get] T.mk` (stage 22d): values of `T` are native.
        -- `mk` builds one from the constructor's arguments (it has the constructor's
        -- type), `get` reads its one runtime field back; the kernel keeps the model.
        let get := (getStx.getId?).getD "_"
        let g := s.globals
        let (T?, _) := target g 0 (eval g [] df.type) 1000
        match s.globals.find? get, ctorShape? df, T? with
        | none, _, _ => reportC getStx.info s!"unknown declaration '{get}'" ErrorCode.unknownDeclaration
        | _, none, _ | _, _, none =>
          report .error fStx.info s!"{f} is not a constructor with exactly one runtime field"
        | some dg, some (tag, nfields, r, mkArity, p), some T =>
          let us := df.levelParams.map Level.param
          if di.levelParams.length != df.levelParams.length || dg.levelParams.length != df.levelParams.length then
            report .error (cmd.getArg 3).info s!"{impl} and {get} must have {f}'s universe parameters"
          else if !convTy g #[] (eval g [] df.type) (eval g [] (di.type.instLevels di.levelParams us)) then
            report .error (cmd.getArg 3).info
              s!"{impl} can't implement {f}: its type {di.type.pretty [] (some s.globals)} is not {f}'s type {df.type.pretty [] (some s.globals)}"
          else if lastDom g 0 (eval g [] dg.type) 1000 != some T then
            report .error getStx.info s!"{get} must take a value of {T} as its last argument"
          else if (reprOf? s.builtins T).isSome then
            report .error fStx.info s!"{T} already has a native representation"
          -- (22k) found by the seal, so `T` has no look-alikes; and built only in its
          -- module (R5: the module keeps the invariant the natives rely on)
          else if !s.builtins.any (·.1 == sealKey T) then
            report .error fStx.info s!"a native representation needs `sealed inductive {T}`: a look-alike of an unsealed type is the same type"
          else if (s.globals.privates.get? f) != some s.module then
            report .error fStx.info s!"a native representation needs a private constructor (`| private {(f.splitOn ".").getLast!} …`): {T}'s module keeps the invariant its natives rely on"
          else
            let (_, getArity) := target g 0 (eval g [] dg.type) 1000
            let key := ReprInfo.key T { mkImpl := impl, getImpl := get, tag, nfields, r, mkArity, p, getArity }
            modify fun s => { s with builtins := (key, f) :: s.builtins,
                                     globals := s.globals.addBuiltin key f }
      else if s.builtins.any (fun (k, x) => x == f && k != inlineKey && !k.startsWith RVal.exportPrefix) then
        report .error fStx.info s!"{f} is a builtin or foreign function: it already has an implementation"
      else if f == impl then report .error (cmd.getArg 3).info s!"{f} can't be implemented by itself"
      -- (linear-case stage 2) as for `extern`: an implementation is where an effect could
      -- hide, and a result of type Unit (or a type) carries nothing erasure must keep
      -- (a proposition is allowed: the implementation is a proof, erased as well)
      else if resultContentless s.globals (eval s.globals [] df.type) && !resultProp s.globals (eval s.globals [] df.type) then
        report .error fStx.info s!"{f}'s result has no runtime content (Unit, a type, …): its implementation could only matter through an effect, which compiled code may drop; return IO or data instead"
      else if df.levelParams.length != di.levelParams.length then
        report .error (cmd.getArg 3).info
          s!"{impl} has {di.levelParams.length} universe parameters, {f} has {df.levelParams.length}"
      else
        let us := df.levelParams.map Level.param
        let tyI := di.type.instLevels di.levelParams us
        let g := s.globals
        if !convTy g #[] (eval g [] df.type) (eval g [] tyI) then
          report .error (cmd.getArg 3).info
            s!"{impl} can't implement {f}: its type {tyI.pretty [] (some s.globals)} is not {f}'s type {df.type.pretty [] (some s.globals)}"
        else
          -- (the kernel checks the constant at `f`'s type too: no implementation is
          -- stored unchecked)
          match setImpl s.globals f (.const impl us) with
          | .ok g' => modify fun s => { s with globals := g' }
          | .error e => report .error (cmd.getArg 3).info s!"kernel rejected {impl} as the implementation of {f}: {e}"
  | "command.attrDefaultInstance" =>
    -- (7f) `attribute [default_instance p] i`: when instance problems are stuck, the
    -- instance `i` is tried on those of its class, highest `p` (default 1000) first
    -- (`applyDefaultInstance`)
    let prio := if (cmd.getArg 3).isNone then 1000 else
      (((if (cmd.getArg 3).isOfKind "null" then (cmd.getArg 3).getArg 0 else cmd.getArg 3).getNat?).getD 1000)
    let iStx := cmd.getArg 5
    let i := (s.globals.resolveName ((iStx.getId?).getD "_")).toOption.getD ((iStx.getId?).getD "_")
    match s.instances.find? fun j => j.name == i && !j.isDefault with
    | none => report .error iStx.info s!"{i} is not an instance"
    | some j => modify fun s => { s with instances := s.instances.push { j with priority := prio, isDefault := true } }
  | "command.attrBinop" =>
    -- (7f) `attribute [binop] C.f`: numeral operands of `C.f` take the type of the others
    let fStx := cmd.getArg 4
    let f := (s.globals.resolveName ((fStx.getId?).getD "_")).toOption.getD ((fStx.getId?).getD "_")
    match s.classes.find? fun c => c.fields.any fun x => c.name ++ "." ++ x == f with
    | none => report .error fStx.info s!"{f} is not a method of a class"
    | some c => modify fun s => { s with classes := s.classes.map fun c' => if c'.name == c.name then { c' with binop := true } else c' }
  | "command.attrDeriver" =>
    let C := ((cmd.getArg 3).getId?).getD "_"
    let f := ((cmd.getArg 5).getId?).getD "_"
    let ok := runElab s.globals do
      let (_, ty) ← Elab.infer {} (.node cmd.info "term.ident" #[cmd.getArg 5])
      let deriverTy ← evalIn {} (.const "Deriver" [])
      unifyAt {} cmd deriverTy ty
    match ok with
    | .error e => report .error e.info s!"{f} is not a deriver: {e.msg}"
    | .ok () =>
      modify fun s => { s with derivers := (C, f) :: s.derivers }
      remakeMetaCode
  | "command.deriving" =>
    -- `deriving instance C₁, C₂ for T₁, T₂`
    let ids (stx : Syntax) := stx.args.toList.filter (·.getId?.isSome)
    for TStx in ids (cmd.getArg 4) do
      for CStx in ids (cmd.getArg 2) do
        let T := (s.globals.resolveName (TStx.getId?.getD "_")).toOption.getD (TStx.getId?.getD "_")
        let C := (s.globals.resolveName (CStx.getId?.getD "_")).toOption.getD (CStx.getId?.getD "_")
        derive C T CStx.info
  | "command.erase" =>
    let nStx := cmd.getArg 1
    match s.globals.resolveName ((nStx.getId?).getD "_") with
    | .error e => reportC nStx.info e ErrorCode.ambiguousName
    | .ok n => match s.globals.find? n with
      | none => reportC cmd.info s!"unknown declaration '{n}'" ErrorCode.unknownDeclaration
      | some d => match eraseDecl s.globals d with
        | .ok e => report .info cmd.info s!"{n} := {e}"
        | .error err => report .error cmd.info s!"cannot erase {n}: {err}"
  | "command.term" =>
    -- (21u) the kernel term: elaborate, erase, run, and read the result back as a term.
    -- This is what `#eval` printed before it printed through `Repr`; the self-hosted
    -- frontend's `#term` prints the same value as its kernel's term (`con(…)` tree).
    let r ← withTraces <| runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals do
      let (t, _) ← Elab.infer {} (cmd.getArg 1)
      solveSortConstraints
      let t ← zonk 0 t
      ensureNoMVars t cmd.info
      pure t
    match r with
    | .error e => reportErr e
    | .ok t =>
      -- (the sorts pass first: the kernel checks the term erasure is given)
      let t := if t.hasHole then (Mark.infer { globals := s.globals, sortsOnly := true } t).1 else t
      let ctx : Ctx R := { globals := s.globals, proof := true }
      let result := do
        let ty ← (inferTermType ctx t).mapError TypeError.other
        let e ← eraseTop ctx t ty
        let (code, failed) ← compileReachableE s.globals s.builtins (e.globals.toList) (externImpls := false)
        pure (ty, e, code, failed)
      match result with
      | .ok (_, _, _, (n, err) :: _) =>
        report .error cmd.info s!"cannot run this: cannot erase {n}: {err}"
      | .ok (ty, e, code, []) =>
        match run code [] e with
        | .stuck m => report .error cmd.info s!"cannot run this: {m}"
        | v => report .info cmd.info ((readback s.globals s.builtins ty v).pretty [] (some s.globals))
      | .error err => report .error cmd.info s!"cannot run this: {err}"
  | "command.eval" =>
    -- elaborate, erase, run, and read the result back using its type
    let r ← withTraces <| runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals do
      let (t, _) ← Elab.infer {} (cmd.getArg 1)
      solveSortConstraints
      let t ← zonk 0 t
      ensureNoMVars t cmd.info
      pure t
    -- `#eval` prints through the value's `Repr` instance, as the self-hosted frontend
    -- does (stage 21u): `Repr.repr e` must elaborate and its instance problem must be
    -- solved. A type with no instance is refused — never read back as a term (`#term`
    -- prints the readback, and is what `#eval` did before). With no `Repr` class in
    -- scope there is no elaborator error to re-report, so the refusal is built here from
    -- the term's type; otherwise the instance search's own message is reported.
    let reprStx : Syntax :=
      .node {} "term.app"
        #[.node {} "term.ident" #[.ident {} "Text.Repr.repr"], .node {} "null" #[cmd.getArg 1]]
    match r with
    | .error e => reportErr e
    | .ok t =>
      -- (the sorts pass first: the kernel checks the term erasure is given)
      let t := if t.hasHole then (Mark.infer { globals := s.globals, sortsOnly := true } t).1 else t
      let ctx : Ctx R := { globals := s.globals, proof := true }
      let reprR : Except (ElabError R) (Term R) :=
        if s.globals.contains "Text.Repr.repr" then
          (runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals do
            let (t, _) ← Elab.infer {} reprStx
            solveSortConstraints
            let t ← zonk 0 t
            ensureNoMVars t cmd.info
            pure t).1
        else
          -- the self-hosted frontend's `noReprMsg` (selfhost/Commands.wiz), from the
          -- term's inferred type: a Prelude-only `#eval 2` refuses in both toolchains
          let msg := match (inferTermType ctx t).toOption with
            | some ty => s!"failed to synthesize an instance of (Text.Repr {(quote s.globals 0 ty).pretty [] (some s.globals)})"
            | none => "failed to synthesize an instance of Text.Repr"
          .error { info := (cmd.getArg 1).info, msg := msg }
      -- (7b) `Bool` keeps its constructor readback (`.true`), the stable spelling, when
      -- the type *has* a `Repr` (so `#eval` is not refusing): the `=deriving` group's
      -- `#eval BEq.beq …` goldens pin `.true`, and `Repr Bool` would print `Bool.true`.
      -- A type with no instance is still refused above, before this choice.
      let hintOf (ty : VTy R) : Option Name := match whnf ty with
        | .mu _ _ _ _ _ (some (T, _, _)) _ => some T
        | .nu _ _ _ _ _ (some (T, _, _)) => some T
        | _ => none
      let keepReadback : Bool := match (inferTermType ctx t).toOption with
        | some ty => hintOf ty == some "Bool"
        | none => false
      match reprR with
      | .error e =>
        -- (21u) the search's message can name the problem's metavariables; name the
        -- term's type instead, as the self-hosted frontend's `evalRepr` does, so both
        -- toolchains print `(Text.Repr T)`
        let e := if e.msg.startsWith "failed to synthesize an instance of " then
            { e with msg := match (inferTermType ctx t).toOption with
              | some ty => s!"failed to synthesize an instance of (Text.Repr {(quote s.globals 0 ty).pretty [] (some s.globals)})"
              | none => e.msg }
          else e
        reportErr e
      | .ok rt =>
        if keepReadback then
          let result := do
            let ty ← (inferTermType ctx t).mapError TypeError.other
            let e ← eraseTop ctx t ty
            let (code, failed) ← compileReachableE s.globals s.builtins (e.globals.toList) (externImpls := false)
            pure (ty, e, code, failed)
          match result with
          | .ok (_, _, _, (n, err) :: _) =>
            report .error cmd.info s!"cannot run this: cannot erase {n}: {err}"
          | .ok (ty, e, code, []) =>
            match run code [] e with
            | .stuck m => report .error cmd.info s!"cannot run this: {m}"
            | v => report .info cmd.info ((readback s.globals s.builtins ty v).pretty [] (some s.globals))
          | .error err => report .error cmd.info s!"cannot run this: {err}"
        else
          let rt := if rt.hasHole then (Mark.infer { globals := s.globals, sortsOnly := true } rt).1 else rt
          let result := do
            let ty ← (inferTermType ctx rt).mapError TypeError.other
            let e ← eraseTop ctx rt ty
            let (code, failed) ← compileReachableE s.globals s.builtins (e.globals.toList) (externImpls := false)
            pure (ty, e, code, failed)
          match result with
          | .ok (_, _, _, (n, err) :: _) =>
            report .error cmd.info s!"cannot run this: cannot erase {n}: {err}"
          | .ok (_, e, code, []) =>
            -- the Repr method returns a `String`: print its text, not the term readback
            match (run code [] e).toString? with
            | some text => report .info cmd.info text
            | none => report .error cmd.info "cannot run this: the Repr instance's result is not a string"
          | .error err => report .error cmd.info s!"cannot run this: {err}"
  | "command.plot" =>
    -- `#plot expr`: elaborate the chart, then run `Plot.widget` on it and report the
    -- `WIZ_WIDGET:` display value as a message at the command (the infoview turns such
    -- a message into a widget item; docs/design/infoview-protocol.md).
    let r ← withTraces <| runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals do
      let (t, _) ← Elab.infer {} (cmd.getArg 1)
      solveSortConstraints
      let t ← zonk 0 t
      ensureNoMVars t cmd.info
      pure t
    match r with
    | .error e => reportErr e
    | .ok t =>
      if !s.globals.contains "Plot.widget" then
        report .error cmd.info "#plot: import Plot first (the widget renderer is Plot.widget)"
      else
        -- (the sort of the term has already been resolved by `Elab.infer`; the app is a
        -- plain `String`, so the readback below is the display value itself, unquoted)
        let t := if t.hasHole then (Mark.infer { globals := s.globals, sortsOnly := true } t).1 else t
        let ctx : Ctx R := { globals := s.globals, proof := true }
        let term := Term.app (.const "Plot.widget" []) t
        let result := do
          let ty ← (inferTermType ctx term).mapError TypeError.other
          let e ← eraseTop ctx term ty
          let (code, failed) ← compileReachableE s.globals s.builtins (e.globals.toList) (externImpls := false)
          pure (ty, e, code, failed)
        match result with
        | .ok (_, _, _, (n, err) :: _) =>
          report .error cmd.info s!"cannot run this: cannot erase {n}: {err}"
        | .ok (_, e, code, []) =>
          match run code [] e with
          | .stuck m => report .error cmd.info s!"#plot: {m}"
          | v =>
            match v.toString? with
            | some text => report .info cmd.info text
            | none => report .error cmd.info "#plot: the value is not a string (expected a Plot.Chart)"
        | .error err => report .error cmd.info s!"cannot run this: {err}"
  | "command.run" =>
    -- like `#eval`, but through the IR, with reference counting, on a checked heap
    let r ← withTraces <| runElabH (macros := s.macros) (builtins := s.builtins) (procMacros := s.procMacros) (tactics := s.tactics) (termElabs := s.termElabs) (simpLemmas := s.simpLemmas) (matchPats := s.matchPats) (metaCode := s.metaCode) (classes := s.classes) (instances := s.instances) (termInfo := s.termInfo) s.globals do
      let (t, _) ← Elab.infer {} (cmd.getArg 1)
      solveSortConstraints
      let t ← zonk 0 t
      ensureNoMVars t cmd.info
      pure t
    match r with
    | .error e => reportErr e
    | .ok t =>
      let t := if t.hasHole then (Mark.infer { globals := s.globals, sortsOnly := true } t).1 else t
      let ctx : Ctx R := { globals := s.globals, proof := true }
      let result : Except String (VTy R × RVal) := do
        let ty ← inferTermType ctx t
        let e ← (eraseTop ctx t ty).mapError toString
        let code ← (compileReachable s.globals s.builtins e.globals.toList (externImpls := false)).mapError toString
        let decls ← IR.lowerProgram code e
        let (v, _) ← IR.runProgram (IR.optimizeProgram decls)
        pure (ty, v)
      match result with
      | .ok (ty, v) => report .info cmd.info ((readback s.globals s.builtins ty v).pretty [] (some s.globals))
      | .error err => report .error cmd.info s!"#run: {err}"
  | "command.ir" =>
    let nStx := cmd.getArg 1
    match s.globals.resolveName ((nStx.getId?).getD "_") with
    | .error e => reportC nStx.info e ErrorCode.ambiguousName
    | .ok n =>
      let result : Except String (Array IR.Decl) := do
        let code ← (compileReachable s.globals s.builtins [n]).mapError toString
        IR.lowerProgram code (.global n)
      match result with
      | .ok decls =>
        -- (not the owned wrappers for closures, stage 8e)
        let mine := (IR.optimizeProgram decls).filter fun d =>
          d.name == n || (d.name.startsWith (n ++ ".") && !d.name.endsWith "._owned")
        report .info cmd.info ("\n".intercalate (mine.toList.map (·.toString)))
      | .error err => report .error cmd.info s!"#ir: {err}"
  | "command.testBegin" =>
    -- (test DSL, `lib/Test.wiz`) `test "desc" <opts> expect (<handler>) <body> end`
    -- is quoted by the module's `macro_rules` into `_test_begin`: the body is a
    -- `test_body` syntax tree of commands, checked here, not at the line that wrote it.
    -- With `test.runner` off the body is ordinary code of this file; with it on the body
    -- runs in a captured scope, its output (messages and new declarations) is bound to
    -- the handler term, and only the result line is kept (the declarations do not leak).
    let descStx := cmd.getArg 1
    let desc? := (descStx.getArg 0).getStr?
    let desc := desc?.getD ""
    let o := parseTestOpts ((cmd.getArg 2).getArg 0).args
    let handlerStx := (cmd.getArg 3).getArg 2
    let body := ((cmd.getArg 4).getArg 0).args
    for (info, text) in o.errors do reportC info s!"test: {text}" ErrorCode.testFailure
    let badImpl := o.implNames.filter fun i => !["lean", "wiz", "both"].contains i
    for i in badImpl do
      reportC descStx.info s!"test: unknown implementation \"{i}\" (use lean, wiz or both)" ErrorCode.testFailure
    -- the host is `lean`; `impl wiz` cases are for the self-hosted compiler and are
    -- skipped here (the same file, checked by that compiler, runs them)
    let runnerOn := ((← get).optValue? "test.runner").bind OptValue.asBool? |>.getD false
    let runBody : StateM (CommandState R) Unit := do
      for c in body do
        let st ← get
        elabCommand (prefixDeclName st.globals.namespacePrefix c)
    if desc?.isNone then
      reportC descStx.info "test: the description must be a string literal" ErrorCode.testFailure
    if desc?.isNone || !badImpl.isEmpty then
      pure ()
    else if !runnerOn then
      -- an ordinary check: the body is just code, in this file's scope
      runBody
    else if !o.wants "lean" then
      report .info descStx.info (testLine "skipped" desc o.implText "")
      modify fun st => { st with testSkipped := st.testSkipped + 1 }
    else
      let saved ← get
      let n0 := saved.messages.size
      let d0 := saved.globals.order.size
      runBody
      let after ← get
      let msgs : Array Msg := after.messages.extract n0 after.messages.size
      let added : Array Name := after.globals.order.extract d0 after.globals.order.size
      let output := encodeTestOutput saved.source after.globals msgs added
      let (verdict, detail) := match runTestHandler after handlerStx output with
        | .error e => ("failed", s!"the test handler failed: {e}")
        | .ok (v, d) => (v, d)
      let line := testLine verdict desc o.implText detail
      let msg : Msg := match verdict with
        | "failed" => { info := descStx.info, severity := .error, text := line, code := ErrorCode.testFailure }
        | _ => { info := descStx.info, severity := .info, text := line }
      modify fun _ => { saved with
        messages := saved.messages.push msg,
        testPassed := saved.testPassed + (if verdict == "passed" then 1 else 0),
        testFailed := saved.testFailed + (if verdict == "failed" then 1 else 0),
        testSkipped := saved.testSkipped + (if verdict == "skipped" then 1 else 0) }
  | "command.expectRun" =>
    -- `#expect (<handler>) <command>` (and `#eval_expecting <command> => <handler>`):
    -- the command runs in a captured scope, its output is bound to the handler, and
    -- only the result line is kept.
    let handlerStx := cmd.getArg 1
    let inner := cmd.getArg 2
    let runnerOn := ((← get).optValue? "test.runner").bind OptValue.asBool? |>.getD false
    let runInner : StateM (CommandState R) Unit := do
      let st ← get
      elabCommand (prefixDeclName st.globals.namespacePrefix inner)
    if !runnerOn then
      runInner
    else
      let saved ← get
      let n0 := saved.messages.size
      let d0 := saved.globals.order.size
      runInner
      let after ← get
      let msgs : Array Msg := after.messages.extract n0 after.messages.size
      let added : Array Name := after.globals.order.extract d0 after.globals.order.size
      let output := encodeTestOutput saved.source after.globals msgs added
      let (verdict, detail) := match runTestHandler after handlerStx output with
        | .error e => ("failed", s!"the test handler failed: {e}")
        | .ok (v, d) => (v, d)
      let what := s!"#expect {handlerStx.reprint} {inner.reprint}"
      let line := match verdict with
        | "passed" => s!"test passed: {what}"
        | "skipped" => s!"test skipped: {what}"
        | _ => s!"test failed: {what}: {detail}"
      let msg : Msg := match verdict with
        | "failed" => { info := inner.info, severity := .error, text := line, code := ErrorCode.testFailure }
        | _ => { info := inner.info, severity := .info, text := line }
      modify fun _ => { saved with
        messages := saved.messages.push msg,
        testPassed := saved.testPassed + (if verdict == "passed" then 1 else 0),
        testFailed := saved.testFailed + (if verdict == "failed" then 1 else 0),
        testSkipped := saved.testSkipped + (if verdict == "skipped" then 1 else 0) }
  | "command.syntax" | "command.declareSyntaxCat" =>
    match updateTables s.tables cmd with
    | .ok tables =>
      -- (11q) where the new kinds and categories were declared
      let site := (cmd.info, s.module)
      let kindSites := tables.kinds.fold (init := s.kindSites) fun m k _ =>
        if s.tables.kinds.contains k then m else m.insert k site
      let catSites := tables.cats.fold (init := s.catSites) fun m c _ =>
        if s.tables.cats.contains c then m else m.insert c site
      -- (11r) the atoms as written, for printing the new kinds
      let raw := stxAtoms (cmd.getArg 4)
      let rawAtoms := tables.kinds.fold (init := s.rawAtoms) fun m k _ =>
        if s.tables.kinds.contains k || raw.isEmpty then m else m.insert k raw
      modify fun s => { s with tables, kindSites, catSites, rawAtoms }
      modify CommandState.refreshPP
    | .error msg => report .error cmd.info msg
  | "command.macroRules" =>
    for alt in (cmd.getArg 1).args do
      let lhs := (alt.getArg 1).args[0]?.getD .missing
      let rhs := alt.getArg 3
      unless lhs.kind.startsWith "quote." && rhs.kind.startsWith "quote." do
        report .error alt.info "a macro rule is `| `(cat| pattern) => `(cat| template)`"
        return
      let pattern := lhs.getArg 3
      let rule : MacroRule := { kind := pattern.kind, pattern, template := rhs.getArg 3, site := alt.info, module := s.module }
      modify fun s => { s with macros := rule :: s.macros }
    modify CommandState.refreshPP
  | "command.notation" | "command.infix" =>
    match notationRule s.tables cmd with
    | .ok (tables, rule) =>
      let raw := if cmd.isOfKind "command.infix" then ((cmd.getArg 3).getStr?).toArray
        else (cmd.getArg 2).args.filterMap fun it => (it.getArg 0).getStr?
      modify fun s => { s with tables, macros := { rule with module := s.module } :: s.macros,
                               kindSites := s.kindSites.insert rule.kind (cmd.info, s.module),
                               rawAtoms := s.rawAtoms.insert rule.kind raw }
      modify CommandState.refreshPP
    | .error e => report .error cmd.info e
  | k =>
    -- user-defined command syntax: expand a macro, if one applies
    -- (11q) what expanded a command the user wrote
    let recordExp (h : SyntaxHandler) (out : Option Syntax) : StateM (CommandState R) Unit :=
      if cmd.info.stop > 0 && !cmd.info.synthetic then
        modify fun s => { s with infos := s.infos.push (.expansion cmd.info k h out) }
      else pure ()
    match Elab.expandMacroRule? s.macros cmd s.nextScope with
    | some (cmd', r) =>
      modify fun s => { s with nextScope := s.nextScope + 1 }
      recordExp (.rule r.site r.module) (some cmd')
      elabCommand cmd'
    | none =>
      -- (HD8) a command macro, written in Wiz
      match s.cmdMacros.lookup k with
      | some f =>
        recordExp (.fn "command macro" f) none
        let r := match metaCodeFor f with
          | .ok code => Elab.runCommandMacro code f cmd s.nextScope (macroEnv s.globals)
          | .error e => (#[], .error e)
        for t in r.1 do report .info cmd.info t
        match r.2 with
        | .error e => report .error cmd.info s!"macro {f}: {e}"
        | .ok (cmds, next) =>
          modify fun s => { s with nextScope := next }
          for c in cmds do
            -- located output (Elab/ProcMacro.lean): diagnostics and generated source,
            -- placed at a node of the macro's input
            let info := Elab.pathInfo cmd (c.getArg 0)
            -- marked source (Elab/ProcMacro.lean, "Positions inside generated source")
            let (text, spans) := Elab.stripMarks (Elab.atomText (c.getArg 1))
            match c.kind with
            | "macro.error" => report .error info text
            | "macro.info" => report .info info text
            | "macro.source" =>
              let chars := text.toList.toArray
              let mut pos := 0
              let errorsBefore : Nat := ((← get).messages.filter (·.severity == .error)).size
              for _ in [0:chars.size + 1] do
                if skipWs chars pos ≥ chars.size then break
                match parseCommand chars (← get).tables pos with
                | .ok (stx, stop) =>
                  let before := (← get).globals.order.size
                  elabCommand (Elab.locateMarked cmd info spans stx)
                  -- what it declares is declared at the input node (go to definition
                  -- inside the block; the frontend keeps these over the whole command)
                  if !spans.isEmpty then
                    modify fun s =>
                      let added := s.globals.order.extract before s.globals.order.size
                      { s with declSites := added.foldl (fun m n => m.insert n (info, s.module)) s.declSites }
                  pos := stop
                | .error e =>
                  report .error info s!"macro {f}: the generated source does not parse: {e.render text}\n{text}"
                  break
              let errorsAfter : Nat := ((← get).messages.filter (·.severity == .error)).size
              if errorsAfter > errorsBefore then
                report .error info s!"macro {f}: the generated source was rejected (an internal error of the macro, unless reported above); it is:\n{text}"
            | _ =>
              -- a user command macro's declarations take the module prefix like written
              -- ones (`theorem aTheorem` in package `Kinds.All` is `Kinds.All.aTheorem`,
              -- not a bare `aTheorem` that collides across modules)
              let st ← get
              elabCommand (prefixDeclName st.globals.namespacePrefix c)
      | none => match s.procMacros.lookup k with
        | some f =>
          -- a `Macro` for a command kind: one command
          recordExp (.fn "macro" f) none
          let r := match metaCodeFor f "Macro.run" with
            | .ok code =>
              let (tr, r) := Elab.runProcMacro code f cmd s.nextScope (macroEnv s.globals)
              (tr, r.map fun (out, next) => (#[out], next))
            | .error e => (#[], .error e)
          elabExpansion s!"macro {f}" r cmd.info
        | none => report .error cmd.info s!"the command syntax {k} has no meaning: no `macro_rules` (or `attribute [macro {k}] f`) for it is in scope (if one is defined above, it was rejected: see its error)"


/-- Compile the Wiz implementation of a command macro / procedural macro (as the
command elaborator's own helper does). -/
def commandMetaCodeFor (env : CommandEnv R) (f : Name) (runner : Name := "CommandMacro.run") :
    Except String Code :=
  match env.metaCode.get with
  | .ok c => if c.contains f && c.contains runner then .ok c
    else (compileReachable env.globals env.builtins [f, runner] (externImpls := false)).mapError
      (s!"cannot compile {f}: {·}")
  | .error e => .error e

/-- A `CommandEnv` as a fresh `CommandState` with default session fields: the starting
point of one command inside a HostM run. -/
def commandStateOfEnv (e : CommandEnv R) : CommandState R :=
  { toCommandEnv := e }

/-- The host implementation of `ElabCommandStx`: run the existing command elaborator on
a snapshot of the HostM base environment, collect the newly added core declarations in
dependency order, and package each with the incremental base snapshot that declaring it
produces. Messages from the command are appended to the HostM environment. If the
command adds no declarations, its final environment is committed immediately. -/
def elabCommandStxAt (h : HostM.HostEnv R) (cmd : Syntax) :
    Except String (RVal × HostM.HostEnv R) := do
  let cmd := prefixDeclName h.base.globals.namespacePrefix cmd
  let start : CommandState R := commandStateOfEnv h.base
  let s : CommandState R := (elabCommand cmd).run start |>.2
  let added := s.globals.order.filter fun n => !h.base.globals.contains n
  let newDecls := (added.filterMap fun n => s.globals.find? n).toList
  for d in newDecls do
    unless HostM.declClosed d do
      throw s!"elabCommand: declaration {d.name} has open metavariables"
  let rec steps (ds : List (Decl R)) (g : Globals R) : List (Decl R × CommandEnv R) :=
    match ds with
    | [] => []
    | d :: rest =>
      let g' := g.insert d
      match rest with
      | [] => [(d, s.toCommandEnv)]
      | _ => (d, { h.base with globals := g' }) :: steps rest g'
  let baseDecls := steps newDecls h.base.globals
  let coreDecls := baseDecls.map fun (d, after) =>
    ({ decl := d, afterBase := after } : HostRef.CoreDeclRef R)
  let sevName : Severity → String
    | .info => "info"
    | .warning => "warning"
    | .error => "error"
  let msgs := s.messages.toList.map fun m => (sevName m.severity, m.text)
  let h' := { h with
    base := if newDecls.isEmpty then s.toCommandEnv else h.base
    messages := h.messages ++ msgs }
  pure (Elab.encodeList (coreDecls.map HostM.encodeCoreDecl), h')

namespace HostM

/-- The public runner: answers every HostM request, including command syntax elaboration
through the existing host command elaborator. -/
def runHostMInCallbacks (R : Type) [QRig R] [DecidableEq R] [ToString R] [QuantitySyntax R] : HostCallbacks R :=
  { command := fun h cmd => elabCommandStxAt h cmd }

/-- The public runner: answers every HostM request, including command syntax
elaboration and core declaration elaboration. -/
def runHostMIn (ctx : HostEnv R) (code : Code) (formats source : RVal) (v : RVal) :
    Except String (RVal × HostEnv R) :=
  runHostMInWith (runHostMInCallbacks R) ctx code formats source v

/-- Interpret a `HostMRes` value on the work loop (mode 1) with command elaboration. -/
def runHostMRes (ctx : HostEnv R) (code : Code) (formats source : RVal) (v : RVal) :
    Except String (RVal × HostEnv R) :=
  runHostMResWith (runHostMInCallbacks R) ctx code formats source v

end HostM

end Wiz
