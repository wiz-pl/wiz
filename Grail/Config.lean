import Grail.Elab

/-!
# Build files

`grail.wiz` is a Wiz file that imports `Grail` (`lib/Grail.wiz`) and defines
`package : Package`; the uncommitted `grail.local.wiz` may define `settings : Settings`
(this machine's compiler flags). grail elaborates the file, evaluates
`Package.render package` (an S-expression) in the interpreter, and reads it back.
-/

namespace Grail
open Wiz

/-- (23i) What a command runs: a program found on `PATH` (or a path), or an `exe` target. -/
inductive Tool where
  | path (name : String)
  | exe (target : String)
  deriving Repr, Inhabited, BEq

/-- A piece of an argument. -/
inductive Part where
  | text (s : String)
  | input (path : String)
  | output (path : String)
  deriving Repr, Inhabited, BEq

/-- A command target (23i), its steps folded. -/
structure Command where
  name : String
  tool : Tool
  args : List (List Part) := []
  /-- every declared input, in order (argument inputs too) -/
  inputs : List String := []
  /-- declared output files and directories (`true`: a directory) -/
  outputs : List (String × Bool) := []
  stdout : Option String := none
  env : List (String × String) := []
  inOutDir : Bool := false
  uses : List Tool := []
  phony : Bool := false
  manual : Bool := false
  deriving Repr, Inhabited, BEq

def Command.outputPaths (c : Command) : List String :=
  c.outputs.map (·.1) ++ c.stdout.toList

inductive Target where
  | lib (name : String) (root : String)
  | check (name : String) (file : String)
  | exe (name : String) (file : String)
  /-- every `.wiz` file under a directory is a test, its expected output beside it -/
  | tests (name : String) (root : String)
  /-- the self-hosted toolchain: `checker`, `compiler`, or the `bootstrap` check -/
  | selfhost (name : String) (role : String)
  /-- an external command with declared inputs and outputs (23i) -/
  | command (c : Command)
  deriving Repr, Inhabited, BEq

def Target.name : Target → String
  | .lib n _ | .check n _ | .exe n _ | .tests n _ | .selfhost n _ => n
  | .command c => c.name

/-- Built by `grail build` without naming it? Not the bootstrap check (it takes minutes),
nor phony or manual commands. -/
def Target.isDefault : Target → Bool
  | .selfhost _ "bootstrap" => false
  | .command c => !c.phony && !c.manual
  | _ => true

/-- A package from git (stage 23h, `Grail/Deps.lean`) -/
structure Dep where
  name : String
  url : String
  rev : String
  deriving Repr, Inhabited, BEq

/-- (23m) A package from the registry: its name and version requirement -/
structure Req where
  name : String
  req : String
  deriving Repr, Inhabited, BEq

/-- A package lint set the manifest declares: the set's name and the module that
defines it. `Package.lintSet "fixture" "lint/Lints.wiz"`. The registry checks the
module when it loads it; the config reader only checks the declaration. -/
structure LintSet where
  name : String
  module : String
  deriving Repr, Inhabited, BEq

structure Package where
  name : String
  targets : List Target
  settings : List (String × String)
  deps : List Dep := []
  /-- (23m) this package's version ("" when it has none) -/
  version : String := ""
  /-- (23m) the toolchain it was tested with (a version requirement) -/
  toolchain : String := ""
  /-- (23m) registry dependencies -/
  requires : List Req := []
  /-- (lock v3, R37) machine-local overrides from `grail.local.wiz`:
  `Package.override NAME PATH` takes `NAME` from `PATH` instead of the registry -/
  overrides : List (String × String) := []
  /-- (lint P2) the package's lint sets, by name and module (`Package.lintSet`);
  `lint.conf` enables them, and a name it enables that is not here is an error -/
  lintSets : List LintSet := []
  deriving Repr, Inhabited

open Cache in
def decodeSettings (x : Sx) : Except String (List (String × String)) := do
  let some xs := items? x | throw "settings: expected a list"
  xs.toList.drop 1 |>.mapM fun
    | .l #[.a "set", .a k, .a v] => pure (k, v)
    | _ => throw "settings: expected (set key value)"

open Cache in
def decodeTool : Sx → Except String Tool
  | .l #[.a "path", .a n] => pure (.path n)
  | .l #[.a "exe", .a n] => pure (.exe n)
  | t => throw s!"bad tool {t.render}"

open Cache in
def decodeCommand (name : String) (tool : Sx) (steps : Sx) : Except String Command := do
  let some ss := items? steps | throw "command: expected a list of steps"
  let mut c : Command := { name, tool := ← decodeTool tool }
  let addOut (c : Command) (p : String) (dir : Bool) : Command :=
    if c.outputs.any (·.1 == p) then c else { c with outputs := c.outputs ++ [(p, dir)] }
  let addIn (c : Command) (p : String) : Command :=
    if c.inputs.contains p then c else { c with inputs := c.inputs ++ [p] }
  for st in ss.toList.drop 1 do
    match st with
    | .l #[.a "arg", ps] =>
      let some ps := items? ps | throw "arg: expected a list of parts"
      let parts ← ps.toList.drop 1 |>.mapM fun
        | .l #[.a "text", .a s] => pure (Part.text s)
        | .l #[.a "in", .a p] => pure (.input p)
        | .l #[.a "out", .a p] => pure (.output p)
        | x => throw s!"bad argument part {x.render}"
      c := { c with args := c.args ++ [parts] }
      for p in parts do
        match p with
        | .input f => c := addIn c f
        | .output f => c := addOut c f false
        | .text _ => pure ()
    | .l #[.a "input", .a p] => c := addIn c p
    | .l #[.a "output", .a p] => c := addOut c p false
    | .l #[.a "dir", .a p] =>
      -- (an output part of the same path, before or after, names the directory)
      c := if c.outputs.any (·.1 == p) then { c with outputs := c.outputs.map fun (q, d) => (q, d || q == p) }
        else addOut c p true
    | .l #[.a "stdout", .a p] => c := { c with stdout := some p }
    | .l #[.a "env", .a k, .a v] => c := { c with env := c.env ++ [(k, v)] }
    | .l #[.a "in-out-dir"] => c := { c with inOutDir := true }
    | .l #[.a "uses", t] => c := { c with uses := c.uses ++ [← decodeTool t] }
    | .l #[.a "phony"] => c := { c with phony := true }
    | .l #[.a "manual"] => c := { c with manual := true }
    | x => throw s!"command {name}: unknown step {x.render}"
  if c.phony && !c.outputPaths.isEmpty then
    throw s!"command {name}: a phony command has no outputs (it is never recorded)"
  pure c

open Cache in
def decodePackage (x : Sx) : Except String Package := do
  -- (23m) the last three fields (version, toolchain, requires) are optional, so a
  -- manifest written for an older grail still decodes
  let .l xs := x | throw "expected (package name targets settings deps)"
  let (name, ts, ss, ds, extra, lss) ← match xs with
    | #[.a "package", .a name, ts, ss, ds] => pure (name, ts, ss, ds, #[], .l #[])
    | #[.a "package", .a name, ts, ss, ds, v, tc, rs] => pure (name, ts, ss, ds, #[v, tc, rs], .l #[])
    | #[.a "package", .a name, ts, ss, ds, v, tc, rs, ls] =>
      pure (name, ts, ss, ds, #[v, tc, rs], ls)
    | _ => throw "expected (package name targets settings deps [version toolchain requires [lint-sets]])"
  let some ts := items? ts | throw "targets: expected a list"
  let targets ← ts.toList.drop 1 |>.mapM fun
    | .l #[.a "lib", .a n, .a r] => pure (Target.lib n r)
    | .l #[.a "check", .a n, .a f] => pure (.check n f)
    | .l #[.a "exe", .a n, .a f] => pure (.exe n f)
    | .l #[.a "tests", .a n, .a r] => pure (.tests n r)
    | .l #[.a "selfhost", .a n, .a r] => pure (.selfhost n r)
    | .l #[.a "command", .a n, tool, steps] => return .command (← decodeCommand n tool steps)
    | t => throw s!"unknown target {t.render}"
  -- (23i) one target per name: `grail build NAME` names one thing
  let mut seen : List String := []
  for t in targets do
    if seen.contains t.name then throw s!"two targets are called {t.name}"
    seen := t.name :: seen
  let some ds := items? ds | throw "deps: expected a list"
  let deps ← ds.toList.drop 1 |>.mapM fun
    | .l #[.a "dep", .a name, .a url, .a rev] => pure { name, url, rev : Dep }
    | d => throw s!"bad dependency {d.render}"
  let (version, toolchain, requires) ← match extra with
    | #[] => pure ("", "", [])
    | #[.a v, .a tc, rs] =>
      let some rs := items? rs | throw "requires: expected a list"
      let requires ← rs.toList.drop 1 |>.mapM fun
        | .l #[.a "require", .a n, .a r] => pure { name := n, req := r : Req }
        | r => throw s!"bad requirement {r.render}"
      pure (v, tc, requires)
    | _ => throw "expected (package name targets settings deps version toolchain requires)"
  let some lsx := items? lss | throw "lint sets: expected a list"
  let lintSets : List LintSet ← lsx.toList.drop 1 |>.mapM fun
    | .l #[.a "lint-set", .a n, .a m] =>
      if n.isEmpty then throw "a lint set needs a name (`Package.lintSet NAME MODULE`)"
      else if m.isEmpty then throw s!"lint set '{n}' needs a module (`Package.lintSet \"{n}\" \"path/to/Lints.wiz\"`)"
      else pure ({ name := n, module := m } : LintSet)
    | l => throw s!"bad lint set {l.render} (expected (lint-set NAME MODULE))"
  let mut lintNames : List String := []
  for ls in lintSets do
    if lintNames.contains ls.name then throw s!"two lint sets are called {ls.name}"
    lintNames := ls.name :: lintNames
  pure { name, targets, settings := ← decodeSettings ss, deps, version, toolchain, requires, lintSets }

/-- Evaluate `expr` (a `String`) in the build file `path`. -/
def evalBuildFile (tc : Toolchain) (salt : UInt64) (roots : List System.FilePath) (path : System.FilePath)
    (expr : String) : IO (Except String Cache.Sx) := do
  let src := (← IO.FS.readFile path) ++ s!"\ndef grailOut : String := {expr}\n"
  let l ← load tc roots salt src (path.parent.getD ".")
  let s ← elaborate tc salt l
  if hasErrors s then return .error (render path.toString l s)
  match evalString s "grailOut" with
  | .error e => pure (.error s!"{path}: {e}")
  | .ok str => match Cache.Sx.parse str with
    | some x => pure (.ok x)
    | none => pure (.error s!"{path}: could not read {str}")

/-- `grail.local.wiz` names an override with `Package.override NAME PATH`, which renders as
the setting `(set "override NAME" "PATH")`. These are not toolchain settings: they are
removed from the settings list and recorded on the package (R37). -/
def isOverrideKey (k : String) : Bool := k.startsWith "override "
def overrideName (k : String) : String := (k.drop "override ".length).toString

/-- Read `grail.wiz` (and `grail.local.wiz`, if there is one) in `dir`. -/
def readConfig (tc : Toolchain) (salt : UInt64) (std dir : System.FilePath) :
    IO (Except String (Package × List (String × String))) := do
  let roots := [std, dir]
  let file := dir / "grail.wiz"
  unless ← file.pathExists do return .error s!"no {file}"
  let pkg ← match ← evalBuildFile tc salt roots file "Grail.Package.render package" with
    | .error e => return .error e
    | .ok x => match decodePackage x with
      | .error e => return .error s!"{file}: {e}"
      | .ok p => pure p
  let localFile := dir / "grail.local.wiz"
  if !(← localFile.pathExists) then return .ok (pkg, [])
  match ← evalBuildFile tc salt roots localFile "Grail.Settings.render settings" with
  | .error e => pure (.error e)
  | .ok x => match decodeSettings x with
    | .error e => pure (.error s!"{localFile}: {e}")
    | .ok ss =>
      -- (R37) overrides are machine-local and uncommitted, like the toolchain settings;
      -- they are recorded on the package and in the lock, never treated as toolchain keys
      let overrides := ss.filterMap fun (k, v) =>
        if isOverrideKey k then some (overrideName k, v) else none
      pure (.ok ({ pkg with overrides }, ss.filter fun (k, _) => !isOverrideKey k))

/-- (lint P2) Read `dir/lint.conf`, if it is there: the package sets to enable (each
resolved to the module the manifest declared) and the public roots. A name the manifest
does not declare, a duplicate, or an unknown directive is an error that names the line;
a policy file never silently enables nothing. -/
def readLintPolicy (dir : System.FilePath) (pkg : Package) :
    IO (Except String Wiz.Lint.LintConf) := do
  let file := dir / "lint.conf"
  if !(← file.pathExists) then return .ok {}
  let text ← IO.FS.readFile file
  match Wiz.Lint.parseLintConf (pkg.lintSets.map fun s => (s.name, s.module)) text with
  | .ok c => pure (.ok c)
  | .error e => pure (.error s!"{file}: {e}")

/-- (23m) The manifest of a `fate-index` repository (`index.wiz`): the index's name,
its format, and the packages it publishes. `Index.render` turns it into
`(index (name "…") (format N) (package "…") …)`, which `grail index check` compares
with the static `index/*.sexpr` files. Keeping it Wiz code means the index repository
is described by the same kind of program as a package. -/
structure IndexManifest where
  name : String
  format : Nat
  packages : List String
  deriving Repr, Inhabited, BEq

open Cache in
/-- Decode `Index.render`'s output: `(index (name S) (format N) (package P) …)`. -/
def decodeIndexManifest (x : Sx) : Except String IndexManifest := do
  let .l xs := x | throw s!"expected (index …), got {x.render}"
  match xs.toList with
  | .a "index" :: fields =>
    let mut m : IndexManifest := { name := "", format := 0, packages := [] }
    for f in fields do
      match f with
      | .l #[.a "name", .a s] => m := { m with name := s }
      | .l #[.a "format", .a n] =>
        match n.toNat? with
        | some k => m := { m with format := k }
        | none => throw s!"format {n} is not a number"
      | .l #[.a "package", .a p] => m := { m with packages := m.packages ++ [p] }
      | _ => throw s!"unknown field {f.render} (expected (name …), (format …), (package …))"
    if m.name.isEmpty then throw "no (name …)"
    if m.format == 0 then throw "no (format N)"
    pure m
  | _ => throw s!"expected (index …), got {x.render}"

/-- Read the index repository's `index.wiz`, if it has one. It is evaluated like a
build file (`evalBuildFile`): the file imports `Grail` and defines `index : Index`. -/
def readIndexManifest (tc : Toolchain) (salt : UInt64) (std dir : System.FilePath) :
    IO (Except String (Option IndexManifest)) := do
  let file := dir / "index.wiz"
  if !(← file.pathExists) then return .ok none
  match ← evalBuildFile tc salt [std, dir] file "Grail.Index.render index" with
  | .error e => pure (.error e)
  | .ok x => match decodeIndexManifest x with
    | .error e => pure (.error s!"{file}: {e}")
    | .ok m => pure (.ok (some m))

end Grail
