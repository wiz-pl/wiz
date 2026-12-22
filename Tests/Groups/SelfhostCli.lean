import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-!
# The self-hosted toolchain's driver (stage 21, D2-D7)

The `selfhost` group tests the toolchain's language; this group tests its *command line*:
`selfhost/Cli.wiz`, the driver that imports the parser
tables. The cases run the compiler binary built by `selfhostCompiler` (the same binary
the `selfhost` group uses, so a job builds it once) in a fresh directory.
-/

/-- Run the self-hosted compiler with `args` in a fresh directory holding `files`
(name → text; a name with a `/` makes the directory): the directory, its exit code, its
standard output and its standard error, killed after `secs` seconds. -/
def cliRunDirSecs (secs : Nat) (exe : System.FilePath) (files : Array (String × String))
    (args : Array String) : IO (System.FilePath × UInt32 × String × String) := do
  let dir ← IO.FS.createTempDir
  for (name, text) in files do
    if let some sub := (System.FilePath.mk name).parent then IO.FS.createDirAll (dir / sub)
    IO.FS.writeFile (dir / name) text
  let out ← IO.Process.output { cmd := "timeout", args := #[toString secs, exe.toString] ++ args, cwd := dir }
  pure (dir, out.exitCode, out.stdout, out.stderr)

/-- `cliRunDirSecs` with the default 120 s timeout. -/
def cliRunDir (exe : System.FilePath) (files : Array (String × String)) (args : Array String) :
    IO (System.FilePath × UInt32 × String × String) :=
  cliRunDirSecs 120 exe files args

/-- `cliRunDirSecs`, without the directory. -/
def cliRunSecs (secs : Nat) (exe : System.FilePath) (files : Array (String × String))
    (args : Array String) : IO (UInt32 × String × String) := do
  let (_, c, out, err) ← cliRunDirSecs secs exe files args
  pure (c, out, err)

/-- `cliRunSecs` with the default 120 s timeout. -/
def cliRun (exe : System.FilePath) (files : Array (String × String)) (args : Array String) :
    IO (UInt32 × String × String) :=
  cliRunSecs 120 exe files args

/-- `want` occurs in `s`. -/
def cliHas (s want : String) : Bool := (s.splitOn want).length > 1

def cliCheck (s want msg : String) : IO Unit :=
  unless cliHas s want do throw (IO.userError s!"{msg}: {want} not in:\n{s}")

/-- The compiler, or a skip (no C toolchain) or the build's error. -/
def withSelfhostCli (k : System.FilePath → IO Unit) : IO Unit := do
  match ← selfhostCompiler with
  | .error e =>
    if (e.splitOn "gmp.h").length > 1 then skipMissing "no toolchain" else throw (IO.userError e)
  | .ok exe => k exe

def cliHello : String := "import Prelude
import IO
def main : IO Unit := do
  IO.println \"hello from the selfhost driver\";
  IO.println (IO.Nat.toString (Nat.add 40 2))
"

def cliGood : String := "import Prelude
def one : Nat := 1
def two : Nat := Nat.add one one
"

/-- (C14) the smallest `native_refl` program: only with `--trust-native` (27a). The
import is needed for `Nat`'s constructors (the frontend's numerals are `Nat.succ …`). -/
def cliNativeRefl : String := "import Prelude
def x : 1 = 1 := native_refl
"

/-- (C14) the same `native_refl` with a `main`, for `build` (the host wants an entry
point there, the self-hosted driver does not). -/
def cliNativeReflMain : String := "import Prelude
import IO
def x : 1 = 1 := native_refl
def main : IO Unit := do
  IO.println (IO.Nat.toString 1)
"

def cliBad : String := "import Prelude
def one : Nat := 1
def two : Nat := nope
"

/-- Copy a directory tree (a cache layer is a copy of a write cache, manifests included). -/
partial def cliCopyDir (src dst : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  for e in ← src.readDir do
    if ← e.path.isDir then cliCopyDir e.path (dst / e.fileName)
    else IO.FS.writeBinFile (dst / e.fileName) (← IO.FS.readBinFile e.path)

/-- A directory's files and a hash of their bytes, for "the layer was not written". -/
partial def cliTree (p : System.FilePath) (rel : String) : IO (Array (String × UInt64)) := do
  if !(← p.isDir) then return #[]
  let mut out : Array (String × UInt64) := #[]
  for e in ← p.readDir do
    let r := if rel.isEmpty then e.fileName else s!"{rel}/{e.fileName}"
    if ← e.path.isDir then
      out := out ++ (← cliTree e.path r)
    else
      out := out.push (r, hash ((← IO.FS.readBinFile e.path).toList))
  return out.qsort (fun a b => a.1 < b.1)

/-- The files of `p` whose name ends with `suf`. -/
def cliFilesEnding (p : System.FilePath) (suf : String) : IO (Array System.FilePath) := do
  if !(← p.isDir) then return #[]
  let mut out : Array System.FilePath := #[]
  for e in ← p.readDir do
    if e.fileName.endsWith suf then out := out.push e.path
  return out

/-- Make `p` look `days` days old (the host prunes by modification time). -/
def cliTouchOld (p : System.FilePath) (days : Nat) : IO Unit := do
  let out ← IO.Process.output
    { cmd := "touch", args := #["-d", s!"{days} days ago", p.toString] }
  unless out.exitCode == 0 do
    throw (IO.userError s!"touch -d failed for {p}: {out.stderr}")

/-- The `run` options for this checkout's C toolchain (garbage collector flags included);
`none` without a collector. -/
def cliRunOptions : IO (Option (Array String)) := do
  let tc ← toolchain
  if tc.gcCflags.isEmpty then return none
  return some (#["--rt", (← IO.currentDir) / "selfhost" |>.toString] ++
    #["--cflags", " ".intercalate tc.gcCflags] ++ #["--ldflags", " ".intercalate tc.gcLdflags])

def cliGroup : Group where
  name := "selfhost-cli"
  exercise := "stage 21 (D2-D7): the self-hosted driver"
  shard := "selfhost"
  cases := [
    { name := "usage: help and version print, exit 0", run := fun _ => withSelfhostCli fun exe => do
        let (c, out, _) ← cliRun exe #[] #["--help"]
        checkEq 0 c
        cliCheck out "wiz-selfhost check FILE" "help"
        let (c, out, _) ← cliRun exe #[] #["help"]
        checkEq 0 c
        cliCheck out "wiz-selfhost run FILE" "help"
        let want := s!"wiz-selfhost {Wiz.version}\n"
        let (c, out, _) ← cliRun exe #[] #["--version"]
        checkEq 0 c
        checkEq want out
        -- the same version from the subcommand (one source: `Wiz.Version.version`)
        let (c, out, _) ← cliRun exe #[] #["version"]
        checkEq 0 c
        checkEq want out },
    { name := "usage: an unknown command, an unknown option, a missing FILE: exit 2", run := fun _ =>
        withSelfhostCli fun exe => do
        let (c, _, err) ← cliRun exe #[] #["nonsense"]
        checkEq 2 c
        cliCheck err "unknown command: nonsense" "unknown command"
        let (c, _, err) ← cliRun exe #[] #["check", "--bogus", "x.wiz"]
        checkEq 2 c
        cliCheck err "unknown flag: --bogus" "unknown option"
        let (c, _, err) ← cliRun exe #[] #["check"]
        checkEq 2 c
        cliCheck err "unknown command: check" "missing FILE"
        let (c, _, err) ← cliRun exe #[] #["check", "a.wiz", "b.wiz"]
        checkEq 2 c
        cliCheck err "unknown command: check a.wiz b.wiz" "two files" },
    { name := "a missing file: one diagnostic, exit 1, no stack trace", run := fun _ =>
        withSelfhostCli fun exe => do
        let (c, out, err) ← cliRun exe #[] #["check", "no.wiz"]
        checkEq 1 c
        checkEq "" out
        checkEq "no.wiz:1:1: error: no such file\n" err },
    { name := "check reports diagnostics only; build writes the C", run := fun _ =>
        withSelfhostCli fun exe => do
        let files := #[("good.wiz", cliGood)]
        let (c, out, err) ← cliRun exe files #["check", "good.wiz"]
        checkEq 0 c
        checkEq "" out
        checkEq "" err
        -- `--types`: the frontend's own output, positioned
        let (c, out, _) ← cliRun exe files #["check", "good.wiz", "--types"]
        checkEq 0 c
        cliCheck out "good.wiz:2:1: info: one : Nat" "types"
        cliCheck out "good.wiz:3:1: info: two : Nat" "types"
        -- `build`: the C, to a file, and no C on standard output
        let (dir, c, out, _) ← cliRunDir exe #[("good.wiz", cliHello)] #["build", "good.wiz", "-o", "out.c"]
        checkEq 0 c
        checkEq "" out
        let ctext ← IO.FS.readFile (dir / "out.c")
        Tests.check (cliHas ctext "int main(") "build's C"
        Tests.check (cliHas ctext "/* main : ") "build's comments"
        -- an error: no file written, exit 1, the diagnostic on standard error
        let (dir, c, out, err) ← cliRunDir exe #[("bad.wiz", cliBad)] #["build", "bad.wiz", "-o", "out.c"]
        checkEq 1 c
        checkEq "" out
        cliCheck err "bad.wiz:3:18: error: unknown identifier nope" "build's diagnostic"
        unless !(← (dir / "out.c").pathExists) do throw (IO.userError "build wrote the C of a bad file") },
    { name := "build: per-module C units, compiled objects and modules.d (and --build-dir)", run := fun _ =>
        withSelfhostCli fun exe => do
        let files := #[
          ("B.wiz", "import Prelude\nnamespace __root__\ndef one : Nat := 41\nend\n"),
          ("A.wiz", "import Prelude\nimport B\nnamespace __root__\ndef two (n : Nat) : Nat := Nat.add one n\nend\n"),
          ("main.wiz", "import Prelude\nimport A\nnamespace __root__\ndef main : Nat := Nat.add (two 1) 1\nend\n")]
        let (dir, c, out, err) ← cliRunDir exe files #["build", "main.wiz", "-o", "out.c", "--no-cache"]
        checkEq 0 c
        checkEq "" out
        checkEq "" err
        let ctext ← IO.FS.readFile (dir / "out.c")
        Tests.check (cliHas ctext "int main(") "build's support C"
        let tree := dir / "out.c.split"
        for f in ["wiz_split.h", "modules.d", "support.c", "support.o",
                  "Prelude.c", "Prelude.o", "B.c", "B.o", "A.c", "A.o", "core.c", "core.o"] do
          unless ← (tree / f).pathExists do throw (IO.userError s!"missing split artifact {f}")
        let aC ← IO.FS.readFile (tree / "A.c")
        cliCheck aC "#include \"wiz_split.h\"" "A's header include"
        cliCheck aC "d_two" "A's function"
        let supC ← IO.FS.readFile (tree / "support.c")
        cliCheck supC "int main(" "the support unit's main"
        let md ← IO.FS.readFile (tree / "modules.d")
        for want in ["# generated by wiz build: per-module C dependency metadata (Make syntax)",
                     "WIZ_MODULES := Prelude B A core",
                     "WIZ_MODULE_OBJECTS := out.c.split/Prelude.o out.c.split/B.o out.c.split/A.o out.c.split/core.o",
                     "WIZ_SUPPORT_OBJECT := out.c.split/support.o",
                     "WIZ_OBJECTS := out.c.split/Prelude.o out.c.split/B.o out.c.split/A.o out.c.split/core.o out.c.split/support.o",
                     "# module B -> out.c.split/B.o; deps: Prelude",
                     "# module A -> out.c.split/A.o; deps: Prelude B",
                     "# module core -> out.c.split/core.o; deps: Prelude A",
                     "out.c.split/A.o: out.c.split/A.c out.c.split/wiz_split.h out.c.split/Prelude.o out.c.split/B.o",
                     "out.c.split/support.o: out.c.split/support.c out.c.split/wiz_split.h out.c.split/Prelude.o out.c.split/B.o out.c.split/A.o out.c.split/core.o"] do
          cliCheck md want "modules.d"
        let (dir2, c2, out2, err2) ← cliRunDir exe files
          #["build", "main.wiz", "-o", "out.c", "--no-cache", "--build-dir", "tree"]
        checkEq 0 c2
        checkEq "" out2
        checkEq "" err2
        unless ← (dir2 / "tree").isDir do throw (IO.userError "--build-dir wrote no directory")
        for f in ["wiz_split.h", "modules.d", "A.c", "A.o", "core.o", "support.o"] do
          unless ← (dir2 / "tree" / f).pathExists do throw (IO.userError s!"missing --build-dir artifact {f}")
        let md2 ← IO.FS.readFile (dir2 / "tree" / "modules.d")
        cliCheck md2 "WIZ_MODULES := Prelude B A core" "--build-dir modules.d" },
    { name := "test DSL: passing and mixed fixtures run with stable lines and summary", run := fun _ =>
        withSelfhostCli fun exe => do
        let passing ← IO.FS.readFile "Tests/fixtures/test-runner/passing.wiz"
        let (c, out, err) ← cliRunSecs 300 exe #[("passing.wiz", passing)] #["check", "--plain", "passing.wiz", "--no-cache"]
        checkEq 0 c
        checkEq "" err
        cliCheck out "test skipped: \"a definition and its #check\" (impl lean)" "selfhost skips impl lean"
        cliCheck out "test passed: \"a wiz-only case\" (impl wiz)" "impl wiz runs"
        cliCheck out "test passed: #expect ( Test.expectOutput \"42\" ) #eval 40 + 2" "expect line reprint"
        cliCheck out "test summary: 6 passed, 0 failed, 1 skipped" "passing summary"
        let mixed ← IO.FS.readFile "Tests/fixtures/test-runner/mixed.wiz"
        let (c, out, err) ← cliRunSecs 300 exe #[("mixed.wiz", mixed)] #["check", "--plain", "mixed.wiz", "--no-cache"]
        checkEq 0 c -- plain mode reports lines and exits 0 (the out-of-process runner reads them)
        let all := out ++ err
        cliCheck all "test failed: \"a failing expectation\" (impl both): expected failure, got no error" "failed expectation"
        cliCheck all "test failed: #expect ( Test.expectOutput \"41\" ) #eval 40 + 2: expected output \"41\", got \"42\"" "failing expect"
        cliCheck all "test summary: 2 passed, 3 failed, 0 skipped" "mixed summary" },
    { name := "test DSL: test.runner off elaborates the body in place and #expect runs its command", run := fun _ =>
        withSelfhostCli fun exe => do
        let src := "import Test\n" ++
          "test \"off\" expect (Test.expectSuccess)\n" ++
          "  def twice (n : Nat) : Nat := n + n\n" ++
          "end\n" ++
          "#check twice\n" ++
          "#expect (Test.expectOutput \"99\") #eval 40 + 2\n"
        let (c, out, err) ← cliRunSecs 300 exe #[("off.wiz", src)] #["check", "off.wiz", "--no-cache", "--types"]
        checkEq 0 c
        checkEq "" err
        cliCheck out "info: twice : (x0 : Nat) → Nat" "runner off body declaration is in scope"
        cliCheck out "info: 42" "#expect off runs its command"
        unless !(cliHas out "test passed:") do throw (IO.userError "runner off printed a test line") },
    { name := "test DSL: an invalid impl is a test-failure and does not run the body", run := fun _ =>
        withSelfhostCli fun exe => do
        let src := "import Test\n" ++
          "set_option test.runner true\n" ++
          "test \"bad\" impl nope expect (Test.expectSuccess)\n" ++
          "  #eval missing\n" ++
          "end\n"
        let (c, out, err) ← cliRunSecs 300 exe #[("bad.wiz", src)] #["check", "bad.wiz", "--no-cache"]
        checkEq 1 c
        checkEq "" out
        cliCheck err "error: test: unknown implementation \"nope\" (use lean, wiz or both)" "bad impl"
        unless !(cliHas err "unknown identifier 'missing'") do throw (IO.userError "invalid test ran its body") },
    { name := "run: a multi-module program links its per-module units in dependency order", run := fun _ => do
        match ← cliRunOptions with
        | none => skipMissing "no garbage collector, --gc-cflags"
        | some opts => withSelfhostCli fun exe => do
          let cacheDir ← IO.FS.createTempDir
          let cache := (cacheDir / "c").toString
          let files := #[
            ("B.wiz", "import Prelude\nnamespace __root__\ndef one : Nat := 41\nend\n"),
            ("A.wiz", "import Prelude\nimport B\nnamespace __root__\ndef two : Nat := Nat.add one 1\nend\n"),
            ("prog.wiz", "import Prelude\nimport IO\nimport A\nnamespace __root__\ndef main : IO Unit := IO.println (IO.Nat.toString (Nat.add two 1))\nend\n")]
          let (c, out, err) ← cliRun exe files (#["run", "prog.wiz", "--cache", cache] ++ opts)
          checkEq 0 c
          checkEq "43\n" out
          checkEq "" err },
    { name := "run: the program's output, and -o keeps the C", run := fun _ => do
        match ← cliRunOptions with
        | none => skipMissing "no garbage collector, --gc-cflags"
        | some opts => withSelfhostCli fun exe => do
          let cacheDir ← IO.FS.createTempDir
          let cache := (cacheDir / "c").toString
          let files := #[("prog.wiz", cliHello)]
          let (c, out, err) ← cliRun exe files (#["run", "prog.wiz", "--cache", cache] ++ opts)
          checkEq 0 c
          checkEq "hello from the selfhost driver\n42\n" out
          checkEq "" err
          -- `-o` keeps the C, and a second run is a warm cache hit
          let (dir, c, out, err) ← cliRunDir exe files (#["run", "prog.wiz", "-o", "kept.c", "--cache", cache] ++ opts)
          checkEq 0 c
          checkEq "hello from the selfhost driver\n42\n" out
          checkEq "" err
          let ctext ← IO.FS.readFile (dir / "kept.c")
          Tests.check (cliHas ctext "int main(") "run's -o C"
          let (_, c, out, err) ← cliRunDir exe files (#["run", "prog.wiz", "-v", "--cache", cache] ++ opts)
          checkEq 0 c
          checkEq "hello from the selfhost driver\n42\n" out
          cliCheck err "cache hit: " "run's warm cache" },
    { name := "run: a `--rt` path and program arguments with spaces, `;`, `$` and `'` are quoted",
      run := fun _ => do
        match ← cliRunOptions with
        | none => skipMissing "no garbage collector, --gc-cflags"
        | some opts => withSelfhostCli fun exe => do
          let cacheDir ← IO.FS.createTempDir
          let cache := (cacheDir / "c").toString
          -- a runtime directory and a source path with the shell's own characters, and
          -- a runtime copy there: the driver's `-I` and the file's name are quoted, so
          -- the compile sees one word each
          let rtDir := "rt dir;x$y"
          let rtText ← IO.FS.readFile "selfhost/rt.c"
          let rtHText ← IO.FS.readFile "selfhost/rt.h"
          let prog := "import Prelude\n" ++
            "import IO\n" ++
            "def printAll : List String → IO Unit\n" ++
            "  | .nil => IO.pure ()\n" ++
            "  | .cons s rest => do\n" ++
            "    IO.println s;\n" ++
            "    printAll rest\n" ++
            "def main : IO Unit := do\n" ++
            "  n ← IO.argCount;\n" ++
            "  IO.println (IO.Nat.toString n);\n" ++
            "  args ← IO.args;\n" ++
            "  printAll args\n"
          -- the runtime `rt.c` includes `../runtime/*.inc`, so the `--rt` directory's
          -- parent needs the checkout's `runtime/` files too (the compile failed on a
          -- missing `rt_num.inc` before this copy)
          let mut files : Array (String × String) :=
            #[(s!"{rtDir}/rt.c", rtText), (s!"{rtDir}/rt.h", rtHText), ("a b;c$d/prog.wiz", prog)]
          for e in ← (System.FilePath.mk "runtime").readDir do
            let text ← IO.FS.readFile e.path
            files := files.push (s!"runtime/{e.fileName}", text)
          -- (the `--rt` after FILE overrides the checkout's; the words after FILE that
          -- do not start with `-` are the program's own arguments)
          let args := #["run", "a b;c$d/prog.wiz"] ++ opts ++
            #["--rt", rtDir, "one two", "a;b", "$HOME", "it's", "back\\slash", "--cache", cache]
          let (c, out, err) ← cliRun exe files args
          unless c == 0 do throw (IO.userError s!"run failed ({c}):\n{err}")
          checkEq "5\none two\na;b\n$HOME\nit's\nback\\slash\n" out
          checkEq "" err },
    { name := "run: a program killed by a signal is a failure, not exit 0", run := fun _ => do
        match ← cliRunOptions with
        | none => skipMissing "no garbage collector, --gc-cflags"
        | some opts => withSelfhostCli fun exe => do
          let cacheDir ← IO.FS.createTempDir
          let cache := (cacheDir / "c").toString
          let prog := "import Prelude\n" ++
            "import IO\n" ++
            "extern \"raise\" (header := \"signal.h\") cRaise : Nat → IO Unit\n" ++
            "def main : IO Unit := do\n" ++
            "  cRaise 11;\n" ++
            "  IO.println \"not reached\"\n"
          let (c, out, err) ← cliRun exe #[("segv.wiz", prog)] (#["run", "segv.wiz", "--cache", cache] ++ opts)
          -- (a shell that execs the program leaves the signal 11 in the wait status; one
          -- that forks reports 128 + 11, and either is a failure, never 0)
          checkEq 1 c
          checkEq "" out
          unless cliHas err "killed by signal 11" || cliHas err "exited with code 139" do
            throw (IO.userError s!"a SIGSEGV was not reported as one (exit {c}): {err}") },
    { name := "-I: a module root, and a module's errors at its own position", run := fun _ =>
        withSelfhostCli fun exe => do
        let files := #[("lib/M.wiz", "import Prelude\ndef one : Nat := 1\n"), ("main.wiz", cliGood.replace "def one : Nat := 1" "import M" |>.replace "one" "M.one")]
        -- without -I the module is not found (exit 1, `unknown-module`): the loader
        -- searches the -I roots and then the working directory, not the importer's
        let (c, _, err) ← cliRun exe files #["check", "main.wiz"]
        checkEq 1 c
        cliCheck err "main.wiz:2:1: error: cannot find module M [unknown-module]" "unknown module"
        -- with -I it is read, and both files' declarations are reported where they are
        let (c, out, err) ← cliRun exe files #["check", "-I", "lib", "main.wiz", "--types"]
        checkEq 0 c
        checkEq "" err
        cliCheck out "lib/M.wiz:2:1: info: M.one : Nat" "-I module"
        cliCheck out "main.wiz:3:1: info: two : Nat" "-I main"
        -- an error inside the module has the module's position
        let files := #[("lib/M.wiz", "import Prelude\ndef one : Nat := 1\ndef bad : Nat := nope\n"), ("main.wiz", "import Prelude\nimport M\ndef two : Nat := M.one\n")]
        let (c, _, err) ← cliRun exe files #["check", "-I", "lib", "main.wiz"]
        checkEq 1 c
        cliCheck err "main.wiz:2:1: error: module M has errors:" "module's nesting"
        cliCheck err "  M:3:18: error: unknown identifier nope [unknown-identifier]" "module's position" },
    { name := "diagnostics: file:line:col, severity, a code", run := fun _ =>
        withSelfhostCli fun exe => do
        let (c, out, err) ← cliRun exe #[("bad.wiz", cliBad)] #["check", "bad.wiz"]
        checkEq 1 c
        checkEq "" out
        checkEq "bad.wiz:3:18: error: unknown identifier nope [unknown-identifier]\n" err
        -- a duplicate declaration
        let dup := "import Prelude\ndef one : Nat := 1\ndef one : Nat := 2\n"
        let (c, _, err) ← cliRun exe #[("dup.wiz", dup)] #["check", "dup.wiz"]
        checkEq 1 c
        cliCheck err "dup.wiz:3:5: error: 'one' has already been declared [duplicate-declaration]" "duplicate"
        -- the loader's errors carry their codes too
        let cyc := #[("c.wiz", "import Prelude\nimport D\n"), ("D.wiz", "import Prelude\nimport c\n")]
        let (c, _, err) ← cliRun exe cyc #["check", "c.wiz"]
        checkEq 1 c
        -- (D6) the cycle is the nested module's own error, under the root's import
        cliCheck err "c.wiz:2:1: error: imported module D → module c has errors:" "cycle nesting"
        -- (the nested line is part of the import diagnostic's text; the driver adds no
        -- code there, as the host prints none: the wording names the cycle)
        cliCheck err "  c:2:1: error: import cycle: D -> c -> D" "cycle position"
        -- the parser's error, at the command that starts it
        let (c, _, err) ← cliRun exe #[("parse.wiz", "import Prelude\ndef one : Nat := 1\ndef two : Nat :=\n")] #["check", "parse.wiz"]
        checkEq 1 c
        cliCheck err "parse.wiz:4:1: error: " "parse position"
        cliCheck err "[parse-error]" "parse code" },
    { name := "the cache: cold, warm, then invalidated by an edit", run := fun _ =>
        withSelfhostCli fun exe => do
        -- (one cache directory across the runs: each run gets a fresh working directory)
        let cacheDir ← IO.FS.createTempDir
        let cache := (cacheDir / "c").toString
        let files := #[("c.wiz", cliGood)]
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", cache, "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "cold"
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", cache, "-v"]
        checkEq 0 c
        cliCheck err "cache hit: " "warm"
        unless !(cliHas err "error:") do throw (IO.userError s!"a warm run of a good file reports no diagnostics:\n{err}")
        -- an error is cached with its exit status, and replayed
        let (c, _, err) ← cliRun exe #[("c.wiz", cliBad)] #["check", "c.wiz", "--cache", cache, "-v"]
        checkEq 1 c
        cliCheck err "cache miss: " "cold after an edit"
        let (c, _, err) ← cliRun exe #[("c.wiz", cliBad)] #["check", "c.wiz", "--cache", cache, "-v"]
        checkEq 1 c
        cliCheck err "cache hit: " "warm error"
        cliCheck err "c.wiz:3:18: error: unknown identifier nope [unknown-identifier]" "replayed"
        -- `--no-cache` never reads the entry
        let (c, _, err) ← cliRun exe #[("c.wiz", cliGood)] #["check", "c.wiz", "--cache", cache, "--no-cache", "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "no-cache" },
    { name := "private names: a warm cache replays the same diagnostic (21n)", run := fun _ =>
        withSelfhostCli fun exe => do
        let cacheDir ← IO.FS.createTempDir
        let cache := (cacheDir / "c").toString
        -- (A declares `secret` privately and uses it; main imports A and writes it)
        let files := #[("A.wiz", "import Prelude\nprivate def secret : Nat := 42\ndef visible : Nat := secret\n"),
                       ("main.wiz", "import Prelude\nimport A\ndef x : Nat := A.secret\n")]
        let (c, _, err) ← cliRun exe files #["check", "main.wiz", "--cache", cache, "-v"]
        checkEq 1 c
        cliCheck err "cache miss: " "cold"
        cliCheck err "main.wiz:3:16: error: 'A.secret' is private to module A [private]" "cold diagnostic"
        -- a warm hit replays it: the visibility check is an elaboration-time lookup, and
        -- the key covers both modules' texts
        let (c, _, err) ← cliRun exe files #["check", "main.wiz", "--cache", cache, "-v"]
        checkEq 1 c
        cliCheck err "cache hit: " "warm"
        cliCheck err "main.wiz:3:16: error: 'A.secret' is private to module A [private]" "warm diagnostic"
        -- the same module with a public reference checks (a private name is visible in
        -- its own module), cold and warm
        let files2 := #[("A.wiz", "import Prelude\nprivate def secret : Nat := 42\n"),
                        ("main.wiz", "import Prelude\nimport A\ndef x : Nat := 1\n")]
        let (c, _, err) ← cliRun exe files2 #["check", "main.wiz", "--cache", cache, "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "good cold"
        let (c, _, err) ← cliRun exe files2 #["check", "main.wiz", "--cache", cache, "-v"]
        checkEq 0 c
        cliCheck err "cache hit: " "good warm" },
    { name := "the cache key covers an imported module's edit", run := fun _ =>
        withSelfhostCli fun exe => do
        let cacheDir ← IO.FS.createTempDir
        let cache := (cacheDir / "c").toString
        -- the per-module key names each import's key, so a module's text (not only the
        -- importer's) invalidates its entry and every importer's
        let files := #[("A.wiz", "import Prelude\ndef a : Nat := 1\n"),
                       ("main.wiz", "import Prelude\nimport A\ndef x : Nat := A.a\n")]
        let (c, _, err) ← cliRun exe files #["check", "main.wiz", "--cache", cache, "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "cold"
        let files2 := #[("A.wiz", "import Prelude\ndef a : Nat := nope\n"),
                        ("main.wiz", "import Prelude\nimport A\ndef x : Nat := A.a\n")]
        let (c, _, err) ← cliRun exe files2 #["check", "main.wiz", "--cache", cache, "-v"]
        checkEq 1 c
        cliCheck err "cache miss: " "invalidated by the imported edit"
        cliCheck err "main.wiz:2:1: error: module A has errors:" "the module's nesting"
        cliCheck err "  A:2:16: error: unknown identifier nope" "the module's error" },
    { name := "the cache is per module: one entry each, keyed by the module and its imports", run := fun _ =>
        withSelfhostCli fun exe => do
        let cacheDir ← IO.FS.createTempDir
        let cache := (cacheDir / "c").toString
        -- three modules: A, B (imports A) and main (imports B). The cache has one
        -- `.wizc` per module (Prelude, A, B, Main), not one per graph.
        let files := #[("A.wiz", "import Prelude\ndef a : Nat := 1\n"),
                       ("B.wiz", "import Prelude\nimport A\ndef b : Nat := A.a\n"),
                       ("main.wiz", "import Prelude\nimport B\ndef x : Nat := B.b\n")]
        let (c, _, err) ← cliRun exe files #["check", "main.wiz", "--cache", cache, "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "cold"
        checkEq 4 (← cliFilesEnding (cacheDir / "c") ".wizc").size
        let names1 := (← cliFilesEnding (cacheDir / "c") ".wizc").map (·.fileName.getD "")
        -- editing A changes A's key and every importer's (B, Main); Prelude's is kept
        let files2 := #[("A.wiz", "import Prelude\ndef a : Nat := 2\n"),
                        ("B.wiz", "import Prelude\nimport A\ndef b : Nat := A.a\n"),
                        ("main.wiz", "import Prelude\nimport B\ndef x : Nat := B.b\n")]
        let (c, _, err) ← cliRun exe files2 #["check", "main.wiz", "--cache", cache, "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "the dependency's edit"
        let names2 := (← cliFilesEnding (cacheDir / "c") ".wizc").map (·.fileName.getD "")
        -- (the old entries stay: a content-addressed cache never deletes; the new A, B
        -- and Main keys are new names, the unchanged Prelude entry is the same one)
        let fresh := names2.filter (fun n => !names1.contains n)
        checkEq 3 fresh.size
        -- and the edited graph is warm: every entry is read, no command runs
        let (c, _, err) ← cliRun exe files2 #["check", "main.wiz", "--cache", cache, "-v"]
        checkEq 0 c
        cliCheck err "cache hit: " "all modules warm" },
    { name := "the cache: a warm check replays a module's info lines once (--types)", run := fun _ =>
        withSelfhostCli fun exe => do
        let d ← IO.FS.createTempDir
        let cache := (d / "c").toString
        let files := #[("M.wiz", "import Prelude\ndef one : Nat := 1\n"),
                       ("main.wiz", "import Prelude\nimport M\ndef two : Nat := M.one\n")]
        let args := #["check", "-I", ".", "main.wiz", "--cache", cache, "--types"]
        let (c, cold, _) ← cliRun exe files args
        checkEq 0 c
        cliCheck cold "./M.wiz:2:1: info: M.one : Nat" "the module's cold info"
        let (c, warm, err) ← cliRun exe files (args.push "-v")
        checkEq 0 c
        cliCheck err "cache hit: " "the warm cache"
        checkEq cold warm },
    { name := "the cache: --cache-ro layers are read in order and never written", run := fun _ =>
        withSelfhostCli fun exe => do
        let d ← IO.FS.createTempDir
        let w := (d / "w").toString
        let ro := (d / "ro").toString
        let w2 := (d / "w2").toString
        let files := #[("c.wiz", cliGood)]
        -- a cold run fills the write cache, with its manifests
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w, "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "cold"
        check ((← cliFilesEnding (d / "w") ".wizm").size > 0) "the cold run wrote no manifest"
        -- the layer is a copy; a fresh write cache stays empty on a layer hit
        cliCopyDir (d / "w") (d / "ro")
        let before ← cliTree (d / "ro") ""
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w2, "--cache-ro", ro, "-v"]
        checkEq 0 c
        cliCheck err "cache hit: " "layer warm"
        cliCheck err s!"(read-only {ro})" "the hit names the layer"
        check (!(← (d / "w2").pathExists)) "a layer hit created the write cache"
        check ((← cliTree (d / "ro") "") == before) "the layer changed on a hit"
        -- `--no-cache --cache-ro DIR`: read-only only, still a hit, still nothing written
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--no-cache", "--cache-ro", ro, "-v"]
        checkEq 0 c
        cliCheck err "cache hit: " "read-only-only warm"
        check ((← cliTree (d / "ro") "") == before) "the layer changed with --no-cache"
        -- (`strict` travels with the layer: its manifests were copied with the entries)
        let (c, _, err) ← cliRun exe files
          #["check", "c.wiz", "--no-cache", "--cache-ro", ro, "--cache-verify", "strict", "-v"]
        checkEq 0 c
        cliCheck err "cache hit: " "a strict layer hit"
        -- a layer that does not exist is a miss, not a directory to create
        let missing := (d / "missing").toString
        let (c, _, _) ← cliRun exe files
          #["check", "c.wiz", "--no-cache", "--cache-ro", missing]
        checkEq 0 c
        check (!(← (d / "missing").pathExists)) "a read-only layer was created"
        -- two layers: the first one's answer wins (a status-only entry, verification off)
        let l1 := d / "l1"
        let l2 := d / "l2"
        IO.FS.createDirAll l1
        IO.FS.createDirAll l2
        -- (every module must be warm for a hit: write each module's entry)
        for f in (← cliFilesEnding (d / "w") ".wizc") do
          let name := f.fileName.getD ""
          IO.FS.writeFile (l1 / name) "s0\n"
          IO.FS.writeFile (l2 / name) "s1\n"
        let (c, _, _) ← cliRun exe files
          #["check", "c.wiz", "--no-cache", "--cache-ro", l1.toString, "--cache-ro",
            l2.toString, "--cache-verify", "off"]
        checkEq 0 c
        let (c, _, _) ← cliRun exe files
          #["check", "c.wiz", "--no-cache", "--cache-ro", l2.toString, "--cache-ro",
            l1.toString, "--cache-verify", "off"]
        checkEq 1 c },
    { name := "the cache: --cache-verify strict uses and writes manifests", run := fun _ =>
        withSelfhostCli fun exe => do
        let d ← IO.FS.createTempDir
        let w := (d / "w").toString
        let files := #[("c.wiz", cliGood)]
        -- strict: a cold miss writes the manifests, and the next run is a hit
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w, "--cache-verify", "strict", "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "strict cold"
        check ((← cliFilesEnding (d / "w") ".wizm").size > 0) "strict wrote no manifest"
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w, "--cache-verify", "strict", "-v"]
        checkEq 0 c
        cliCheck err "cache hit: " "strict warm"
        -- `off` writes no manifest; `warn` still reads that entry, `strict` does not
        let d2 ← IO.FS.createTempDir
        let w2 := (d2 / "w").toString
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w2, "--cache-verify", "off", "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "off cold"
        checkEq 0 (← cliFilesEnding (d2 / "w") ".wizm").size
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w2, "--cache-verify", "off", "-v"]
        checkEq 0 c
        cliCheck err "cache hit: " "off warm"
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w2, "--cache-verify", "warn", "-v"]
        checkEq 0 c
        cliCheck err "cache hit: " "warn without a manifest"
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w2, "--cache-verify", "strict", "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "strict needs a manifest"
        -- a mismatch is a miss (the bytes are not served): `s1` would exit 1
        let bad := (← cliFilesEnding (d / "w") ".wizc")[0]!
        IO.FS.writeFile bad "s1\n"
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w, "--cache-verify", "warn", "-v"]
        checkEq 0 c
        cliCheck err "cache miss: " "a mismatched manifest"
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w, "--cache-verify", "warn", "-v"]
        checkEq 0 c
        cliCheck err "cache hit: " "the rewritten entry" },
    { name := "the cache: --cache-prune removes old keyed entries from the write cache only", run := fun _ =>
        withSelfhostCli fun exe => do
        let d ← IO.FS.createTempDir
        let w := (d / "w").toString
        let ro := (d / "ro").toString
        let files := #[("c.wiz", cliGood)]
        -- `build` writes one `.wizc` and `.wizm` per module (Prelude and Main), and one
        -- `.wizr` (the C) with its `.wizs` checksum
        let (c, _, _) ← cliRun exe files #["build", "c.wiz", "-o", "out.c", "--cache", w]
        checkEq 0 c
        checkEq 2 (← cliFilesEnding (d / "w") ".wizc").size
        checkEq 2 (← cliFilesEnding (d / "w") ".wizm").size
        checkEq 1 (← cliFilesEnding (d / "w") ".wizr").size
        checkEq 1 (← cliFilesEnding (d / "w") ".wizs").size
        -- (D5) the graph's text is the `.wizr` region, never a per-target `.c`/`.ll`
        -- entry: the third `.wizm` this case once saw was a `.c` + `.wizm` writer bug
        checkEq 0 (← cliFilesEnding (d / "w") ".c").size
        checkEq 0 (← cliFilesEnding (d / "w") ".ll").size
        -- a layer copy, then age both copies (a layer is never pruned)
        cliCopyDir (d / "w") (d / "ro")
        let before ← cliTree (d / "ro") ""
        for f in (← cliFilesEnding (d / "w") ".wizc") ++ (← cliFilesEnding (d / "w") ".wizm")
            ++ (← cliFilesEnding (d / "w") ".wizr") ++ (← cliFilesEnding (d / "w") ".wizs") do
          cliTouchOld f 10
        for f in (← cliFilesEnding (d / "ro") ".wizc") ++ (← cliFilesEnding (d / "ro") ".wizm")
            ++ (← cliFilesEnding (d / "ro") ".wizr") ++ (← cliFilesEnding (d / "ro") ".wizs") do
          cliTouchOld f 10
        let (c, _, err) ← cliRun exe files
          #["check", "c.wiz", "--cache", w, "--cache-ro", ro, "--cache-prune", "7", "-v"]
        checkEq 0 c
        cliCheck err "cache prune: removed 6 files (2 .wizc, 2 .wizm, 1 .wizr, 1 .wizs)" "the prune summary"
        cliCheck err "older than 7 days in " "the prune age"
        -- the write cache's entries are gone; the layer's are untouched and answer
        checkEq 0 (← cliFilesEnding (d / "w") ".wizc").size
        checkEq 0 (← cliFilesEnding (d / "w") ".wizr").size
        check ((← cliTree (d / "ro") "") == before) "the prune touched a layer"
        cliCheck err "cache hit: " "the layer answers after the prune"
        checkEq 0 (← cliFilesEnding (d / "w") ".wizc").size
        -- a fresh entry is kept: the first run rewrites it (a miss), the second hits
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w, "--cache-prune", "7", "-v"]
        checkEq 0 c
        cliCheck err "cache prune: removed 0 files" "nothing old"
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w, "--cache-prune", "7", "-v"]
        checkEq 0 c
        cliCheck err "cache prune: removed 0 files" "nothing old again"
        cliCheck err "cache hit: " "a fresh entry is kept"
        -- the host's argument checks
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w, "--cache-prune", "0"]
        checkEq 1 c
        cliCheck err "--cache-prune needs at least one day" "zero days"
        let (c, _, err) ← cliRun exe files #["check", "c.wiz", "--cache", w, "--cache-prune", "x"]
        checkEq 1 c
        cliCheck err "--cache-prune needs a number of days, not x" "not a number" },
    { name := "the cache: a C build and an LLVM build of one file are different regions (.wizr keys differ)", run := fun _ =>
        withSelfhostCli fun exe => do
        let d ← IO.FS.createTempDir
        let w := (d / "w").toString
        -- a closed `main : Nat` is inside C5's LLVM slice (`build` needs no llc)
        let files := #[("n.wiz", "import Prelude\ndef main : Nat := Nat.add 40 2\n")]
        let (c, _, err) ← cliRun exe files #["build", "n.wiz", "-o", "out.c", "--cache", w]
        unless c == 0 do throw (IO.userError s!"the C build failed ({c}):\n{err}")
        checkEq 1 (← cliFilesEnding (d / "w") ".wizr").size
        let (c, _, err) ← cliRun exe files #["build", "n.wiz", "-o", "out.ll", "--target", "llvm", "--cache", w]
        unless c == 0 do throw (IO.userError s!"the LLVM build failed ({c}):\n{err}")
        -- `--target` is in the graph key, so the IR is a second region rather than the
        -- C entry read back (both use D5's `.wizr` name)
        checkEq 2 (← cliFilesEnding (d / "w") ".wizr").size
        checkEq 2 (← cliFilesEnding (d / "w") ".wizs").size
        checkEq 0 (← cliFilesEnding (d / "w") ".c").size
        checkEq 0 (← cliFilesEnding (d / "w") ".ll").size
        let regions ← cliFilesEnding (d / "w") ".wizr"
        let cText ← IO.FS.readFile regions[0]!
        let llText ← IO.FS.readFile regions[1]!
        unless !(cText == llText) do throw (IO.userError "the C and LLVM regions hold the same text") },
    { name := "(C15) smt: the host's refusal without --trust-smt; the flag is taken and says what is missing", run := fun _ =>
        withSelfhostCli fun exe => do
        let src := "import Prelude\ndef t (a b : Nat) : Nat.add a b = Nat.add b a := by smt\n"
        let refuse := "f.wiz:2:53: error: SMT solving is not enabled: `smt` closes a goal on an SMT solver's word, which the kernel does not check; run with --trust-smt to allow it\n"
        let noSolver := "f.wiz:2:53: error: smt: the self-hosted toolchain has no SMT translation or solver (C15); --trust-smt cannot close a goal here\n"
        -- (the message is the host's, and the goal is not listed after it: the host's
        -- `smt` error is an elaboration error, not a tactic failure)
        let (c, out, err) ← cliRun exe #[("f.wiz", src)] #["check", "f.wiz"]
        checkEq 1 c
        checkEq "" out
        checkEq refuse err
        -- the flag is the host's, before or after the command; the self-hosted frontend
        -- cannot run the solver, so it says so rather than closing the goal
        for args in [#["check", "f.wiz", "--trust-smt"], #["--trust-smt", "check", "f.wiz"]] do
          let (c, out, err) ← cliRun exe #[("f.wiz", src)] args
          checkEq 1 c
          checkEq "" out
          checkEq noSolver err
        -- a file that does not use `smt`: the flag is accepted and changes nothing, as
        -- in the host
        let (c, out, err) ← cliRun exe #[("good.wiz", cliGood)] #["check", "good.wiz", "--trust-smt"]
        checkEq 0 c
        checkEq "" out
        checkEq "" err
        -- the flag is in the cache key: the entry a run without the flag wrote is not
        -- replayed with it (and vice versa), so the message always matches the run
        let cacheDir ← IO.FS.createTempDir
        let cache := (cacheDir / "c").toString
        let (c, _, err) ← cliRun exe #[("f.wiz", src)] #["check", "f.wiz", "--cache", cache, "-v"]
        checkEq 1 c
        cliCheck err "cache miss: " "cold"
        cliCheck err refuse "cold message"
        let (c, _, err) ← cliRun exe #[("f.wiz", src)] #["check", "f.wiz", "--cache", cache, "-v", "--trust-smt"]
        checkEq 1 c
        cliCheck err "cache miss: " "the flag's entry is a different key"
        cliCheck err noSolver "the flag's message"
        let (c, _, err) ← cliRun exe #[("f.wiz", src)] #["check", "f.wiz", "--cache", cache, "-v"]
        checkEq 1 c
        cliCheck err "cache hit: " "warm"
        cliCheck err refuse "warm message" },
    { name := "the one-shot mode (input.wiz to standard output) still works", run := fun _ =>
        withSelfhostCli fun exe => do
        let (c, out, _) ← cliRun exe #[("input.wiz", cliHello)] #[]
        checkEq 0 c
        cliCheck out "/* main : " "comments"
        cliCheck out "int main(" "C main"
        -- an error: the errors on standard error, no C, exit 1
        let (c, out, err) ← cliRun exe #[("input.wiz", "import Prelude\ndef bad : Nat := nope\n")] #[]
        checkEq 1 c
        checkEq "" out
        cliCheck err "error: unknown identifier nope" "one-shot error" },
    { name := "(C14) --trust-native: native_refl is accepted with it (before or after the command) and refused without it", run := fun _ =>
        withSelfhostCli fun exe => do
        let files := #[("native.wiz", cliNativeRefl)]
        -- without the flag: the host's message verbatim, exit 1, no output
        let (c, out, err) ← cliRun exe files #["check", "native.wiz"]
        checkEq 1 c
        checkEq "" out
        cliCheck err "native.wiz:2:1: error: native evaluation is not enabled: `native_refl` decides an equation by running compiled code, which the kernel does not check; run with --trust-native to allow it" "untrusted refusal"
        -- with the flag, after the command and before it (the host's positional flags)
        for args in [#["check", "native.wiz", "--trust-native"],
                     #["--trust-native", "check", "native.wiz"]] do
          let (c, out, err) ← cliRun exe files args
          checkEq 0 c
          checkEq "" out
          checkEq "" err
        -- the frontend's own lines: the declaration's type and the axiom `#print axioms` names
        let files2 := #[("axioms.wiz", cliNativeRefl ++ "#print axioms x\n")]
        let (c, out, _) ← cliRun exe files2 #["check", "axioms.wiz", "--trust-native", "--types"]
        checkEq 0 c
        cliCheck out "axioms.wiz:2:1: info: x : Eq(Nat, 1, 1)" "the declaration's type"
        cliCheck out "'x' depends on axioms: [x.native✝]" "the axiom"
        -- `build` with the flag writes the C; without it, no artifact and exit 1
        let (dir, c, out, err) ← cliRunDir exe files #["build", "native.wiz", "-o", "out.c", "--trust-native"]
        checkEq 0 c
        checkEq "" out
        checkEq "" err
        let ctext ← IO.FS.readFile (dir / "out.c")
        Tests.check (cliHas ctext "/* x : ") "build's comments"
        let (dir, c, _, err) ← cliRunDir exe files #["build", "native.wiz", "-o", "out.c"]
        checkEq 1 c
        cliCheck err "native evaluation is not enabled" "build's refusal"
        unless !(← (dir / "out.c").pathExists) do throw (IO.userError "build wrote the C of an untrusted native_refl")
        -- an unknown trust flag is the host's usage error (exit 2); the value form is not
        -- one in the host either (`--trust-smt` itself is taken: C15)
        for bad in ["--trust-native=1"] do
          let (c, out, err) ← cliRun exe files #["check", "native.wiz", bad]
          checkEq 2 c
          checkEq "" out
          cliCheck err (String.append "unknown flag: " bad) "the host's unknown-flag message" },
    { name := "(C14) --trust-native is part of the cache key: an untrusted refusal is not replayed as an acceptance", run := fun _ =>
        withSelfhostCli fun exe => do
        let cacheDir ← IO.FS.createTempDir
        let cache := (cacheDir / "c").toString
        let files := #[("native.wiz", cliNativeRefl)]
        -- cold, without the flag: an error, cached under the untrusted key
        let (c, _, err) ← cliRun exe files #["check", "native.wiz", "--cache", cache, "-v"]
        checkEq 1 c
        cliCheck err "cache miss: " "untrusted cold"
        cliCheck err "native evaluation is not enabled" "untrusted diagnostic"
        -- the same file with the flag must be a miss (a different key), then a hit
        let (c, _, err) ← cliRun exe files #["check", "native.wiz", "--cache", cache, "-v", "--trust-native"]
        checkEq 0 c
        cliCheck err "cache miss: " "the trusted run must not read the untrusted entry"
        unless !(cliHas err "error:") do throw (IO.userError s!"the trusted warm-up reported an error:\n{err}")
        let (c, _, err) ← cliRun exe files #["check", "native.wiz", "--cache", cache, "-v", "--trust-native"]
        checkEq 0 c
        cliCheck err "cache hit: " "trusted warm"
        -- and the untrusted key still holds its own answer
        let (c, _, err) ← cliRun exe files #["check", "native.wiz", "--cache", cache, "-v"]
        checkEq 1 c
        cliCheck err "cache hit: " "untrusted warm"
        cliCheck err "native evaluation is not enabled" "the replayed refusal" },
    { name := "--target llvm: a closed `main : Nat` is lowered to the host's IR, printed, built and run (C5)", run := fun _ =>
        withSelfhostCli fun exe => do
        let files := #[("n.wiz", "import Prelude\ndef main : Nat := Nat.add 40 2\n")]
        -- the module, to OUT: text only, so no C toolchain is needed here
        let (dir, c, out, err) ← cliRunDir exe files #["build", "n.wiz", "-o", "out.ll", "--target", "llvm"]
        unless c == 0 do throw (IO.userError s!"build n.wiz --target llvm failed ({c}):\n{err}")
        checkEq 0 c
        checkEq "" out
        checkEq "" err
        let ll ← IO.FS.readFile (dir / "out.ll")
        Tests.check (cliHas ll "define i32 @main()") "the module's main"
        -- `Nat.add 40 2` is not a numeral at the ETm level: it is lowered to the IR
        -- (`Lit 40`, `Lit 2`, `nat.add`), folded to `42` (`Simp.lean`), and the dead
        -- argument bindings are removed (`Reuse.lean`'s `elimDead`): one `add 85`
        -- (the scalar `2n+1`) named as in the host's module, and nothing for 40 or 2.
        Tests.check (cliHas ll "define internal i64 @w_main()") "the lowered `main`"
        Tests.check (cliHas ll "add i64 0, 85") "the folded literal, through the IR"
        Tests.check (!cliHas ll "add i64 0, 81") "an argument binding survived dead-code elimination (40)"
        Tests.check (!cliHas ll "add i64 0, 5") "an argument binding survived dead-code elimination (2)"
        Tests.check (cliHas ll "define internal i64 @w_wiz_2e_entry()") "the entry's call of main"
        Tests.check (cliHas ll "call i64 @w_main()") "the entry's call of main"
        Tests.check (cliHas ll "@printf") "the result's print"
        -- `--llvm` is the host's alias: the same text
        let (dir2, c, _, _) ← cliRunDir exe files #["build", "n.wiz", "-o", "out.ll", "--llvm"]
        checkEq 0 c
        checkEq ll (← IO.FS.readFile (dir2 / "out.ll"))
        -- `check --target llvm` selects nothing to compile, as in the host (silent, 0);
        -- wasm is still C5 and is refused by name (exit 1, the host's `takeTarget` shape)
        let (c, out, err) ← cliRun exe files #["check", "n.wiz", "--target", "llvm"]
        checkEq 0 c
        checkEq "" out
        checkEq "" err
        let (c, _, err) ← cliRun exe files #["check", "n.wiz", "--target", "wasm"]
        checkEq 1 c
        cliCheck err "unsupported target wasm" "wasm is still C5"
        -- the brief's own example, `Nat.add 2 3`: 5, not a numeral in the source
        let small := #[("s.wiz", "import Prelude\ndef main : Nat := Nat.add 2 3\n")]
        let (sdir, c, _, serr) ← cliRunDir exe small #["build", "s.wiz", "-o", "s.ll", "--target", "llvm"]
        unless c == 0 do throw (IO.userError s!"build s.wiz --target llvm failed ({c}):\n{serr}")
        checkEq 0 c
        let sll ← IO.FS.readFile (sdir / "s.ll")
        Tests.check (cliHas sll "add i64 0, 11") "`Nat.add 2 3` folded through the IR"
        -- `llc` and `cc`, then the value as `wiz run` prints a Nat
        match ← cliRunOptions with
        | none => skipMissing "no C toolchain (--gc-cflags): the module is built, `run` is not exercised"
        | some opts => do
          let tc ← toolchain
          -- (a `grail.local.wiz` written on another machine names a store path that may
          -- not exist here; the module is still built above, so only `run` skips)
          if tc.llc.startsWith "/" && !(← (System.FilePath.mk tc.llc).pathExists) then
            skipMissing s!"llc is not present at {tc.llc}: the module is built, `run` is not exercised"
          else do
            let opts := opts ++ #["--cc", tc.cc, "--llc", tc.llc]
            let (c, out, err) ← cliRun exe files (#["run", "n.wiz", "--target", "llvm"] ++ opts)
            unless c == 0 do throw (IO.userError s!"run n.wiz --target llvm failed ({c}):\n{err}")
            checkEq 0 c
            checkEq "42\n" out
            checkEq "" err
            let (c, out, err) ← cliRun exe small (#["run", "s.wiz", "--target", "llvm"] ++ opts)
            unless c == 0 do throw (IO.userError s!"run s.wiz --target llvm failed ({c}):\n{err}")
            checkEq 0 c
            checkEq "5\n" out
            checkEq "" err
        -- outside the slice: one explicit error, exit 1, and no artifact
        let (dir, c, out, err) ← cliRunDir exe #[("b.wiz", cliHello)] #["build", "b.wiz", "-o", "b.ll", "--target", "llvm"]
        checkEq 1 c
        checkEq "" out
        cliCheck err "the LLVM backend's slice" "the slice's error"
        unless !(← (dir / "b.ll").pathExists) do
          throw (IO.userError "the LLVM build wrote an artifact for a program outside the slice") }
  ]

builtin_initialize registerGroup cliGroup

end Tests.Elab
