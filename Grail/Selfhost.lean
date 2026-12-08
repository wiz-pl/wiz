import Grail.Build

/-!
# The self-hosted toolchain as targets (stage 23e)

`selfhost NAME ROLE` targets build the self-hosted programs from `selfhost/*.wiz`:

* `checker`: the self-hosted frontend (reads `input.wiz`, prints what it makes of it);
* `compiler`: the frontend and backend (reads `input.wiz`, prints C);
* `bootstrap`: the fixpoint check of `scripts/fixpoint.sh`. Stage 1 (the compiler, built
  by the Lean `wiz`) compiles the toolchain to C (`self1.c`); that C, compiled with
  `selfhost/rt.c` and the collector, is stage 2, which compiles the toolchain again
  (`self2.c`). The two must be equal.

Each step is a job (`Grail/Graph.lean`): the generated source (keyed by the
`selfhost/*.wiz` texts — the tables are `selfhost/Tables.wiz`, so this binary only names
them — installed as `.grail/gen/ROLE.wiz`), then the executable as for any `exe`, then
`self1.c` (keyed by the stage-1 binary and its input), stage 2 (by `self1.c`, `rt.c`,
the compiler and the collector's flags) and `self2.c`. Run again, the check runs nothing
unless something it depends on changed.
-/

namespace Grail
open Wiz

/-- The program for `role` (`checker` or `compiler`), and the toolchain as an input
(`self.wiz`). -/
def Runner.selfhostSources (r : Runner) (_role : String) : IO (String × String) := do
  -- one program: `checker` and `compiler` are the same source (the checker role is the
  -- binary's `check --plain`), so the role only names the installed target. The root is
  -- the checked-in `selfhost/Main.wiz`; its imports (`selfhost.Cli`, …) resolve from the
  -- package directory. The source-identity comment makes the `.source` job's content key
  -- cover every module, not just the root.
  let srcs ← Selfhost.compilerFiles.mapM fun (f : String) => IO.FS.readFile (r.ctx.dir / f)
  let root ← IO.FS.readFile (r.ctx.dir / "selfhost" / "Main.wiz")
  pure ("-- toolchain " ++ Selfhost.toolchainId srcs ++ "\n" ++ root, root)

/-- Where the generated program for `role` is installed, relative to the package. -/
def genFile (role : String) : String := s!".grail/gen/{role}.wiz"
def genSelf (role : String) : String := s!".grail/gen/{role}-self.wiz"

/-- Run `exe` in a fresh directory with `input` as `input.wiz`, as a module build of
`input.wiz` rooted at `root` (the package directory the `selfhost.*` imports are under);
its C goes to `file`. -/
def runOn (exe : System.FilePath) (input : String) (out : System.FilePath) (file : String)
    (root : System.FilePath) : IO (Except String Unit) := do
  let exe ← IO.FS.realPath exe  -- it runs in another directory
  let root ← IO.FS.realPath root
  let work := out / "work"
  IO.FS.createDirAll work
  IO.FS.writeFile (work / "input.wiz") input
  let c := work / "out.c"
  let o ← IO.Process.output { cmd := exe.toString, cwd := work, args := #["build", "input.wiz", "-o", c.toString, "-I", root.toString] }
  let text ← if ← c.pathExists then pure (some (← IO.FS.readFile c)) else pure none
  IO.FS.removeDirAll work
  if o.exitCode != 0 then return .error s!"{exe} failed ({o.exitCode}): {o.stderr.take 2000}"
  let some text := text | return .error s!"{exe} wrote no C"
  IO.FS.writeFile (out / file) text
  pure (.ok ())

/-- The first line where stage 1's and stage 2's C differ. -/
def firstDiff (a b : String) : String := Id.run do
  let as := a.splitOn "\n"
  let bs := b.splitOn "\n"
  for i in [0:max as.length bs.length] do
    if as[i]? != bs[i]? then
      return s!"line {i + 1}: stage 1 {(as[i]?.getD "<end>").take 200} / stage 2 {(bs[i]?.getD "<end>").take 200}"
  pure "(equal)"

end Grail
