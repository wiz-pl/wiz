/- Writes the inputs of the bootstrap fixpoint check (scripts/fixpoint.sh) into $OUT:
     toolchain/    the checked-in module graph (`selfhost/*.wiz`), plus a generated
                   `BuildInfo.wiz` with this tree's identity (the checked-in copy has
                   development defaults)
     compiler.wiz  the root (`Main.wiz`): the self-hosted compiler, built with
                   `-I $OUT/toolchain`
     self.wiz      the same root as an input (the toolchain compiling itself)
   Nothing is concatenated: the sources stay the modules they are.
   usage (from the repository root): OUT=DIR lake lean scripts/GenSelfhost.lean -/
import Wiz
import Tests.Elab
open Wiz Tests.Elab

def gen (out : String) : IO Unit := do
  -- (the module names are the path from the root: `selfhost.Cli` is `selfhost/Cli.wiz`)
  let tc : System.FilePath := System.FilePath.mk out / "toolchain" / "selfhost"
  IO.FS.createDirAll tc
  let files := Selfhost.compilerFiles
  let srcs ← files.mapM fun (f : String) => IO.FS.readFile f
  for f in files do
    let name := (System.FilePath.mk f).fileName.getD f
    IO.FS.writeFile (tc / name) (← IO.FS.readFile f)
  IO.FS.writeFile (tc / "BuildInfo.wiz") (Selfhost.buildInfoSource (Selfhost.toolchainId srcs) "")
  let root ← IO.FS.readFile (tc / "Main.wiz")
  IO.FS.writeFile s!"{out}/compiler.wiz" root
  IO.FS.writeFile s!"{out}/self.wiz" root

-- `lake lean` passes no arguments to the file, so the output directory comes from $OUT.
#eval show IO Unit from do gen ((← IO.getEnv "OUT").getD ".")
