import Tests.Grail

namespace Tests.Grail
open Wiz Tests

def grailSelfhostGroup : Group where
  name := "grail-selfhost"
  exercise := "Stage 23e"
  cases := [
    { name := "grail builds the self-hosted compiler, the same program as the tests'", run := fun _ => do
        -- the suite's elaboration cache (`lake test -- --cache DIR`, as CI does), else a fresh one
        let tc ← toolchain
        let tc : Toolchain := { tc with cacheDir := some (← tc.cacheDir.getDM IO.FS.createTempDir) }
        let dir ← IO.FS.realPath "."
        let log ← IO.mkRef ""
        let target := Grail.Target.selfhost "selfhost-compiler" "compiler"
        let r ← runner dir tc { name := "wiz", targets := [target], settings := [] } 4 log
        -- (the selfhost compiler build is the fixpoint: the CI lean job's
        -- `nix build .#selfhost-compiler` measured 44 min (2640 s) on the runner;
        -- grail's default 30 min job limit killed this case. The build then exceeded
        -- the harness's 3600 s case wall on the runner (CI 48091443922), so the case
        -- carries its own 5400 s wall below: the measured nix build plus half again.)
        let r := { r with timeoutMs := 3600000 }
        if !(← r.build [target] [target]) then
          if ((← log.get).splitOn "gmp.h").length > 1 then skipMissing "no toolchain"; return
          throw (IO.userError (← log.get))
        let mine := dir / ".grail" / "bin" / "selfhost-compiler"
        let .ok theirs ← Tests.Elab.selfhostChecker | throw (IO.userError "the tests' checker failed")
        let work ← IO.FS.createTempDir
        IO.FS.writeFile (work / "input.wiz") "import Prelude\ndef two : Nat := 1 + 1\n#check two\n"
        -- (the selfhost CLI's `check` takes FILE and prints the diagnostics on stdout;
        -- `--plain` is not a check option, so `check --plain` treated the flag as the
        -- file and both programs printed nothing)
        let a ← IO.Process.output { cmd := mine.toString, args := #["check", "input.wiz"], cwd := work }
        let b ← IO.Process.output { cmd := theirs.toString, args := #["check", "input.wiz"], cwd := work }
        checkEq b.stdout a.stdout
        check (!a.stdout.isEmpty) "no output"
        -- again: nothing runs
        let r : Grail.Runner := { r with stats := ← IO.mkRef ({} : Grail.Stats), memo := ← IO.mkRef ({} : Grail.Memo) }
        check (← r.build [target] [target]) "the second build failed"
        checkEq 0 (← r.stats.get).ran
      limit := some 5400 }
  ]

builtin_initialize registerGroup grailSelfhostGroup

end Tests.Grail
