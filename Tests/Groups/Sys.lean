import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- A `Sys` program, on the C backend and on the LLVM backend: `body` is the lines of an
`EIO` do block. -/
def sysRun (body : List String) (expected : String) (defs : String := "") (cflags : List String := []) : IO Unit := do
  let src := "import Sys\n" ++ defs ++ "def main : IO Unit := Sys.EIO.toIO (do\n" ++
    ";\n".intercalate (body.map ("  " ++ ·)) ++ ")"
  ioRun src expected (cflags := cflags)
  ioRun src expected (llvm := true) (cflags := cflags)

def sysBytesCases : List Case := [
    { name := "bytes: slices, lists and explicit encodings", run := fun _ =>
        sysRun ["let all := IO.Bytes.range 256", "say (IO.Nat.toString (IO.Bytes.size all))",
          "say (IO.Bytes.show (IO.Bytes.slice all 250 10))",
          "say (IO.Bytes.show (IO.Bytes.append (IO.Bytes.take all 3) (IO.Bytes.drop all 254)))",
          "say (yesNo (IO.Bytes.eq (IO.Bytes.ofList (IO.Bytes.toList all)) all))",
          r#"let u := IO.Bytes.ofUtf8 (String.append "aλ✓" (String.append (String.mk (.cons (Char.mk 0) .nil)) "𝄞"))"#,
          "say (IO.Bytes.show u)", "say (IO.Nat.toString (IO.Bytes.size (IO.Bytes.ofUtf8 (utf8 u))))",
          "say (utf8 all)", "say (utf8 (IO.Bytes.ofList (.cons 237 (.cons 160 (.cons 128 .nil)))))",
          "say (utf8 (IO.Bytes.ofList (.cons 192 (.cons 128 .nil))))",
          r#"say (match IO.Bytes.ofLatin1 (IO.Bytes.toLatin1 all) with | .ok b => yesNo (IO.Bytes.eq b all) | .error e => e)"#,
          r#"say (match IO.Bytes.ofLatin1 "aλ" with | .ok b => "?" | .error e => e)"#,
          r#"say (match IO.Bytes.at all 300 with | .some x => "?" | .none => "none")"#]
          ("256\n[250, 251, 252, 253, 254, 255]\n[0, 1, 2, 254, 255]\nyes\n[97, 206, 187, 226, 156, 147, 0, 240, 157, 132, 158]\n11\n" ++
           "invalid UTF-8 at byte 128\ninvalid UTF-8 at byte 0\ninvalid UTF-8 at byte 0\nyes\nnot Latin-1: character 1 is U+955\nnone\n")
          sysBytesShow },
    { name := "descriptors: every byte value through a pipe, end of file, a time limit", run := fun _ =>
        sysRun ["p ← Sys.Fd.pipe", "let all := IO.Bytes.range 256", "Sys.Fd.write p.2 all", "Sys.Fd.write p.2 all",
          "g ← Sys.Fd.readExactly p.1 256", "say (gotShow all g)",
          "h ← Sys.Fd.readExactlyWithin p.1 256 (Sys.Duration.seconds 5)", "say (gotShow all h)",
          "t0 ← Sys.EIO.lift Sys.Clock.monotonic", "r ← Sys.Fd.readWithin p.1 10 (Sys.Duration.millis 200)",
          "t1 ← Sys.EIO.lift Sys.Clock.monotonic",
          r#"say (match r with | .timedOut => "timed out" | .ready _ => "data?")"#,
          "say (yesNo (Sys.Duration.lt (Sys.Duration.millis 150) (Sys.Duration.sub t1 t0)))",
          "ok ← Sys.Fd.readableWithin p.1 (Sys.Duration.millis 10)", "say (yesNo ok)",
          "Sys.Fd.write p.2 (IO.Bytes.take all 5)",
          "k ← Sys.Fd.readExactlyWithin p.1 10 (Sys.Duration.millis 100)", "say (gotShow all k)",
          "Sys.Fd.write p.2 (IO.Bytes.take all 3)", "Sys.Fd.close p.2",
          "e ← Sys.Fd.readExactly p.1 10", "say (gotShow all e)",
          r#"z ← Sys.Fd.read p.1 10"#, r#"say (match z with | .none => "end" | .some _ => "data?")"#,
          "Sys.Fd.close p.1", "c ← Sys.EIO.lift (Sys.Fd.close p.1)",
          r#"say (match c with | .ok _ => "closed twice?" | .error m => m)"#,
          "q ← Sys.EIO.lift (Sys.Fd.read p.1 1)", r#"say (match q with | .ok _ => "read?" | .error m => m)"#]
          ("all yes\nall yes\ntimed out\nyes\nno\ntimeout after 5\neof after 3\nend\nclose: Bad file descriptor\nread: Bad file descriptor\n")
          sysBytesShow },
    { name := "files: bytes, seek, the end", run := fun _ =>
        sysRun ["d ← Sys.FS.createTempDir", "f ← Sys.File.open (Sys.Path.join d \"bin\") \"w+\"",
          "Sys.File.writeBytes f (IO.Bytes.range 256)", "n ← Sys.File.seek f (.start 250)", "say (IO.Nat.toString n)",
          r#"b ← Sys.File.readBytes f 100"#, r#"say (match b with | .some x => IO.Bytes.show x | .none => "end")"#,
          r#"b2 ← Sys.File.readBytes f 100"#, r#"say (match b2 with | .some x => IO.Bytes.show x | .none => "end")"#,
          "m ← Sys.File.seek f (.fromEnd 3)", "say (IO.Nat.toString m)", "n2 ← Sys.File.seek f (.back 1)",
          r#"b3 ← Sys.File.readBytes f 2"#, r#"say (match b3 with | .some x => IO.Bytes.show x | .none => "end")"#,
          "Sys.File.close f", "x ← Sys.FS.readBytes (Sys.Path.join d \"bin\")", "say (yesNo (IO.Bytes.eq x (IO.Bytes.range 256)))",
          "g ← Sys.Fd.open (Sys.Path.join d \"bin\") .read Sys.OpenFlags.none", "n3 ← Sys.Fd.seek g (.start 254)",
          "y ← Sys.Fd.readExactly g 4", "say (gotShow x y)", "Sys.FS.removeAll d"]
          "250\n[250, 251, 252, 253, 254, 255]\nend\n253\n[252, 253]\nyes\neof after 2\n"
          sysBytesShow },
    { name := "spawn options: directory, environment, process groups, try-wait", run := fun _ =>
        sysRun [r#"Sys.Env.set "WIZ_T_HOME" "set""#, r#"o ← Sys.Process.outputWith "sh" (.cons "-c" (.cons "pwd; echo $A $B; echo ${WIZ_T_HOME:-unset}" .nil)) "" (Sys.SpawnOptions.default |> Sys.SpawnOptions.inDir "/" |> Sys.SpawnOptions.setEnv "A" "x" |> Sys.SpawnOptions.setEnv "B" "y" |> Sys.SpawnOptions.setEnv "A" "z" |> Sys.SpawnOptions.unsetEnv "WIZ_T_HOME")"#,
          "Sys.EIO.lift (IO.print o.stdout)",
          r#"e ← Sys.Process.outputWith "/usr/bin/env" .nil "" (Sys.SpawnOptions.default |> Sys.SpawnOptions.emptyEnv |> Sys.SpawnOptions.setEnv "ONLY" "1")"#,
          "Sys.EIO.lift (IO.print e.stdout)",
          r#"c ← Sys.Process.spawnWith "sh" (.cons "-c" (.cons "sleep 30 & sleep 30; true" .nil)) (Sys.SpawnOptions.default |> Sys.SpawnOptions.withGroup .newGroup)"#,
          r#"w ← Sys.Child.tryWait c"#, r#"say (match w with | .none => "running" | .some s => Sys.ExitStatus.toString s)"#,
          "Sys.Child.killGroup c 15", "s ← Sys.Child.wait c", "say (Sys.ExitStatus.toString s)",
          r#"w2 ← Sys.Child.tryWait c"#, r#"say (match w2 with | .none => "running" | .some s => Sys.ExitStatus.toString s)"#,
          r#"r ← Sys.Process.runWith "true" .nil (Sys.SpawnOptions.default |> Sys.SpawnOptions.withGroup .newSession)"#,
          "say (Sys.ExitStatus.toString r)"]
          "/\nz y\nunset\nONLY=1\nrunning\nsignal 15\nsignal 15\nexit code 0\n"
          sysBytesShow },
    -- (26f) spawning in a directory without posix_spawn_file_actions_addchdir_np (glibc
    -- < 2.29, as the release toolchain's sysroot): fork, chdir, exec; and its errors
    { name := "spawn in a directory: posix_spawn and the fork fallback (-DWIZ_NO_SPAWN_CHDIR)", run := fun _ => do
        let body := [r#"o ← Sys.Process.outputWith "sh" (.cons "-c" (.cons "pwd; echo $A" .nil)) "" (Sys.SpawnOptions.default |> Sys.SpawnOptions.inDir "/" |> Sys.SpawnOptions.setEnv "A" "x")"#,
          "Sys.EIO.lift (IO.print o.stdout)",
          r#"p ← Sys.Process.outputWith "pwd" .nil "" (Sys.SpawnOptions.default |> Sys.SpawnOptions.inDir "/tmp")"#,
          "Sys.EIO.lift (IO.print p.stdout)",
          r#"c ← Sys.Process.spawnWith "sh" (.cons "-c" (.cons "read x; echo got $x; pwd" .nil)) (Sys.SpawnOptions.default |> Sys.SpawnOptions.inDir "/" |> Sys.SpawnOptions.withStdio .piped .piped .inherit |> Sys.SpawnOptions.withGroup .newGroup)"#,
          r#"Sys.Child.write c "line\n""#, "Sys.Child.closeStdin c", "out ← Sys.Child.readStdout c", "Sys.EIO.lift (IO.print out)",
          "s ← Sys.Child.wait c", "say (Sys.ExitStatus.toString s)",
          r#"r ← Sys.EIO.lift (Sys.Process.spawnWith "pwd" .nil (Sys.SpawnOptions.default |> Sys.SpawnOptions.inDir "/wiz-no-such-dir"))"#,
          r#"say (match r with | .ok c => "spawned" | .error e => e)"#,
          r#"q ← Sys.EIO.lift (Sys.Process.spawnWith "wiz-no-such-program" .nil (Sys.SpawnOptions.default |> Sys.SpawnOptions.inDir "/"))"#,
          r#"say (match q with | .ok c => "spawned" | .error e => e)"#]
        let want := "/\nx\n/tmp\ngot line\n/\nexit code 0\npwd: No such file or directory\nwiz-no-such-program: No such file or directory\n"
        sysRun body want sysBytesShow
        sysRun body want sysBytesShow (cflags := ["-DWIZ_NO_SPAWN_CHDIR"]) },
    { name := "poll, and a child's pipe as a descriptor", run := fun _ =>
        sysRun ["a ← Sys.Fd.pipe", "z ← Sys.Fd.pipe",
          "r0 ← Sys.Fd.poll (.cons (a.1, .readable) (.cons (z.1, .readable) .nil)) (Sys.Duration.millis 50)",
          r#"say (String.append "poll: " (showR r0))"#, r#"Sys.Fd.writeUtf8 z.2 "hi""#, "Sys.Fd.close a.2",
          "r1 ← Sys.Fd.poll (.cons (a.1, .readable) (.cons (z.1, .readable) .nil)) (Sys.Duration.millis 50)",
          r#"say (String.append "poll: " (showR r1))"#,
          r#"ch ← Sys.Process.spawn "echo" (.cons "piped" .nil) .null .piped .null"#,
          "out ← Sys.Child.takePipe ch 1", "rr ← Sys.Fd.readWithin out 100 (Sys.Duration.seconds 5)",
          r#"say (match rr with | .ready (.some x) => utf8 x | _ => "?")"#,
          "st ← Sys.Child.wait ch", "say (Sys.ExitStatus.toString st)",
          r#"again ← Sys.EIO.lift (Sys.Child.readStdout ch)"#, r#"say (match again with | .ok _ => "?" | .error m => m)"#,
          "Sys.Fd.close z.1", "Sys.Fd.close a.1", "Sys.Fd.close z.2"]
          "poll: \npoll: 0noyes;1yesno;\npiped\n\nexit code 0\nread child stdout: Bad file descriptor\n"
          sysBytesShow },
    { name := "paths and clocks", run := fun _ =>
        sysRun ["d ← Sys.FS.createTempDir", "Sys.FS.writeFile (Sys.Path.join d \"f\") \"x\"",
          r#"Sys.FS.symlink "f" (Sys.Path.join d "l")"#,
          r#"a ← Sys.FS.realPath (Sys.Path.join d "l")"#,
          r#"b ← Sys.FS.realPath (Sys.Path.join (Sys.Path.join d ".") "f")"#, "say (yesNo (strEq a b))",
          r#"m ← Sys.EIO.lift (Sys.FS.realPath "/nonexistent/x")"#, r#"say (match m with | .ok _ => "?" | .error e => e)"#,
          "p ← Sys.IO.appPath", "s ← Sys.FS.stat p", "say (match s.kind with | .file => \"file\" | _ => \"?\")",
          "w ← Sys.EIO.lift Sys.Clock.wall", "say (yesNo (Nat.lt 1700000000 (Nat.div w.ns 1000000000)))",
          "t0 ← Sys.EIO.lift Sys.Clock.monotonic", "Sys.EIO.lift (Sys.Clock.sleep (Sys.Duration.millis 20))", "t1 ← Sys.EIO.lift Sys.Clock.monotonic",
          "say (yesNo (Sys.Duration.lt (Sys.Duration.millis 19) (Sys.Duration.sub t1 t0)))", "Sys.FS.removeAll d"]
          "yes\n/nonexistent/x: No such file or directory\nfile\nyes\nyes\n"
          (sysBytesShow ++ "def chEq : List Char → List Char → Bool\n  | .nil, .nil => .true\n  | .cons a xs, .cons b ys => Bool.and (Nat.beq (Char.code a) (Char.code b)) (chEq xs ys)\n  | _, _ => .false\n" ++
            "def strEq : String → String → Bool\n  | .mk a, .mk b => chEq a b\n") },
    -- (rtffi-03) `Fd.adopt` does not narrow the Nat: 2^32 + 1 is not fd 1 (stdout)
    { name := "Fd.adopt rejects a number above INT_MAX instead of wrapping it", run := fun _ =>
        sysRun ["x ← Sys.EIO.lift (Sys.Fd.adopt 4294967297)", "e ← Sys.EIO.lift (Sys.Fd.closeRaw x)",
          r#"say (match Sys.status "close" e with | .ok _ => "closed?" | .error m => m)"#,
          "say \"stdout still open\""]
          "close: Bad file descriptor\nstdout still open\n" sysShow }
  ]

/-- (rtffi-04) A C shim: cap the address space at the current size plus `margin` bytes
(Linux `/proc/self/statm`), and put the old soft limit back. The hard limit is untouched. -/
def capShim : String :=
  "#define _GNU_SOURCE\n#include <stdint.h>\n#include <stdio.h>\n#include <unistd.h>\n" ++
  "#include <sys/resource.h>\n" ++
  "static struct rlimit wiz_cap_saved;\nstatic int wiz_cap_have = 0;\n" ++
  "uint64_t rtffi_test_cap(uint64_t margin) {\n" ++
  "  FILE *f = fopen(\"/proc/self/statm\", \"r\");\n  unsigned long pages = 0;\n" ++
  "  if (!f) return 1;\n" ++
  "  if (fscanf(f, \"%lu\", &pages) != 1) { fclose(f); return 1; }\n" ++
  "  fclose(f);\n" ++
  "  if (getrlimit(RLIMIT_AS, &wiz_cap_saved) < 0) return 1;\n" ++
  "  wiz_cap_have = 1;\n" ++
  "  struct rlimit r = wiz_cap_saved;\n" ++
  "  r.rlim_cur = (rlim_t)pages * (rlim_t)sysconf(_SC_PAGESIZE) + (rlim_t)margin;\n" ++
  "  return setrlimit(RLIMIT_AS, &r) == 0 ? 0 : 1;\n}\n" ++
  "uint64_t rtffi_test_uncap(void) {\n" ++
  "  return wiz_cap_have && setrlimit(RLIMIT_AS, &wiz_cap_saved) == 0 ? 0 : 1;\n}\n"

/-- (rtffi-06) A C shim for `readdir`: fail the (n+1)-th call with `EIO`, then pass through
again (`rtffi_test_readdir_ok` stops the failure early). -/
def readdirShim : String :=
  "#define _GNU_SOURCE\n#include <stdint.h>\n#include <dirent.h>\n#include <dlfcn.h>\n" ++
  "#include <errno.h>\n" ++
  "static struct dirent *(*wiz_real_readdir)(DIR *) = 0;\nstatic long wiz_fail_after = -1;\n" ++
  "static struct dirent *wiz_readdir(DIR *d) {\n" ++
  "  if (!wiz_real_readdir) wiz_real_readdir = (struct dirent *(*)(DIR *))dlsym(RTLD_NEXT, \"readdir\");\n" ++
  "  if (wiz_fail_after >= 0) {\n" ++
  "    if (wiz_fail_after == 0) { wiz_fail_after = -1; errno = Sys.EIO; return 0; }\n" ++
  "    wiz_fail_after--;\n  }\n" ++
  "  return wiz_real_readdir ? wiz_real_readdir(d) : 0;\n}\n" ++
  "struct dirent *readdir(DIR *d) { return wiz_readdir(d); }\n" ++
  "struct dirent64 *readdir64(DIR *d) { return (struct dirent64 *)wiz_readdir(d); }\n" ++
  "uint64_t rtffi_test_readdir_fail(uint64_t n) { wiz_fail_after = (long)n; return 0; }\n" ++
  "uint64_t rtffi_test_readdir_ok(void) { wiz_fail_after = -1; return 0; }\n"

def sysGroup : Group where
  name := "sys"
  exercise := "Stage 9h"
  parallel := true
  cases := [
    { name := "spawn echo and collect its output", run := fun _ =>
        sysRun ["o ← Sys.Process.output \"echo\" (.cons \"hello\" (.cons \"world\" .nil)) \"\"",
          "Sys.EIO.lift (IO.print o.stdout)", "say (Sys.ExitStatus.toString o.status)",
          "say (yesNo (Sys.ExitStatus.success o.status))"]
          "hello world\nexit code 0\nyes\n" sysShow },
    { name := "a pipe through cat, and stderr apart", run := fun _ =>
        sysRun ["o ← Sys.Process.output \"cat\" .nil \"piped through cat\\nline two\\n\"", "Sys.EIO.lift (IO.print o.stdout)",
          "e ← Sys.Process.output \"sh\" (.cons \"-c\" (.cons \"echo out; echo err >&2; exit 3\" .nil)) \"\"",
          "say (String.append \"stdout: \" e.stdout)", "say (String.append \"stderr: \" e.stderr)",
          "say (Sys.ExitStatus.toString e.status)"]
          "piped through cat\nline two\nstdout: out\n\nstderr: err\n\nexit code 3\n" sysShow },
    { name := "communicate doesn't deadlock on big output", run := fun _ =>
        -- 200 KB on stdout and 100 KB on stderr: more than a pipe buffer each
        sysRun ["o ← Sys.Process.output \"sh\" (.cons \"-c\" (.cons \"yes abcdefghi | head -c 200000; yes x | head -c 100000 >&2\" .nil)) \"\"",
          "say (IO.Nat.toString (strLen o.stdout))", "say (IO.Nat.toString (strLen o.stderr))"]
          "200000\n100000\n" (sysShow ++ "def strLen : String → Nat\n  | .mk cs => List.length cs\n") },
    { name := "a child, step by step", run := fun _ =>
        sysRun ["c ← Sys.Process.spawn \"cat\" .nil .piped .piped .inherit", "Sys.Child.write c \"one\\n\"",
          "Sys.Child.write c \"two\\n\"", "Sys.Child.closeStdin c", "out ← Sys.Child.readStdout c", "Sys.EIO.lift (IO.print out)",
          "st ← Sys.Child.wait c", "say (Sys.ExitStatus.toString st)",
          "k ← Sys.Process.spawn \"sleep\" (.cons \"10\" .nil) .null .null .null", "Sys.Child.kill k 9",
          "ks ← Sys.Child.wait k", "say (Sys.ExitStatus.toString ks)",
          "r ← Sys.Process.run \"true\" .nil", "say (Sys.ExitStatus.toString r)"]
          "one\ntwo\nexit code 0\nsignal 9\nexit code 0\n" sysShow },
    { name := "spawning a missing program is an error", run := fun _ =>
        sysRun ["r ← Sys.EIO.lift (Sys.Process.spawn \"wiz-no-such-program\" .nil .null .null .null)",
          "say (match r with | .ok c => \"spawned\" | .error e => e)"]
          "wiz-no-such-program: No such file or directory\n" sysShow },
    { name := "environment variables round-trip", run := fun _ =>
        sysRun ["Sys.Env.set \"WIZ_SYS_TEST\" \"v1\"", "a ← Sys.EIO.lift (Sys.Env.get \"WIZ_SYS_TEST\")", "say (orUnset a)",
          "Sys.Env.set \"WIZ_SYS_TEST\" \"v2 = λ\"", "b ← Sys.EIO.lift (Sys.Env.get \"WIZ_SYS_TEST\")", "say (orUnset b)",
          "all ← Sys.EIO.lift Sys.Env.list", "say (orUnset (lookup all))",
          "o ← Sys.Process.output \"sh\" (.cons \"-c\" (.cons \"echo $WIZ_SYS_TEST\" .nil)) \"\"", "Sys.EIO.lift (IO.print o.stdout)",
          "Sys.Env.unset \"WIZ_SYS_TEST\"", "c ← Sys.EIO.lift (Sys.Env.get \"WIZ_SYS_TEST\")", "say (orUnset c)",
          "r ← Sys.EIO.lift (Sys.Env.set \"A=B\" \"x\")", "say (match r with | .ok u => \"set\" | .error e => e)"]
          "v1\nv2 = λ\nv2 = λ\nv2 = λ\n(unset)\nsetenv A=B: Invalid argument\n"
          (sysShow ++ "def chEq : List Char → List Char → Bool\n  | .nil, .nil => .true\n  | .cons a xs, .cons b ys => Bool.and (Nat.beq (Char.code a) (Char.code b)) (chEq xs ys)\n  | _, _ => .false\n" ++
            "def strEq : String → String → Bool\n  | .mk a, .mk b => chEq a b\n" ++ "def lookup : List (String × String) → Option String\n  | .nil => .none\n" ++
            "  | .cons (k, v) rest => match strEq k \"WIZ_SYS_TEST\" with\n    | .true => .some v\n    | .false => lookup rest\n") },
    { name := "a temporary directory: files, links, stat, listing, removal", run := fun _ =>
        sysRun ["d ← Sys.FS.createTempDir", "Sys.FS.createDir (Sys.Path.join d \"sub\")",
          "Sys.FS.writeFile (Sys.Path.join d \"a.txt\") \"alpha\\n\"", "Sys.FS.appendFile (Sys.Path.join d \"a.txt\") \"beta\\n\"",
          "Sys.FS.rename (Sys.Path.join d \"a.txt\") (Sys.Path.join d \"b.txt\")", "Sys.FS.symlink \"b.txt\" (Sys.Path.join d \"link\")",
          "Sys.FS.writeFile (Sys.Path.join (Sys.Path.join d \"sub\") \"deep\") \"x\"",
          "t ← Sys.FS.readLink (Sys.Path.join d \"link\")", "say t",
          "xs ← Sys.FS.listDir d", "say (showList xs)",
          "s ← Sys.FS.stat (Sys.Path.join d \"link\")", "say (IO.Nat.toString s.size)",
          "l ← Sys.FS.linkStat (Sys.Path.join d \"link\")", "say (match l.kind with | .symlink => \"link\" | _ => \"not a link\")",
          "say (yesNo (Nat.lt 1600000000 s.mtime))",
          "txt ← Sys.FS.readFile (Sys.Path.join d \"link\")", "Sys.EIO.lift (IO.print txt)",
          "a ← Sys.EIO.lift (Sys.FS.isDir (Sys.Path.join d \"sub\"))", "b ← Sys.EIO.lift (Sys.FS.isFile (Sys.Path.join d \"sub\"))",
          "say (String.append (yesNo a) (yesNo b))",
          "r ← Sys.EIO.lift (Sys.FS.removeDir (Sys.Path.join d \"sub\"))", "say (match r with | .ok u => \"removed\" | .error e => \"not empty\")",
          "Sys.FS.setMode (Sys.Path.join d \"b.txt\") 384", "m ← Sys.FS.stat (Sys.Path.join d \"b.txt\")", "say (IO.Nat.toString m.mode)",
          "Sys.FS.removeFile (Sys.Path.join d \"link\")", "ys ← Sys.FS.listDir d", "say (showList ys)",
          "Sys.FS.removeAll d", "e ← Sys.EIO.lift (Sys.FS.exists d)", "say (yesNo e)"]
          "b.txt\nb.txt;link;sub;\n11\nlink\nyes\nalpha\nbeta\nyesno\nnot empty\n384\nb.txt;sub;\nno\n" sysShow },
    { name := "the working directory", run := fun _ =>
        sysRun ["d ← Sys.FS.createTempDir", "Sys.FS.setCurrentDir d", "Sys.FS.writeFile \"here.txt\" \"hi\"",
          "c ← Sys.FS.currentDir", "x ← Sys.FS.readFile (Sys.Path.join c \"here.txt\")", "say x",
          "o ← Sys.Process.output \"ls\" .nil \"\"", "Sys.EIO.lift (IO.print o.stdout)",
          "Sys.FS.setCurrentDir \"/\"", "Sys.FS.removeAll d"]
          "hi\nhere.txt\n" sysShow },
    { name := "errors carry errno messages", run := fun _ =>
        sysRun ["r ← Sys.EIO.lift (Sys.FS.readFile \"/nonexistent/x\")", "say (match r with | .ok s => s | .error m => m)",
          "q ← Sys.EIO.lift (Sys.FS.listDir \"/nonexistent\")", "say (match q with | .ok s => \"listed\" | .error m => m)",
          "w ← Sys.EIO.lift (Sys.FS.createDir \"/\")", "say (match w with | .ok s => \"made\" | .error m => m)"]
          "/nonexistent/x: No such file or directory\n/nonexistent: No such file or directory\n/: File exists\n" sysShow },
    { name := "file handles and bytes", run := fun _ =>
        sysRun ["d ← Sys.FS.createTempDir", "let p := Sys.Path.join d \"f.txt\"",
          "f ← Sys.File.open p \"w\"", "Sys.File.write f \"first\\n\"", "Sys.File.write f \"second\\n\"", "Sys.File.close f",
          "g ← Sys.File.open p \"r\"", "a ← Sys.File.readLine g", "b ← Sys.File.readLine g", "c ← Sys.File.readLine g",
          "say (String.append (orUnset a) (String.append \",\" (String.append (orUnset b) (String.append \",\" (orUnset c)))))",
          "Sys.FS.writeBytes (Sys.Path.join d \"bin\") (IO.Bytes.push (IO.Bytes.push (IO.Bytes.push IO.Bytes.empty 0) 255) 7)",
          "bs ← Sys.FS.readBytes (Sys.Path.join d \"bin\")",
          "say (String.append (IO.Nat.toString (IO.Bytes.size bs)) (String.append \" \" (IO.Nat.toString (IO.Bytes.get bs 1))))",
          "o ← Sys.EIO.lift Sys.File.stdout", "Sys.File.write o \"to stdout\\n\"", "Sys.File.flush o",
          "Sys.FS.removeAll d"]
          "first,second,(unset)\n3 255\nto stdout\n" sysShow },
    -- (rtffi-01) `Process.exec` sets SIGPIPE to its default action for the program it
    -- replaces; when `exec` fails it must put this program's ignore back, or the next
    -- write to a pipe with no reader kills the process instead of returning EPIPE.
    { name := "a failed exec leaves SIGPIPE ignored: a write to a dead child is EPIPE", run := fun _ =>
        sysRun ["c ← Sys.Process.spawn \"cat\" .nil .piped .piped .inherit", "Sys.Child.kill c 9",
          "st ← Sys.Child.wait c", "say (Sys.ExitStatus.toString st)",
          "r1 ← Sys.EIO.lift (Sys.Child.write c \"x\")",
          "say (match r1 with | .ok _ => \"wrote?\" | .error m => m)",
          "e ← Sys.EIO.lift (Sys.Process.exec \"wiz-no-such-program\" .nil)",
          "say (match e with | .ok _ => \"exec?\" | .error m => m)",
          "r2 ← Sys.EIO.lift (Sys.Child.write c \"y\")",
          "say (match r2 with | .ok _ => \"wrote?\" | .error m => m)"]
          ("signal 9\nwrite to child: Broken pipe\nwiz-no-such-program: No such file or directory\n" ++
           "write to child: Broken pipe\n") sysShow },
    -- (rtffi-02) a `File` handle is close-on-exec: the child does not inherit it
    { name := "File.open is close-on-exec: a child does not see the handle", run := fun _ =>
        sysRun ["d ← Sys.FS.createTempDir", "let p := Sys.Path.join d \"leak.txt\"",
          "Sys.FS.writeFile p \"x\"", "f ← Sys.File.open p \"r\"",
          r#"o ← Sys.Process.outputWith "sh" (.cons "-c" (.cons "ls -l /proc/self/fd | grep -c -F $WIZ_T_FILE" .nil)) "" (Sys.SpawnOptions.default |> Sys.SpawnOptions.setEnv "WIZ_T_FILE" p)"#,
          "Sys.EIO.lift (IO.print o.stdout)", "Sys.File.close f", "Sys.FS.removeAll d"]
          "0\n" sysShow },
    -- (rtffi-08) `input` with no stdin pipe is an error, not silently dropped
    { name := "communicate without a stdin pipe reports the lost input", run := fun _ =>
        sysRun ["c ← Sys.Process.spawn \"cat\" .nil .null .piped .inherit",
          "r ← Sys.EIO.lift (Sys.Child.communicate c \"dropped input\")",
          "say (match r with | .ok _ => \"dropped?\" | .error m => m)",
          "o ← Sys.Child.readStdout c", "say (IO.Nat.toString (strLen o))",
          "st ← Sys.Child.wait c", "say (Sys.ExitStatus.toString st)"]
          "communicate: Bad file descriptor\n0\nexit code 0\n"
          (sysShow ++ "def strLen : String → Nat\n  | .mk cs => List.length cs\n") },
    -- (rtffi-04) an allocation failure in `File.readAll` is `read: …`, not a SIGSEGV
    { name := "allocation failure in File.readAll is an error, not a crash", run := fun _ => do
        let files : List (String × String) :=
          [("main.wiz", "import Sys\nlink_c \"c/cap.c\"\n" ++ sysShow ++
            "extern \"rtffi_test_cap\" testCap : Nat → IO Nat\nextern \"rtffi_test_uncap\" testUncap : IO Nat\n" ++
            "def main : IO Unit := Sys.EIO.toIO (do\n" ++
            "  d ← Sys.FS.createTempDir;\n" ++
            "  let p := Sys.Path.join d \"big\";\n" ++
            "  o ← Sys.Process.output \"sh\" (.cons \"-c\" (.cons (String.append \"head -c 64000000 /dev/zero > \" p) .nil)) \"\";\n" ++
            "  say (Sys.ExitStatus.toString o.status);\n" ++
            "  n ← Sys.EIO.lift (testCap 2097152);\n" ++
            "  say (IO.Nat.toString n);\n" ++
            "  f ← Sys.File.open p \"r\";\n" ++
            "  r ← Sys.EIO.lift (Sys.File.readAll f);\n" ++
            "  say (match r with | .ok _ => \"read?\" | .error m => m);\n" ++
            "  Sys.File.close f;\n" ++
            "  u ← Sys.EIO.lift testUncap;\n" ++
            "  say (IO.Nat.toString u);\n" ++
            "  say \"survived\";\n" ++
            "  Sys.FS.removeAll d)\n"),
           ("c/cap.c", capShim)]
        let want := "exit code 0\n0\nread: Cannot allocate memory\n0\nsurvived\n"
        linkRun files want
        linkRun files want (llvm := true) },
    -- (rtffi-05) `IO.writeFile` writes the text up to the first NUL and reports a failure
    { name := "IO.writeFile: text up to a NUL, and a failure stops the program", run := fun _ => do
        let files : List (String × String) :=
          [("main.wiz", "import Sys\nimport Std\n" ++ sysShow ++
            "def main : IO Unit := Sys.EIO.toIO (do\n" ++
            "  d ← Sys.FS.createTempDir;\n" ++
            "  let p := Sys.Path.join d \"w.txt\";\n" ++
            "  Sys.EIO.lift (Std.IO.writeFile p (String.append \"ab\" (String.append (String.mk (.cons (Char.mk 0) .nil)) \"cd\")));\n" ++
            "  b ← Sys.FS.readBytes p;\n" ++
            "  say (IO.Nat.toString (IO.Bytes.size b));\n" ++
            "  say (yesNo (IO.Bytes.eq b (IO.Bytes.ofUtf8 \"ab\")));\n" ++
            "  Sys.FS.removeAll d;\n" ++
            "  say \"done\")\n")]
        linkRun files "2\nyes\ndone\n"
        linkRun files "2\nyes\ndone\n" (llvm := true)
        let bad : List (String × String) :=
          [("main.wiz", "import Std\ndef main : IO Unit := do\n  Std.IO.writeFile \"/nonexistent-dir/w\" \"x\";\n  IO.println \"after\"\n")]
        linkRunFails bad "/nonexistent-dir/w: No such file or directory"
        linkRunFails bad "/nonexistent-dir/w: No such file or directory" (llvm := true) },
    -- (rtffi-06) a `readdir` error is the listing's error, not the end of the directory
    { name := "FS.listDir reports a readdir error, not a truncated listing", run := fun _ => do
        let files : List (String × String) :=
          [("main.wiz", "import Sys\nlink_c \"c/readdir.c\"\nlink_lib \"dl\"\n" ++ sysShow ++
            "extern \"rtffi_test_readdir_fail\" failAfter : Nat → IO Nat\n" ++
            "extern \"rtffi_test_readdir_ok\" readdirOk : IO Nat\n" ++
            "def main : IO Unit := Sys.EIO.toIO (do\n" ++
            "  d ← Sys.FS.createTempDir;\n" ++
            "  Sys.FS.writeFile (Sys.Path.join d \"a\") \"x\";\n" ++
            "  Sys.FS.writeFile (Sys.Path.join d \"b\") \"x\";\n" ++
            "  Sys.FS.writeFile (Sys.Path.join d \"c\") \"x\";\n" ++
            "  n ← Sys.EIO.lift (failAfter 2);\n" ++
            "  say (IO.Nat.toString n);\n" ++
            "  r ← Sys.EIO.lift (Sys.FS.listDir d);\n" ++
            "  say (match r with | .ok _ => \"listed?\" | .error _ => \"error\");\n" ++
            "  u ← Sys.EIO.lift readdirOk;\n" ++
            "  say (IO.Nat.toString u);\n" ++
            "  xs ← Sys.FS.listDir d;\n" ++
            "  say (showList xs);\n" ++
            "  Sys.FS.removeAll d)\n"),
           ("c/readdir.c", readdirShim)]
        linkRun files "0\nerror\n0\na;b;c;\n"
        linkRun files "0\nerror\n0\na;b;c;\n" (llvm := true) },
    -- (rtffi-07) the owned release drains a piped stream before it waits
    { name := "spawnOwned + waitOwned drains 200 KB of piped output (no deadlock)", run := fun _ => do
        let files : List (String × String) :=
          [("main.wiz", "import Sys\nimport Handle\n" ++ sysShow ++
            "def main : IO Unit := Sys.EIO.toIO (do\n" ++
            "  s ← Handle.Process.spawnOwned \"sh\" (.cons \"-c\" (.cons \"yes abcdefghi | head -c 200000\" .nil)) .null .piped .inherit\n" ++
            "        (fun c o => Handle.Child.releaseOwned c o (fun r => IO.pure r));\n" ++
            "  say (Sys.ExitStatus.toString s))\n")]
        linkRun files "exit code 0\n"
        linkRun files "exit code 0\n" (llvm := true) },
    -- (audit F17) `FS.removeAll` opens each entry with `O_DIRECTORY | O_NOFOLLOW` and
    -- walks from that descriptor, so a link is removed as a link and the tree it points
    -- at is never entered. Deterministic form of the lstat→opendir race: a path naming a
    -- link with a trailing slash (which the OS resolves for `lstat`/`opendir`) must still
    -- remove only the link.
    { name := "FS.removeAll: a link is refused, not followed into another tree", run := fun _ =>
        sysRun ["d ← Sys.FS.createTempDir",
          "Sys.FS.createDir (Sys.Path.join d \"outside\")",
          "Sys.FS.writeFile (Sys.Path.join d \"outside/keep\") \"kept\"",
          "Sys.FS.symlink (Sys.Path.join d \"outside\") (Sys.Path.join d \"link\")",
          "Sys.FS.removeAll (String.append (Sys.Path.join d \"link\") \"/\")",
          "k ← Sys.EIO.lift (Sys.FS.exists (Sys.Path.join d \"outside/keep\"))", "say (yesNo k)",
          "l ← Sys.EIO.lift (Sys.FS.exists (Sys.Path.join d \"link\"))", "say (yesNo l)",
          "Sys.FS.createDir (Sys.Path.join d \"tree\")",
          "Sys.FS.createDir (Sys.Path.join d \"tree/sub\")",
          "Sys.FS.writeFile (Sys.Path.join d \"tree/sub/file\") \"f\"",
          "Sys.FS.symlink (Sys.Path.join d \"outside\") (Sys.Path.join d \"tree/sub/link\")",
          "Sys.FS.removeAll (Sys.Path.join d \"tree\")",
          "k2 ← Sys.EIO.lift (Sys.FS.exists (Sys.Path.join d \"outside/keep\"))", "say (yesNo k2)",
          "t ← Sys.EIO.lift (Sys.FS.exists (Sys.Path.join d \"tree\"))", "say (yesNo t)",
          "Sys.FS.removeAll d"]
          "yes\nno\nyes\nno\n" sysShow }
  ] ++ sysBytesCases

builtin_initialize registerGroup sysGroup

end Tests.Elab
