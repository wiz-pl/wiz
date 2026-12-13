import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- (21ag) The messages of a program that imports headers, preprocessed as `ioRun`
does; `#check`'s info is in the list, so an imported signature can be pinned. -/
def importCMsgs (src : String) : IO (List String) := do
  let prelude ← IO.FS.readFile "lib/Prelude.wiz"
  let ioLib ← IO.FS.readFile "lib/IO.wiz"
  let loader : Name → Option String := fun m =>
    if m == "Prelude" then some prelude else if m == "IO" then some ioLib else none
  let headers ← Build.preprocessHeaders (← toolchain) src
  let s := runFrontend (R := ZeroOneMany) src { loader, cHeaders := (headers[·]?) }
  pure (s.messages.filter (·.severity == .info) |>.toList.map (·.text))

/-- (21ag) The header of the `import_c` signature pins: every spelling of a buffer
pointer with a length, one without, and an integer that is not a length. -/
def sigHeader : String :=
  "#ifndef WIZ_SIG_H\n#define WIZ_SIG_H\n" ++
  "typedef unsigned char uint8_t;\n" ++
  "static inline unsigned long sig_const(const char *buf, unsigned long n) { return n + buf[0]; }\n" ++
  "static inline unsigned long sig_mut(char *buf, unsigned long n) { return n + buf[0]; }\n" ++
  "static inline unsigned long sig_alone(char *buf) { return (unsigned long)buf[0]; }\n" ++
  "static inline unsigned long sig_k(char *buf, int k) { return (unsigned long)k + (unsigned long)buf[0]; }\n" ++
  "static inline unsigned long sig_len(char *buf, int n) { return (unsigned long)n + (unsigned long)buf[0]; }\n" ++
  "static inline unsigned long sig_signed(signed char *buf, unsigned long n) { return n + (unsigned long)buf[0]; }\n" ++
  "#endif\n"

def ffiGroup : Group where
  name := "ffi"
  exercise := "Stage 9a"
  parallel := true
  cases := [
    { name := "IO actions run in order", run := fun _ =>
        ioRun "import IO\ndef main : IO Unit := do\n  IO.println \"one\";\n  IO.println \"two\"" "one\ntwo\n" },
    { name := "IO.arg past the end is empty (no i+1 overflow at 2^64-1)", run := fun _ =>
        ioRun "import IO\ndef main : IO Unit := do\n  a ← IO.arg 18446744073709551615;\n  IO.println a" "\n" },
    { name := "IO.readFile: a missing file is empty text, any other failure is reported and exits 1 (so is a failed IO.writeFile)", run := fun _ => do
        -- absence is an answer (the module loader probes candidate paths with a read):
        -- a missing file reads as "", indistinguishable from an empty one
        cRunLibs ("import IO\ndef main : IO Unit := do\n" ++
          "  s ← IO.readFile \"/nonexistent-wiz-test/x\";\n" ++
          "  IO.print \"[\";\n  IO.print s;\n  IO.println \"]\"") "[]\n"
        -- a directory is not empty text: the failure names the path and exits 1
        match ← cRunLibsOut ("import IO\ndef main : IO Unit := do\n" ++
          "  s ← IO.readFile \"/\";\n  IO.println s") with
        | .ok v => throw (IO.userError s!"a directory read as {repr v}, expected a reported failure")
        | .error (.run code err) => do
          checkEq (1 : UInt32) code
          unless (err.splitOn "wiz: /: ").length > 1 do
            throw (IO.userError s!"the failure does not name the path: {repr err}")
        | .error e => failRun e
        -- a write that cannot open its path is reported, not dropped (`IO.writeFile` is
        -- declared in lib/Std.wiz)
        match ← cRunLibsOut ("import Std\ndef main : IO Unit := do\n" ++
          "  Std.IO.writeFile \"/nonexistent-wiz-test/x\" \"x\"") with
        | .ok v => throw (IO.userError s!"a failed write printed {repr v}")
        | .error (.run code err) => do
          checkEq (1 : UInt32) code
          unless (err.splitOn "wiz: /nonexistent-wiz-test/x: ").length > 1 do
            throw (IO.userError s!"the failure does not name the path: {repr err}")
        | .error e => failRun e },
    { name := "the world is linear: it can't be duplicated", run := fun _ =>
        ioFails "import IO\ndef bad (x : IO Unit) : IO Unit := fun w =>\n  let 1 (a, w') := x w; x w" "quantity 1" },
    { name := "linear sequencing: IO.bind, IO.then1 and do1 take an action and a continuation that use a linear value (L6)", run := fun _ => do
        ioFails ("import IO\naxiom Tok : Type\naxiom Tok.close : (1 t : Tok) → IO Unit\n" ++
          "def seqs (1 t : Tok) : IO Nat := do1\n  IO.println \"closing\";\n  Tok.close t;\n  IO.pure 3\n" ++
          "def seq2 (1 t : Tok) : IO Nat := IO.then1 (Tok.close t) (IO.pure 3)\n" ++
          "def seq3 (1 t : Tok) : IO Nat := IO.bind (IO.println \"x\") (fun _ => IO.bind (Tok.close t) (fun _ => IO.pure 3))\n" ++
          "def bad (1 t : Tok) : IO Nat := do\n  IO.println \"closing\";\n  Tok.close t;\n  IO.pure 3")
          "variable t declared with quantity 1 but used ω"
        ioRun ("import IO\ndef main : IO Unit := do1\n  IO.println \"one\";\n  n ← IO.pure 2;\n  let m := n + n;\n  IO.println (IO.Nat.toString m)") "one\n4\n" },
    { name := "... and a linear value is still used exactly once", run := fun _ =>
        ioFails ("import IO\naxiom Tok : Type\naxiom Tok.close : (1 t : Tok) → IO Unit\n" ++ "def bad (1 t : Tok) : IO Unit := do1\n  Tok.close t;\n  Tok.close t")
          "quantity 1 but used ω" },
    { name := "an action's result is split, not projected: (x w).1 would drop the world (R1)", run := fun _ => do
        ioFails ("import IO\ndef peek {A : Type} (1 x : IO A) (1 w : IO.World) : A := (x w).1") "cannot project (x w).1"
        ioFails ("import IO\ndef peek {A : Type} (1 x : IO A) (1 w : IO.World) : A := (x w).1") "which has quantity 1; take the pair apart with `let 1 (x, y) := x w; …`"
        ioFails ("import IO\ndef keep {A : Type} (1 x : IO A) (1 w : IO.World) : IO.World := (x w).2") "a projection needs an unrestricted pair"
        ioRun ("import IO\ndef twice (1 x : IO Nat) : IO Nat := fun w => let 1 (a, w') := x w; (a + a, w')\n" ++
          "def main : IO Unit := do\n  n ← twice (IO.pure 4);\n  IO.println (IO.Nat.toString n)") "8\n" },
    { name := "... and compiled code never evaluates a 0 position (a let at 0, a 0 field, a split at 0, a 0 argument)", run := fun _ =>
        ioRun ("import IO\npartial def loop (u : Unit) : Nat × Nat := loop u\n" ++
          "def a : Nat := let 0 x : Nat := (loop ()).1; 1\ndef b : (0 x : Nat) × Nat := ((loop ()).1, 2)\n" ++
          "def c : Nat := let 0 (x, y) := loop (); 3\ndef d (f : (0 x : Nat) → Nat) : Nat := f (loop ()).1\n" ++
          "def main : IO Unit := IO.println (IO.Nat.toString (a + b.2 + c + d (fun _ => 4)))") "10\n" },
    -- erasure used to bind `let s := <scrutinee>` for every split, so the action below ran
    -- (its usage of `w` is multiplied by 0, so the kernel accepted the second use of `w`)
    { name := "... nor performs an effect in the scrutinee of a split at 0 (C and LLVM)", run := fun _ => do
        let src := "import IO\ndef main : IO Unit := fun w =>\n  let 0 (a, w0) := IO.println \"ghost\" w;\n  IO.println \"real\" w"
        ioRun src "real\n"
        ioRun src "real\n" (llvm := true)
        let loop := "import IO\npartial def loop (u : Unit) : Nat × Nat := loop u\n" ++
          "def c : Nat := let 0 (x, y) := loop (); 3\ndef main : IO Unit := IO.println (IO.Nat.toString c)"
        ioRun loop "3\n" (llvm := true) },
    { name := "... nor a constructor field at 0, a 0 field of a structure, a 0 argument of an extern (C and LLVM)", run := fun _ => do
        let src := "import IO\n" ++ zeroFieldDecls ++
          "extern \"strlen\" (header := \"string.h\") slen : (0 ghost : Nat) → String → Nat\n" ++
          "def e5 : Nat := slen (loop ()) \"abc\"\n" ++
          "def main : IO Unit := IO.println (IO.Nat.toString (e1 + e2 + e3 + e4 + e5))"
        ioRun src "29\n"
        ioRun src "29\n" (llvm := true) },
    { name := "machine integers and floats", run := fun _ =>
        ioRun ("import IO\ndef main : IO Unit := do\n" ++
          "  IO.println (IO.Nat.toString (IO.UInt64.toNat (IO.UInt64.mul (IO.UInt64.ofNat 1000000) (IO.UInt64.ofNat 1000000))));\n" ++
          "  IO.println (IO.Float64.toString (IO.Float64.div (IO.Float64.ofNat 1) (IO.Float64.ofNat 4)))") "1000000000000\n2.5E-1\n" },
    -- `wiz_u64_id` takes a `uint64_t` (the marshalling is `wiz_in_nat`), so
    -- `UInt64.ofNat` has to reduce mod 2^64 in Wiz: a Nat at or above 2^64 used to
    -- reach the C side and panic ("a number is too big for a C integer").
    { name := "UInt64.ofNat reduces mod 2^64 at the boundary (C and LLVM)", run := fun _ => do
        let src := "import IO\ndef main : IO Unit := do\n" ++
          "  IO.println (IO.Nat.toString (IO.UInt64.toNat (IO.UInt64.ofNat (Nat.sub (Nat.pow 2 64) 1))));\n" ++
          "  IO.println (IO.Nat.toString (IO.UInt64.toNat (IO.UInt64.ofNat (Nat.pow 2 64))));\n" ++
          "  IO.println (IO.Nat.toString (IO.UInt64.toNat (IO.UInt64.ofNat (Nat.add (Nat.pow 2 64) 1))));\n" ++
          "  IO.println (IO.Nat.toString (IO.UInt64.toNat (IO.UInt64.ofNat (Nat.add (Nat.pow 2 65) 7))));\n" ++
          "  IO.println (IO.Nat.toString (IO.UInt64.toNat (18446744073709551616 : IO.UInt64)))"
        let want := "18446744073709551615\n0\n1\n7\n0\n"
        ioRun src want
        ioRun src want (llvm := true) },
    { name := "strings are marshalled as UTF-8", run := fun _ =>
        ioRun "import IO\ndef main : IO Unit := IO.println \"λ ✓\"" "λ ✓\n" },
    { name := "a C library function, through its header", run := fun _ =>
        ioRun ("import IO\nextern \"strlen\" (header := \"string.h\") strlen : String → Nat\n" ++
          "def main : IO Unit := IO.println (IO.Nat.toString (strlen \"hello\"))") "5\n" },
    { name := "import_c binds a header's functions", run := fun _ =>
        ioRun ("import IO\nimport_c \"string.h\"\nimport_c \"stdlib.h\" (pure)\ndef main : IO Unit := do\n" ++
          "  n ← C.strlen \"hello, world\";\n  IO.println (IO.Nat.toString n);\n  IO.println (IO.Nat.toString (C.atoi \"42\"))") "12\n42\n" },
    -- a header says nothing about nullability, and `strchr`/`strstr`/`getenv` return NULL
    -- on a miss; the wrapper used to call `strlen(NULL)` and SIGSEGV (exit 139)
    { name := "import_c: a NULL string result is empty (strchr on a miss, getenv unset)", run := fun _ => do
        let src := "import IO\nimport_c \"stdlib.h\" (pure)\nimport_c \"string.h\" (pure)\n" ++
          "def main : IO Unit := do\n" ++
          "  IO.println (C.getenv \"WIZ_CGEN02_UNSET\");\n" ++
          "  IO.println (IO.Nat.toString (C.strlen (C.strchr \"abc\" 122)));\n" ++
          "  IO.println (IO.Nat.toString (C.strlen (C.strchr \"abc\" 98)))"
        ioRun src "\n0\n2\n"
        ioRun src "\n0\n2\n" (llvm := true) },
    -- (21ag) `isBuf` folds a buffer pointer and its length into one `Bytes` parameter.
    -- This pins which prototypes that changes: a `const char*` + length and a writable
    -- `char*` + length (or `signed char*`) are one `Bytes`; a `char*` alone stays
    -- `String`; a `char*, int` whose second name is not a length stays `String → Nat`;
    -- and `char*, int n` changes arity from two to one.
    { name := "import_c: a buffer pointer and its length fold into one Bytes (21ag)", run := fun _ => do
        let dir ← IO.FS.createTempDir
        let h := dir / "wiz_sig.h"
        IO.FS.writeFile h sigHeader
        let src := s!"import IO\nimport_c \"{h}\" (pure)\n" ++
          "#check C.sig_const\n#check C.sig_mut\n#check C.sig_alone\n" ++
          "#check C.sig_k\n#check C.sig_len\n#check C.sig_signed\n" ++
          "def good : Nat := C.sig_mut (IO.Bytes.ofString \"A\")\n"
        checkEq (repr [
          "C.sig_const : IO.Bytes → Nat",
          "C.sig_mut : IO.Bytes → Nat",
          "C.sig_alone : String → Nat",
          "C.sig_k : String → Nat → Nat",
          "C.sig_len : IO.Bytes → Nat",
          "C.sig_signed : IO.Bytes → Nat"]).pretty
          (repr (← importCMsgs src)).pretty },
    { name := "the C subset parser (Exercise 9.1)", run := fun _ => do
        let fs := FFI.parseHeader "typedef unsigned long size_t;\nextern size_t strlen (const char *__s) __attribute__ ((__pure__));\nstruct S { int x; };\ntypedef int (*cmp_t)(const void *, const void *);\nvoid qsort(void *b, size_t n, size_t s, cmp_t c);\nstatic inline int twice(int x) { return 2 * x; }\nint printf(const char *f, ...);"
        checkEq "[strlen, qsort, twice, printf]" (toString (fs.toList.map (·.name)))
        checkEq "true" (toString (fs.toList.find? (·.name == "printf") |>.map (·.variadic) |>.getD false))
        let q := (fs.toList.find? (·.name == "qsort")).get!
        checkEq "true" (toString (q.params.getLast! == FFI.CType.other "function pointer")) },
    { name := "glue: checked C snippets", run := fun _ =>
        ioRun ("import IO\nimport_c \"string.h\"\n" ++
          "glue sumTo (n : Nat) : Nat := \"uint64_t s = 0; for (uint64_t i = 0; i < n; i++) s += i; return s;\"\n" ++
          "glue twiceLen (s : String) : Nat := \"return strlen(s) * 2;\"\n" ++
          "def main : IO Unit := do\n  IO.println (IO.Nat.toString (sumTo 100));\n  IO.println (IO.Nat.toString (twiceLen \"hello\"))")
          "4950\n10\n" },
    { name := "glue: no pointers (Exercise 9.2)", run := fun _ =>
        ioFails "import IO\nglue bad (n : Nat) : Nat := \"return *n;\"" "pointer dereference" },
    { name := "glue: no indexing", run := fun _ =>
        ioFails "import IO\nglue bad (s : String) : Nat := \"return s[0];\"" "indexing" },
    { name := "glue: only declared functions", run := fun _ =>
        ioFails "import IO\nglue bad (n : Nat) : Nat := \"return system(n);\"" "unknown C function system" },
    { name := "observing codata is memoised", run := fun _ =>
        -- `noisy` prints when it runs. Building `s` unfolds `counter 0` (one step: the
        -- next state is computed with the payload); the first `s.head` unfolds `s` and
        -- overwrites it with its payload, so the second doesn't (`wiz_lazy_set`).
        ioRun ("import IO\nimport_c \"stdio.h\" (pure)\ncoinductive Stream (A : Type) where\n  head : A\n  tail : Stream A\n" ++
          "def noisy (n : Nat) : Nat := n + 0 * C.puts \"step\"\n" ++
          "def counter (n : Nat) : Stream Nat\n  | .head => n\n  | .tail => counter (noisy (n + 1))\n" ++
          "def main : IO Unit := do\n  let s := (counter 0).tail;\n  IO.println (IO.Nat.toString s.head);\n  IO.println (IO.Nat.toString s.head)")
          "step\nstep\n1\n1\n" },
    { name := "a long stream observed twice computes each element once", run := fun _ =>
        ioRun ("import IO\nimport_c \"stdio.h\" (pure)\ncoinductive Stream (A : Type) where\n  head : A\n  tail : Stream A\n" ++
          "def noisy (n : Nat) : Nat := n + 0 * C.puts \"step\"\n" ++
          "def counter (n : Nat) : Stream Nat\n  | .head => n\n  | .tail => counter (noisy (n + 1))\n" ++
          "def sumN : Nat → Stream Nat → Nat\n  | .zero, _ => 0\n  | .succ k, s => s.head + sumN k s.tail\n" ++
          "def main : IO Unit := do\n  let s := counter 0;\n  IO.println (IO.Nat.toString (sumN 1000 s));\n  IO.println (IO.Nat.toString (sumN 1000 s))")
          (String.join (List.replicate 1000 "step\n") ++ "499500\n499500\n") },
    { name := "glue: types are checked", run := fun _ =>
        ioFails "import IO\nglue bad (n : Nat) : String := \"return n + 1;\"" "expected a string" },
    { name := "foreign pointers are released by their finalizer", run := fun _ =>
        ioRun ("import IO\nforeign_type FILE (finalizer := \"fclose\")\n" ++
          "extern \"fopen\" (header := \"stdio.h\") fopen : String → String → IO FILE\n" ++
          "extern \"fputs\" (header := \"stdio.h\") fputs : String → FILE → IO Nat\n" ++
          "def main : IO Unit := do\n  f ← fopen \"/tmp/wiz_test_fin.txt\" \"w\";\n  n ← fputs \"closed\\n\" f;\n" ++
          "  s ← IO.readFile \"/tmp/wiz_test_fin.txt\";\n  IO.print s") "closed\n" },
    { name := "byte buffers", run := fun _ =>
        ioRun ("import IO\ndef fill : Nat → IO.Bytes → IO.Bytes\n  | .zero, b => b\n  | .succ n, b => IO.Bytes.push (fill n b) (65 + n)\n" ++
          "def main : IO Unit := do\n  IO.println (IO.Bytes.toString (fill 3 IO.Bytes.empty));\n" ++
          "  IO.println (IO.Nat.toString (IO.Bytes.size (IO.Bytes.ofString \"λx\")))") "ABC\n3\n" },
    { name := "byte buffers in #term and #run (the interpreters' model, 21ag)", run := fun _ =>
        okLib ("import Std\n" ++
          "#term IO.Bytes.show (IO.Bytes.ofList (List.cons 1 (List.cons 2 (List.cons 300 .nil))))\n" ++
          "#term IO.Bytes.size (IO.Bytes.push IO.Bytes.empty 256)\n" ++
          "#term IO.Bytes.get (IO.Bytes.ofList (List.cons 7 .nil)) 3\n" ++
          "#term IO.Bytes.eq (IO.Bytes.ofList (List.cons 1 .nil)) (IO.Bytes.ofList (List.cons 1 .nil))\n" ++
          "#term IO.Bytes.eq (IO.Bytes.ofString \"ab\") (IO.Bytes.ofString \"abc\")\n" ++
          "#term IO.Bytes.toString (IO.Bytes.ofList (List.cons 65 (List.cons 0 (List.cons 66 .nil))))\n" ++
          "#term IO.Bytes.size (IO.Bytes.ofString \"a\\x00b\")\n" ++
          "#term IO.Bytes.ofList (List.cons 1 (List.cons 255 .nil))\n" ++
          "#term IO.Bytes.show (IO.Bytes.slice (IO.Bytes.ofList (List.cons 1 (List.cons 2 (List.cons 3 .nil)))) 1 9)\n" ++
          "#run IO.Bytes.show (IO.Bytes.ofList (List.cons 1 (List.cons 2 (List.cons 300 .nil))))\n" ++
          "#run IO.Bytes.eq (IO.Bytes.ofString \"ab\") (IO.Bytes.ofString \"ab\")\n" ++
          "#run IO.Bytes.toString (IO.Bytes.ofUtf8 \"é\")\n" ++
          "#run IO.Bytes.size (IO.Bytes.ofUtf8 \"𝄞\")\n" ++
          -- (21ag) the one UTF-8 rule in the interpreters' model: a lone continuation
          -- byte, an overlong form, a surrogate half, and a non-scalar encoder input
          "#term IO.Bytes.show (IO.Bytes.ofUtf8 (IO.Bytes.toString (IO.Bytes.ofList (List.cons 136 (List.cons 65 .nil)))))\n" ++
          "#term IO.Bytes.show (IO.Bytes.ofUtf8 (IO.Bytes.toString (IO.Bytes.ofList (List.cons 192 (List.cons 128 .nil)))))\n" ++
          "#term IO.Bytes.show (IO.Bytes.ofUtf8 (IO.Bytes.toString (IO.Bytes.ofList (List.cons 237 (List.cons 160 (List.cons 128 .nil))))))\n" ++
          "#term IO.Bytes.show (IO.Bytes.ofUtf8 (String.mk (List.cons (Char.mk 55296) .nil)))\n" ++
          "#term IO.Bytes.show (IO.Bytes.ofString (String.mk (List.cons (Char.mk 55296) .nil)))\n" ++
          "#term IO.Bytes.show (IO.Bytes.pushUtf8 IO.Bytes.empty 1114112)\n")
          -- (`Bytes.show` is a `String`, so `#eval`/`#run` print it quoted, as they print
          -- `Bytes.toString`'s; a `Bytes` value itself prints as `[1, 255]`, unquoted)
          ["\"[1, 2, 44]\"", "1", "0", ".true", ".false", "\"A\"", "1", "[1, 255]", "\"[2, 3]\"",
           "\"[1, 2, 44]\"", ".true", "\"é\"", "4",
           "\"[239, 191, 189, 65]\"", "\"[239, 191, 189]\"", "\"[239, 191, 189]\"",
           "\"[239, 191, 189]\"", "\"[239, 191, 189]\"", "\"[239, 191, 189]\""] },
    { name := "foreign types are checked", run := fun _ =>
        ioFails "import IO\nextern \"f\" f : ((Nat → Nat) → Nat) → Nat" "foreign function" },
    { name := "link_c: a C file and a library linked with the program (C backend)", run := fun _ =>
        linkRun linkFiles "42\n42\n" },
    { name := "link_c: the same with the LLVM backend", run := fun _ =>
        linkRun linkFiles "42\n42\n" (llvm := true) },
    { name := "link_c: a module's file is relative to the module", run := fun _ =>
        linkRun [("main.wiz", "import IO\nimport Lib.Glue\ndef main : IO Unit := IO.println (IO.Nat.toString (Lib.Glue.three 0))\n"),
                 ("Lib/Glue.wiz", "import Prelude\nlink_c \"glue.c\"\nextern \"three\" three : Nat → Nat\n"),
                 ("Lib/glue.c", "#include <stdint.h>\nuint64_t three(uint64_t n) { return n + 3; }\n")] "3\n" },
    { name := "link_c: a missing file is an error at the command", run := fun _ => do
        let (s, src, _) ← elabTree [("main.wiz", "import IO\nlink_c \"nowhere.c\"\ndef main : IO Unit := IO.println \"x\"\n")]
        let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render src
        checkEq #["2:8: error: link_c: no file nowhere.c (paths are relative to the .wiz file)"] errs
        let (s, src, _) ← elabTree [("main.wiz", "import Prelude\nlink_lib \"-lm\"\n")]
        let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render src
        checkEq 1 errs.size },
    { name := "link_c: a file is linked once, however often it is named", run := fun _ => do
        let (s, _, _) ← elabTree [("main.wiz", "import Prelude\nlink_c \"a.c\"\nlink_c \"./a.c\"\nlink_lib \"m\"\nlink_lib \"m\"\n"), ("a.c", "")]
        checkEq 1 s.linkC.size
        checkEq #["m"] s.linkLibs },
    { name := "include_str: the included file's text is a String (#term and #run)", run := fun _ => do
        let (s, src, _) ← elabTree
          [("main.wiz", "import Prelude\ndef s : String := include_str \"data/hi.txt\"\n#term s\n#run s\n"),
           ("data/hi.txt", "hi\n")]
        let errs := (s.messages.filter (·.severity == .error)).map (·.render src)
        checkEq #[] errs
        let infos := (s.messages.filter (·.severity == .info)).map (·.text)
        checkEq 2 infos.size
        for i in infos do checkEq "\"hi\\n\"" i },
    { name := "include_str: a program prints the included text", run := fun _ =>
        linkRun [("main.wiz", "import IO\ndef main : IO Unit := IO.print (include_str \"greeting.txt\")\n"),
                 ("greeting.txt", "hello\nworld\n")] "hello\nworld\n" },
    { name := "include_str: a module's file is relative to the module", run := fun _ =>
        linkRun [("main.wiz", "import IO\nimport Lib.Data\ndef main : IO Unit := IO.print Lib.Data.greeting\n"),
                 ("Lib/Data.wiz", "import Prelude\ndef greeting : String := include_str \"data.txt\"\n"),
                 ("Lib/data.txt", "from the module\n")] "from the module\n" },
    { name := "include_str: a missing file is an error at the include", run := fun _ => do
        let (s, src, _) ← elabTree [("main.wiz", "import Prelude\ndef s := include_str \"nowhere.txt\"\n")]
        let errs := (s.messages.filter (·.severity == .error)).map (·.render src)
        checkEq #["2:22: error: include_str: no file nowhere.txt (paths are relative to the .wiz file)"] errs },
    { name := "include_str: paths outside the .wiz file's directory are errors", run := fun _ => do
        let (s, src, _) ← elabTree [("main.wiz", "import Prelude\ndef s := include_str \"../secret.txt\"\n")]
        let errs := (s.messages.filter (·.severity == .error)).map (·.render src)
        checkEq 1 errs.size
        check ((errs[0]!.splitOn "leaves the directory of the .wiz file").length > 1) errs[0]!
        let (s, src, _) ← elabTree [("main.wiz", "import Prelude\ndef s := include_str \"/etc/hostname\"\n")]
        let errs := (s.messages.filter (·.severity == .error)).map (·.render src)
        checkEq 1 errs.size
        check ((errs[0]!.splitOn "is an absolute path").length > 1) errs[0]! },
    { name := "include_str: a file that is not UTF-8 is an error", run := fun _ => do
        let dir ← IO.FS.createTempDir
        IO.FS.writeBinFile (dir / "bad.txt") (ByteArray.mk #[0xFF, 0xFE])
        let src := "import Prelude\ndef s := include_str \"bad.txt\"\n"
        let includes ← Module.includeTable dir src {}
        let prelude ← IO.FS.readFile "lib/Prelude.wiz"
        let s := runFrontend (R := ZeroOneMany) src
          { loader := fun m => if m == "Prelude" then some prelude else none,
            trustedModule := Tests.libModule, includes := some (Module.includeResolver includes) }
        let errs := (s.messages.filter (·.severity == .error)).map (·.render src)
        checkEq #["2:22: error: include_str: bad.txt is not UTF-8 text"] errs },
    { name := "include_str: editing an included file invalidates the cache", run := fun _ => do
        let dir ← IO.FS.createTempDir
        let cache ← IO.FS.createTempDir
        let src := "import Prelude\ndef s : String := include_str \"data.txt\"\n#term s\n"
        let state (text : String) : IO (CommandState ZeroOneMany) := do
          IO.FS.writeFile (dir / "data.txt") text
          let includes ← Module.includeTable dir src {}
          let prelude ← IO.FS.readFile "lib/Prelude.wiz"
          pure { loader := fun m => if m == "Prelude" then some prelude else none,
                 trustedModule := Tests.libModule, includes := some (Module.includeResolver includes) }
        let infos (s : CommandState ZeroOneMany) := (s.messages.filter (·.severity == .info)).map (·.text)
        let (s1, h1) ← Cache.elaborateCached (some cache) [] src (← state "one\n") 0
        checkEq 0 h1
        checkEq #["\"one\\n\""] (infos s1)
        let (s2, h2) ← Cache.elaborateCached (some cache) [] src (← state "two\n") 0
        checkEq #["\"two\\n\""] (infos s2)
        let (_, h3) ← Cache.elaborateCached (some cache) [] src (← state "two\n") 0
        -- the edit re-elaborates the `#eval` command (the imported Prelude is still cached)
        check (h2 < h3) s!"the edited include did not invalidate the #term command: {h2} vs {h3}" },
  ]

builtin_initialize registerGroup ffiGroup

end Tests.Elab
