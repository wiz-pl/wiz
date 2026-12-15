import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- A `Serial` program (lib/Serial.wiz links lib/serial.c), on both backends. -/
def serialRun (body : List String) (expected : String) (defs : String := "") : IO Unit := do
  let src := "import Serial\n" ++ sysBytesShow ++ defs ++ "def main : IO Unit := Sys.EIO.toIO (do\n" ++
    ";\n".intercalate (body.map ("  " ++ ·)) ++ ")\n"
  linkRun [("main.wiz", src)] expected
  linkRun [("main.wiz", src)] expected (llvm := true)

def serialTryAll : String := r#"def tryAll (t : Sys.Fd) : List Serial.SerialConfig → Sys.EIO String
  | .nil => Sys.EIO.pure ""
  | .cons c cs => do
    Serial.configure t c;
    s ← Serial.settings t;
    rest ← tryAll t cs;
    Sys.EIO.pure (String.append (yesNo (Serial.SerialSettings.matches s c)) rest)
def bauds : List Serial.Baud → List Serial.SerialConfig
  | .nil => .nil
  | .cons b bs => .cons (Serial.SerialConfig.raw8N1 b) (bauds bs)
"#

def serialGroup : Group where
  name := "serial"
  exercise := "Stage 9k"
  parallel := true
  cases := [
    { name := "a pseudo-terminal: every byte value both ways, raw settings read back", run := fun _ =>
        serialRun ["pty ← Serial.Pty.open", "let all := IO.Bytes.range 256",
          "t ← Serial.open pty.path (Serial.SerialConfig.raw8N1 .b115200)",
          "s ← Serial.settings t", "say (yesNo (Serial.SerialSettings.matches s (Serial.SerialConfig.raw8N1 .b115200)))",
          "say (yesNo s.raw)", "say (IO.Nat.toString s.minBytes)",
          "Sys.Fd.write t all", "Sys.Fd.write t all",
          "h ← Sys.Fd.readExactlyWithin pty.controller 512 (Sys.Duration.seconds 5)",
          "say (gotShow (IO.Bytes.append all all) h)",
          "Sys.Fd.write pty.controller all", "Serial.drain pty.controller",
          "k ← Sys.Fd.readExactlyWithin t 256 (Sys.Duration.seconds 5)", "say (gotShow all k)",
          "Sys.Fd.close t", "e ← Sys.Fd.readWithin pty.controller 10 (Sys.Duration.seconds 5)",
          r#"say (match e with | .ready .none => "end" | .ready (.some _) => "data?" | .timedOut => "timed out")"#,
          "Sys.Fd.close pty.controller"]
          "yes\nyes\n1\nall yes\nall yes\nend\n" },
    { name := "a terminal that does not answer in time", run := fun _ =>
        serialRun ["pty ← Serial.Pty.open",
          "t ← Serial.open pty.path (Serial.SerialConfig.raw8N1 .b9600)",
          "t0 ← Sys.EIO.lift Sys.Clock.monotonic",
          "q ← Sys.Fd.readExactlyWithin t 3 (Sys.Duration.millis 300)", "t1 ← Sys.EIO.lift Sys.Clock.monotonic",
          "say (gotShow IO.Bytes.empty q)", "say (yesNo (Sys.Duration.lt (Sys.Duration.millis 250) (Sys.Duration.sub t1 t0)))",
          "Sys.Fd.write pty.controller (IO.Bytes.ofUtf8 \"ab\")",
          "r ← Sys.Fd.readExactlyWithin t 3 (Sys.Duration.millis 300)", "say (gotShow IO.Bytes.empty r)",
          "Sys.Fd.write pty.controller (IO.Bytes.ofUtf8 \"stale\")", "Serial.discard t .input",
          "w ← Sys.Fd.readWithin t 10 (Sys.Duration.millis 100)",
          r#"say (match w with | .timedOut => "nothing left" | .ready _ => "data?")"#,
          "Sys.Fd.close t", "Sys.Fd.close pty.controller"]
          "timeout after 0\nyes\ntimeout after 2\nnothing left\n" },
    { name := "settings: every rate, stop bits and flow control read back; errors", run := fun _ =>
        serialRun ["pty ← Serial.Pty.open", "t ← Sys.Fd.open pty.path .readWrite Sys.OpenFlags.device",
          "s0 ← Serial.settings t", "say (yesNo s0.raw)",
          "r ← tryAll t (List.append (bauds Serial.Baud.all) (.cons (Serial.SerialConfig.mk .b9600 .eight .none .two .none) (.cons (Serial.SerialConfig.mk .b57600 .eight .none .one .rtsCts) (.cons (Serial.SerialConfig.mk .b19200 .eight .none .two .xonXoff) .nil))))",
          "say r", "s ← Serial.settings t",
          r#"say (match s.baud with | .some b => IO.Nat.toString (Serial.Baud.bitsPerSecond b) | .none => "?")"#,
          "say (IO.Nat.toString s.stopBits)", "say (yesNo s.xonXoff)",
          r#"say (match Serial.Baud.ofBitsPerSecond 115200 with | .some b => IO.Nat.toString (Serial.Baud.toIndex b) | .none => "?")"#,
          r#"say (match Serial.Baud.ofBitsPerSecond 115201 with | .some b => "?" | .none => "not standard")"#,
          "q ← Sys.EIO.lift (Serial.configure t (Serial.SerialConfig.mk .b9600 .seven .even .one .none))",
          r#"say (match q with | .ok _ => "7E1 kept?" | .error m => m)"#,
          "p ← Sys.Fd.pipe", "e ← Sys.EIO.lift (Serial.configure p.1 (Serial.SerialConfig.raw8N1 .b9600))",
          r#"say (match e with | .ok _ => "?" | .error m => m)"#,
          "a ← Sys.EIO.lift (Serial.isTty t)", "b ← Sys.EIO.lift (Serial.isTty p.2)",
          "say (String.append (yesNo a) (yesNo b))",
          r#"n ← Sys.EIO.lift (Serial.open "/nonexistent/tty" (Serial.SerialConfig.raw8N1 .b9600))"#,
          r#"say (match n with | .ok _ => "?" | .error m => m)"#,
          "Sys.Fd.close t", "Sys.Fd.close pty.controller"]
          ("no\nyesyesyesyesyesyesyesyesyesyesyesyesyesyesyesyesyes\n19200\n2\nyes\n7\nnot standard\n" ++
           "configure terminal: the device did not keep these settings (a pseudo-terminal is always 8 data bits without parity)\n" ++
           "configure terminal: Inappropriate ioctl for device\nyesno\n/nonexistent/tty: No such file or directory\n")
          serialTryAll }
  ]

builtin_initialize registerGroup serialGroup

end Tests.Elab
