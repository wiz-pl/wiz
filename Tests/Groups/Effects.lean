import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

def effectsGroup : Group where
  name := "effects"
  exercise := "Stage 10a"
  parallel := true
  cases := [
    { name := "a program reads its command-line arguments (IO.args, 21k), C and LLVM", run := fun _ => do
        let src := "import IO\ndef printAll : List String → IO Unit\n  | .nil => IO.pure ()\n  | .cons s rest => do\n    IO.println s;\n    printAll rest\n" ++
          "def main : IO Unit := do\n  n ← IO.argCount;\n  IO.println (IO.Nat.toString n);\n  args ← IO.args;\n  printAll args\n"
        ioRun src "0\n"
        ioRun src "2\n--rc\na b\n" (args := #["--rc", "a b"])
        ioRun src "1\nx\n" (args := #["x"]) (llvm := true) },
    { name := "state, exceptions and output, handled in turn", run := fun _ =>
        ioRun ("import Eff\ndef prog : Eff (Eff.Row.cons (Eff.State Nat) (Eff.Row.cons (Eff.Exn String) (Eff.Row.cons Eff.Console Eff.Row.nil))) Nat := do\n" ++
          "  n ← Eff.get;\n  Eff.println \"starting\";\n  Eff.put (n + 1);\n  m ← Eff.get;\n  Monad.pure (m * 10)\n" ++
          "def report : Except String (Nat × Nat) → String\n  | .ok p => IO.Nat.toString p.1\n  | .error e => e\n" ++
          "def main : IO Unit := do\n  r ← Eff.runConsole (Eff.runExn (Eff.runState prog 4));\n  IO.println (report r)") "starting\n50\n" },
    { name := "an exception stops the computation", run := fun _ =>
        ioRun ("import Eff\ndef prog : Eff (Eff.Row.cons (Eff.Exn String) (Eff.Row.cons Eff.Console Eff.Row.nil)) Nat := do\n" ++
          "  Eff.println \"before\";\n  n ← Eff.throw \"boom\";\n  Eff.println \"after\";\n  Monad.pure n\n" ++
          "def report : Except String Nat → String\n  | .ok n => IO.Nat.toString n\n  | .error e => e\n" ++
          "def main : IO Unit := do\n  r ← Eff.runConsole (Eff.runExn prog);\n  IO.println (report r)") "before\nboom\n" },
    { name := "fusion: one program, as a tree or directly", run := fun _ => do
        let prog := "import Eff\ndef tick {m : Type → Type} [i : Monad m] [st : Eff.MonadState Nat m] : Nat → m Unit\n" ++
          "  | .zero => Monad.pure ()\n  | .succ n => do\n    k ← Eff.MonadState.getS;\n    Eff.MonadState.putS (k + 2);\n    tick n\n" ++
          "def prog {m : Type → Type} [i : Monad m] [st : Eff.MonadState Nat m] [c : Eff.MonadConsole m] : m Nat := do\n" ++
          "  Eff.MonadConsole.printLn \"counting\";\n  tick 50;\n  Eff.MonadState.getS\n" ++
          "def report (p : Nat × Nat) : IO Unit := IO.println (IO.Nat.toString p.1)\n"
        ioRun (prog ++ "def main : IO Unit := do\n  p ← Eff.runConsole (Eff.runState (prog : Eff (Eff.Row.cons (Eff.State Nat) (Eff.Row.cons Eff.Console Eff.Row.nil)) Nat) 0);\n  report p")
          "counting\n100\n"
        ioRun (prog ++ "def main : IO Unit := do\n  p ← (prog : Eff.StateT Nat IO Nat) 0;\n  report p") "counting\n100\n" },
    { name := "one-shot effects: a continuation may hold a linear value; Eff programs run under one-shot handlers", run := fun _ =>
        ioRun "import Eff\ndef Coin : Type := Nat\ndef Coin.mk (n : Nat) : Coin := n\ndef Coin.spend (1 c : Coin) : Nat := c\ndef prog {R : Type} (1 c : Coin) : Eff.Eff1 1 (Eff.Row.cons (Eff.State Nat) Eff.Row.nil) R Coin :=\n  Eff.Eff1.bind (do1 n ← Eff.get1; Eff.put1 (n + 1)) (fun u => Eff.Eff1.pure c)\ndef spent : Nat := Coin.spend (Eff.Eff1.run1 (Eff.evalState1 (prog (Coin.mk 5)) 10))\ndef count {R : Type} : Eff.Eff1 ω (Eff.Row.cons (Eff.State Nat) (Eff.Row.cons Eff.Console Eff.Row.nil)) R Nat := do1\n  n ← Eff.get1;\n  Eff.println1 \"counting\";\n  Eff.put1 (n + 1);\n  Eff.get1\ndef old : Eff (Eff.Row.cons (Eff.State Nat) Eff.Row.nil) Nat := do\n  n ← Eff.get;\n  Eff.put (n * 2);\n  Eff.get\ndef runOld : Nat := (Eff.Eff1.run (Eff.runState1 (Eff.toEff1 old) 21)).1\ndef main : IO Unit := do1\n  p ← Eff.runConsole1 (Eff.runState1 count 10);\n  IO.println (IO.Nat.toString p.1);\n  IO.println (IO.Nat.toString spent);\n  IO.println (IO.Nat.toString runOld)" "counting\n11\n5\n42\n" },
    { name := "... which a multi-shot continuation can't", run := fun _ =>
        ioFails "import Eff\ndef Coin : Type := Nat\ndef Coin.mk (n : Nat) : Coin := n\ndef Coin.spend (1 c : Coin) : Nat := c\ndef prog (1 c : Coin) : Eff (Eff.Row.cons (Eff.State Nat) Eff.Row.nil) Coin :=\n  Eff.bind (do n ← Eff.get; Eff.put (n + 1)) (fun u => Eff.pure c)" "quantity 1 but used ω" },
    { name := "a one-shot handler resumes exactly once: not twice, not never", run := fun _ => do
        ioFails "import Eff\ndef twice {r : Eff.Row} {R A : Type} (1 m : Eff.Eff1 ω (Eff.Row.cons Eff.Console r) (Eff.Eff1 ω r R A) A) : Eff.Eff1 ω r R A :=\n  Eff.Eff1.handle (fun a => Eff.Eff1.pure a) (fun o k => Eff.Eff1.bind (k ()) (fun x => k ())) m" "variable k declared with quantity 1 but used ω"
        ioFails "import Eff\ndef abort {r : Eff.Row} {R A : Type} (d : A) (1 m : Eff.Eff1 ω (Eff.Row.cons (Eff.Exn String) r) (Eff.Eff1 ω r R A) A) : Eff.Eff1 ω r R A :=\n  Eff.Eff1.handle (fun a => Eff.Eff1.pure a) (fun o k => Eff.Eff1.pure d) m" "variable k declared with quantity 1 but used 0"
        ioRun "import Eff\ndef quiet {r : Eff.Row} {R A : Type} (1 m : Eff.Eff1 ω (Eff.Row.cons Eff.Console r) (Eff.Eff1 ω r R A) A) : Eff.Eff1 ω r R A :=\n  Eff.Eff1.handle (fun a => Eff.Eff1.pure a) (fun o k => k ()) m\ndef main : IO Unit := IO.println \"ok\"" "ok\n" },
    { name := "effects that commute: the proof is checked", run := fun _ =>
        ioRun ("import Eff\ndef ReaderM (E A : Type) : Type := E → A\ninstance {E : Type} : Monad (ReaderM E) where\n" ++
          "  pure := fun a => fun _ => a\n  bind := fun x f => fun env => f (x env) env\n" ++
          "instance {E : Type} : Eff.Handler (Eff.Reader E) (ReaderM E) where\n  handle := fun _ => fun env => env\n" ++
          "instance {E : Type} : Eff.Commute (Eff.Reader E) (Eff.Reader E) (ReaderM E) where\n  comm := fun o₁ o₂ B f => rfl\n" ++
          "def main : IO Unit := IO.println \"ok\"") "ok\n" },
    { name := "effects that don't commute: no proof", run := fun _ =>
        ioFails ("import Eff\ndef StateM (S A : Type) : Type := S → A × S\ninstance {S : Type} : Monad (StateM S) where\n" ++
          "  pure := fun a => fun s => (a, s)\n  bind := fun x f => fun s => let (a, s') := x s; f a s'\n" ++
          "instance {S : Type} : Eff.Handler (Eff.State S) (StateM S) where\n  handle := fun o => match o with\n" ++
          "    | .get => fun s => (s, s)\n    | .put s' => fun _ => ((), s')\n" ++
          "instance {S : Type} : Eff.Commute (Eff.State S) (Eff.State S) (StateM S) where\n  comm := fun o₁ o₂ B f => rfl")
          -- (13b) the elaborator compares the two sides of `rfl` itself, before the kernel
          "rfl: the two sides are not definitionally equal" }
  ]

builtin_initialize registerGroup effectsGroup

end Tests.Elab
