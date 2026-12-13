import Tests.Elab

open Wiz

-- Closed terms are normally evaluated at program start-up; that would execute
-- unimplemented `sorry`s before any test runs.
set_option compiler.extract_closed false

namespace Tests.Elab

/-- A user-declared `ShareLet` (no HDL library): the hook fires on a `let` in check mode
with no explicit quantity, and only when an instance exists. -/
def shareLetHook : String := "import Prelude
import Deriving
structure W where
  n : Nat
class ShareLet (A B : Type) where
  share : A → (A → B) → B
instance : ShareLet W W where
  share := fun x f => f (W.mk (x.n + 100))
def t1 : W := let y := W.mk 1; y
def t2 : W := let ω y := W.mk 1; y
def t3 : Nat := let y := 1; y
#eval t1.n
#eval t2.n
#eval t3
"

/-- Circuits whose Verilog the `hdl` group looks at: a counter (non-zero initial value), a
64-bit state (an initial value above 2^32) and a circuit with an input and a pair state. -/
def hdlVerilogSrc : String := "import Hdl.Core
def u8 : Hdl.Core.HwTy := Hdl.Core.HwTy.bits 8
def c1 : Hdl.Core.Circuit (Hdl.Core.HwTy.bits 1) u8 := Hdl.Core.Circuit.mk u8 (BitVec.ofNat 8 250) (fun s u => Hdl.Core.Hw.pair (Hdl.Core.Hw.add s (Hdl.Core.Hw.lit 8 1)) s)
def v1 : String := Hdl.Core.Verilog.emit (Hdl.Core.Circuit.netlist \"counter\" c1)
def u64 : Hdl.Core.HwTy := Hdl.Core.HwTy.bits 64
def c2 : Hdl.Core.Circuit u8 u64 := Hdl.Core.Circuit.mk u64 (BitVec.ofNat 64 13835062455471964160) (fun s x => Hdl.Core.Hw.pair (Hdl.Core.Hw.add s (Hdl.Core.Hw.lit 64 1)) s)
def v2 : String := Hdl.Core.Verilog.emit (Hdl.Core.Circuit.netlist \"wide\" c2)
def c3 : Hdl.Core.Circuit u8 u8 := Hdl.Core.Circuit.mk (Hdl.Core.HwTy.prod u8 u8) (BitVec.ofNat 8 1, BitVec.ofNat 8 2)
  (fun s x => Hdl.Core.Hw.pair (Hdl.Core.Hw.pair x (Hdl.Core.Hw.fst s)) (Hdl.Core.Hw.mux (Hdl.Core.Hw.ult x (Hdl.Core.Hw.snd s)) (Hdl.Core.Hw.fst s) (Hdl.Core.Hw.sub x (Hdl.Core.Hw.snd s))))
def v3 : String := Hdl.Core.Verilog.emit (Hdl.Core.Circuit.netlist \"pairs\" c3)
"

/-- The memories of hdl/examples/hdl-mem.wiz through Icarus (the RAM's test bench) and yosys
(block RAM inferred for the RAM and a 256-word ROM), each when it is on PATH. -/
def hdlMemTools : IO Unit := do
    let has (c : String) : IO Bool := (do let o ← IO.Process.output { cmd := c, args := #["-V"] }; pure (o.exitCode == 0)) <|> pure false
    let iv ← has "iverilog"
    let ys ← (do let o ← IO.Process.output { cmd := "yosys", args := #["-V"] }; pure (o.exitCode == 0)) <|> pure false
    unless iv || ys do skipMissing "no iverilog, no yosys"; return
    let src ← Tests.hdlRead "examples/hdl-mem.wiz"
    let s := runFrontend (R := ZeroOneMany) (src ++ "\n#eval vRom\n#eval tbRam\n#eval vecRam\n" ++
        "def big : Hdl.Core.HwTy.El (Hdl.Core.HwTy.mem 8 8) := fun (a : BitVec 8) => BitVec.ofNat 8 (Nat.mul a.toNat 3)\n" ++
        "def bigC : Hdl.Core.Circuit (Hdl.Core.HwTy.bits 8) B8 := Hdl.Core.Circuit.mk B8 (BitVec.ofNat 8 0) (fun s a => Hdl.Core.Hw.pair (Hdl.Core.Hw.memRead (Hdl.Core.Hw.const (Hdl.Core.HwTy.mem 8 8) big) a) s)\n" ++
        "#eval Hdl.Core.Verilog.emit (Hdl.Core.Circuit.netlist \"rom\" bigC)\n")
      { trustedModule := Tests.libModule, loader := ← libLoader }
    let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render ""
    unless errs.isEmpty do throw (IO.userError s!"unexpected errors: {errs}")
    let texts := (s.messages.toList.map (·.text)).drop 4
    let unq (t : String) : String := ((t.drop 1).dropRight 1).replace "\\n" "\n" |>.replace "\\\"" "\""
    IO.FS.withTempDir fun dir => do
      let names := ["ram.v", "rom.v", "tb.v", "ram.vec", "rom256.v"]
      for t in texts, nm in names do IO.FS.writeFile (dir / nm) (unq t)
      if iv then
        let o ← IO.Process.output { cmd := "iverilog", args := #["-g2005", "-o", (dir / "tb.vvp").toString, (dir / "tb.v").toString, (dir / "ram.v").toString], cwd := dir }
        unless o.exitCode == 0 do throw (IO.userError s!"iverilog rejects the RAM bench:\n{o.stderr}")
        let r ← IO.Process.output { cmd := "vvp", args := #["-n", (dir / "tb.vvp").toString], cwd := dir }
        unless (r.stdout.splitOn "PASS ram: 7 cycles").length > 1 do throw (IO.userError s!"RAM bench: {r.stdout}{r.stderr}")
      if ys then
        for (f, top) in [("ram.v", "ram"), ("rom256.v", "rom")] do
          let o ← IO.Process.output { cmd := "yosys", args := #["-q", "-p", s!"read_verilog {f}; synth_ice40 -top {top}; tee -o stat.txt stat"], cwd := dir }
          unless o.exitCode == 0 do throw (IO.userError s!"yosys fails on {f}:\n{o.stderr}")
          let st ← IO.FS.readFile (dir / "stat.txt")
          unless (st.splitOn "SB_RAM40_4K").length > 1 do throw (IO.userError s!"no block RAM inferred for {f}:\n{st}")

/-- hdl/examples/hdl-arty.wiz through the front end: its eight `#eval` texts (four about the
board's pin constraints, then four Verilog modules). -/
def hdlArtyTexts : IO (List String) := do
    let src ← Tests.hdlRead "examples/hdl-arty.wiz"
    let s := runFrontend (R := ZeroOneMany) src { trustedModule := Tests.libModule, loader := ← libLoader }
    let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render src
    unless errs.isEmpty do throw (IO.userError s!"unexpected errors: {errs}")
    pure (s.messages.toList.map (·.text))

/-- The pin constraints of hdl/examples/hdl-arty.wiz: the "\"set_property -dict { PACKAGE_PIN E3 IOSTANDARD LVCMOS33 } [get_ports { clk }]\\ncreate_clock -period 10.000 -name clk [get_ports { clk }]\\nset_property -dict { PACKAGE_PIN D9 IOSTANDARD LVCMOS33 } [get_ports { btn[0] }]\\nset_property -dict { PACKAGE_PIN C9 IOSTANDARD LVCMOS33 } [get_ports { btn[1] }]\\nset_property -dict { PACKAGE_PIN B9 IOSTANDARD LVCMOS33 } [get_ports { btn[2] }]\\nset_property -dict { PACKAGE_PIN B8 IOSTANDARD LVCMOS33 } [get_ports { btn[3] }]\\nset_property -dict { PACKAGE_PIN A9 IOSTANDARD LVCMOS33 } [get_ports { uart_rx }]\\nset_property -dict { PACKAGE_PIN H5 IOSTANDARD LVCMOS33 } [get_ports { led[0] }]\\nset_property -dict { PACKAGE_PIN J5 IOSTANDARD LVCMOS33 } [get_ports { led[1] }]\\nset_property -dict { PACKAGE_PIN T9 IOSTANDARD LVCMOS33 } [get_ports { led[2] }]\\nset_property -dict { PACKAGE_PIN T10 IOSTANDARD LVCMOS33 } [get_ports { led[3] }]\\nset_property -dict { PACKAGE_PIN D10 IOSTANDARD LVCMOS33 } [get_ports { uart_tx }]\\n\"" of a design on the Arty A7, the
problems of a board that does not fit it, the two devices. -/
def hdlArtyXdc : IO Unit := do
    let texts ← hdlArtyTexts
    checkEq (repr (["\"set_property -dict { PACKAGE_PIN E3 IOSTANDARD LVCMOS33 } [get_ports {clk}]\\ncreate_clock -period 10.000 [get_ports {clk}]\\nset_property -dict { PACKAGE_PIN D9 IOSTANDARD LVCMOS33 } [get_ports {btn[0]}]\\nset_property -dict { PACKAGE_PIN C9 IOSTANDARD LVCMOS33 } [get_ports {btn[1]}]\\nset_property -dict { PACKAGE_PIN B9 IOSTANDARD LVCMOS33 } [get_ports {btn[2]}]\\nset_property -dict { PACKAGE_PIN B8 IOSTANDARD LVCMOS33 } [get_ports {btn[3]}]\\nset_property -dict { PACKAGE_PIN A9 IOSTANDARD LVCMOS33 } [get_ports {uart_rx}]\\nset_property -dict { PACKAGE_PIN H5 IOSTANDARD LVCMOS33 } [get_ports {led[0]}]\\nset_property -dict { PACKAGE_PIN J5 IOSTANDARD LVCMOS33 } [get_ports {led[1]}]\\nset_property -dict { PACKAGE_PIN T9 IOSTANDARD LVCMOS33 } [get_ports {led[2]}]\\nset_property -dict { PACKAGE_PIN T10 IOSTANDARD LVCMOS33 } [get_ports {led[3]}]\\nset_property -dict { PACKAGE_PIN D10 IOSTANDARD LVCMOS33 } [get_ports {uart_tx}]\\n\"",
      "[]",
      "[\"no pin for port btn\", \"no pin for port uart_rx\", \"port led has 4 bits, the board's led 2\", \"no pin for port uart_tx\"]",
      "[(\"xc7a35ticsg324-1L\", \"xc7a35tcsg324-1\"), (\"xc7a100tcsg324-1\", \"xc7a100tcsg324-1\")]"] : List String)).pretty
      (repr (texts.take 4)).pretty

/-- yosys's synth_xilinx on the Verilog of hdl/examples/hdl-arty.wiz: the RAMs become a
RAMB18E1 and a RAMB36E1, the ROM a RAMB18E1, the multiply a DSP48E1 (when yosys is on
PATH). -/
def hdlArtyTools : IO Unit := do
    let ys ← (do let o ← IO.Process.output { cmd := "yosys", args := #["-V"] }; pure (o.exitCode == 0)) <|> pure false
    unless ys do skipMissing "no yosys"; return
    let texts := (← hdlArtyTexts).drop 4
    let unq (t : String) : String := ((t.drop 1).dropRight 1).replace "\\n" "\n" |>.replace "\\\"" "\""
    IO.FS.withTempDir fun dir => do
      let cases := [("ram18", "RAMB18E1"), ("ram36", "RAMB36E1"), ("rom", "RAMB18E1"), ("mul", "DSP48E1")]
      for t in texts, (top, cell) in cases do
        IO.FS.writeFile (dir / s!"{top}.v") (unq t)
        let o ← IO.Process.output { cmd := "yosys", args := #["-q", "-p", s!"read_verilog {top}.v; synth_xilinx -family xc7 -top {top}; tee -q -o {top}.stat stat"], cwd := dir }
        unless o.exitCode == 0 do throw (IO.userError s!"yosys fails on {top}.v:\n{o.stderr}")
        let st ← IO.FS.readFile (dir / s!"{top}.stat")
        unless (st.splitOn cell).length > 1 do throw (IO.userError s!"no {cell} for {top}:\n{st}")

/-- hdl/examples/hdl-prim.wiz through the front end: its seven `#eval` texts. -/
def hdlPrimTexts : IO (List String) := do
    let src ← Tests.hdlRead "examples/hdl-prim.wiz"
    let s := runFrontend (R := ZeroOneMany) src { trustedModule := Tests.libModule, loader := ← libLoader }
    let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render src
    unless errs.isEmpty do throw (IO.userError s!"unexpected errors: {errs}")
    pure (s.messages.toList.map (·.text))

def hdlUnq (t : String) : String := ((t.drop 1).dropRight 1).replace "\\n" "\n" |>.replace "\\\"" "\""

/-- Primitive instances (H14 P1): the Verilog of a PLL-wrapped OSERDESE2/IOBUF/ODDR/OBUF
design, the refusal to simulate cells without a model, a buffer simulated by its model,
and the kind errors. -/
def hdlPrimCheck : IO Unit := do
    let texts ← hdlPrimTexts
    unless texts.length == 7 do throw (IO.userError s!"expected 7 texts, got {texts.length}: {texts}")
    let v := hdlUnq texts[0]!
    for frag in ["module serial_core(input clk, input [0:0] sys4x, input [7:0] d, output [0:0] ck, output [0:0] q, inout [0:0] dq, output [0:0] back);",
        "OSERDESE2 #(.DATA_RATE_OQ(\"DDR\"), .DATA_RATE_TQ(\"BUF\"), .DATA_WIDTH(8), .TRISTATE_WIDTH(1), .SERDES_MODE(\"MASTER\"))",
        ".CLK(sys4x), .CLKDIV(clk), .D1(", ".OCE(1'd1), .RST(1'd0), .T1(r), .TCE(1'd1), .OQ(", "IOBUF u", ".IO(dq));", "ODDR #(.DDR_CLK_EDGE(\"SAME_EDGE\"), .INIT(1'b0), .SRTYPE(\"SYNC\"))", ".O(ck));",
        "module serial(input clk, input [7:0] d, output [0:0] ck, output [0:0] q, inout [0:0] dq, output [0:0] back);",
        "PLLE2_BASE #(.CLKIN1_PERIOD(10.0), .CLKFBOUT_MULT(8), .DIVCLK_DIVIDE(1), .CLKOUT0_DIVIDE(8), .CLKOUT0_PHASE(0.0), .CLKOUT1_DIVIDE(2), .CLKOUT1_PHASE(0.0)) clocking (.CLKIN1(clk), .RST(1'b0), .PWRDWN(1'b0), .CLKFBOUT(ck_CLKFBOUT), .CLKFBIN(ck_CLKFBOUT), .CLKOUT0(ck_CLKOUT0), .CLKOUT1(ck_CLKOUT1));",
        "BUFG bufg_CLKOUT0 (.I(ck_CLKOUT0), .O(ck_CLKOUT0_g));",
        "serial_core core (.clk(ck_CLKOUT0_g), .sys4x(ck_CLKOUT1_g), .d(d), .ck(ck), .q(q), .dq(dq), .back(back));"] do
      unless (v.splitOn frag).length > 1 do throw (IO.userError s!"missing from the Verilog: {frag}\n{v}")
    if (v.splitOn "assign dq").length > 1 then throw (IO.userError s!"a pad is assigned:\n{v}")
    checkEq (repr (["[\"OSERDESE2 (node 14) has no behavioural model\", \"ODDR (node 21) has no behavioural model\"]",
      "Except.error \"simulation refused: OSERDESE2 (node 14) has no behavioural model; ODDR (node 21) has no behavioural model\"",
      "[]",
      "\"module blink(input clk, input [0:0] x, output [0:0] led, inout [0:0] pin, output [0:0] seen);\\n  reg [0:0] r; initial r = 1'd0;\\n  wire [0:0] n2 = ~x;\\n  wire [0:0] n4;\\n  wire [0:0] n6 = ~r;\\n  IOBUF u3 (.I(r), .T(n2), .O(n4), .IO(pin));\\n  OBUF u7 (.I(r), .O(led));\\n  always @(posedge clk) r <= n6;\\n  assign seen = n4;\\nendmodule\\n\"",
      "Except.ok [(BitVec.ofNat 1 0, (BitVec.ofNat 1 0, BitVec.ofNat 1 0)), (BitVec.ofNat 1 1, (BitVec.ofNat 1 1, BitVec.ofNat 1 0)), (BitVec.ofNat 1 0, (BitVec.ofNat 1 0, BitVec.ofNat 1 0)), (BitVec.ofNat 1 1, (BitVec.ofNat 1 1, BitVec.ofNat 1 1))]",
      "[\"ODDR port C wants a clock, not a data signal (node 2)\", \"a clock (input sys4x) is used as data by register r\", \"output y_1 is a data signal but gets a pad (OBUF.O)\"]"] : List String)).pretty
      (repr (texts.drop 1)).pretty

/-- yosys's synth_xilinx keeps the primitives of hdl/examples/hdl-prim.wiz as cells:
PLLE2_BASE, BUFG, OSERDESE2, IOBUF, ODDR, OBUF (when yosys is on PATH). -/
def hdlPrimTools : IO Unit := do
    let ys ← (do let o ← IO.Process.output { cmd := "yosys", args := #["-V"] }; pure (o.exitCode == 0)) <|> pure false
    unless ys do skipMissing "no yosys"; return
    let v := hdlUnq (← hdlPrimTexts)[0]!
    IO.FS.withTempDir fun dir => do
      IO.FS.writeFile (dir / "serial.v") v
      let o ← IO.Process.output { cmd := "yosys", args := #["-q", "-p", "read_verilog serial.v; synth_xilinx -family xc7 -top serial; tee -q -o serial.stat stat"], cwd := dir }
      unless o.exitCode == 0 do throw (IO.userError s!"yosys fails on serial.v:\n{o.stderr}")
      let st ← IO.FS.readFile (dir / "serial.stat")
      for cell in ["PLLE2_BASE", "BUFG", "OSERDESE2", "IOBUF", "ODDR", "OBUF"] do
        unless (st.splitOn cell).length > 1 do throw (IO.userError s!"no {cell} in serial:\n{st}")
      if (o.stderr.splitOn "has no driver").length > 1 then throw (IO.userError s!"undriven wire:\n{o.stderr}")

/-- H14 S5: yosys `check -assert` on the data-path and flow pipelines of
hdl/examples/hdl-pipe.wiz (when yosys is on PATH). -/
def hdlPipeTools : IO Unit := do
    let ys ← (do let o ← IO.Process.output { cmd := "yosys", args := #["-V"] }; pure (o.exitCode == 0)) <|> pure false
    unless ys do skipMissing "no yosys"; return
    let src ← Tests.hdlRead "examples/hdl-pipe.wiz"
    let s := runFrontend (R := ZeroOneMany) (src ++ "\n#eval aluVerilog\n#eval flowVerilog\n")
      { trustedModule := Tests.libModule, loader := ← libLoader }
    let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render src
    unless errs.isEmpty do throw (IO.userError s!"unexpected errors: {errs}")
    let all := s.messages.toList.map (·.text)
    let texts := all.drop (all.length - 2)
    let unq (t : String) : String := ((t.drop 1).dropRight 1).replace "\\n" "\n" |>.replace "\\\"" "\""
    IO.FS.withTempDir fun dir => do
      for (t, top) in texts.zip ["alu3", "flow3"] do
        IO.FS.writeFile (dir / s!"{top}.v") (unq t)
        let o ← IO.Process.output { cmd := "yosys", args := #["-q", "-p", s!"read_verilog {top}.v; hierarchy -top {top}; check -assert"], cwd := dir }
        unless o.exitCode == 0 do throw (IO.userError s!"yosys check fails on {top}.v:\n{o.stderr}")

/-- hdl/examples/hdl-formal.wiz's emitted texts: the correct, `prove` and wrong harnesses,
then their `.sby` files (`qv`, `pv`, `bv`, `qsby`, `psby`, `bsby`). -/
def hdlFormalTexts : IO (List String) := do
    let src ← Tests.hdlRead "examples/hdl-formal.wiz"
    let s := runFrontend (R := ZeroOneMany)
      (src ++ "\n#eval qv\n#eval pv\n#eval bv\n#eval qsby\n#eval psby\n#eval bsby\n")
      { trustedModule := Tests.libModule, loader := ← libLoader }
    let errs := (s.messages.filter (·.severity == .error)).map (·.render src)
    unless errs.isEmpty do throw (IO.userError s!"unexpected errors: {errs}")
    unless s.messages.size == 6 do
      throw (IO.userError s!"expected 6 texts, got {s.messages.size}: {s.messages.toList.map (·.text)}")
    pure (s.messages.toList.map (·.text))

/-- Hdl.Formal end to end: yosys reads the emitted module in formal mode and
`yosys-smtbmc` proves the correct harness (BMC depth 8 and, for the k-inductive
`ready` monitor, induction depth 4) and finds a counterexample for the wrong RTL. The
generated `.sby` files are the same checks for a SymbiYosys install. Skipped only when
yosys, yosys-smtbmc or z3 is missing. -/
def hdlFormalTools : IO Unit := do
    let has (cmd : String) (args : Array String) : IO Bool :=
      (do let o ← IO.Process.output { cmd := cmd, args := args }; pure (o.exitCode == 0)) <|> pure false
    let ys ← has "yosys" #["-V"]
    let smt ← has "yosys-smtbmc" #["--help"]
    let z3 ← has "z3" #["--version"]
    unless ys && smt && z3 do
      skipMissing s!"no formal toolchain (yosys {ys}, yosys-smtbmc {smt}, z3 {z3})"; return
    let texts ← hdlFormalTexts
    let unq (t : String) : String := ((t.drop 1).dropRight 1).replace "\\n" "\n" |>.replace "\\\"" "\""
    IO.FS.withTempDir fun dir => do
      let names := ["queue.v", "queue_prove.v", "queue_bug.v", "queue.sby", "queue_prove.sby", "queue_bug.sby"]
      for t in texts, nm in names do IO.FS.writeFile (dir / nm) (unq t)
      let prep (file top : String) : IO Unit := do
        let o ← IO.Process.output { cmd := "yosys", args := #["-q", "-p",
          s!"read_verilog -formal {file}; prep -top {top}; clk2fflogic; write_smt2 -wires {top}.smt2"], cwd := dir }
        unless o.exitCode == 0 do throw (IO.userError s!"yosys rejects {file}:\n{o.stderr}")
      let check (top : String) (steps : Nat) (induction : Bool) : IO String := do
        let args := if induction then #["-s", "z3", "-i", "-t", toString steps, s!"{top}.smt2"]
          else #["-s", "z3", "-t", toString steps, s!"{top}.smt2"]
        let o ← IO.Process.output { cmd := "yosys-smtbmc", args, cwd := dir }
        pure (o.stdout ++ o.stderr)
      -- the correct RTL: all monitors pass in BMC, and the combinational law by induction
      prep "queue.v" "queue"
      let bmcQ ← check "queue" 8 false
      unless (bmcQ.splitOn "Status: PASSED").length > 1 do
        throw (IO.userError s!"queue.v: BMC did not pass:\n{bmcQ}")
      prep "queue_prove.v" "queue_prove"
      let indQ ← check "queue_prove" 4 true
      unless (indQ.splitOn "Status: PASSED").length > 1 do
        throw (IO.userError s!"queue_prove.v: induction did not pass:\n{indQ}")
      -- the wrong RTL: stability must fail, with a counterexample
      prep "queue_bug.v" "queue_bug"
      let bmcB ← check "queue_bug" 8 false
      unless (bmcB.splitOn "Status: FAILED").length > 1 do
        throw (IO.userError s!"queue_bug.v: BMC did not find the stability bug:\n{bmcB}")
      unless (bmcB.splitOn "Assert failed").length > 1 do
        throw (IO.userError s!"queue_bug.v: no failed assertion in the trace:\n{bmcB}")

def hdlGroup : Group where
  name := "hdl"
  exercise := "HDL stage S0 (hdl-plan H14)"
  parallel := true
  cases := [
    { name := "S2: operators on signals: same Verilog as the Hw operations, numerals at the width, if as a mux, printed back", run := fun _ => do
        -- the three designs agree with their Hw-operation twins (Verilog text); the counter
        -- wraps at 10; shifts by 3, 0, 8 places; the counter's Verilog; three terms printed
        -- in notation; `if` on a Bool, a dependent `if b then rfl else rfl`, Nat bitwise
        okLibs (← Tests.hdlRead "examples/hdl-operators.wiz")
          [
          "(Bool.true, (Bool.true, Bool.true))",
          "[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1]",
          "((72, 25), ((201, 201), (0, 0)))",
          "\"module count(input clk, input [0:0] x, output [3:0] y);\\n  reg [3:0] r; initial r = 4'd0;\\n  wire [0:0] n3 = r == 4'd9;\\n  wire [3:0] n6 = r + 4'd1;\\n  wire [3:0] n7 = n3 ? 4'd0 : n6;\\n  always @(posedge clk) r <= n7;\\n  assign y = r;\\nendmodule\\n\"",
          "fun c x y => if c then x + 1 &&& ~~~y else x <<< 2 ||| y >>> 3 : Hdl.Core.Wire Bit → Hdl.Core.Wire B8 → Hdl.Core.Wire B8 → Hdl.Core.Wire B8",
          "fun x y => x === y ||| x <ᵤ 3 : Hdl.Core.Wire B8 → Hdl.Core.Wire B8 → Hdl.Core.Wire Hdl.Core.HwTy.bit",
          "fun c x => if c then x else 0 : Hdl.Core.Wire Bit → Hdl.Core.Wire B8 → Hdl.Core.Wire B8",
          "(1, (24, 14))"] },
    { name := "S4: shifts by a signal, signed comparisons, && and || on bits, deriving BitPack, registers with reset and enable", run := fun _ => do
        -- hdl/examples/hdl-gaps.wiz: the values against lib/BitVec.wiz (every 8-bit value),
        -- netlist simulations = values (shifter, comparisons, gates, a phase register, a
        -- bundle in one register, the registers with rst/en), operator twins' Verilog,
        -- printing, enum and bundle encodings, the reset/enable Verilog
        okLibs (← Tests.hdlRead "examples/hdl-gaps.wiz")
          ["(Bool.true, Bool.true)",
           "(Bool.true, 12)",
           "(Bool.true, Bool.true)",
           "\"module shifts(input clk, input [7:0] x_0, input [3:0] x_1, output [7:0] y_0, output [7:0] y_1, output [7:0] y_2, output [7:0] y_3);\\n  wire [7:0] n3 = x_0 << x_1;\\n  wire [7:0] n4 = x_0 >> x_1;\\n  wire [7:0] n5 = $signed(x_0) >>> x_1;\\n  wire [0:0] n6 = x_0[7:7];\\n  wire [2:0] n9 = n6 ? 3'd7 : 3'd0;\\n  wire [10:0] n10 = {n9, x_0};\\n  wire [7:0] n11 = n10[10:3];\\n  assign y_0 = n3;\\n  assign y_1 = n4;\\n  assign y_2 = n5;\\n  assign y_3 = n11;\\nendmodule\\n\"",
           "fun x s => x <<< s ||| x >>> s ^^^ x >>>ₛ s ^^^ x >>>ₛ 2 : Hdl.Core.Wire B8 → Hdl.Core.Wire B3 → Hdl.Core.Wire (.bits 8)",
           "fun x y => x <ₛ y ||| x ≥ₛ 2 : Hdl.Core.Wire B8 → Hdl.Core.Wire B8 → Hdl.Core.Wire Hdl.Core.HwTy.bit",
           "(Bool.true, Bool.true)",
           "fun a b => a &&& b ||| b : Hdl.Core.Wire Bit → Hdl.Core.Wire Bit → Hdl.Core.Wire Bit",
           "(Bool.false, Bool.true)",
           "(2, ([0, 1, 2, 3], (7, 5)))",
           "83",
           ".true",
           "(Bool.true, [9, 0, 0, 1, 1, 2, 3, 0, 0, 0, 1, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2])",
           "(Bool.true, [10, 83, 0, 95, 9, 120, 5, 81, 108, 56, 115, 60, 104])",
           "\"module phase(input clk, input [0:0] x, output [1:0] y);\\n  reg [1:0] r; initial r = 2'd0;\\n  wire [0:0] n3 = r == 2'd3;\\n  wire [1:0] n6 = r + 2'd1;\\n  wire [1:0] n7 = n3 ? 2'd0 : n6;\\n  wire [1:0] n8 = x ? n7 : r;\\n  always @(posedge clk) r <= n8;\\n  assign y = r;\\nendmodule\\n\"",
           "((Bool.true, [4, 42, 42, 174, 174, 174, 174, 174, 174, 174, 174, 174, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 87, 87, 87, 87, 42, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 58, 58, 58]), ((Bool.true, [5, 0, 0, 174, 174, 174, 174, 174, 174, 174, 174, 174, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 121, 121, 121, 121, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 5, 5, 63]), (Bool.true, Bool.true)))",
           ".true",
           "\"module reg_(input clk, input [0:0] rst, input [0:0] en, input [7:0] x, output [7:0] y);\\n  reg [7:0] r; initial r = 8'd42;\\n  always @(posedge clk) if (rst) r <= 8'd42; else if (en) r <= x;\\n  assign y = r;\\nendmodule\\n\""] },
    { name := "S4: deriving BitPack for inductives with fields and a plain structure (TxState, Instr), the tag/payload layout, samples by refl; non-packable fields and no constructors rejected", run := fun _ => do
        -- hdl/examples/hdl-bitpack.wiz: a 4-constructor enumeration and a plain structure
        -- (the UART's TxState: a derived enum field then 16 bits, no tag), a 5-constructor
        -- Instr (3 tag bits + a 4-bit operand), a two-constructor payload (Move); the tags
        -- and payloads pinned, the round trip on every small value and on samples, and
        -- `Instr.lit` as a decoder constant in a circuit
        okLibs (← Tests.hdlRead "examples/hdl-bitpack.wiz")
          ["(2, (18, (0, 18)))",
           "(7, (3, 4))",
           "(5, (1, 4))",
           "9",
           "51",
           "64",
           "19",
           "131372",
           "(Bool.true, (Bool.true, Bool.true))",
           "[Bool.true, Bool.true, Bool.true, Bool.true]",
           "[0, 0, 1, 0]",
           "(8, (6, 4))",
           "(165, 90)",
           "53",
           "(0, 13)",
           ".true",
           ".true",
           "\"module point(input clk, input [3:0] x_0, input [3:0] x_1, output [7:0] y);\\n  wire [7:0] n3 = {x_0, x_1};\\n  assign y = n3;\\nendmodule\\n\""]
        failsLibs "import Hdl.Core\ninductive Bad where\n  | c (n : Nat)\n  deriving Hdl.Core.BitPack" "no Hdl.Core.BitPack"
        failsLibs "import Hdl.Core\ninductive Bad where\n  | c (b : Bad)\n  deriving Hdl.Core.BitPack" "recursive, implicit or a proof"
        failsLibs "import Hdl.Core\ninductive Empty where\n  deriving Hdl.Core.BitPack" "no constructors"
        -- the two width guards, called directly (a constructor payload wider than the
        -- declared payload width; a tag width too small for the constructors)
        failsLibs ("import Hdl.Core\n" ++
          "def payM : CommandMacro := fun _ => do\n" ++
          "  Hdl.Core.HdlDerive.checkPayloads \"Bad\" 2 (.cons 3 .nil);\n" ++
          "  MacroM.pure .nil\n" ++
          "syntax (name := pay) \"pay_bad\" : command\n" ++
          "attribute [macro command.pay] payM\npay_bad") "wider than the declared width"
        failsLibs ("import Hdl.Core\n" ++
          "def tagM : CommandMacro := fun _ => do\n" ++
          "  Hdl.Core.HdlDerive.checkTag \"Bad\" 3 1;\n" ++
          "  MacroM.pure .nil\n" ++
          "syntax (name := tag) \"tag_bad\" : command\n" ++
          "attribute [macro command.tag] tagM\ntag_bad") "do not fit in 1 tag bits" },
    { name := "S4: match on a signal: an enumeration case tree equals the if chain (same netlist), Bool, nested, non-exhaustive rejected", run := fun _ => do
        okLibs (← Tests.hdlRead "examples/hdl-match.wiz")
          [
          "[0, 1, 2, 3]",
          "[0, 1, 2, 3]",
          "(15, 15)",
          ".true",
          "[7, 9]",
          "[7, 9]",
          "[10, 20]",
          "[1, 2]",
          "[5, 6, 1, 2, 3]",
          "[4, 5, 6, 7]"]
        failsLibs "import Hdl.Core\ndef B8 : Hdl.Core.HwTy := Hdl.Core.HwTy.bits 8\ninductive P where | a | b | c\n  deriving Hdl.Core.BitPack\ndef f {r : Hdl.Core.HwTy → Type} [Hdl.Core.Hw r] (p : r P.code) : r B8 := match p with | .a => 0 | .b => 1" "not exhaustive"
        failsLibs "import Hdl.Core\ndef B8 : Hdl.Core.HwTy := Hdl.Core.HwTy.bits 8\ndef f {r : Hdl.Core.HwTy → Type} [Hdl.Core.Hw r] (b : r Hdl.Core.HwTy.bit) : r B8 := match b with | .true => 1" "not exhaustive"
        failsLibs "import Hdl.Core\ndef B8 : Hdl.Core.HwTy := Hdl.Core.HwTy.bits 8\ndef f {r : Hdl.Core.HwTy → Type} [Hdl.Core.Hw r] (x : r B8) : r B8 := match x with | 0 => 1 | _ => 0" "literal patterns" },
    { name := "S2: if on a condition that is no signal takes the ordinary path (its messages)", run := fun _ => do
        failsLibs "import Prelude\ndef f (n : Nat) : Nat := if n then 1 else 2" "constructor"
        failsLibs "import Prelude\ndef f (A : Type) (a : A) : Nat := if a then 1 else 2" "cannot match on a value of type A"
        okLibs "import Prelude\ndef f (b : Bool) : (if b then 1 else 1) = 1 := if b then rfl else rfl\n#check fun (b : Bool) (x : Nat) => if b then x + 1 else 0"
          ["fun b x => if b then x + 1 else 0 : Bool → Nat → Nat"] },
    { name := "auto-share: a let becomes ShareLet.share when an instance exists", run := fun _ =>
        okLibs shareLetHook ["101", "1", "1"] },
    { name := "L2 examples: hash-consed netlists are no bigger, three simulations agree; the doubling chain is linear", run := fun _ => do
        -- r1–r4: (nodes hash-consed, nodes naive), then the value simulation and the netlist
        -- simulations (hash-consed, naive). q1: the chain at k = 20 (nodes, adders, builder
        -- work). q2: the chain at k = 3 simulated. q3: the chain without sharing (`let ω`) at
        -- k = 10 (nodes, work, naive nodes). Last: (x + y) * (y + x) has one adder.
        okLibs (← Tests.hdlRead "examples/hdl.wiz") ["((4, 4), ([0, 1, 2, 3, 4, 5], ([0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5])))", "((7, 7), ([250, 251, 252, 253, 254, 255], ([250, 251, 252, 253, 254, 255], [250, 251, 252, 253, 254, 255])))", "((28, 35), ([1, 1, 2, 1, 3, 3], ([1, 1, 2, 1, 3, 3], [1, 1, 2, 1, 3, 3])))", "((8, 9), ([1, 4, 9, 15, 216, 162], ([1, 4, 9, 15, 216, 162], [1, 4, 9, 15, 216, 162])))", "(22, (20, 22))", "([8, 16, 24, 32, 64, 56], [8, 16, 24, 32, 64, 56])", "(11, (2047, 2047))", "4"] },
    { name := "auto-share elaborates an object let to ShareLet.share; an erased or meta let stays a let", run := fun _ =>
        okLibs ("import Hdl.Core\ndef f {r : Hdl.Core.HwTy → Type} [Hdl.Core.Hw r] (x : r (Hdl.Core.HwTy.bits 8)) : r (Hdl.Core.HwTy.bits 8) := let y := Hdl.Core.Hw.add x x; Hdl.Core.Hw.add y y\n" ++
          "def g {r : Hdl.Core.HwTy → Type} [Hdl.Core.Hw r] (x : r (Hdl.Core.HwTy.bits 8)) (k : Nat) : r (Hdl.Core.HwTy.bits 8) := let j := Nat.succ k; Hdl.Core.Hw.lit 8 j\n#erase f\n#erase g")
          ["f := (λr. (λinst✝. (λx. (((((Hdl.Core.ShareLet.share ◾) ◾) ((((instHdlCoreShareLetRARB ◾) #1) ⟨0 8⟩) ⟨0 8⟩)) (((((Hdl.Core.Hw.add ◾) #1) 8) #0) #0)) (λy. (((((Hdl.Core.Hw.add ◾) #2) 8) #0) #0))))))",
           "g := (λr. (λinst✝. (λx. (λk. (let j := (Nat.succ #0); ((((Hdl.Core.Hw.lit ◾) #3) 8) #0))))))"] },
    { name := "traces: a circuit's run along a trace (lib/Trace.wiz); the finite simulation is its prefix", run := fun _ =>
        okLibs ("import Hdl.Core\ndef u8 : Hdl.Core.HwTy := Hdl.Core.HwTy.bits 8\n" ++
          "def ctr : Hdl.Core.Circuit (Hdl.Core.HwTy.bits 1) u8 := Hdl.Core.Circuit.mk u8 (BitVec.ofNat 8 250) (fun s u => Hdl.Core.Hw.pair (Hdl.Core.Hw.add s (Hdl.Core.Hw.lit 8 1)) s)\n" ++
          "def xs : Trace (BitVec 1) := Trace.const (BitVec.ofNat 1 0)\n" ++
          "def t3 : Hdl.Core.Circuit.trace ctr xs 3 = BitVec.ofNat 8 253 := rfl\n" ++
          "def pre (n : Nat) (ys : Trace (BitVec 1)) : Hdl.Core.Circuit.run ctr (Trace.take n ys) = Trace.take n (Hdl.Core.Circuit.trace ctr ys) := Hdl.Core.Circuit.run_take ctr n ys\n" ++
          "#eval Hdl.Core.map BitVec.toNat (Trace.take 8 (Hdl.Core.Circuit.trace ctr xs))\n")
          ["[250, 251, 252, 253, 254, 255, 0, 1]"] },
    { name := "Arty A7 (hdl/src/Hdl/Arty.wiz): pin constraints (XDC) from the board's table, what does not fit, the two devices", run := fun _ => hdlArtyXdc },
    { name := "H14 P1: primitive instances: Verilog of an OSERDESE2/IOBUF/ODDR/OBUF design under a PLL wrapper, refusal without models, buffer models, kind errors", run := fun _ => hdlPrimCheck },
    { name := "H14 P1: yosys synth_xilinx keeps PLLE2_BASE, BUFG, OSERDESE2, IOBUF, ODDR, OBUF (skipped without yosys)", run := fun _ => hdlPrimTools },
    { name := "Xilinx 7-series: yosys synth_xilinx maps two RAMs, a 1024-byte ROM and a multiply to RAMB18E1, RAMB36E1 and DSP48E1 (skipped without yosys)", run := fun _ => hdlArtyTools },
    { name := "optics: deriving Lens on structures and bundles (laws, independence by rfl); a step zoomed into a field, the frame rule", run := fun _ => do
        okLibs (← Tests.hdlRead "examples/hdl-optic.wiz")
          ["([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], Bool.true)"]
        okLibs ("import OpticDerive\nstructure P where\n  x : Nat\n  y : Bool\n  z : Nat\n  deriving Optic.Lens\n" ++
          "structure Q (A : Type) (n : Nat) where\n  a : A\n  b : List A\n  deriving Optic.Lens\n" ++
          -- (t1 is general: the closed `Lens.get … = .true` reduces to `True`, so it
          -- cannot be told from `True.intro`; a variable's projection does not reduce)
          "def t1 (p : P) : Optic.Lens.get P.yL p = p.y := rfl\n" ++
          "def t2 : Optic.Lens.set P.zL (P.mk 1 .true 3) 7 = P.mk 1 .true 7 := rfl\n" ++
          "def t3 : Optic.Lens.Indep P.xL P.zL := P.x_z_indep\n" ++
          "def t4 : Optic.Lens.set (@Q.bL Nat 3) (Q.mk 1 .nil) (.cons 2 .nil) = Q.mk 1 (.cons 2 .nil) := rfl\n" ++
          "def t5 {A : Type} {n : Nat} : Optic.Lens.Lawful (@Q.aL A n) := Q.aL_lawful\n" ++
          "#eval Optic.Lens.get P.zL (Optic.Lens.set P.xL (P.mk 1 .true 3) 9)\n" ++
          -- (the `#check`s pin the statements: deleting or weakening a theorem changes
          -- this list, so the final `#eval` alone cannot keep the case green)
          "#check t1\n#check t2\n#check t3\n#check t4\n#check t5\n")
          ["3",
           "t1 : (p : P) → Optic.Lens.get P Bool P.yL p = p.2.1",
           "t2 : (1, .true, 7, fun fields✝ => ()) = (1, .true, 7, fun fields✝ => ())",
           "t3 : Optic.Lens.Indep P Nat Nat P.xL P.zL",
           "t4 : (1, .cons 2 .nil, fun phantom✝ fields✝ => ()) = (1, .cons 2 .nil, fun phantom✝ fields✝ => ())",
           "t5 : {A : Type} → {n : Nat} → Optic.Lens.Lawful (Q A n) A (Q.aL A n)"] },
    { name := "docs/hardware.md's example: a circuit refines a specification; a temporal property of every run; simulation agrees", run := fun _ => do
        okLibs (← IO.FS.readFile "examples/hardware-tour.wiz") ["([2, 0, 0, 1, 2, 0], Bool.true)"] },
    { name := "memories: RAM with a registered read, ROM, enable and reset; values = netlist; read/write lemmas; misuse reported; Verilog arrays", run := fun _ => do
        okLibs (← Tests.hdlRead "examples/hdl-mem.wiz")
          [
          "([0, 0, 42, 99, 13, 99, 0], Bool.true)",
          "([0, 9, 225, 0, 49], Bool.true)",
          "([0, 0, 0, 0, 42], Bool.true)",
          "[\"a choice between two different memories (a memory can only be written, not chosen)\"]",
          "\"module ram(input clk, input [0:0] we, input [3:0] waddr, input [7:0] wdata, input [3:0] raddr, output [7:0] y);\\n  reg [7:0] q; initial q = 8'd0;\\n  reg [7:0] cells [0:15];\\n  initial begin\\n    cells[0] = 8'd0;\\n    cells[1] = 8'd0;\\n    cells[2] = 8'd0;\\n    cells[3] = 8'd0;\\n    cells[4] = 8'd0;\\n    cells[5] = 8'd0;\\n    cells[6] = 8'd0;\\n    cells[7] = 8'd0;\\n    cells[8] = 8'd0;\\n    cells[9] = 8'd0;\\n    cells[10] = 8'd0;\\n    cells[11] = 8'd0;\\n    cells[12] = 8'd0;\\n    cells[13] = 8'd0;\\n    cells[14] = 8'd0;\\n    cells[15] = 8'd0;\\n  end\\n  wire [7:0] n5 = cells[raddr];\\n  always @(posedge clk) q <= n5;\\n  always @(posedge clk) begin\\n    if (we) cells[waddr] <= wdata;\\n  end\\n  assign y = q;\\nendmodule\\n\""] },
    { name := "memories in Verilog: Icarus replays the RAM's test bench; yosys maps RAM and a 256-word ROM to SB_RAM40_4K (skipped without the tools)", run := fun _ => hdlMemTools },
    { name := "Hdl.Mem: word/byte read-after-write and no-alias laws, every byte-strobe mask, one- and two-cycle RAMs, values = netlist", run := fun _ => do
        okLibs (← Tests.hdlRead "examples/hdl-mem-laws.wiz")
          [
          "[Bool.true, Bool.true, Bool.true, Bool.true, Bool.true, Bool.true, Bool.true, Bool.true, Bool.true]"] },
    { name := "Hdl.Bus.ramWC: wait timeline, read-after-write for every 8/16/32-bit strobe, no alias, no bypass, byte addressing; values = netlist", run := fun _ => do
        cRunLibs (← Tests.hdlRead "examples/hdl-ramwc.wiz")
          ("wait timeline 0 0 1 1 2 0 0\n" ++
           "masked read-after-write 8/16/32: yes yes yes\n" ++
           "no alias 8/16/32: yes yes yes\n" ++
           "write answer rvalid 0, data 0 (no bypass; the write is visible to the next read)\n" ++
           "byte addressing shift=2 yes\n" ++
           "value = simulate = simFast yes\n" ++
           "well formed yes\n") },
    { name := "Hdl.Crc.protoC: line-framed CRC service (one outstanding line), host model, ready/drop laws, values = netlist", run := fun _ => do
        cRunLibs (← Tests.hdlRead "examples/hdl-crc-link.wiz")
          ("replies 70 52 10 52 53 10, host model yes, lines 2\n" ++
           "early newline dropped yes, lines 2\n" ++
           "ready = not valid yes\n" ++
           "value = simulate = simFast yes\n" ++
           "well formed yes\n") },
    { name := "bits: one-bit laws by case split (Hdl.Bits); control logic written with gates proved with symbolic inputs; the Boolean bridge", run := fun _ => do
        -- (the `#check`s name the proofs the case is about: deleting or weakening one
        -- changes this message list, so the final `#eval` alone cannot keep it green)
        okLibs ((← Tests.hdlRead "examples/hdl-bits.wiz") ++
          "\n#check stall_out\n#check stall_halt\n#check stall_is_mux\n")
          ["1",
           "stall_out : (tx : BitVec 1) → (rx : BitVec 1) → stall Hdl.Core.HwTy.El instHdlCoreHwHdlCoreHwTyEl Hdl.Bits.Bit.one tx Hdl.Bits.Bit.zero rx Hdl.Bits.Bit.zero = ~~~tx",
           "stall_halt : (o : BitVec 1) → (t : BitVec 1) → (i : BitVec 1) → (f : BitVec 1) → stall Hdl.Core.HwTy.El instHdlCoreHwHdlCoreHwTyEl o t i f Hdl.Bits.Bit.one = Hdl.Bits.Bit.one",
           "stall_is_mux : (o : BitVec 1) → (t : BitVec 1) → (i : BitVec 1) → (f : BitVec 1) → (h : BitVec 1) → stall Hdl.Core.HwTy.El instHdlCoreHwHdlCoreHwTyEl o t i f h = stallMux o t i f h"] },
    { name := "Verilog: declarations before use (regs, wires, then the updates), sized initial values", run := fun _ =>
        okLibs (hdlVerilogSrc ++ "#eval v1\n")
          ["\"module counter(input clk, input [0:0] x, output [7:0] y);\\n  reg [7:0] r; initial r = 8'd250;\\n  wire [7:0] n3 = r + 8'd1;\\n  always @(posedge clk) r <= n3;\\n  assign y = r;\\nendmodule\\n\""] },
    { name := "C1: clock domains: a clk2 circuit emits input clk2 and posedge clk2; Hw.clockOf drives a primitive", run := fun _ => do
        -- `n2.clocks` is the named domain; its Verilog names the port and the always block
        -- after it; an ODDR clocked by `Hw.clockOf d2` connects `.C(clk2)`.
        okLibs ("import Hdl.Core\nimport Hdl.Prim\n" ++
          "def u8 : Hdl.Core.HwTy := Hdl.Core.HwTy.bits 8\n" ++
          "def c1 : Hdl.Core.Circuit (Hdl.Core.HwTy.bits 1) u8 := Hdl.Core.Circuit.mk u8 (BitVec.ofNat 8 250) (fun s u => Hdl.Core.Hw.pair (Hdl.Core.Hw.add s (Hdl.Core.Hw.lit 8 1)) s)\n" ++
          "def d2 : Hdl.Core.ClockDomain := Hdl.Core.ClockDomain.named \"clk2\"\n" ++
          "def n2 : Hdl.Core.Netlist := Hdl.Core.Circuit.netlistIn d2 \"dom2\" c1\n" ++
          "#eval Hdl.Core.map (fun (d : Hdl.Core.ClockDomain) => (d.name, d.periodPs)) n2.clocks\n" ++
          "#eval Hdl.Core.Verilog.emit n2\n" ++
          "def oddrP : Hdl.Core.Prim (Hdl.Core.HwTy.prod Hdl.Core.HwTy.clock (Hdl.Core.HwTy.prod Hdl.Core.HwTy.bit Hdl.Core.HwTy.bit)) Hdl.Core.HwTy.bit :=\n" ++
          "  Hdl.Prim.Core.Prim.decl \"ODDR\" .nil (.cons \"C\" (.cons \"D1\" (.cons \"D2\" .nil))) (.cons \"Q\" .nil) .none\n" ++
          "def primC : Hdl.Core.Circuit (Hdl.Core.HwTy.bits 8) Hdl.Core.HwTy.bit :=\n" ++
          "  Hdl.Core.Circuit.mk (Hdl.Core.HwTy.bits 8) (BitVec.ofNat 8 0)\n" ++
          "    (fun s x => Hdl.Core.Hw.pair s (Hdl.Core.Hw.prim oddrP (Hdl.Core.Hw.pair (Hdl.Core.Hw.clockOf d2) (Hdl.Core.Hw.pair (Hdl.Core.Hw.lit 1 0) (Hdl.Core.Hw.lit 1 1)))))\n" ++
          "#eval Hdl.Core.Verilog.emit (Hdl.Core.Circuit.netlistIn d2 \"dom3\" primC)\n")
          ["[(\"clk2\", 0)]",
           "\"module dom2(input clk2, input [0:0] x, output [7:0] y);\\n  reg [7:0] r; initial r = 8'd250;\\n  wire [7:0] n3 = r + 8'd1;\\n  always @(posedge clk2) r <= n3;\\n  assign y = r;\\nendmodule\\n\"",
           "\"module dom3(input clk2, input [7:0] x, output [0:0] y);\\n  reg [7:0] r; initial r = 8'd0;\\n  wire [0:0] n6;\\n  ODDR u5 (.C(clk2), .D1(1'd0), .D2(1'd1), .Q(n6));\\n  always @(posedge clk2) r <= r;\\n  assign y = n6;\\nendmodule\\n\""] },
    { name := "C2/C3: clock domains: a synchronised crossing accepted, an unsynchronised one rejected; Multi parts and wires; Clocking.domains; XDC/PCF periods; BUFG output domain; runners refuse two clocks", run := fun _ => do
        -- hdl/examples/hdl-cdc.wiz: the C2 raw-netlist checks (a two-domain top with and without
        -- Cdc.sync2, the sync clocked by its own source domain, a clock input used as data,
        -- a one-domain circuit, a circuit that tries to smuggle a second domain in), then
        -- C3: the same design as two Multi parts with a link (rejected) and Cdc.wire
        -- (accepted), its core and PLL-wrapper Verilog, a pin-sourced second clock, XDC and
        -- PCF constraints from ClockDomain.periodPs, a BUFG output as a synchroniser's
        -- clock (Prim.withOutDom), and the multi-clock simulation refusal
        okLibs (← Tests.hdlRead "examples/hdl-cdc.wiz")
          [
          "[]",
          "\"module cross(input clk, input clk2, output [0:0] y);\\n  reg [0:0] r; initial r = 1'd0;\\n  reg [0:0] s; initial s = 1'd0;\\n  wire [0:0] n3;\\n  wiz_sync2 u2 (.clk(clk2), .d(r), .q(n3));\\n  always @(posedge clk) r <= r;\\n  always @(posedge clk2) s <= n3;\\n  assign y = s;\\nendmodule\\n\"",
          "[\"a clk signal (register r) is used by clk2 logic (register s): no synchroniser\"]",
          "[\"a clk signal (register r) is used by clk2 logic (register s): no synchroniser\"]",
          "[\"synchroniser wiz_sync2 (node 2): its data is in its clock's own domain clk, not another one\", \"a clk signal (wiz_sync2.q) is used by clk2 logic (register s): no synchroniser\"]",
          "[\"a clock (input ck) is used as data by register r\"]",
          "[]",
          "[]",
          "\"module counter(input clk, output [7:0] y);\\n  reg [7:0] r; initial r = 8'd0;\\n  wire [7:0] n3 = r + 8'd1;\\n  always @(posedge clk) r <= n3;\\n  assign y = r;\\nendmodule\\n\"",
          "[\"a clk2 signal (wiz_sync2.q) is used by clk logic (register r): no synchroniser\", \"the clock net at node 2 is on clock domain clk2, which the netlist does not declare (clk)\"]",
          "Except.error \"simulation refused: 2 clock domains (clk, clk2): multi-clock simulation needs an event schedule; wiz_sync2 (node 2) has no behavioural model\"",
          "[\"a clk signal (register tx_r) is used by clk2 logic (register rx_r): no synchroniser\"]",
          "[]",
          "\"module cross(input clk, input clk2, input [0:0] go, output [0:0] q);\\n  reg [0:0] tx_r; initial tx_r = 1'd0;\\n  reg [0:0] rx_r; initial rx_r = 1'd0;\\n  wire [0:0] n4;\\n  wiz_sync2 u3 (.clk(clk2), .d(tx_r), .q(n4));\\n  always @(posedge clk) tx_r <= go;\\n  always @(posedge clk2) rx_r <= n4;\\n  assign q = rx_r;\\nendmodule\\n\"",
          "\"module cross_core(input clk, input clk2, input [0:0] go, output [0:0] q);\\n  reg [0:0] tx_r; initial tx_r = 1'd0;\\n  reg [0:0] rx_r; initial rx_r = 1'd0;\\n  wire [0:0] n4;\\n  wiz_sync2 u3 (.clk(clk2), .d(tx_r), .q(n4));\\n  always @(posedge clk) tx_r <= go;\\n  always @(posedge clk2) rx_r <= n4;\\n  assign q = rx_r;\\nendmodule\\nmodule cross(input clk, input [0:0] go, output [0:0] q);\\n  wire ck_CLKFBOUT;\\n  wire ck_CLKOUT0;\\n  wire ck_CLKOUT1;\\n  PLLE2_BASE #(.CLKIN1_PERIOD(10.0), .CLKFBOUT_MULT(8), .DIVCLK_DIVIDE(1), .CLKOUT0_DIVIDE(8), .CLKOUT0_PHASE(0.0), .CLKOUT1_DIVIDE(2), .CLKOUT1_PHASE(0.0)) clocking (.CLKIN1(clk), .RST(1'b0), .PWRDWN(1'b0), .CLKFBOUT(ck_CLKFBOUT), .CLKFBIN(ck_CLKFBOUT), .CLKOUT0(ck_CLKOUT0), .CLKOUT1(ck_CLKOUT1));\\n  wire ck_CLKOUT0_g;\\n  BUFG bufg_CLKOUT0 (.I(ck_CLKOUT0), .O(ck_CLKOUT0_g));\\n  wire ck_CLKOUT1_g;\\n  BUFG bufg_CLKOUT1 (.I(ck_CLKOUT1), .O(ck_CLKOUT1_g));\\n  cross_core core (.clk(ck_CLKOUT0_g), .clk2(ck_CLKOUT1_g), .go(go), .q(q));\\nendmodule\\n\"",
          "\"module cross_core(input clk, input clk2, input [0:0] go, output [0:0] q);\\n  reg [0:0] tx_r; initial tx_r = 1'd0;\\n  reg [0:0] rx_r; initial rx_r = 1'd0;\\n  wire [0:0] n4;\\n  wiz_sync2 u3 (.clk(clk2), .d(tx_r), .q(n4));\\n  always @(posedge clk) tx_r <= go;\\n  always @(posedge clk2) rx_r <= n4;\\n  assign q = rx_r;\\nendmodule\\nmodule cross(input clk, input [0:0] go, input clk2, output [0:0] q);\\n  wire ck_CLKFBOUT;\\n  wire ck_CLKOUT0;\\n  PLLE2_BASE clocking (.CLKIN1(clk), .CLKFBOUT(ck_CLKFBOUT), .CLKFBIN(ck_CLKFBOUT), .CLKOUT0(ck_CLKOUT0));\\n  wire ck_CLKOUT0_g;\\n  BUFG bufg_CLKOUT0 (.I(ck_CLKOUT0), .O(ck_CLKOUT0_g));\\n  cross_core core (.clk(ck_CLKOUT0_g), .clk2(clk2), .go(go), .q(q));\\nendmodule\\n\"",
          "\"set_property -dict { PACKAGE_PIN E3 IOSTANDARD LVCMOS33 } [get_ports {clk}]\\ncreate_clock -period 10.000 [get_ports {clk}]\\ncreate_clock -period 2.500 [get_ports {clk2}]\\nset_property -dict { PACKAGE_PIN F3 IOSTANDARD LVCMOS33 } [get_ports {clk2}]\\nset_property -dict { PACKAGE_PIN D9 IOSTANDARD LVCMOS33 } [get_ports {go}]\\nset_property -dict { PACKAGE_PIN D10 IOSTANDARD LVCMOS33 } [get_ports {q}]\\n\"",
          "[]",
          "\"set_io clk 21\\nset_io go 1\\nset_io q 2\\nset_frequency clk 100\\nset_frequency clk2 400\\n\"",
          "[\"synchroniser wiz_sync2 (node 5): its data is in its clock's own domain clk2, not another one\"]",
          "[]",
          "\"module cross(input clk, input clk2, input [0:0] go, output [0:0] q);\\n  reg [0:0] tx_r; initial tx_r = 1'd0;\\n  reg [0:0] rx_r; initial rx_r = 1'd0;\\n  wire [0:0] n4;\\n  wire [0:0] n6;\\n  BUFG u3 (.I(clk2), .O(n4));\\n  wiz_sync2 u5 (.clk(n4), .d(tx_r), .q(n6));\\n  always @(posedge clk) tx_r <= go;\\n  always @(posedge clk2) rx_r <= n6;\\n  assign q = rx_r;\\nendmodule\\n\"",
          "Except.error \"simulation refused: 2 clock domains (clk, clk2): multi-clock simulation needs an event schedule; wiz_sync2 (node 3) has no behavioural model\""] },
    { name := "S1: bundles, composition, reset and enable at random cycles; netlist simulation = values; names, test bench, PCF, VCD", run := fun _ => do
        -- t1–t6: (agreement of the netlist simulations with `Circuit.run`, the netlist size
        -- and the outputs) for the bundled counter, a delay chain, `par`, a feedback loop,
        -- two instances, and reset and enable driven at random cycles; then the counter's
        -- Verilog (named ports and registers, `if (rst) … else if (en)`), pin constraints,
        -- the problems of a bad pin list, a waveform, and the sizes of a list of designs
        okLibs (← Tests.hdlRead "examples/hdl-compose.wiz")
          [
          "(Bool.true, [17, 0, 0, 0, 0, 2, 4, 6, 8, 8, 10, 10, 10, 12, 14, 14, 14, 16, 19, 16, 14, 12, 12, 12, 12, 10, 8, 6, 6, 4, 2])",
          "(Bool.true, [5, 9, 7, 0, 0, 140, 173, 172, 30, 11, 226, 250, 211])",
          "(Bool.true, [9, 2389, 1798, 150, 40, 17709, 24795, 35041, 43032])",
          "(Bool.true, [4, 1, 1, 26, 128, 123, 250, 41, 185])",
          "(Bool.true, [29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])",
          "(Bool.true, [19, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])",
          "\"module counter(input clk, input [0:0] rst, input [0:0] en, input [0:0] go, output [3:0] leds, output [0:0] top);\\n  reg [3:0] count; initial count = 4'd0;\\n  reg [0:0] up; initial up = 1'd1;\\n  wire [3:0] n6 = count + 4'd1;\\n  wire [3:0] n7 = count - 4'd1;\\n  wire [3:0] n8 = up ? n6 : n7;\\n  wire [3:0] next = go ? n8 : count;\\n  wire [0:0] n11 = next == 4'd9;\\n  wire [0:0] n13 = next == 4'd0;\\n  wire [0:0] n16 = n13 ? 1'd1 : up;\\n  wire [0:0] n17 = n11 ? 1'd0 : n16;\\n  wire [0:0] n18 = count == 4'd9;\\n  always @(posedge clk) if (rst) count <= 4'd0; else if (en) count <= next;\\n  always @(posedge clk) if (rst) up <= 1'd1; else if (en) up <= n17;\\n  assign leds = count;\\n  assign top = n18;\\nendmodule\\n\"",
          "\"set_io clk 21\\nset_io rst 1\\nset_io en 2\\nset_io go 3\\nset_io leds[0] 99\\nset_io leds[1] 98\\nset_io leds[2] 97\\nset_io leds[3] 96\\nset_io top 95\\nset_frequency clk 100\\n\"",
          "[\"no pin for port rst\", \"no pin for port en\", \"port leds has 4 bits, one pin given\", \"no pin for port top\", \"pin for no port: led\"]",
          "\"$timescale 1ns $end\\n$scope module counter $end\\n$var wire 1 ! clk $end\\n$var wire 1 \\\" go $end\\n$var wire 4 # leds $end\\n$var wire 1 $ top $end\\n$var wire 4 % count $end\\n$var wire 1 & up $end\\n$upscope $end\\n$enddefinitions $end\\n#0\\n0!\\n0\\\"\\nb0000 #\\n0$\\nb0000 %\\n1&\\n#1\\n1!\\n#2\\n0!\\n#3\\n1!\\n#4\\n0!\\n#5\\n1!\\n#6\\n0!\\n1\\\"\\n#7\\n1!\\n#8\\n\"",
          "[17, 5, 4]"] },
    { name := "traces: refinement and case-analysis tools (Trace.Mealy.follows, Trace.Mealy.seq, Trace.Nat.All, Trace.Bool.forall9, simulatesInv)", run := fun _ =>
        okLibs ("import Trace\nimport Deriving\n" ++
          "def cnt : Trace.Mealy Nat Bool Nat := fun (s : Nat) (b : Bool) => (match b with | .true => Nat.succ s | .false => s, s)\n" ++
          "def up : Trace Bool := Trace.const .true\n" ++
          "def steps : Trace.Nat.All (fun (k : Nat) => (cnt k .true).1 = Nat.succ k) 3 := Logic.And.intro (Logic.And.intro (Logic.And.intro Logic.True.intro rfl) rfl) rfl\n" ++
          "def run3 (t : Nat) (h0 : Trace.Mealy.stateAt cnt 0 up t = 0) : Trace.Mealy.stateAt cnt 0 up (Nat.add 3 t) = 3 :=\n" ++
          "  Trace.Mealy.follows cnt 0 up (fun (k : Nat) => k) t 3 h0 (fun (k : Nat) (hk : Nat.lt k 3 = .true) => Trace.Nat.all_spec (fun (j : Nat) => (cnt j .true).1 = Nat.succ j) 3 steps k hk) 3 rfl\n" ++
          "def lem (a b c d e f g i j : Bool) : Bool.or a (Bool.not a) = .true :=\n" ++
          "  Trace.Bool.forall9 (fun (a b c d e f g i j : Bool) => Bool.or a (Bool.not a)) (refl Bool.true) a b c d e f g i j\n" ++
          "def acc : Trace.Mealy Nat Nat Nat := fun (s x : Nat) => (Nat.add s x, s)\n" ++
          "def two (t : Nat) : Trace.Mealy.outAt (Trace.Mealy.seq cnt acc) (0, 0) up t = Trace.Mealy.outAt acc 0 (Trace.Mealy.outAt cnt 0 up) t :=\n" ++
          "  Trace.Mealy.seq_outAt cnt acc 0 0 up t\n" ++
          "def evenInv (s : Nat) : Prop := True\n" ++
          "def same (t : Nat) : Trace.Mealy.stateAt cnt 0 (Trace.map (fun (b : Bool) => b) up) t = Trace.Mealy.stateAt cnt 0 up t :=\n" ++
          "  Trace.Mealy.simulatesInv cnt cnt (fun (s : Nat) => s) (fun (b : Bool) => b) (fun (o : Nat) => o) evenInv\n" ++
          "    (fun (s : Nat) (b : Bool) (h : evenInv s) => Logic.True.intro) (fun (s : Nat) (b : Bool) (h : evenInv s) => refl (cnt s b)) 0 Logic.True.intro up t\n" ++
          "#eval Trace.Mealy.stateAt (Trace.Mealy.seq cnt acc) (0, 0) up 4\n")
          ["(4, 6)"] },
    { name := "H14 T: temporal properties (UART idle-high and delivery for ever, valid/ready refinement, stability, liveness)", run := fun _ => do
        okLibs (← Tests.hdlRead "examples/hdl-temporal.wiz") },
    { name := "H14 T: temporal notation □ ◇ ○ ~> |-> |=>, printed back; `|=>` leaves `fun`/`match` alone (13o)", run := fun _ => do
        okLibs ("import Hdl.Temporal\n" ++
          "def p (a b : Temporal.TL Nat) : Temporal.TL Nat := □ (a ~> ◇ b)\n#check p\n#check fun (a b : Temporal.TL Nat) => Temporal.TL.always (Temporal.TL.leadsTo a (Temporal.TL.eventually b))\n" ++
          "#check fun (a b : Temporal.TL Nat) => a |-> ○ b\n#check fun (a b : Temporal.TL Nat) => a |=> b |-> a\n" ++
          "def q (n : Nat) : Nat := match n with\n  |.zero=>1\n  | .succ k => k\ndef r : Nat → Nat := fun x=>x\n#eval q 0")
          ["p : Temporal.TL Nat → Temporal.TL Nat → Temporal.TL Nat", "fun a b => □ (a ~> ◇ b) : Temporal.TL Nat → Temporal.TL Nat → Temporal.TL Nat",
           "fun a b => a |-> ○ b : Temporal.TL Nat → Temporal.TL Nat → Temporal.TL Nat", "fun a b => a |=> b |-> a : Temporal.TL Nat → Temporal.TL Nat → Temporal.TL Nat", "1"] },
    { name := "Hdl.Formal: the ifdef FORMAL harness (monitors, $past/$stable/anyconst, reset assumption, .sby) is emitted verbatim", run := fun _ => do
        let texts ← hdlFormalTexts
        -- the harness is inside the ifdef and the non-formal module is Verilog.emit's:
        -- check the structure, the monitor names and the generated job files
        let q := hdlUnq texts[0]!
        let p := hdlUnq texts[1]!
        let b := hdlUnq texts[2]!
        -- the golden: the module plus the whole harness, byte for byte
        checkEq
          "module queue(input clk, input [0:0] rst, input [0:0] in_valid, input [7:0] in_data, input [0:0] out_ready, output [0:0] out_valid, output [7:0] out_data, output [0:0] in_ready);\n  reg [0:0] full; initial full = 1'd0;\n  reg [7:0] data; initial data = 8'd0;\n  wire [0:0] n6 = ~full;\n  wire [0:0] n7 = out_ready | n6;\n  wire [0:0] n8 = in_valid & n7;\n  wire [0:0] n9 = ~out_ready;\n  wire [0:0] n10 = full & n9;\n  wire [0:0] n11 = n8 | n10;\n  wire [7:0] n12 = n8 ? in_data : data;\n  always @(posedge clk) if (rst) full <= 1'd0; else full <= n11;\n  always @(posedge clk) if (rst) data <= 8'd0; else data <= n12;\n  assign out_valid = full;\n  assign out_data = data;\n  assign in_ready = n7;\n\n`ifdef FORMAL\n  // Hdl.Formal harness: 5 monitor(s) on posedge clk, history depth 2.\n  reg [1:0] f_cycle = 2'd0;\n  always @(posedge clk) if (f_cycle != 2'd2) f_cycle <= f_cycle + 2'd1;\n  (* anyconst *) reg [7:0] f_k;\n  // reset is asserted in the first cycle and not again: the environment the\n  // properties are stated for (a design that needs a longer reset says so).\n  initial assume (rst);\n  always @(posedge clk) if (f_cycle >= 1'd1) assume (~rst);\n  // [ready] always\n  always @(posedge clk) if (f_cycle >= 1'd1) assert (((~(out_valid) | (in_ready == out_ready))));\n  // [stability] impliesNext\n  always @(posedge clk) if (f_cycle >= 2'd2) assert (!$past((out_valid & ~(out_ready))) || ($stable(out_data)));\n  // [accepted] impliesNext\n  always @(posedge clk) if (f_cycle >= 2'd2) assert (!$past((in_valid & in_ready)) || ((out_valid & (out_data == $past(in_data, 1)))));\n  // [anyconst] impliesNext\n  always @(posedge clk) if (f_cycle >= 2'd2) assert (!$past(((in_valid & in_ready) & (in_data == f_k))) || ((out_data == f_k)));\n  // [transfer] cover\n  always @(posedge clk) if (f_cycle >= 1'd1) cover (((in_valid & in_ready)));\n`endif\nendmodule\n"
          q
        for (what, v) in [("queue", q), ("queue_prove", p), ("queue_bug", b)] do
          unless (v.splitOn "`ifdef FORMAL").length > 1 do
            throw (IO.userError s!"{what}.v has no ifdef FORMAL harness:\n{v}")
          unless (v.splitOn "`endif").length > 1 do
            throw (IO.userError s!"{what}.v does not close the ifdef:\n{v}")
        for frag in ["// Hdl.Formal harness: 5 monitor(s) on posedge clk, history depth 2.",
            "(* anyconst *) reg [7:0] f_k;", "initial assume (rst);",
            "always @(posedge clk) if (f_cycle >= 1'd1) assume (~rst);",
            "// [stability] impliesNext",
            "assert (!$past((out_valid & ~(out_ready))) || ($stable(out_data)));",
            "// [anyconst] impliesNext",
            "$past(((in_valid & in_ready) & (in_data == f_k)))",
            "// [transfer] cover", "cover (((in_valid & in_ready)));"] do
          unless (q.splitOn frag).length > 1 do
            throw (IO.userError s!"missing from queue.v: {frag}\n{q}")
        unless (p.splitOn "// Hdl.Formal harness: 1 monitor(s) on posedge clk, history depth 1.").length > 1 do
          throw (IO.userError s!"queue_prove.v has the wrong harness:\n{p}")
        unless (p.splitOn "// [stability]").length == 1 do
          throw (IO.userError s!"queue_prove.v should only have the ready monitor:\n{p}")
        checkEq
          "[options]\nmode bmc\ndepth 8\n\n[engines]\nsmtbmc\n\n[script]\nread -formal queue.v\nprep -top queue\n\n[files]\nqueue.v\n"
          (hdlUnq texts[3]!)
        checkEq
          "[options]\nmode prove\ndepth 4\n\n[engines]\nsmtbmc\n\n[script]\nread -formal queue_prove.v\nprep -top queue_prove\n\n[files]\nqueue_prove.v\n"
          (hdlUnq texts[4]!)
        -- the unsuffixed text is exactly Verilog.emit's: remove everything from the ifdef on
        let before := (q.splitOn "`ifdef FORMAL")[0]!
        unless (before.splitOn "module queue(").length > 1 && (before.splitOn "endmodule").length == 1 do
          throw (IO.userError s!"the non-formal prefix of queue.v is not Verilog.emit's:\n{before}") },
    { name := "Hdl.Formal: yosys-smtbmc proves the correct harness and finds the wrong RTL (skipped without yosys, yosys-smtbmc or z3)", run := fun _ => hdlFormalTools },
    { name := "Verilog: Icarus Verilog accepts the emitted modules (skipped without iverilog on PATH)", run := fun _ => do
        let found ← (do let o ← IO.Process.output { cmd := "iverilog", args := #["-V"] }; pure (o.exitCode == 0)) <|> pure false
        unless found do skipMissing "no iverilog"; return
        let s := runFrontend (R := ZeroOneMany) (hdlVerilogSrc ++ "#eval v1\n#eval v2\n#eval v3\n")
          { trustedModule := Tests.libModule, loader := ← libLoader }
        let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render ""
        unless errs.isEmpty do throw (IO.userError s!"unexpected errors: {errs}")
        IO.FS.withTempDir fun dir => do
          for m in s.messages.toList, i in [0:3] do
            -- the message is the string as `#eval` prints it: quoted, newlines escaped
            let text := ((m.text.drop 1).dropRight 1).replace "\\n" "\n"
            let file := dir / s!"m{i}.v"
            IO.FS.writeFile file text
            let o ← IO.Process.output { cmd := "iverilog", args := #["-g2005", "-o", (dir / "out.vvp").toString, file.toString] }
            unless o.exitCode == 0 do throw (IO.userError s!"iverilog rejects module {i}:\n{o.stderr}\n{text}")
        -- the composed circuits, and the generated test bench replaying the counter with
        -- reset and enable at random cycles against its value simulation
        let src ← Tests.hdlRead "examples/hdl-compose.wiz"
        let s := runFrontend (R := ZeroOneMany) (src ++ "\n#eval vCounter\n#eval vTwo\n#eval vPipe\n#eval tbCounter\n#eval vecCounter\n")
          { trustedModule := Tests.libModule, loader := ← libLoader }
        let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render ""
        unless errs.isEmpty do throw (IO.userError s!"unexpected errors: {errs}")
        let texts := (s.messages.toList.map (·.text)).drop 11
        let unq (t : String) : String := ((t.drop 1).dropRight 1).replace "\\n" "\n" |>.replace "\\\"" "\""
        IO.FS.withTempDir fun dir => do
          let names := ["counter.v", "two.v", "pipe.v", "tb.v", "counter.vec"]
          for t in texts, nm in names do IO.FS.writeFile (dir / nm) (unq t)
          for nm in ["two.v", "pipe.v"] do
            let o ← IO.Process.output { cmd := "iverilog", args := #["-g2005", "-o", (dir / "x.vvp").toString, (dir / nm).toString] }
            unless o.exitCode == 0 do throw (IO.userError s!"iverilog rejects {nm}:\n{o.stderr}")
          let o ← IO.Process.output { cmd := "iverilog", args := #["-g2005", "-o", (dir / "tb.vvp").toString, (dir / "tb.v").toString, (dir / "counter.v").toString], cwd := dir }
          unless o.exitCode == 0 do throw (IO.userError s!"iverilog rejects the test bench:\n{o.stderr}")
          let r ← IO.Process.output { cmd := "vvp", args := #["-n", (dir / "tb.vvp").toString], cwd := dir }
          unless (r.stdout.splitOn "PASS counter: 60 cycles").length > 1 do
            throw (IO.userError s!"test bench: {r.stdout}{r.stderr}")
        -- (H14 S4) the shifts by a signal and the signed comparisons: Icarus Verilog
        -- replays their value simulations
        let src ← Tests.hdlRead "examples/hdl-gaps.wiz"
        let s := runFrontend (R := ZeroOneMany) (src ++ "\n#eval vShift\n#eval tbShift\n#eval vecShift\n#eval vCmp\n#eval tbCmp\n#eval vecCmp\n")
          { trustedModule := Tests.libModule, loader := ← libLoader }
        let errs := (s.messages.filter (·.severity == .error)).map fun m => m.render ""
        unless errs.isEmpty do throw (IO.userError s!"unexpected errors: {errs}")
        let all := s.messages.toList.map (·.text)
        let texts := all.drop (all.length - 6)
        IO.FS.withTempDir fun dir => do
          let names := ["shifts.v", "tbs.v", "shifts.vec", "cmps.v", "tbc.v", "cmps.vec"]
          for t in texts, nm in names do IO.FS.writeFile (dir / nm) (unq t)
          for (tb, m, pass) in [("tbs.v", "shifts.v", "PASS shifts: 200 cycles"), ("tbc.v", "cmps.v", "PASS cmps: 200 cycles")] do
            let o ← IO.Process.output { cmd := "iverilog", args := #["-g2005", "-o", (dir / "t.vvp").toString, (dir / tb).toString, (dir / m).toString], cwd := dir }
            unless o.exitCode == 0 do throw (IO.userError s!"iverilog rejects {m}:\n{o.stderr}")
            let r ← IO.Process.output { cmd := "vvp", args := #["-n", (dir / "t.vvp").toString], cwd := dir }
            unless (r.stdout.splitOn pass).length > 1 do
              throw (IO.userError s!"test bench {m}: {r.stdout}{r.stderr}") },
    { name := "Netlist simulation theorem (Hdl.Netlist): a synthesised one-bit delay satisfies Circuit.Simulates by rfl; Netlist.simulate = Circuit.run", run := fun _ => do
        -- hdl/examples/hdl-sim-theorem.wiz: a one-bit delay built with Circuit.netlist; the
        -- relation's oneClock/memFree/initOk/stepOk are discharged by kernel evaluation,
        -- the theorem is applied to a four-cycle trace, and both simulations agree
        okLibs (← Tests.hdlRead "examples/hdl-sim-theorem.wiz")
          [
          "[[0], [1], [0], [1]]",
          "[[0], [1], [0], [1]]",
          ".true"] },
    { name := "fast netlist simulation (Hdl.Sim, compiled): = Netlist.simulate = Circuit.run, cycle for cycle; not well formed falls back", run := fun _ => do
        -- hdl/examples/hdl-sim.wiz: every netlist operation (shifts by a signal too), 70-bit widths, reset and enable, a
        -- table tree, composition, memories (two write ports, read-during-write, a ROM,
        -- out-of-range addresses); 3000 random cycles each, hash-consed and naive netlists
        cRunLibs (← Tests.hdlRead "examples/hdl-sim.wiz")
          ("alu: yes, 3000 cycles, well formed yes, checksum 840993931\n" ++
           "alu with reset and enable: yes, 3000 cycles, well formed yes, checksum 86608463\n" ++
           "piped: yes, 3000 cycles, well formed yes, checksum 623585979\n" ++
           "memories: yes, 3000 cycles, well formed yes, checksum 380888474\n" ++
           "memories, raw out-of-range values: simFast = simulate: yes\n" ++
           "shifter: yes, 3000 cycles, well formed yes, checksum 331396695\n" ++
           "not well formed: yes, simFast = simulate: yes\n") },
    { name := "H14 S5: pipeline arrows (Pipe/Flow): latency, identity/associativity laws, throughput, stalls, reset; values = netlist; notation round-trip", run := fun _ => do
        okLibs (← Tests.hdlRead "examples/hdl-pipe.wiz")
          [
          "(1, (2, 3))",
          "[0, 254, 254, 13, 18, 23, 28, 33, 38]",
          ".true",
          "fun p q => p |>> q : Pipe B8 B8 → Pipe B8 B8 → Pipe B8 B8",
          "fun p q => p *** q : Pipe B8 B8 → Pipe B8 B8 → Pipe (.prod B8 B8) (.prod B8 B8)",
          "fun p q => p &> q : Pipe B8 B8 → Pipe B8 B8 → Pipe B8 (.prod B8 B8)",
          "fun p i => Hdl.Pipe.loop B8 B8 B8 p i : Pipe (.prod B8 B8) (.prod B8 B8) → Hdl.Core.HwTy.El B8 → Pipe B8 B8",
          "([0, 0, 0, 1, 1, 1, 1, 1, 1], [0, 254, 254, 63, 68, 73, 78, 83, 88])",
          "([0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 254, 254, 13, 13, 13, 18, 23, 28, 33, 38, 43])",
          "[13, 18, 23, 28, 33, 38, 43]",
          ".true",
          "[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]",
          "[(0, (0, 1)), (0, (0, 1)), (0, (0, 1)), (254, (0, 1)), (254, (0, 1)), (163, (1, 1))]"] },
    { name := "H14 S5: yosys check -assert on the data-path and flow pipeline Verilog (skipped without yosys)", run := fun _ => hdlPipeTools },
    { name := "H14 S5: simFast = Circuit.run = netlist for the pipelines (compiled; skipped without a C toolchain)", run := fun _ => do
        let has (c : String) : IO Bool := (do let o ← IO.Process.output { cmd := c, args := #["--version"] }; pure (o.exitCode == 0)) <|> pure false
        unless (← has "cc") do skipMissing "no cc"; return
        cRunLibs (← Tests.hdlRead "examples/hdl-pipe.wiz")
          "alu3: simFast = run = netlist: yes\nflow3: simFast = run = netlist: yes\n" },
    { name := "L3: signals — sized `mapS`, the counter through `Hdl.Signal.fix`, the baud generator, and `+`/`if` at a size (hdl/examples/hdl-l3.wiz)", run := fun _ => do
        -- lane L3 of the Clash HDL plan on lane L2: the applied former `(Signal d A)^i`
        -- and its one size bump `registerS`; a numeral at a size; `+`/`if` at size ∞ on
        -- `Hdl.Signal.Sig`; and the sized surface (`mapS`, `Hdl.Signal.fix`, the Clash counter
        -- and baud generator) compiled to `scofix`.
        okLibs (← Tests.hdlRead "examples/hdl-l3.wiz")
          ["[(3, 0), (3, 0), (3, 0)]",
           "[(0, 1), (0, 1)]",
           "[(2, 0), (2, 0)]",
           "[251, 251, 251, 251, 251]",
           "[7, 7, 7]",
           "[5, 5, 5]",
           "[3, 3, 3]",
           "[251, 251, 251]",
           "[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]",
           "[0, 0, 0, 1, 0, 0, 0, 1, 0, 0]"] }
  ]

builtin_initialize registerGroup hdlGroup

end Tests.Elab
