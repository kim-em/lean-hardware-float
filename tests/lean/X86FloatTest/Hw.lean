import X86FloatTest.Hex

/-! Interface to the hardware driver `tests/hw` (built to `.lake/hw/x86float-hw`). -/
namespace X86FloatTest

/-- One driver command: `op mxcsr a b c`. -/
structure HwCmd where
  op : String
  mxcsr : UInt32
  a : UInt64
  b : UInt64
  c : UInt64
deriving Repr, Inhabited

/-- One driver result. `ok r mx`: completed with result `r` and MXCSR `mx`
afterwards.  `fault d mx`: SIGFPE was taken; `d` is the destination register
at the fault and `mx` the MXCSR at the fault. -/
inductive HwOut where
  | ok (r : UInt64) (mxcsr : UInt32)
  | fault (dest : UInt64) (mxcsr : UInt32)
  | err (msg : String)
deriving Repr, Inhabited, BEq

def HwOut.toString : HwOut → String
  | .ok r m => s!"ok {toHex r.toNat} mxcsr={toHex m.toNat}"
  | .fault d m => s!"FAULT dest={toHex d.toNat} mxcsr={toHex m.toNat}"
  | .err m => s!"error {m}"

instance : ToString HwOut := ⟨HwOut.toString⟩

def HwCmd.render (c : HwCmd) : String :=
  s!"{c.op} {toHex c.mxcsr.toNat} {toHex c.a.toNat} {toHex c.b.toNat} {toHex c.c.toNat}"

def parseOut (line : String) : HwOut :=
  match line.trimAscii.toString.splitOn " " with
  | ["R", r, m] => match ofHex? r, ofHex? m with
    | some r, some m => .ok r.toUInt64 m.toUInt32
    | _, _ => .err line
  | ["F", d, m] => match ofHex? d, ofHex? m with
    | some d, some m => .fault d.toUInt64 m.toUInt32
    | _, _ => .err line
  | _ => .err line

def defaultDriver : System.FilePath := ".lake/hw/x86float-hw"

/-- Run a batch of commands through the driver. -/
def runBatch (driver : System.FilePath) (cmds : Array HwCmd) : IO (Array HwOut) := do
  let input := String.intercalate "\n" (cmds.toList.map HwCmd.render) ++ "\n"
  let out ← IO.Process.output { cmd := driver.toString } (some input)
  if out.exitCode != 0 then
    throw <| IO.userError s!"driver exited with {out.exitCode}: {out.stderr}"
  let lines := (out.stdout.splitOn "\n").filter (· ≠ "")
  if lines.length != cmds.size then
    throw <| IO.userError s!"driver returned {lines.length} lines for {cmds.size} commands"
  return (lines.map parseOut).toArray

/-- Query the CPU description line. -/
def cpuInfo (driver : System.FilePath) : IO String := do
  let out ← IO.Process.output { cmd := driver.toString } (some "cpu\n")
  return out.stdout.trimAscii.toString

/-- The set of ops the driver supports on this CPU. -/
def supportedOps (driver : System.FilePath) : IO (List String) := do
  let out ← IO.Process.output { cmd := driver.toString } (some "ops\n")
  return ((out.stdout.trimAscii.toString.splitOn " ").drop 1)

end X86FloatTest
