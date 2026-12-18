import HardwareFloatTest.Hex

/-! Interface to the hardware driver `tests/hw` (built to `tests/.lake/hw/x86float-hw`). -/
namespace HardwareFloatTest

/-- One driver command: `op mxcsr a b c`. -/
structure HwCmd where
  op : String
  mxcsr : UInt32
  a : UInt64
  b : UInt64
  c : UInt64
deriving Repr, Inhabited

/-- One driver result. `ok r mx`: completed with result `r` and MXCSR `mx`
afterwards.  `fault reg d mx`: SIGFPE was taken; `reg` names the destination
register (`xmm0`, `rax` or `rflags`), `d` is its contents at the fault (for
`rflags`, masked to OF/SF/ZF/AF/PF/CF) and `mx` the MXCSR at the fault.
`err msg`: the driver rejected the command or the reply was malformed; this
is an infrastructure error, never a model mismatch. -/
inductive HwOut where
  | ok (r : UInt64) (mxcsr : UInt32)
  | fault (reg : String) (dest : UInt64) (mxcsr : UInt32)
  | err (msg : String)
deriving Repr, Inhabited, BEq

def HwOut.toString : HwOut → String
  | .ok r m => s!"ok {toHex r.toNat} mxcsr={toHex m.toNat}"
  | .fault g d m => s!"FAULT {g}={toHex d.toNat} mxcsr={toHex m.toNat}"
  | .err m => s!"error {m}"

instance : ToString HwOut := ⟨HwOut.toString⟩

def HwCmd.render (c : HwCmd) : String :=
  s!"{c.op} {toHex c.mxcsr.toNat} {toHex c.a.toNat} {toHex c.b.toNat} {toHex c.c.toNat}"

def parseOut (line : String) : HwOut :=
  match line.trimAscii.toString.splitOn " " with
  | ["R", r, m] => match ofHex? r, ofHex? m with
    | some r, some m => .ok r.toUInt64 m.toUInt32
    | _, _ => .err line
  | ["F", g, d, m] => match ofHex? d, ofHex? m with
    | some d, some m =>
      if ["xmm0", "rax", "rflags"].contains g then .fault g d.toUInt64 m.toUInt32 else .err line
    | _, _ => .err line
  | _ => .err line

def defaultDriver : System.FilePath := "tests/.lake/hw/x86float-hw"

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

/-- Run one driver query and return its single reply line, which must start
with `tag`. -/
def query (driver : System.FilePath) (cmd tag : String) : IO String := do
  let out ← IO.Process.output { cmd := driver.toString } (some (cmd ++ "\n"))
  if out.exitCode != 0 then
    throw <| IO.userError s!"driver exited with {out.exitCode} on `{cmd}`: {out.stderr}"
  let line := out.stdout.trimAscii.toString
  if !line.startsWith (tag ++ " ") then
    throw <| IO.userError s!"unexpected driver reply to `{cmd}`: {line}"
  return line

/-- Query the CPU description line. -/
def cpuInfo (driver : System.FilePath) : IO String := query driver "cpu" "C"

/-- The set of ops the driver supports on this CPU. -/
def supportedOps (driver : System.FilePath) : IO (List String) := do
  return ((← query driver "ops" "O").splitOn " ").drop 1

end HardwareFloatTest
