import X86FloatTest.HwDiff
import X86FloatTest.HostModel
import X86FloatTest.KatModel

open X86FloatTest

/-- Models available to the hardware harness. -/
def models : List (String × ModelEntry) := [("host", { model := hostModel }), ("kat", katModel)]

/-- See `X86FloatTest.HwDiff` for the exit statuses.  Any uncaught I/O error
is an infrastructure error (status 3), never a detected mismatch. -/
def main (args : List String) : IO UInt32 := do
  match parseHwArgs args with
  | .error e => IO.eprintln e; return 2
  | .ok cfg =>
    try runHw cfg models
    catch e =>
      IO.eprintln s!"hwdiff: infrastructure error: {e}"
      return 3
