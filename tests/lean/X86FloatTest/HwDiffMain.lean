import X86FloatTest.HwDiff
import X86FloatTest.HostModel

open X86FloatTest

/-- Models available to the hardware harness. -/
def models : List (String × Model) := [("host", hostModel)]

def main (args : List String) : IO UInt32 := do
  match parseHwArgs args with
  | .error e => IO.eprintln e; return 2
  | .ok cfg => runHw cfg models
