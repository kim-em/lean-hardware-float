import X86FloatTest.TestFloat

/-! `lake exe testfloat`: the specification against Berkeley TestFloat. -/

def main (args : List String) : IO UInt32 := do
  match X86FloatTest.TestFloat.parseArgs args with
  | .error e => IO.eprintln e; return 2
  | .ok cfg =>
    try X86FloatTest.TestFloat.run cfg
    catch e =>
      IO.eprintln s!"testfloat: infrastructure error: {e}"
      return 3
