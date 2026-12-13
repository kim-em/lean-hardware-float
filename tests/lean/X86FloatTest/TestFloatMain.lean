import X86FloatTest.TestFloat
import X86FloatTest.TestFloatA64

/-! `lake exe testfloat`: the specification against Berkeley TestFloat
(`--arch x86`, the default; `--arch a64 [--model spec|ref]` for AArch64). -/

def main (args : List String) : IO UInt32 := do
  match X86FloatTest.TestFloat.parseArgs args with
  | .error e => IO.eprintln e; return 2
  | .ok cfg =>
    let impl := if cfg.model == "ref" then X86FloatTest.TestFloat.refImpl
      else X86FloatTest.TestFloat.specImpl
    let cfg := if cfg.arch == "a64" then
        { cfg with table := X86FloatTest.TestFloat.funcsA64 impl }
      else cfg
    try X86FloatTest.TestFloat.run cfg
    catch e =>
      IO.eprintln s!"testfloat: infrastructure error: {e}"
      return 3
