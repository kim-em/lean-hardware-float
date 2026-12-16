import X86FloatTest.TestFloat
import X86FloatTest.TestFloatA64
import X86FloatTest.TestFloatX87
import X86FloatTest.TestFloatF128

/-! `lake exe testfloat`: the specification against Berkeley TestFloat
(`--arch x86`, the default, which includes the x87 conversions of
`X86FloatTest.TestFloatX87`; `--arch a64 [--model spec|ref]` for AArch64;
`--arch f128 [--model spec|api]` for binary128, `X86FloatTest.TestFloatF128`). -/

def main (args : List String) : IO UInt32 := do
  match X86FloatTest.TestFloat.parseArgs args with
  | .error e => IO.eprintln e; return 2
  | .ok cfg =>
    if cfg.model == "ref" && cfg.arch != "a64" then
      IO.eprintln "testfloat: --model ref needs --arch a64 (the x86 run checks the specification)"
      return 2
    if cfg.model == "api" && cfg.arch != "f128" then
      IO.eprintln "testfloat: --model api needs --arch f128"
      return 2
    let impl := if cfg.model == "ref" then X86FloatTest.TestFloat.refImpl
      else X86FloatTest.TestFloat.specImpl
    let f128Model : X86FloatTest.F128.Model := if cfg.model == "api" then .api else .spec
    let cfg := if cfg.arch == "f128" then
        { cfg with table := X86FloatTest.TestFloat.funcsF128 f128Model }
      else if cfg.arch == "a64" then
        { cfg with table := X86FloatTest.TestFloat.funcsA64 impl }
      else { cfg with table := cfg.table ++ X86FloatTest.TestFloat.funcsX87 }
    try X86FloatTest.TestFloat.run cfg
    catch e =>
      IO.eprintln s!"testfloat: infrastructure error: {e}"
      return 3
