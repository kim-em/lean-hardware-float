import HardwareFloatTest.TestFloat
import HardwareFloatTest.TestFloatA64
import HardwareFloatTest.TestFloatX87
import HardwareFloatTest.TestFloatF128

/-! `lake -d tests exe testfloat`: the specification against Berkeley TestFloat
(`--arch x86`, the default, which includes the x87 conversions of
`HardwareFloatTest.TestFloatX87`; `--arch a64 [--model spec|ref]` for AArch64;
`--arch f128 [--model spec|api]` for binary128, `HardwareFloatTest.TestFloatF128`). -/

def main (args : List String) : IO UInt32 := do
  match HardwareFloatTest.TestFloat.parseArgs args with
  | .error e => IO.eprintln e; return 2
  | .ok cfg =>
    if cfg.model == "ref" && cfg.arch != "a64" then
      IO.eprintln "testfloat: --model ref needs --arch a64 (the x86 run checks the specification)"
      return 2
    if cfg.model == "api" && cfg.arch != "f128" then
      IO.eprintln "testfloat: --model api needs --arch f128"
      return 2
    let impl := if cfg.model == "ref" then HardwareFloatTest.TestFloat.refImpl
      else HardwareFloatTest.TestFloat.specImpl
    let f128Model : HardwareFloatTest.F128.Model := if cfg.model == "api" then .api else .spec
    let cfg := if cfg.arch == "f128" then
        { cfg with table := HardwareFloatTest.TestFloat.funcsF128 f128Model }
      else if cfg.arch == "a64" then
        { cfg with table := HardwareFloatTest.TestFloat.funcsA64 impl }
      else { cfg with table := cfg.table ++ HardwareFloatTest.TestFloat.funcsX87 }
    try HardwareFloatTest.TestFloat.run cfg
    catch e =>
      IO.eprintln s!"testfloat: infrastructure error: {e}"
      return 3
