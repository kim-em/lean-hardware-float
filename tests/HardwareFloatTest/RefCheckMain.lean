import HardwareFloatTest.RefCheck
import HardwareFloatTest.A64RefLib

open HardwareFloatTest

/-- Cross-check the specification against a reference-library oracle driver
(`tests/reflibs/*-oracle`, built by `scripts/fetch-reflibs.sh`): the SSE
forms, or with `--arch a64` the A64 forms (`--model spec|ref`). -/
def main (args : List String) : IO UInt32 := do
  match parseRefArgs args with
  | .error e => IO.eprintln e; return 2
  | .ok cfg =>
    if cfg.model == "ref" && cfg.arch != "a64" then
      IO.eprintln "refcheck: --model ref needs --arch a64 (the x86 run checks the specification)"
      return 2
    try
      if cfg.arch == "a64" then
        if cfg.model == "ref" then A64.runRefA64 cfg "ref" A64.refModel
        else A64.runRefA64 cfg "spec" A64.specModel
      else runRef cfg (specModelWith)
    catch e =>
      IO.eprintln s!"refcheck: infrastructure error: {e}"
      return 3
