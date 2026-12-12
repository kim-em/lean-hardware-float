import X86FloatTest.RefCheck

open X86FloatTest

/-- Cross-check the specification against a reference-library oracle driver
(`tests/reflibs/*-oracle`, built by `scripts/fetch-reflibs.sh`). -/
def main (args : List String) : IO UInt32 := do
  match parseRefArgs args with
  | .error e => IO.eprintln e; return 2
  | .ok cfg =>
    try runRef cfg (specModelWith none)
    catch e =>
      IO.eprintln s!"refcheck: infrastructure error: {e}"
      return 3
