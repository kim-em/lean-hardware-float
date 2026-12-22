/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.LibmRound

/-! `lake -d tests exe libmround`: see `HardwareFloatTest.LibmRound`. -/

open HardwareFloatTest.LibmRound

def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .ok cfg => run cfg
  | .error e =>
    IO.eprintln s!"libmround: {e}"
    IO.eprintln "usage: libmround [--n N] [--seed S] [--fault ulp|flag|zerosign] [--quiet] [--max-report K]"
    return 2
