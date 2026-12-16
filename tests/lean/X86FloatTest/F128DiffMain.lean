/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.F128Diff

/-! `lake exe f128diff`: binary128 against the oracle of `tests/f128`
(`X86FloatTest.F128Diff`). -/

def main (args : List String) : IO UInt32 := do
  match X86FloatTest.F128.parseArgs args with
  | .error e => IO.eprintln s!"f128diff: {e}"; return 2
  | .ok cfg =>
    try X86FloatTest.F128.run cfg
    catch e =>
      IO.eprintln s!"f128diff: infrastructure error: {e}"
      return 3
