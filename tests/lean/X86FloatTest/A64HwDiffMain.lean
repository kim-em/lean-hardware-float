/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.A64HwDiff

open X86FloatTest.A64

/-- See `X86FloatTest.A64HwDiff` for the exit statuses.  Any uncaught I/O
error is an infrastructure error (status 3), never a detected mismatch. -/
def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error e => IO.eprintln s!"a64hwdiff: {e}"; return 2
  | .ok cfg =>
    try run cfg
    catch e =>
      IO.eprintln s!"a64hwdiff: infrastructure error: {e}"
      return 3
