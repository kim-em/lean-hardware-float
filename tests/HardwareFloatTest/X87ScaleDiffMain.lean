/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87ScaleDiff

open HardwareFloatTest.X87Scale

/-- `x87scalediff [--n N] [--seed S] [--ops a,b] [--cws nearest,down,up,zero] [--fault f]
[--no-corpus] [--quiet] [--driver path] [--jobs J] [--observe-n] [--report]
[--assume-uncharacterized] [--require-characterized]`.  See
`HardwareFloatTest.X87ScaleDiff` for the exit statuses; any uncaught I/O error is an
infrastructure error (status 3). -/
def main (args : List String) : IO UInt32 := do
  try
    match parseArgs args with
    | .error e => IO.eprintln s!"x87scalediff: {e}"; return 2
    | .ok cfg => runAll cfg
  catch e =>
    IO.eprintln s!"x87scalediff: infrastructure error: {e}"
    return 3
