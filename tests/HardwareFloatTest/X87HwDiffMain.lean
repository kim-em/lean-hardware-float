/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87HwDiff

open HardwareFloatTest.X87Hw

/-- `x87hwdiff [--n N] [--seed S] [--ops a,b] [--cws nearest,down,up,zero]
[--fault f] [--no-corpus] [--quiet] [--driver path] [--jobs J]`, or `x87hwdiff sweep ...`.
See `HardwareFloatTest.X87HwDiff` for the exit statuses; any uncaught I/O error
is an infrastructure error (status 3). -/
def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "sweep" :: rest => sweepMain rest
    | _ =>
      match parseArgs args with
      | .error e => IO.eprintln s!"x87hwdiff: {e}"; return 2
      | .ok cfg => runAll cfg
  catch e =>
    IO.eprintln s!"x87hwdiff: infrastructure error: {e}"
    return 3
