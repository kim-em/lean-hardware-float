/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87ExecDiff

open HardwareFloatTest.X87Exec

/-- `x87execdiff [--n N] [--corpus share|all|none] [--seed S] [--ops a,b]
[--family corpus,random,pcb,den,store] [--pcs single,double,extended]
[--rcs nearest,down,up,zero] [--masks masked,im,...] [--fault f] [--quiet]
[--driver path] [--batch B] [--max-report K] [--jobs J]`.  See
`HardwareFloatTest.X87ExecDiff` for the exit statuses; any uncaught I/O error
is an infrastructure error (status 3). -/
def main (args : List String) : IO UInt32 := do
  try
    match parseArgs args with
    | .error e => IO.eprintln s!"x87execdiff: {e}"; return 2
    | .ok cfg => runAll cfg
  catch e =>
    IO.eprintln s!"x87execdiff: infrastructure error: {e}"
    return 3
