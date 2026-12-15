/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.X87ArithDiff

open X86FloatTest.X87Arith

/-- `x87arithdiff [--n N] [--seed S] [--ops a,b] [--family arith,sqrt,cmp,vendor,seq,lib]
[--cws nearest,down,up,zero] [--fault f] [--no-corpus] [--quiet] [--driver path]
[--vendor AuthenticAMD|GenuineIntel|...]`.
See `X86FloatTest.X87ArithDiff` for the exit statuses; any uncaught I/O
error is an infrastructure error (status 3). -/
def main (args : List String) : IO UInt32 := do
  try
    match parseArgs args with
    | .error e => IO.eprintln s!"x87arithdiff: {e}"; return 2
    | .ok cfg => runAll cfg
  catch e =>
    IO.eprintln s!"x87arithdiff: infrastructure error: {e}"
    return 3
