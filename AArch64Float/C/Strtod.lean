/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Strtod
public import IEEEFloat.Types

open IEEEFloat

@[expose] public section

/-!
# `strtod`, `strtof` and `strtold` on AArch64

C11 7.22.1.3 for the three floating types of AArch64 Linux: `double`
(binary64), `float` (binary32) and `long double` (binary128).  Each takes
the current rounding direction (`…With rm`; the plain forms round to
nearest even) and returns a `Strtod.Result`: the value, the exceptions
raised, the characters consumed and whether `errno` is set to `ERANGE`.
The grammar, the rounding and the implementation-defined choices are those
of `IEEEFloat.Strtod.toBits` (`IEEEFloat/Literal/Strtod.lean`).

Tininess is detected before rounding, as by the A64 floating-point
instructions with `FPCR.AH = 0` and by the binary128 routines
(`f128Policy`), so the underflow flag, and with it `ERANGE`, can differ
from x86-64 for a result rounded up to the smallest normal value.  The
values are the same as on x86-64 for `double` and `float`.
-/

namespace AArch64Float
namespace C

/-- `strtod` in rounding mode `rm`. -/
def strtodWith (rm : RoundingMode) (s : String) : Strtod.Result IEEEFloat.F64 :=
  (Strtod.toBits .beforeRounding Format.binary64 rm s).map IEEEFloat.F64.ofBits

/-- `strtod` in the default rounding mode (to nearest, ties to even). -/
def strtod (s : String) : Strtod.Result IEEEFloat.F64 := strtodWith .nearestEven s

/-- `strtof` in rounding mode `rm`: the value is rounded once, directly to
binary32. -/
def strtofWith (rm : RoundingMode) (s : String) : Strtod.Result IEEEFloat.F32 :=
  (Strtod.toBits .beforeRounding Format.binary32 rm s).map IEEEFloat.F32.ofBits

/-- `strtof` in the default rounding mode. -/
def strtof (s : String) : Strtod.Result IEEEFloat.F32 := strtofWith .nearestEven s

/-- `strtold` in rounding mode `rm`: the value is rounded once, directly to
binary128. -/
def strtoldWith (rm : RoundingMode) (s : String) : Strtod.Result IEEEFloat.F128 :=
  (Strtod.toBits .beforeRounding Format.binary128 rm s).map IEEEFloat.F128.ofBits

/-- `strtold` in the default rounding mode. -/
def strtold (s : String) : Strtod.Result IEEEFloat.F128 := strtoldWith .nearestEven s

end C
end AArch64Float
