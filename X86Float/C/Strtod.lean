/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Strtod
public import IEEEFloat.Types
public import X86Float.X87.Ext

open IEEEFloat

@[expose] public section

/-!
# `strtod`, `strtof` and `strtold` on x86-64

C11 7.22.1.3 for the three floating types of the x86-64 System V ABI:
`double` (binary64), `float` (binary32) and `long double` (the x87
format, returned as its canonical 80-bit encoding).  Each takes the
current rounding direction (`…With rm`; the plain forms round to nearest
even) and returns a `Strtod.Result`: the value, the exceptions raised, the
characters consumed and whether `errno` is set to `ERANGE`.  The grammar,
the rounding and the implementation-defined choices (the NaN payload of
`NAN(n-char-sequence)`, `ERANGE` on underflow) are those of
`IEEEFloat.Strtod.toBits` (`IEEEFloat/Literal/Strtod.lean`).  Tininess is
detected after rounding, as by SSE and the x87 FPU (Intel SDM Vol. 1,
4.9.1.5).

These are not the C floating-constant parsers (`F64.ofCLiteral?` and its
siblings), which accept exactly the constants of C11 6.4.4.2 and reject
anything else.
-/

namespace X86Float
namespace C

/-- `strtod` in rounding mode `rm`. -/
def strtodWith (rm : RoundingMode) (s : String) : Strtod.Result IEEEFloat.F64 :=
  (Strtod.toBits .afterRounding Format.binary64 rm s).map IEEEFloat.F64.ofBits

/-- `strtod` in the default rounding mode (to nearest, ties to even). -/
def strtod (s : String) : Strtod.Result IEEEFloat.F64 := strtodWith .nearestEven s

/-- `strtof` in rounding mode `rm`: the value is rounded once, directly to
binary32. -/
def strtofWith (rm : RoundingMode) (s : String) : Strtod.Result IEEEFloat.F32 :=
  (Strtod.toBits .afterRounding Format.binary32 rm s).map IEEEFloat.F32.ofBits

/-- `strtof` in the default rounding mode. -/
def strtof (s : String) : Strtod.Result IEEEFloat.F32 := strtofWith .nearestEven s

/-- `strtold` in rounding mode `rm`: the value is rounded once, directly to
the x87 format, and returned as the canonical encoding. -/
def strtoldWith (rm : RoundingMode) (s : String) : Strtod.Result X87.Ext :=
  (Strtod.toBits .afterRounding Format.x87 rm s).map fun b => X87.Ext.ofBits (X87.ofCanon b)

/-- `strtold` in the default rounding mode. -/
def strtold (s : String) : Strtod.Result X87.Ext := strtoldWith .nearestEven s

end C
end X86Float
