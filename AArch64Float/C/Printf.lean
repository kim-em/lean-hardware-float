/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Printf
public import IEEEFloat.Types

open IEEEFloat

@[expose] public section

/-!
# `printf` conversions on AArch64

The floating-point conversions of C11 7.21.6.1 (`%a %A %e %E %f %F %g %G`,
with flags, field width and precision; `Printf.ConvSpec`) for the three
floating types of the AArch64 procedure call standard (AAPCS64): `double`
(binary64), `float` (binary32, passed to `printf` as a `double`) and
`long double` (binary128).  Each takes the current rounding direction
(`…With rm`; the plain forms round to nearest even).  `%a` prints a normal
number as `0x1.…p±d` and a subnormal as `0x0.…p` with the smallest normal
exponent, in each format (`HexForm.ieee`).  The conversions and the
implementation-defined choices are those of `IEEEFloat.Printf.format`
(`IEEEFloat/Literal/Printf.lean`).

The text is that of the number itself; `formatFloat` assumes the standard
IEEE promotion of the `float` to `double`.  With `FPCR.FZ` set, `fcvt`
flushes a subnormal `float` to zero before `printf` sees it, so `%a` of
the smallest positive subnormal then prints `0x0p+0` where `formatFloat`
prints `0x1p-149`; that environment is not modelled.  Neither are the
floating-point exceptions: the promotion of a signalling NaN raises
invalid (IEEE 754-2019 §7.2), and no flag is returned here.
-/

namespace AArch64Float
namespace C

/-- `snprintf` of a `double` under the conversion `cs`, rounding in `rm`. -/
def formatDoubleWith (rm : RoundingMode) (cs : Printf.ConvSpec) (x : F64) : String :=
  Printf.format (.ieee Format.binary64) cs rm (Printf.Num.ofBits (f := Format.binary64) x.toBits)

@[inherit_doc formatDoubleWith]
def formatDouble (cs : Printf.ConvSpec) (x : F64) : String := formatDoubleWith .nearestEven cs x

/-- `snprintf` of a `float` (promoted to `double`) under `cs`, rounding in `rm`. -/
def formatFloatWith (rm : RoundingMode) (cs : Printf.ConvSpec) (x : F32) : String :=
  Printf.format (.ieee Format.binary64) cs rm (Printf.Num.ofBits (f := Format.binary32) x.toBits)

@[inherit_doc formatFloatWith]
def formatFloat (cs : Printf.ConvSpec) (x : F32) : String := formatFloatWith .nearestEven cs x

/-- `snprintf` of a `long double` (binary128) under `cs` (with the `L`
length modifier), rounding in `rm`. -/
def formatLongDoubleWith (rm : RoundingMode) (cs : Printf.ConvSpec) (x : F128) : String :=
  Printf.format (.ieee Format.binary128) cs rm (Printf.Num.ofBits (f := Format.binary128) x.toBits)

@[inherit_doc formatLongDoubleWith]
def formatLongDouble (cs : Printf.ConvSpec) (x : F128) : String := formatLongDoubleWith .nearestEven cs x

end C
end AArch64Float
