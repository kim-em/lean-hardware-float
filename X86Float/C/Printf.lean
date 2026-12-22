/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Printf
public import IEEEFloat.Types
public import X86Float.X87.Ext

open IEEEFloat

@[expose] public section

/-!
# `printf` conversions on x86-64

The floating-point conversions of C11 7.21.6.1 (`%a %A %e %E %f %F %g %G`,
with flags, field width and precision; `Printf.ConvSpec`) for the three
floating types of the x86-64 System V ABI.  Each takes the current
rounding direction (`…With rm`; the plain forms round to nearest even) and
returns the text `snprintf` writes.  The conversions and the
implementation-defined choices are those of `IEEEFloat.Printf.format`
(`IEEEFloat/Literal/Printf.lean`).  Floating-point exceptions are not
modelled: the promotion of a signalling NaN `float` raises invalid (IEEE
754-2019 §7.2), and no flag is returned.

* `formatDouble`: `double`, `%a` as `0x1.…p±d` (`HexForm.ieee
  Format.binary64`).
* `formatFloat`: a `float` argument, which C passes to `printf` as a
  `double` (default argument promotions, 6.5.2.2p6); the conversion to
  `double` is exact, so this is `formatDouble` of the same number.  This
  assumes the standard IEEE promotion: with `MXCSR.DAZ` set, `cvtss2sd`
  reads a subnormal `float` as zero, which is not modelled.
* `formatLongDouble`: `long double`, the x87 format, `%La` on the 64-bit
  significand (`0x8p-3` for `1.0`; `HexForm.x87`).  A pseudo-denormal
  prints as its value.  An unsupported encoding (unnormal, pseudo-infinity,
  pseudo-NaN) prints as a NaN with its sign bit, as glibc 2.34 does.
-/

namespace X86Float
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

/-- The number an 80-bit encoding prints as: its operand's value, or a NaN
with its sign bit for an unsupported encoding. -/
def longDoubleNum (x : X87.Ext) : Printf.Num :=
  match x.toBits.operand with
  | some (b, _) => Printf.Num.ofBits b
  | none => .nan x.toBits.sign

/-- `snprintf` of a `long double` (x87) under `cs` (with the `L` length
modifier), rounding in `rm`. -/
def formatLongDoubleWith (rm : RoundingMode) (cs : Printf.ConvSpec) (x : X87.Ext) : String :=
  Printf.format .x87 cs rm (longDoubleNum x)

@[inherit_doc formatLongDoubleWith]
def formatLongDouble (cs : Printf.ConvSpec) (x : X87.Ext) : String := formatLongDoubleWith .nearestEven cs x

end C
end X86Float
