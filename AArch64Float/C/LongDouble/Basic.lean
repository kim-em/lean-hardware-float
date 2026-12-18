/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Basic
public import AArch64Float.C.Basic
public import IEEEFloat.CmpPred

@[expose] public section

/-!
# `long double` in the AArch64 C view: definitions

C's `long double` on AArch64 Linux is IEEE 754-2019 binary128
(`Format.binary128`), and every `long double` operation is a call into the
runtime: libgcc's soft-float routines (`__addtf3`, `__subtf3`, `__multf3`,
`__divtf3`, the comparisons and conversions) and libm's `sqrtl` and `fmal`.
The C view `AArch64Float.C.LongDouble` is, on the value type
`IEEEFloat.F128`, the binary128 operation of `AArch64Float.F128` for each,
at round to nearest even (the C default
rounding direction, F.8.3), which is what the routines do with FPCR = 0
(they read only `FPCR.RMode`; PLAN.md, *binary128*).  The NaN rules and the
integer conversions are the observed ones of `f128Policy`.

* `+ - * /`, `sqrt` (`sqrtl`), `fma` (`fmal(x, y, z) = x · y + z`) are
  `F128.add sub mul div sqrt fma`;
* `-x` and `fabsl` flip and clear the sign bit (`IEEEFloat.F128.neg`,
  `IEEEFloat.F128.abs`);
* `fminl`/`fmaxl` are C's `fmin`/`fmax` (Annex F.10.9.2–3) defined from the
  binary128 comparison: `IEEEFloat.C.fmin`/`fmax` at binary128.  A single NaN
  argument loses (`fmin(x, NaN) = x`), two NaNs give the first quieted, and
  `fmin(−0, +0) = −0`, `fmax(−0, +0) = +0` in either order (`-0 < +0` for
  these functions);
* `copysignl`, `signbit`, `isnan`, `isinf`, `isfinite`, `isnormal`,
  `fpclassify` are bit operations;
* `== != < <= > >=` are the binary128 comparisons (`__eqtf2`, `__lttf2` …):
  `==`, `!=` quiet, the others invalid for any NaN; `cmpPred` is the
  §5.11 predicate form;
* `(float) x`, `(double) x` round to nearest even (`__trunctfsf2`,
  `__trunctfdf2`), `(long double) f` and `(long double) d` are exact
  (`__extendsftf2`, `__extenddftf2`);
* integer to `long double`: exact from 32- and 64-bit integers
  (`__floatsitf`, `__floatditf`, `__floatunsitf`, `__floatunditf`), rounded
  to nearest even from `__int128` and `unsigned __int128` (`__floattitf`,
  `__floatuntitf`), finite for every operand;
* floating to integer, the two views kept distinct as for `double`:
  ordinary C (6.3.1.4, `toInt32?` … `toUInt128?`, `none` where the
  conversion is undefined) and Annex F (`toInt32AnnexF` … `toUInt128AnnexF`:
  the runtime's `__fixtfsi` … `__fixunstfti`, value and flags).  The
  unspecified value saturates, *NaNs by their sign*: a NaN with sign 0
  gives the maximum, with sign 1 the minimum (`F128.saturateSign`), where
  A64 `fcvtzs` gives 0 for every NaN.

The results C permits, and that these are permitted results, are in
`AArch64Float/C/LongDouble/Permitted.lean`.
-/

namespace AArch64Float
namespace C

open IEEEFloat

namespace LongDouble

/-- A `long double` value: binary128. -/
abbrev T := F128

/-- `a + b` (`__addtf3`), round to nearest even. -/
def add (a b : T) : T := F128.add a b
/-- `a - b` (`__subtf3`). -/
def sub (a b : T) : T := F128.sub a b
/-- `a * b` (`__multf3`). -/
def mul (a b : T) : T := F128.mul a b
/-- `a / b` (`__divtf3`). -/
def div (a b : T) : T := F128.div a b
/-- `sqrtl(a)`. -/
def sqrt (a : T) : T := F128.sqrt a
/-- `fmal(x, y, z)` = `x · y + z` with one rounding. -/
def fma (x y z : T) : T := F128.fma x y z
/-- `-a`: the sign bit flipped, NaNs included. -/
def neg (a : T) : T := a.neg
/-- `fabsl(a)`: the sign bit cleared, NaNs included. -/
def fabs (a : T) : T := a.abs
/-- `fminl(a, b)` (C11 F.10.9.3), from the binary128 comparison: a single
NaN argument loses, two NaNs give the first quieted, `fmin(−0, +0) = −0`
in either order (`IEEEFloat.C.fmin`). -/
def fmin (a b : T) : T := F128.ofBits (IEEEFloat.C.fmin (f := Format.binary128) a.toBits b.toBits)
/-- `fmaxl(a, b)` (C11 F.10.9.2): as `fmin`, with `fmax(−0, +0) = +0`
(`IEEEFloat.C.fmax`). -/
def fmax (a b : T) : T := F128.ofBits (IEEEFloat.C.fmax (f := Format.binary128) a.toBits b.toBits)
/-- `copysignl(x, y)`: `x` with the sign bit of `y`. -/
def copysign (x y : T) : T := F128.ofBits (IEEEFloat.C.copysign (f := Format.binary128) x.toBits y.toBits)
def signbit (a : T) : Bool := C.signbit (f := Format.binary128) a.toBits
def isnan (a : T) : Bool := C.isnan (f := Format.binary128) a.toBits
def isinf (a : T) : Bool := C.isinf (f := Format.binary128) a.toBits
def isfinite (a : T) : Bool := C.isfinite (f := Format.binary128) a.toBits
def isnormal (a : T) : Bool := C.isnormal (f := Format.binary128) a.toBits
def fpclassify (a : T) : C.FpCategory := C.fpclassify (f := Format.binary128) a.toBits

/-- `==` (`__eqtf2`, quiet), `!=` (true for NaNs), `<`, `<=`, `>`, `>=`
(`__lttf2` …, invalid for any NaN). -/
def eq (a b : T) : Bool := F128.eq a b
def ne (a b : T) : Bool := !F128.eq a b
def lt (a b : T) : Bool := F128.lt a b
def le (a b : T) : Bool := F128.le a b
def gt (a b : T) : Bool := F128.lt b a
def ge (a b : T) : Bool := F128.le b a

/-- The §5.11 comparison `a p b` for a predicate `p : IEEEFloat.CmpPred`: the
binary128 four-way comparison, then the predicate's truth table. -/
def cmpPred (p : CmpPred) (a b : T) : Bool := p.holds (F128.cmp a b)

/-- `(float) x` (`__trunctfsf2`), rounded to nearest even. -/
def toFloat (a : T) : F32 := F128.toF32 a
/-- `(double) x` (`__trunctfdf2`), rounded to nearest even. -/
def toDouble (a : T) : F64 := F128.toF64 a
/-- `(long double) f` (`__extendsftf2`): exact. -/
def ofFloat (a : F32) : T := F128.ofF32 a
/-- `(long double) d` (`__extenddftf2`): exact. -/
def ofDouble (a : F64) : T := F128.ofF64 a

/-- Integer to `long double`: exact from 32 and 64 bits. -/
def ofInt32 (n : Int32) : T := F128.ofInt32 n
def ofInt64 (n : Int64) : T := F128.ofInt64 n
def ofUInt32 (n : UInt32) : T := F128.ofUInt32 n
def ofUInt64 (n : UInt64) : T := F128.ofUInt64 n
/-- `(long double) n` for `__int128` and `unsigned __int128`, rounded to
nearest even; finite for every operand. -/
def ofInt128 (n : BitVec 128) : T := F128.ofInt128 n
@[inherit_doc ofInt128] def ofUInt128 (n : BitVec 128) : T := F128.ofUInt128 n

/-- Ordinary C (6.3.1.4): `(int32_t) x` truncates; `none` (undefined
behaviour) for NaN, infinity or an out-of-range value. -/
def toInt32? (a : T) : Option Int32 := F128.toInt32? a
def toInt64? (a : T) : Option Int64 := F128.toInt64? a
def toUInt32? (a : T) : Option UInt32 := F128.toUInt32? a
def toUInt64? (a : T) : Option UInt64 := F128.toUInt64? a
/-- To `__int128`, as a `BitVec 128`. -/
def toInt128? (a : T) : Option (BitVec 128) := F128.toInt128? a
/-- To `unsigned __int128`, as a `BitVec 128`. -/
def toUInt128? (a : T) : Option (BitVec 128) := F128.toUInt128? a

/-- Annex F (F.4) `(int32_t) x`: `__fixtfsi`, value and flags.  Out of range
raises invalid; the unspecified value saturates, a NaN by its sign. -/
def toInt32AnnexF (a : T) : Int32 × Flags := F128.truncInt32With a
/-- Annex F `(int64_t) x`: `__fixtfdi`. -/
def toInt64AnnexF (a : T) : Int64 × Flags := F128.truncInt64With a
/-- Annex F `(__int128) x`: `__fixtfti`. -/
def toInt128AnnexF (a : T) : BitVec 128 × Flags := F128.truncInt128With a
/-- Annex F `(uint32_t) x`: `__fixunstfsi` (a negative value whose integral
part is not 0, or a NaN with sign 1, gives 0 with invalid). -/
def toUInt32AnnexF (a : T) : UInt32 × Flags := F128.truncUInt32With a
/-- Annex F `(uint64_t) x`: `__fixunstfdi`. -/
def toUInt64AnnexF (a : T) : UInt64 × Flags := F128.truncUInt64With a
/-- Annex F `(unsigned __int128) x`: `__fixunstfti`. -/
def toUInt128AnnexF (a : T) : BitVec 128 × Flags := F128.truncUInt128With a

end LongDouble

end C
end AArch64Float
