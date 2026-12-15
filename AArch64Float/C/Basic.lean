/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API
public import AArch64Float.Csimp
public import AArch64Float.Native
public import IEEEFloat.C.Basic

@[expose] public section

/-!
# The C view on AArch64 (C11 Annex F)

The operations a C semantics needs, defined on the A64 instructions
(`AArch64Float.F32`/`AArch64Float.F64`), as the x86 view `X86Float.C` is on
SSE.  C `float` is binary32 and `double` is binary64; evaluation is in the
type (`FLT_EVAL_METHOD == 0`), in the default environment, FPCR = 0
(`Env.default`: round to nearest even, no flushing, no default-NaN mode,
IEEE half, no traps).  Every operation is a single A64 instruction or a
bit operation:

* `+ - * /`, `sqrt`, `fma` are `fadd fsub fmul fdiv fsqrt fmadd`
  (`fma(x, y, z)` is `fmadd d0, x, y, z`, that is `z + x · y`);
* `-x` and `fabs` are `fneg` and `fabs`;
* `fmin`/`fmax` are **`fminnm`/`fmaxnm`** (IEEE 754-2008 `minNum`/`maxNum`,
  DDI 0487 `FPMinNum`/`FPMaxNum`): a single quiet NaN argument loses; for two
  quiet NaNs the result is the first, quieted; `fmin(−0, +0) = −0` and
  `fmax(−0, +0) = +0` in either order.  Unlike the x86 view (`IEEEFloat.C.fmin`,
  the target-neutral `IEEEFloat.C.fmin`), a *signalling* NaN argument is not
  treated as quiet: the result is that NaN quieted, with invalid (signalling
  NaNs are outside C11 Annex F, F.2.1).  On non-signalling arguments the two
  agree bit for bit (`AArch64Float.Consumer.fminnm_eq_fmin`);
* `copysign`, `signbit`, `isnan`, `isinf`, `isfinite`, `isnormal`,
  `fpclassify` are bit operations (`copysign` is the target-neutral
  `IEEEFloat.C.copysign`; A64 has no scalar `copysign` instruction in scope);
* `== != < <= > >=` are the IEEE predicates of `fcmp` (`==`, `!=`: quiet)
  and `fcmpe` (`<`, `<=`, `>`, `>=`: invalid for any NaN), the core
  `Spec.eq`/`lt`/`le` at the A64 policy;
* `(float) d` and `(double) f` are `fcvt`;
* integer to floating: `scvtf`/`ucvtf` from `W` or `X` (A64 has direct
  unsigned conversions, so no sequence is needed);
* floating to integer, two views kept distinct: ordinary C (6.3.1.4) leaves an
  out-of-range conversion undefined (`toInt32?`, …, `toUInt64?` return
  `none`: the target-neutral `Spec.toInt?`); Annex F (F.4) requires invalid and
  an unspecified value (`toInt32AnnexF`, …, `toUInt64AnnexF`: `fcvtzs`/`fcvtzu`,
  value and flags).  The A64 unspecified value **saturates**: a NaN gives 0,
  any other out-of-range operand the bound on its side (`INT_MIN`/`INT_MAX`,
  `0`/`UINT_MAX`), where x86 gives the integer indefinite `0x80…0` for a
  signed conversion and all ones (`UINT_MAX`) for an unsigned one.

The results C permits, and that these are permitted results, are in
`AArch64Float/C/Permitted.lean`; the single-instruction consumer facts in
`AArch64Float/Consumer.lean`.
-/

namespace AArch64Float
namespace C
open IEEEFloat.C

open IEEEFloat

/-! ## Classification (`<math.h>`) -/

/-- The `fpclassify` categories. -/
inductive FpCategory where
  | nan | infinite | zero | subnormal | normal
deriving DecidableEq, Repr, Inhabited

/-- The values of the `FP_*` macros: `FP_NAN = 0`, `FP_INFINITE = 1`,
`FP_ZERO = 2`, `FP_SUBNORMAL = 3`, `FP_NORMAL = 4`.  C only requires distinct
values; these are the ones of the x86 view (`X86Float.C.FpCategory.toInt`). -/
def FpCategory.toInt : FpCategory → Int
  | .nan => 0 | .infinite => 1 | .zero => 2 | .subnormal => 3 | .normal => 4

def FpCategory.ofClass : FpClass → FpCategory
  | .qnan | .snan => .nan
  | .infinite => .infinite
  | .zero => .zero
  | .subnormal => .subnormal
  | .normal => .normal

/-! ## Generic definitions over a format -/

section Generic

variable {f : Format}

/-- `fpclassify`. -/
def fpclassify (a : Bits f) : FpCategory := FpCategory.ofClass a.cls
/-- `signbit`: the sign bit (also of zeros and NaNs). -/
def signbit (a : Bits f) : Bool := a.sign
/-- `isnan`. -/
def isnan (a : Bits f) : Bool := a.isNaN
/-- `isinf`. -/
def isinf (a : Bits f) : Bool := a.isInf
/-- `isfinite`. -/
def isfinite (a : Bits f) : Bool := a.isFinite
/-- `isnormal`. -/
def isnormal (a : Bits f) : Bool := a.cls == .normal

/-- **The exception contract of `fmin`/`fmax`** (Annex F): invalid only if an
argument is a signalling NaN, and none of divide-by-zero, overflow, underflow
and inexact.  C11 F.10.9.2–3 specify no exception for `fmin`/`fmax`, so quiet
NaN arguments must not raise invalid; signalling NaNs are outside C11 Annex F
(F.2.1).  The A64 input-denormal flag (`IDC`, `Flags.denormal`), raised only
by input flushing, is not a C exception and is unconstrained.  The same
contract as the x86 view's `X86Float.C.MinMaxFlagsOK`. -/
def MinMaxFlagsOK (a b : Bits f) (fl : Flags) : Bool :=
  (!fl.invalid || a.isSNaN || b.isSNaN) && !fl.divByZero && !fl.overflow && !fl.underflow &&
    !fl.precision

end Generic

/-! ## `double` -/

namespace Double

abbrev T := BitVec 64

/-- `a + b` (`fadd d0, a, b`) in the default environment. -/
def add (a b : T) : T := F64.add a b
/-- `a - b` (`fsub`). -/
def sub (a b : T) : T := F64.sub a b
/-- `a * b` (`fmul`). -/
def mul (a b : T) : T := F64.mul a b
/-- `a / b` (`fdiv`). -/
def div (a b : T) : T := F64.div a b
/-- `sqrt(a)` (`fsqrt`). -/
def sqrt (a : T) : T := F64.sqrt a
/-- `fma(x, y, z)` = `x · y + z` with one rounding: `fmadd d0, x, y, z`. -/
def fma (x y z : T) : T := F64.madd x y z
/-- `-a` (`fneg`). -/
def neg (a : T) : T := F64.neg a
/-- `fabs(a)` (`fabs`). -/
def fabs (a : T) : T := F64.abs a
/-- `fmin(a, b)`: `fminnm`. -/
def fmin (a b : T) : T := F64.minnm a b
/-- `fmax(a, b)`: `fmaxnm`. -/
def fmax (a b : T) : T := F64.maxnm a b
def copysign (x y : T) : T := IEEEFloat.C.copysign (f := Format.binary64) x y
def signbit (a : T) : Bool := C.signbit (f := Format.binary64) a
def isnan (a : T) : Bool := C.isnan (f := Format.binary64) a
def isinf (a : T) : Bool := C.isinf (f := Format.binary64) a
def isfinite (a : T) : Bool := C.isfinite (f := Format.binary64) a
def isnormal (a : T) : Bool := C.isnormal (f := Format.binary64) a
def fpclassify (a : T) : FpCategory := C.fpclassify (f := Format.binary64) a

/-- `==`, `!=` (`fcmp`), `<`, `<=`, `>`, `>=` (`fcmpe`); `!=` is true for NaNs. -/
def eq (a b : T) : Bool := F64.eq a b
def ne (a b : T) : Bool := !F64.eq a b
def lt (a b : T) : Bool := F64.lt a b
def le (a b : T) : Bool := F64.le a b
def gt (a b : T) : Bool := F64.lt b a
def ge (a b : T) : Bool := F64.le b a

/-- `(float) d` (`fcvt s0, d1`). -/
def toFloat (a : T) : BitVec 32 := F64.toF32 a

/-- Integer to `double`: `scvtf d0, w1` / `x1`, `ucvtf d0, w1` / `x1`. -/
def ofInt32 (n : BitVec 32) : T := F64.ofInt32 n
def ofInt64 (n : BitVec 64) : T := F64.ofInt64 n
def ofUInt32 (n : BitVec 32) : T := F64.ofUInt32 n
def ofUInt64 (n : BitVec 64) : T := F64.ofUInt64 n
/-- `(double) n` for `__int128` and `unsigned __int128`, rounded to nearest
even (`F64.ofInt128`, `F64.ofUInt128`; no A64 instruction converts a 128-bit
integer).  Both are finite for every operand (`Double.ofInt128_finite`,
`Double.ofUInt128_finite`). -/
def ofInt128 (n : BitVec 128) : T := F64.ofInt128 n
@[inherit_doc ofInt128] def ofUInt128 (n : BitVec 128) : T := F64.ofUInt128 n

/-- Ordinary C (6.3.1.4): `(int32_t) d` truncates; `none` (undefined
behaviour) for NaN, infinity or an out-of-range value. -/
def toInt32? (a : T) : Option Int32 :=
  (IEEEFloat.Spec.toInt? Format.binary64 (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt
def toInt64? (a : T) : Option Int64 :=
  (IEEEFloat.Spec.toInt? Format.binary64 (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt
def toUInt32? (a : T) : Option UInt32 :=
  (IEEEFloat.Spec.toInt? Format.binary64 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat)
def toUInt64? (a : T) : Option UInt64 :=
  (IEEEFloat.Spec.toInt? Format.binary64 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat)

/-- Annex F (F.4) `(int32_t) d`: `fcvtzs w0, d1`, value and flags.  Out of
range raises invalid; the unspecified value saturates (NaN: 0). -/
def toInt32AnnexF (a : T) : BitVec 32 × Flags := F64.cvtzs32With Env.default a
/-- Annex F `(int64_t) d`: `fcvtzs x0, d1`. -/
def toInt64AnnexF (a : T) : BitVec 64 × Flags := F64.cvtzs64With Env.default a
/-- Annex F `(uint32_t) d`: `fcvtzu w0, d1` (a negative value whose integral
part is not 0 gives 0 with invalid). -/
def toUInt32AnnexF (a : T) : BitVec 32 × Flags := F64.cvtzu32With Env.default a
/-- Annex F `(uint64_t) d`: `fcvtzu x0, d1`. -/
def toUInt64AnnexF (a : T) : BitVec 64 × Flags := F64.cvtzu64With Env.default a

end Double

/-! ## `float` (namespace `Single`, avoiding a clash with Lean's `Float`) -/

namespace Single

abbrev T := BitVec 32

def add (a b : T) : T := F32.add a b
def sub (a b : T) : T := F32.sub a b
def mul (a b : T) : T := F32.mul a b
def div (a b : T) : T := F32.div a b
def sqrt (a : T) : T := F32.sqrt a
/-- `fmaf(x, y, z)`: `fmadd s0, x, y, z`. -/
def fma (x y z : T) : T := F32.madd x y z
def neg (a : T) : T := F32.neg a
def fabs (a : T) : T := F32.abs a
/-- `fminf`: `fminnm`. -/
def fmin (a b : T) : T := F32.minnm a b
/-- `fmaxf`: `fmaxnm`. -/
def fmax (a b : T) : T := F32.maxnm a b
def copysign (x y : T) : T := IEEEFloat.C.copysign (f := Format.binary32) x y
def signbit (a : T) : Bool := C.signbit (f := Format.binary32) a
def isnan (a : T) : Bool := C.isnan (f := Format.binary32) a
def isinf (a : T) : Bool := C.isinf (f := Format.binary32) a
def isfinite (a : T) : Bool := C.isfinite (f := Format.binary32) a
def isnormal (a : T) : Bool := C.isnormal (f := Format.binary32) a
def fpclassify (a : T) : FpCategory := C.fpclassify (f := Format.binary32) a

def eq (a b : T) : Bool := F32.eq a b
def ne (a b : T) : Bool := !F32.eq a b
def lt (a b : T) : Bool := F32.lt a b
def le (a b : T) : Bool := F32.le a b
def gt (a b : T) : Bool := F32.lt b a
def ge (a b : T) : Bool := F32.le b a

/-- `(double) f` (`fcvt d0, s1`): exact. -/
def toDouble (a : T) : BitVec 64 := F32.toF64 a

def ofInt32 (n : BitVec 32) : T := F32.ofInt32 n
def ofInt64 (n : BitVec 64) : T := F32.ofInt64 n
def ofUInt32 (n : BitVec 32) : T := F32.ofUInt32 n
def ofUInt64 (n : BitVec 64) : T := F32.ofUInt64 n
/-- `(float) n` for `__int128`, rounded to nearest even (`F32.ofInt128`):
always finite (`Single.ofInt128_finite`). -/
def ofInt128 (n : BitVec 128) : T := F32.ofInt128 n
/-- `(float) n` for `unsigned __int128`, rounded to nearest even
(`F32.ofUInt128`): finite exactly below `2^128 - 2^103`
(`Single.ofUInt128_finite_iff`), `+∞` from there on.  Always defined: the C
view treats every operand as in range (C11 5.2.4.2.2p5, F.1). -/
def ofUInt128 (n : BitVec 128) : T := F32.ofUInt128 n

/-- C11 6.3.1.4p2 for `(float) n` of `unsigned __int128`, reading the range
as `[-FLT_MAX, FLT_MAX]` (`IEEEFloat.C.Int128.toFloatInRange`).  A stricter
reading than the C view's, which treats every operand as in range (C11
5.2.4.2.2p5, F.1). -/
def ofUInt128InRange (n : BitVec 128) : Bool := IEEEFloat.C.Int128.toFloatInRange n
/-- C11 6.3.1.4p2 for `(float) n` of `unsigned __int128`, reading the range
as the values that round to a finite `float`
(`IEEEFloat.C.Int128.toFloatRoundsFinite`).  A stricter reading than the C
view's, which treats every operand as in range (C11 5.2.4.2.2p5, F.1). -/
def ofUInt128RoundsFinite (n : BitVec 128) : Bool := IEEEFloat.C.Int128.toFloatRoundsFinite n

def toInt32? (a : T) : Option Int32 :=
  (IEEEFloat.Spec.toInt? Format.binary32 (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt
def toInt64? (a : T) : Option Int64 :=
  (IEEEFloat.Spec.toInt? Format.binary32 (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt
def toUInt32? (a : T) : Option UInt32 :=
  (IEEEFloat.Spec.toInt? Format.binary32 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat)
def toUInt64? (a : T) : Option UInt64 :=
  (IEEEFloat.Spec.toInt? Format.binary32 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat)

/-- Annex F `(int32_t) f`: `fcvtzs w0, s1`. -/
def toInt32AnnexF (a : T) : BitVec 32 × Flags := F32.cvtzs32With Env.default a
/-- Annex F `(int64_t) f`: `fcvtzs x0, s1`. -/
def toInt64AnnexF (a : T) : BitVec 64 × Flags := F32.cvtzs64With Env.default a
/-- Annex F `(uint32_t) f`: `fcvtzu w0, s1`. -/
def toUInt32AnnexF (a : T) : BitVec 32 × Flags := F32.cvtzu32With Env.default a
/-- Annex F `(uint64_t) f`: `fcvtzu x0, s1`. -/
def toUInt64AnnexF (a : T) : BitVec 64 × Flags := F32.cvtzu64With Env.default a

end Single

end C
end AArch64Float
