/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API.Basic
public import AArch64Float.Fast.Csimp
public import AArch64Float.Native
public import IEEEFloat.C.Types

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
* `fmin`/`fmax` are **`fminnm`/`fmaxnm`** (IEEE 754-2008 `minNum`/`maxNum`,
  DDI 0487 `FPMinNum`/`FPMaxNum`): a single quiet NaN argument loses; for two
  quiet NaNs the result is the first, quieted; `fmin(−0, +0) = −0` and
  `fmax(−0, +0) = +0` in either order.  Unlike the target-neutral
  `IEEEFloat.C.fmin`, which the x86 view uses, a *signalling* NaN argument is not
  treated as quiet: the result is that NaN quieted, with invalid (signalling
  NaNs are outside C11 Annex F, F.2.1).  On non-signalling arguments the two
  agree bit for bit (`AArch64Float.Consumer.fminnm_eq_fmin`);
* `-x`, `fabs`, `copysign`, `signbit`, `isnan`, `isinf`, `isfinite`,
  `isnormal` and `fpclassify` are bit operations, and the ordinary-C
  conversions to integers `toInt32?`, …, `toUInt64?` are the target-neutral
  `Spec.toInt?`: these are the target-independent part of the view,
  `IEEEFloat.C.Double` and `IEEEFloat.C.Single` (`IEEEFloat/C/Types.lean`),
  shared with the x86 view (`-x` and `fabs` are `fneg` and `fabs`; A64 has
  no scalar `copysign` instruction in scope);
* `== != < <= > >=` are the IEEE predicates of `fcmp` (`==`, `!=`: quiet)
  and `fcmpe` (`<`, `<=`, `>`, `>=`: invalid for any NaN), the core
  `Spec.eq`/`lt`/`le` at the A64 policy;
* `(float) d` and `(double) f` are `fcvt`;
* integer to floating: `scvtf`/`ucvtf` from `W` or `X` (A64 has direct
  unsigned conversions, so no sequence is needed);
* floating to integer, two views kept distinct: ordinary C (6.3.1.4) leaves an
  out-of-range conversion undefined (`toInt32?`, …, `toUInt64?` return
  `none`); Annex F (F.4) requires invalid and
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

/-! ## `double` -/

namespace Double
export IEEEFloat.C.Double (neg fabs copysign signbit isnan isinf isfinite isnormal fpclassify
  toInt32? toInt64? toUInt32? toUInt64?)

abbrev T := F64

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
/-- `fmin(a, b)`: `fminnm`. -/
def fmin (a b : T) : T := F64.minnm a b
/-- `fmax(a, b)`: `fmaxnm`. -/
def fmax (a b : T) : T := F64.maxnm a b

/-- `==`, `!=` (`fcmp`), `<`, `<=`, `>`, `>=` (`fcmpe`); `!=` is true for NaNs. -/
def eq (a b : T) : Bool := F64.eq a b
def ne (a b : T) : Bool := !F64.eq a b
def lt (a b : T) : Bool := F64.lt a b
def le (a b : T) : Bool := F64.le a b
def gt (a b : T) : Bool := F64.lt b a
def ge (a b : T) : Bool := F64.le b a

/-- `(float) d` (`fcvt s0, d1`). -/
def toFloat (a : T) : F32 := F64.toF32 a

/-- Integer to `double`: `scvtf d0, w1` / `x1`, `ucvtf d0, w1` / `x1`. -/
def ofInt32 (n : Int32) : T := F64.ofInt32 n
def ofInt64 (n : Int64) : T := F64.ofInt64 n
def ofUInt32 (n : UInt32) : T := F64.ofUInt32 n
def ofUInt64 (n : UInt64) : T := F64.ofUInt64 n
/-- `(double) n` for `__int128` and `unsigned __int128`, rounded to nearest
even (`F64.ofInt128`, `F64.ofUInt128`; no A64 instruction converts a 128-bit
integer).  Both are finite for every operand (`Double.ofInt128_finite`,
`Double.ofUInt128_finite`). -/
def ofInt128 (n : BitVec 128) : T := F64.ofInt128 n
@[inherit_doc ofInt128] def ofUInt128 (n : BitVec 128) : T := F64.ofUInt128 n

/-- Annex F (F.4) `(int32_t) d`: `fcvtzs w0, d1`, value and flags.  Out of
range raises invalid; the unspecified value saturates (NaN: 0). -/
def toInt32AnnexF (a : T) : Int32 × Flags := F64.cvtzs32With a
/-- Annex F `(int64_t) d`: `fcvtzs x0, d1`. -/
def toInt64AnnexF (a : T) : Int64 × Flags := F64.cvtzs64With a
/-- Annex F `(uint32_t) d`: `fcvtzu w0, d1` (a negative value whose integral
part is not 0 gives 0 with invalid). -/
def toUInt32AnnexF (a : T) : UInt32 × Flags := F64.cvtzu32With a
/-- Annex F `(uint64_t) d`: `fcvtzu x0, d1`. -/
def toUInt64AnnexF (a : T) : UInt64 × Flags := F64.cvtzu64With a

end Double

/-! ## `float` (namespace `Single`, avoiding a clash with Lean's `Float`) -/

namespace Single
export IEEEFloat.C.Single (neg fabs copysign signbit isnan isinf isfinite isnormal fpclassify
  toInt32? toInt64? toUInt32? toUInt64? ofUInt128InRange ofUInt128RoundsFinite)

abbrev T := F32

def add (a b : T) : T := F32.add a b
def sub (a b : T) : T := F32.sub a b
def mul (a b : T) : T := F32.mul a b
def div (a b : T) : T := F32.div a b
def sqrt (a : T) : T := F32.sqrt a
/-- `fmaf(x, y, z)`: `fmadd s0, x, y, z`. -/
def fma (x y z : T) : T := F32.madd x y z
/-- `fminf`: `fminnm`. -/
def fmin (a b : T) : T := F32.minnm a b
/-- `fmaxf`: `fmaxnm`. -/
def fmax (a b : T) : T := F32.maxnm a b

def eq (a b : T) : Bool := F32.eq a b
def ne (a b : T) : Bool := !F32.eq a b
def lt (a b : T) : Bool := F32.lt a b
def le (a b : T) : Bool := F32.le a b
def gt (a b : T) : Bool := F32.lt b a
def ge (a b : T) : Bool := F32.le b a

/-- `(double) f` (`fcvt d0, s1`): exact. -/
def toDouble (a : T) : F64 := F32.toF64 a

def ofInt32 (n : Int32) : T := F32.ofInt32 n
def ofInt64 (n : Int64) : T := F32.ofInt64 n
def ofUInt32 (n : UInt32) : T := F32.ofUInt32 n
def ofUInt64 (n : UInt64) : T := F32.ofUInt64 n
/-- `(float) n` for `__int128`, rounded to nearest even (`F32.ofInt128`):
always finite (`Single.ofInt128_finite`). -/
def ofInt128 (n : BitVec 128) : T := F32.ofInt128 n
/-- `(float) n` for `unsigned __int128`, rounded to nearest even
(`F32.ofUInt128`): finite exactly below `2^128 - 2^103`
(`Single.ofUInt128_finite_iff`), `+∞` from there on.  Always defined: the C
view treats every operand as in range (C11 5.2.4.2.2p5, F.1). -/
def ofUInt128 (n : BitVec 128) : T := F32.ofUInt128 n

/-- Annex F `(int32_t) f`: `fcvtzs w0, s1`. -/
def toInt32AnnexF (a : T) : Int32 × Flags := F32.cvtzs32With a
/-- Annex F `(int64_t) f`: `fcvtzs x0, s1`. -/
def toInt64AnnexF (a : T) : Int64 × Flags := F32.cvtzs64With a
/-- Annex F `(uint32_t) f`: `fcvtzu w0, s1`. -/
def toUInt32AnnexF (a : T) : UInt32 × Flags := F32.cvtzu32With a
/-- Annex F `(uint64_t) f`: `fcvtzu x0, s1`. -/
def toUInt64AnnexF (a : T) : UInt64 × Flags := F32.cvtzu64With a

end Single

end C
end AArch64Float
