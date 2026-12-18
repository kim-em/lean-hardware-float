/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C.Basic
public import X86Float.Fast.Csimp

open IEEEFloat

@[expose] public section

/-!
# `@[csimp]` hooks for the C view

`X86Float/C/Basic.lean` defines `C.Double` / `C.Single` on top of the `F64` / `F32`
API and of format-generic definitions (`C.fmin`, `C.fpclassify`, ...).  It is
compiled without the hooks of `X86Float/Fast/Csimp.lean`, so each of its
functions gets its own hook here: to the `Fast` API function it forwards to,
or to a `UInt64` version (`Fast.C`) proved equal.  The Annex F unsigned
conversions `toUInt32AnnexF`/`toUInt64AnnexF`, which have no x86 instruction,
run the integer kernel `IEEEFloat.Fast.toUIntAnnexFU` on the word.

`Fast.C.Double` and `Fast.C.Single` use the names of `C.Double` and
`C.Single`, so with both `X86Float` and `X86Float.Fast` open, `C.Double.fmin`
and the rest are ambiguous; write `X86Float.C.Double.fmin` or
`Fast.C.Double.fmin`.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast
namespace C

namespace Double

abbrev T := BitVec 64

def ne (a b : T) : Bool := !F64.eq a b
def gt (a b : T) : Bool := F64.lt b a
def ge (a b : T) : Bool := F64.le b a
def fpclassify (a : T) : X86Float.C.FpCategory := X86Float.C.FpCategory.ofClass (F64.cls a)
def copysign (x y : T) : T :=
  ((x.toNat.toUInt64 &&& 0x7FFFFFFFFFFFFFFF) ||| (y.toNat.toUInt64 &&& 0x8000000000000000)).toBitVec

/-- `C.fmin` with the fast classification and comparison. -/
def fmin (a b : T) : T :=
  if F64.isNaN a && F64.isNaN b then Bits.quiet (f := Format.binary64) a
  else if F64.isNaN a then b
  else if F64.isNaN b then a
  else if F64.isZero a && F64.isZero b then a ||| b
  else if F64.cmp a b == .gt then b else a

/-- `C.fmax` with the fast classification and comparison. -/
def fmax (a b : T) : T :=
  if F64.isNaN a && F64.isNaN b then Bits.quiet (f := Format.binary64) a
  else if F64.isNaN a then b
  else if F64.isNaN b then a
  else if F64.isZero a && F64.isZero b then a &&& b
  else if F64.cmp a b == .lt then b else a

theorem fmin_eq (a b : T) : fmin a b = IEEEFloat.C.fmin (f := Format.binary64) a b := by
  simp only [fmin, IEEEFloat.C.fmin, F64.isNaN_eq, F64.isZero_eq, F64.cmp_eq_spec]; rfl

theorem fmax_eq (a b : T) : fmax a b = IEEEFloat.C.fmax (f := Format.binary64) a b := by
  simp only [fmax, IEEEFloat.C.fmax, F64.isNaN_eq, F64.isZero_eq, F64.cmp_eq_spec]; rfl

theorem copysign_eq (x y : T) : copysign x y = IEEEFloat.C.copysign (f := Format.binary64) x y := by
  show _ = (x &&& ~~~0x8000000000000000#64) ||| (y &&& 0x8000000000000000#64)
  rw [copysign, UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_and]; simp

/-- `C.toUIntAnnexF` (C11 F.4) to `uint32_t`, on the word (`toUIntAnnexFU`). -/
def toUInt32AnnexF (a : T) : BitVec 32 × Flags := toUIntAnnexFU C64 32 a.toNat.toUInt64
/-- `C.toUIntAnnexF` (C11 F.4) to `uint64_t`, on the word (`toUIntAnnexFU`). -/
def toUInt64AnnexF (a : T) : BitVec 64 × Flags := toUIntAnnexFU C64 64 a.toNat.toUInt64

theorem toUInt32AnnexF_eq (a : T) :
    toUInt32AnnexF a = X86Float.C.toUIntAnnexF (f := Format.binary64) 32 a := by
  unfold toUInt32AnnexF X86Float.C.toUIntAnnexF
  exact toUIntAnnexFU_eq good_binary64 32 (by decide) (by decide) a

theorem toUInt64AnnexF_eq (a : T) :
    toUInt64AnnexF a = X86Float.C.toUIntAnnexF (f := Format.binary64) 64 a := by
  unfold toUInt64AnnexF X86Float.C.toUIntAnnexF
  exact toUIntAnnexFU_eq good_binary64 64 (by decide) (by decide) a

end Double

namespace Single

abbrev T := BitVec 32

def ne (a b : T) : Bool := !F32.eq a b
def gt (a b : T) : Bool := F32.lt b a
def ge (a b : T) : Bool := F32.le b a
def fpclassify (a : T) : X86Float.C.FpCategory := X86Float.C.FpCategory.ofClass (F32.cls a)
def copysign (x y : T) : T :=
  ((x.toNat.toUInt32 &&& 0x7FFFFFFF) ||| (y.toNat.toUInt32 &&& 0x80000000)).toBitVec

/-- `C.fmin` with the fast classification and comparison. -/
def fmin (a b : T) : T :=
  if F32.isNaN a && F32.isNaN b then Bits.quiet (f := Format.binary32) a
  else if F32.isNaN a then b
  else if F32.isNaN b then a
  else if F32.isZero a && F32.isZero b then a ||| b
  else if F32.cmp a b == .gt then b else a

/-- `C.fmax` with the fast classification and comparison. -/
def fmax (a b : T) : T :=
  if F32.isNaN a && F32.isNaN b then Bits.quiet (f := Format.binary32) a
  else if F32.isNaN a then b
  else if F32.isNaN b then a
  else if F32.isZero a && F32.isZero b then a &&& b
  else if F32.cmp a b == .lt then b else a

theorem fmin_eq (a b : T) : fmin a b = IEEEFloat.C.fmin (f := Format.binary32) a b := by
  simp only [fmin, IEEEFloat.C.fmin, F32.isNaN_eq, F32.isZero_eq, F32.cmp_eq_spec]; rfl

theorem fmax_eq (a b : T) : fmax a b = IEEEFloat.C.fmax (f := Format.binary32) a b := by
  simp only [fmax, IEEEFloat.C.fmax, F32.isNaN_eq, F32.isZero_eq, F32.cmp_eq_spec]; rfl

theorem copysign_eq (x y : T) : copysign x y = IEEEFloat.C.copysign (f := Format.binary32) x y := by
  show _ = (x &&& ~~~0x80000000#32) ||| (y &&& 0x80000000#32)
  rw [copysign, UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_and]; simp

/-- `C.toUIntAnnexF` (C11 F.4) to `uint32_t`, on the word (`toUIntAnnexFU`). -/
def toUInt32AnnexF (a : T) : BitVec 32 × Flags := toUIntAnnexFU C32 32 a.toNat.toUInt64
/-- `C.toUIntAnnexF` (C11 F.4) to `uint64_t`, on the word (`toUIntAnnexFU`). -/
def toUInt64AnnexF (a : T) : BitVec 64 × Flags := toUIntAnnexFU C32 64 a.toNat.toUInt64

theorem toUInt32AnnexF_eq (a : T) :
    toUInt32AnnexF a = X86Float.C.toUIntAnnexF (f := Format.binary32) 32 a := by
  unfold toUInt32AnnexF X86Float.C.toUIntAnnexF
  exact toUIntAnnexFU_eq good_binary32 32 (by decide) (by decide) a

theorem toUInt64AnnexF_eq (a : T) :
    toUInt64AnnexF a = X86Float.C.toUIntAnnexF (f := Format.binary32) 64 a := by
  unfold toUInt64AnnexF X86Float.C.toUIntAnnexF
  exact toUIntAnnexFU_eq good_binary32 64 (by decide) (by decide) a

end Single

end C
end Fast

namespace C
open IEEEFloat.C

namespace Double

@[csimp] theorem add_eq_fast : @add = @Fast.F64.add := by funext a b; simp only [add, F64.add_eq_fast]
@[csimp] theorem sub_eq_fast : @sub = @Fast.F64.sub := by funext a b; simp only [sub, F64.sub_eq_fast]
@[csimp] theorem mul_eq_fast : @mul = @Fast.F64.mul := by funext a b; simp only [mul, F64.mul_eq_fast]
@[csimp] theorem div_eq_fast : @div = @Fast.F64.div := by funext a b; simp only [div, F64.div_eq_fast]
@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.F64.sqrt := by funext a; simp only [sqrt, F64.sqrt_eq_fast]
@[csimp] theorem fma_eq_fast : @fma = @Fast.F64.fma := by funext x y z; simp only [fma, F64.fma_eq_fast]
@[csimp] theorem neg_eq_fast : @neg = @Fast.F64.neg := by funext a; simp only [neg, F64.neg_eq_fast]
@[csimp] theorem fabs_eq_fast : @fabs = @Fast.F64.abs := by funext a; simp only [fabs, F64.abs_eq_fast]
@[csimp] theorem fmin_eq_fast : @fmin = @Fast.C.Double.fmin := by
  funext a b; exact (Fast.C.Double.fmin_eq a b).symm
@[csimp] theorem fmax_eq_fast : @fmax = @Fast.C.Double.fmax := by
  funext a b; exact (Fast.C.Double.fmax_eq a b).symm
@[csimp] theorem copysign_eq_fast : @copysign = @Fast.C.Double.copysign := by
  funext x y; exact (Fast.C.Double.copysign_eq x y).symm
@[csimp] theorem signbit_eq_fast : @signbit = @Fast.F64.signbit := by
  funext a; exact (Fast.F64.signbit_eq a).symm
@[csimp] theorem isnan_eq_fast : @isnan = @Fast.F64.isNaN := by
  funext a; exact (Fast.F64.isNaN_eq a).symm
@[csimp] theorem isinf_eq_fast : @isinf = @Fast.F64.isInf := by
  funext a; exact (Fast.F64.isInf_eq a).symm
@[csimp] theorem isfinite_eq_fast : @isfinite = @Fast.F64.isFinite := by
  funext a; exact (Fast.F64.isFinite_eq a).symm
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.C.Double.fpclassify := by
  funext a; simp only [fpclassify, C.fpclassify, Fast.C.Double.fpclassify, Fast.F64.cls_eq]; rfl
@[csimp] theorem eq_eq_fast : @eq = @Fast.F64.eq := by funext a b; simp only [eq, F64.eq_eq_fast]
@[csimp] theorem ne_eq_fast : @ne = @Fast.C.Double.ne := by
  funext a b; simp only [ne, Fast.C.Double.ne, F64.eq_eq_fast]
@[csimp] theorem lt_eq_fast : @lt = @Fast.F64.lt := by funext a b; simp only [lt, F64.lt_eq_fast]
@[csimp] theorem le_eq_fast : @le = @Fast.F64.le := by funext a b; simp only [le, F64.le_eq_fast]
@[csimp] theorem gt_eq_fast : @gt = @Fast.C.Double.gt := by
  funext a b; simp only [gt, Fast.C.Double.gt, F64.lt_eq_fast]
@[csimp] theorem ge_eq_fast : @ge = @Fast.C.Double.ge := by
  funext a b; simp only [ge, Fast.C.Double.ge, F64.le_eq_fast]
@[csimp] theorem toFloat_eq_fast : @toFloat = @Fast.F64.toF32 := by
  funext a; simp only [toFloat, F64.toF32_eq_fast]
@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @Fast.F64.ofInt32 := by
  funext n; simp only [ofInt32, F64.ofInt32_eq_fast]
@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.F64.ofInt64 := by
  funext n; simp only [ofInt64, F64.ofInt64_eq_fast]
@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @Fast.F64.ofUInt32 := by
  funext n; simp only [ofUInt32, F64.ofUInt32_eq_fast]
@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.F64.ofUInt64 := by
  funext n; simp only [ofUInt64, F64.ofUInt64_eq_fast]
@[csimp] theorem ofInt128_eq_fast : @ofInt128 = @Fast.F64.ofInt128 := by
  funext n; simp only [ofInt128, F64.ofInt128_eq_fast]
@[csimp] theorem ofUInt128_eq_fast : @ofUInt128 = @Fast.F64.ofUInt128 := by
  funext n; simp only [ofUInt128, F64.ofUInt128_eq_fast]
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.F64.toInt32? := by
  funext a; simp only [toInt32?, F64.toInt32?_eq_fast]
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.F64.toInt64? := by
  funext a; simp only [toInt64?, F64.toInt64?_eq_fast]
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.F64.toUInt32? := by
  funext a; simp only [toUInt32?, F64.toUInt32?_eq_fast]
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.F64.toUInt64? := by
  funext a; simp only [toUInt64?, F64.toUInt64?_eq_fast]
@[csimp] theorem toInt32AnnexF_eq_fast : @toInt32AnnexF = @Fast.F64.cvtt32With := by
  funext a; simp only [toInt32AnnexF, F64.cvtt32With_eq_fast]
@[csimp] theorem toInt64AnnexF_eq_fast : @toInt64AnnexF = @Fast.F64.cvtt64With := by
  funext a; simp only [toInt64AnnexF, F64.cvtt64With_eq_fast]
@[csimp] theorem toUInt32AnnexF_eq_fast : @toUInt32AnnexF = @Fast.C.Double.toUInt32AnnexF := by
  funext a; exact (Fast.C.Double.toUInt32AnnexF_eq a).symm
@[csimp] theorem toUInt64AnnexF_eq_fast : @toUInt64AnnexF = @Fast.C.Double.toUInt64AnnexF := by
  funext a; exact (Fast.C.Double.toUInt64AnnexF_eq a).symm

end Double

namespace Single

@[csimp] theorem add_eq_fast : @add = @Fast.F32.add := by funext a b; simp only [add, F32.add_eq_fast]
@[csimp] theorem sub_eq_fast : @sub = @Fast.F32.sub := by funext a b; simp only [sub, F32.sub_eq_fast]
@[csimp] theorem mul_eq_fast : @mul = @Fast.F32.mul := by funext a b; simp only [mul, F32.mul_eq_fast]
@[csimp] theorem div_eq_fast : @div = @Fast.F32.div := by funext a b; simp only [div, F32.div_eq_fast]
@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.F32.sqrt := by funext a; simp only [sqrt, F32.sqrt_eq_fast]
@[csimp] theorem fma_eq_fast : @fma = @Fast.F32.fma := by funext x y z; simp only [fma, F32.fma_eq_fast]
@[csimp] theorem neg_eq_fast : @neg = @Fast.F32.neg := by funext a; simp only [neg, F32.neg_eq_fast]
@[csimp] theorem fabs_eq_fast : @fabs = @Fast.F32.abs := by funext a; simp only [fabs, F32.abs_eq_fast]
@[csimp] theorem fmin_eq_fast : @fmin = @Fast.C.Single.fmin := by
  funext a b; exact (Fast.C.Single.fmin_eq a b).symm
@[csimp] theorem fmax_eq_fast : @fmax = @Fast.C.Single.fmax := by
  funext a b; exact (Fast.C.Single.fmax_eq a b).symm
@[csimp] theorem copysign_eq_fast : @copysign = @Fast.C.Single.copysign := by
  funext x y; exact (Fast.C.Single.copysign_eq x y).symm
@[csimp] theorem signbit_eq_fast : @signbit = @Fast.F32.signbit := by
  funext a; exact (Fast.F32.signbit_eq a).symm
@[csimp] theorem isnan_eq_fast : @isnan = @Fast.F32.isNaN := by
  funext a; exact (Fast.F32.isNaN_eq a).symm
@[csimp] theorem isinf_eq_fast : @isinf = @Fast.F32.isInf := by
  funext a; exact (Fast.F32.isInf_eq a).symm
@[csimp] theorem isfinite_eq_fast : @isfinite = @Fast.F32.isFinite := by
  funext a; exact (Fast.F32.isFinite_eq a).symm
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.C.Single.fpclassify := by
  funext a; simp only [fpclassify, C.fpclassify, Fast.C.Single.fpclassify, Fast.F32.cls_eq]; rfl
@[csimp] theorem eq_eq_fast : @eq = @Fast.F32.eq := by funext a b; simp only [eq, F32.eq_eq_fast]
@[csimp] theorem ne_eq_fast : @ne = @Fast.C.Single.ne := by
  funext a b; simp only [ne, Fast.C.Single.ne, F32.eq_eq_fast]
@[csimp] theorem lt_eq_fast : @lt = @Fast.F32.lt := by funext a b; simp only [lt, F32.lt_eq_fast]
@[csimp] theorem le_eq_fast : @le = @Fast.F32.le := by funext a b; simp only [le, F32.le_eq_fast]
@[csimp] theorem gt_eq_fast : @gt = @Fast.C.Single.gt := by
  funext a b; simp only [gt, Fast.C.Single.gt, F32.lt_eq_fast]
@[csimp] theorem ge_eq_fast : @ge = @Fast.C.Single.ge := by
  funext a b; simp only [ge, Fast.C.Single.ge, F32.le_eq_fast]
@[csimp] theorem toDouble_eq_fast : @toDouble = @Fast.F32.toF64 := by
  funext a; simp only [toDouble, F32.toF64_eq_fast]
@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @Fast.F32.ofInt32 := by
  funext n; simp only [ofInt32, F32.ofInt32_eq_fast]
@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.F32.ofInt64 := by
  funext n; simp only [ofInt64, F32.ofInt64_eq_fast]
@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @Fast.F32.ofUInt32 := by
  funext n; simp only [ofUInt32, F32.ofUInt32_eq_fast]
@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.F32.ofUInt64 := by
  funext n; simp only [ofUInt64, F32.ofUInt64_eq_fast]
@[csimp] theorem ofInt128_eq_fast : @ofInt128 = @Fast.F32.ofInt128 := by
  funext n; simp only [ofInt128, F32.ofInt128_eq_fast]
@[csimp] theorem ofUInt128_eq_fast : @ofUInt128 = @Fast.F32.ofUInt128 := by
  funext n; simp only [ofUInt128, F32.ofUInt128_eq_fast]
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.F32.toInt32? := by
  funext a; simp only [toInt32?, F32.toInt32?_eq_fast]
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.F32.toInt64? := by
  funext a; simp only [toInt64?, F32.toInt64?_eq_fast]
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.F32.toUInt32? := by
  funext a; simp only [toUInt32?, F32.toUInt32?_eq_fast]
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.F32.toUInt64? := by
  funext a; simp only [toUInt64?, F32.toUInt64?_eq_fast]
@[csimp] theorem toInt32AnnexF_eq_fast : @toInt32AnnexF = @Fast.F32.cvtt32With := by
  funext a; simp only [toInt32AnnexF, F32.cvtt32With_eq_fast]
@[csimp] theorem toInt64AnnexF_eq_fast : @toInt64AnnexF = @Fast.F32.cvtt64With := by
  funext a; simp only [toInt64AnnexF, F32.cvtt64With_eq_fast]
@[csimp] theorem toUInt32AnnexF_eq_fast : @toUInt32AnnexF = @Fast.C.Single.toUInt32AnnexF := by
  funext a; exact (Fast.C.Single.toUInt32AnnexF_eq a).symm
@[csimp] theorem toUInt64AnnexF_eq_fast : @toUInt64AnnexF = @Fast.C.Single.toUInt64AnnexF := by
  funext a; exact (Fast.C.Single.toUInt64AnnexF_eq a).symm

end Single

end C
end X86Float
