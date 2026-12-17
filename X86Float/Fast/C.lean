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
to the value type's own fast classification (`IEEEFloat.F64.Fast`), or to a
version on the `UInt` field (`Fast.C`) proved equal.  The Annex F unsigned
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

abbrev T := F64

theorem toBits_ite (c : Prop) [Decidable c] (x y : T) :
    (if c then x else y).toBits = if c then x.toBits else y.toBits := by
  split <;> rfl

def ne (a b : T) : Bool := !F64.eq a b
def gt (a b : T) : Bool := F64.lt b a
def ge (a b : T) : Bool := F64.le b a
def fpclassify (a : T) : X86Float.C.FpCategory := X86Float.C.FpCategory.ofClass (F64.Fast.cls a)
def copysign (x y : T) : T := ⟨(x.bits &&& 0x7FFFFFFFFFFFFFFF) ||| (y.bits &&& 0x8000000000000000)⟩

/-- `C.fmin` with the fast classification and comparison. -/
def fmin (a b : T) : T :=
  if F64.Fast.isNaN a && F64.Fast.isNaN b then F64.ofBits (Bits.quiet (f := Format.binary64) a.toBits)
  else if F64.Fast.isNaN a then b
  else if F64.Fast.isNaN b then a
  else if F64.Fast.isZero a && F64.Fast.isZero b then ⟨a.bits ||| b.bits⟩
  else if F64.cmp a b == .gt then b else a

/-- `C.fmax` with the fast classification and comparison. -/
def fmax (a b : T) : T :=
  if F64.Fast.isNaN a && F64.Fast.isNaN b then F64.ofBits (Bits.quiet (f := Format.binary64) a.toBits)
  else if F64.Fast.isNaN a then b
  else if F64.Fast.isNaN b then a
  else if F64.Fast.isZero a && F64.Fast.isZero b then ⟨a.bits &&& b.bits⟩
  else if F64.cmp a b == .lt then b else a

theorem fmin_eq (a b : T) : fmin a b = X86Float.C.Double.fmin a b := by
  apply F64.ext
  simp only [fmin, X86Float.C.Double.fmin, IEEEFloat.C.fmin, toBits_ite,
    ← F64.isNaN_eq_fast, ← F64.isZero_eq_fast, F64.cmp_eq_spec, F64.isNaN_def, F64.isZero_def]
  rfl

theorem fmax_eq (a b : T) : fmax a b = X86Float.C.Double.fmax a b := by
  apply F64.ext
  simp only [fmax, X86Float.C.Double.fmax, IEEEFloat.C.fmax, toBits_ite,
    ← F64.isNaN_eq_fast, ← F64.isZero_eq_fast, F64.cmp_eq_spec, F64.isNaN_def, F64.isZero_def]
  rfl

theorem copysign_eq (x y : T) : copysign x y = X86Float.C.Double.copysign x y := by
  apply F64.ext
  show _ = (x.toBits &&& ~~~0x8000000000000000#64) ||| (y.toBits &&& 0x8000000000000000#64)
  simp only [copysign, F64.toBits_mk, UInt64.toBitVec_or, UInt64.toBitVec_and]; simp

/-- `C.toUIntAnnexF` (C11 F.4) to `uint32_t`, on the word (`toUIntAnnexFU`). -/
def toUInt32AnnexF (a : T) : UInt32 × Flags :=
  let r := toUIntAnnexFU C64 32 a.bits; (UInt32.ofBitVec r.1, r.2)
/-- `C.toUIntAnnexF` (C11 F.4) to `uint64_t`, on the word (`toUIntAnnexFU`). -/
def toUInt64AnnexF (a : T) : UInt64 × Flags :=
  let r := toUIntAnnexFU C64 64 a.bits; (UInt64.ofBitVec r.1, r.2)

theorem toUInt32AnnexF_eq (a : T) : toUInt32AnnexF a = X86Float.C.Double.toUInt32AnnexF a := by
  have h := toUIntAnnexFU_eq good_binary64 32 (by decide) (by decide) a.toBits
  rw [toNat_bits64] at h
  simp only [toUInt32AnnexF, X86Float.C.Double.toUInt32AnnexF, X86Float.C.toUIntAnnexF, C64, h]; rfl
theorem toUInt64AnnexF_eq (a : T) : toUInt64AnnexF a = X86Float.C.Double.toUInt64AnnexF a := by
  have h := toUIntAnnexFU_eq good_binary64 64 (by decide) (by decide) a.toBits
  rw [toNat_bits64] at h
  simp only [toUInt64AnnexF, X86Float.C.Double.toUInt64AnnexF, X86Float.C.toUIntAnnexF, C64, h]; rfl

end Double

namespace Single

abbrev T := F32

theorem toBits_ite (c : Prop) [Decidable c] (x y : T) :
    (if c then x else y).toBits = if c then x.toBits else y.toBits := by
  split <;> rfl

def ne (a b : T) : Bool := !F32.eq a b
def gt (a b : T) : Bool := F32.lt b a
def ge (a b : T) : Bool := F32.le b a
def fpclassify (a : T) : X86Float.C.FpCategory := X86Float.C.FpCategory.ofClass (F32.Fast.cls a)
def copysign (x y : T) : T := ⟨(x.bits &&& 0x7FFFFFFF) ||| (y.bits &&& 0x80000000)⟩

/-- `C.fmin` with the fast classification and comparison. -/
def fmin (a b : T) : T :=
  if F32.Fast.isNaN a && F32.Fast.isNaN b then F32.ofBits (Bits.quiet (f := Format.binary32) a.toBits)
  else if F32.Fast.isNaN a then b
  else if F32.Fast.isNaN b then a
  else if F32.Fast.isZero a && F32.Fast.isZero b then ⟨a.bits ||| b.bits⟩
  else if F32.cmp a b == .gt then b else a

/-- `C.fmax` with the fast classification and comparison. -/
def fmax (a b : T) : T :=
  if F32.Fast.isNaN a && F32.Fast.isNaN b then F32.ofBits (Bits.quiet (f := Format.binary32) a.toBits)
  else if F32.Fast.isNaN a then b
  else if F32.Fast.isNaN b then a
  else if F32.Fast.isZero a && F32.Fast.isZero b then ⟨a.bits &&& b.bits⟩
  else if F32.cmp a b == .lt then b else a

theorem fmin_eq (a b : T) : fmin a b = X86Float.C.Single.fmin a b := by
  apply F32.ext
  simp only [fmin, X86Float.C.Single.fmin, IEEEFloat.C.fmin, toBits_ite,
    ← F32.isNaN_eq_fast, ← F32.isZero_eq_fast, F32.cmp_eq_spec, F32.isNaN_def, F32.isZero_def]
  rfl

theorem fmax_eq (a b : T) : fmax a b = X86Float.C.Single.fmax a b := by
  apply F32.ext
  simp only [fmax, X86Float.C.Single.fmax, IEEEFloat.C.fmax, toBits_ite,
    ← F32.isNaN_eq_fast, ← F32.isZero_eq_fast, F32.cmp_eq_spec, F32.isNaN_def, F32.isZero_def]
  rfl

theorem copysign_eq (x y : T) : copysign x y = X86Float.C.Single.copysign x y := by
  apply F32.ext
  show _ = (x.toBits &&& ~~~0x80000000#32) ||| (y.toBits &&& 0x80000000#32)
  simp only [copysign, F32.toBits_mk, UInt32.toBitVec_or, UInt32.toBitVec_and]; simp

/-- `C.toUIntAnnexF` (C11 F.4) to `uint32_t`, on the word (`toUIntAnnexFU`). -/
def toUInt32AnnexF (a : T) : UInt32 × Flags :=
  let r := toUIntAnnexFU C32 32 (w32 a); (UInt32.ofBitVec r.1, r.2)
/-- `C.toUIntAnnexF` (C11 F.4) to `uint64_t`, on the word (`toUIntAnnexFU`). -/
def toUInt64AnnexF (a : T) : UInt64 × Flags :=
  let r := toUIntAnnexFU C32 64 (w32 a); (UInt64.ofBitVec r.1, r.2)

theorem toUInt32AnnexF_eq (a : T) : toUInt32AnnexF a = X86Float.C.Single.toUInt32AnnexF a := by
  have h := toUIntAnnexFU_eq good_binary32 32 (by decide) (by decide) a.toBits
  rw [toNat_w32'] at h
  simp only [toUInt32AnnexF, X86Float.C.Single.toUInt32AnnexF, X86Float.C.toUIntAnnexF, C32, h]; rfl
theorem toUInt64AnnexF_eq (a : T) : toUInt64AnnexF a = X86Float.C.Single.toUInt64AnnexF a := by
  have h := toUIntAnnexFU_eq good_binary32 64 (by decide) (by decide) a.toBits
  rw [toNat_w32'] at h
  simp only [toUInt64AnnexF, X86Float.C.Single.toUInt64AnnexF, X86Float.C.toUIntAnnexF, C32, h]; rfl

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
@[csimp] theorem neg_eq_fast : @neg = @F64.Fast.neg := by funext a; simp only [neg, F64.neg_eq_fast]
@[csimp] theorem fabs_eq_fast : @fabs = @F64.Fast.abs := by funext a; simp only [fabs, F64.abs_eq_fast]
@[csimp] theorem fmin_eq_fast : @fmin = @Fast.C.Double.fmin := by
  funext a b; exact (Fast.C.Double.fmin_eq a b).symm
@[csimp] theorem fmax_eq_fast : @fmax = @Fast.C.Double.fmax := by
  funext a b; exact (Fast.C.Double.fmax_eq a b).symm
@[csimp] theorem copysign_eq_fast : @copysign = @Fast.C.Double.copysign := by
  funext x y; exact (Fast.C.Double.copysign_eq x y).symm
@[csimp] theorem signbit_eq_fast : @signbit = @F64.Fast.sign := by
  funext a; exact congrFun F64.sign_eq_fast a
@[csimp] theorem isnan_eq_fast : @isnan = @F64.Fast.isNaN := by
  funext a; exact congrFun F64.isNaN_eq_fast a
@[csimp] theorem isinf_eq_fast : @isinf = @F64.Fast.isInf := by
  funext a; exact congrFun F64.isInf_eq_fast a
@[csimp] theorem isfinite_eq_fast : @isfinite = @F64.Fast.isFinite := by
  funext a; exact congrFun F64.isFinite_eq_fast a
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.C.Double.fpclassify := by
  funext a; simp only [Fast.C.Double.fpclassify, ← F64.cls_eq_fast]; rfl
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
@[csimp] theorem neg_eq_fast : @neg = @F32.Fast.neg := by funext a; simp only [neg, F32.neg_eq_fast]
@[csimp] theorem fabs_eq_fast : @fabs = @F32.Fast.abs := by funext a; simp only [fabs, F32.abs_eq_fast]
@[csimp] theorem fmin_eq_fast : @fmin = @Fast.C.Single.fmin := by
  funext a b; exact (Fast.C.Single.fmin_eq a b).symm
@[csimp] theorem fmax_eq_fast : @fmax = @Fast.C.Single.fmax := by
  funext a b; exact (Fast.C.Single.fmax_eq a b).symm
@[csimp] theorem copysign_eq_fast : @copysign = @Fast.C.Single.copysign := by
  funext x y; exact (Fast.C.Single.copysign_eq x y).symm
@[csimp] theorem signbit_eq_fast : @signbit = @F32.Fast.sign := by
  funext a; exact congrFun F32.sign_eq_fast a
@[csimp] theorem isnan_eq_fast : @isnan = @F32.Fast.isNaN := by
  funext a; exact congrFun F32.isNaN_eq_fast a
@[csimp] theorem isinf_eq_fast : @isinf = @F32.Fast.isInf := by
  funext a; exact congrFun F32.isInf_eq_fast a
@[csimp] theorem isfinite_eq_fast : @isfinite = @F32.Fast.isFinite := by
  funext a; exact congrFun F32.isFinite_eq_fast a
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.C.Single.fpclassify := by
  funext a; simp only [Fast.C.Single.fpclassify, ← F32.cls_eq_fast]; rfl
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
