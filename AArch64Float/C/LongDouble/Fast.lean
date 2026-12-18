/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.LongDouble.Basic
public import AArch64Float.F128

@[expose] public section

/-!
# `long double` bit operations in compiled code

Most `C.LongDouble` operations are `F128` calls and compile through the
hooks of `AArch64Float/F128/Fast/Csimp.lean`.  The sign operations and the
classification (`neg`, `fabs`, `signbit`, `isnan`, `isinf`, `isfinite`,
`isnormal`, `fpclassify`) are those of the value type, hooked here to its
word forms (`IEEEFloat.F128.Fast`); `copysign` gets a version on the words,
a mask of the two `hi` fields.  `fmin` and `fmax`, the generic C
definitions at binary128 (`IEEEFloat.C.fmin`, `fmax`), get a field-reading
implementation over `Nat` (`AArch64Float.C.LongDouble.Fast`), proved equal
and installed with `@[csimp]`.  This file also hooks every `long double`
operation that is a direct `F128` call (see below).
-/

namespace AArch64Float
namespace C.LongDouble
namespace Fast

open IEEEFloat IEEEFloat.Fast.N AArch64Float.F128.Fast
open AArch64Float.F128 (fmt)
open AArch64Float.C.LongDouble (T)

theorem wf : fmt.WF := by decide

/-- `fmin` with the comparison of the fast kernels. -/
@[inline] def fminG (f : Format) (a b : Bits f) : Bits f :=
  if isNaNG f a && isNaNG f b then quietG f a
  else if isNaNG f a then b
  else if isNaNG f b then a
  else if isZeroG f a && isZeroG f b then a ||| b
  else match cmpG f a b with
    | .gt => b
    | _ => a

/-- `fmax` with the comparison of the fast kernels. -/
@[inline] def fmaxG (f : Format) (a b : Bits f) : Bits f :=
  if isNaNG f a && isNaNG f b then quietG f a
  else if isNaNG f a then b
  else if isNaNG f b then a
  else if isZeroG f a && isZeroG f b then a &&& b
  else match cmpG f a b with
    | .lt => b
    | _ => a

theorem fminG_eq {f : Format} (hf : f.WF) (a b : Bits f) : fminG f a b = IEEEFloat.C.fmin a b := by
  unfold fminG IEEEFloat.C.fmin
  rw [isNaNG_eq, isNaNG_eq, isZeroG_eq hf, isZeroG_eq hf, quietG_eq, cmpG_eq hf, Ref.cmp_eq_spec]
  split <;> (try rfl)
  split <;> (try rfl)
  split <;> (try rfl)
  split <;> (try rfl)
  cases Spec.cmp f a b <;> rfl

theorem fmaxG_eq {f : Format} (hf : f.WF) (a b : Bits f) : fmaxG f a b = IEEEFloat.C.fmax a b := by
  unfold fmaxG IEEEFloat.C.fmax
  rw [isNaNG_eq, isNaNG_eq, isZeroG_eq hf, isZeroG_eq hf, quietG_eq, cmpG_eq hf, Ref.cmp_eq_spec]
  split <;> (try rfl)
  split <;> (try rfl)
  split <;> (try rfl)
  split <;> (try rfl)
  cases Spec.cmp f a b <;> rfl

def fmin (a b : T) : T := F128.ofBits (fminG fmt a.toBits b.toBits)
def fmax (a b : T) : T := F128.ofBits (fmaxG fmt a.toBits b.toBits)
def copysign (x y : T) : T := ⟨x.lo, (x.hi &&& 0x7FFFFFFFFFFFFFFF) ||| (y.hi &&& 0x8000000000000000)⟩
def fpclassify (a : T) : C.FpCategory := C.FpCategory.ofClass (F128.Fast.cls a)

private theorem copysign_eq (x y : T) : copysign x y = AArch64Float.C.LongDouble.copysign x y := by
  apply F128.ext
  refine Eq.trans ?_ (F128.toBits_ofBits _).symm
  show (x.hi &&& 0x7FFFFFFFFFFFFFFF ||| y.hi &&& 0x8000000000000000).toBitVec ++ x.lo.toBitVec =
    ((x.hi.toBitVec ++ x.lo.toBitVec) &&& ~~~(BitVec.ofNat 128 (2 ^ 127))) |||
    ((y.hi.toBitVec ++ y.lo.toBitVec) &&& BitVec.ofNat 128 (2 ^ 127))
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
    UInt64.toBitVec_and, UInt64.toBitVec_or]
  split
  · rw [BitVec.getElem_eq_testBit_toNat (BitVec.ofNat 128 _)]
    show _ = ((_ && !Nat.testBit ((2 ^ 127) % 2 ^ 128) i) || (_ && Nat.testBit ((2 ^ 127) % 2 ^ 128) i))
    rw [Nat.mod_eq_of_lt (by decide), Nat.testBit_two_pow]
    have : ¬ (127 = i) := by lia
    simp [this]
  · rw [BitVec.getElem_eq_testBit_toNat (BitVec.ofNat 128 _),
      BitVec.getElem_eq_testBit_toNat (UInt64.toBitVec _),
      BitVec.getElem_eq_testBit_toNat (UInt64.toBitVec _)]
    show ((_ && Nat.testBit (2 ^ 63 - 1) (i - 64)) || (_ && Nat.testBit (2 ^ 63) (i - 64))) =
      ((_ && !Nat.testBit ((2 ^ 127) % 2 ^ 128) i) || (_ && Nat.testBit ((2 ^ 127) % 2 ^ 128) i))
    rw [Nat.mod_eq_of_lt (by decide), Nat.testBit_two_pow, Nat.testBit_two_pow,
      Nat.testBit_two_pow_sub_one]
    by_cases h : i = 127
    · subst h; simp
    · have : i - 64 < 63 := by lia
      have h' : ¬ (63 = i - 64) := by lia
      simp [this, Ne.symm h, h']

def ne (a b : T) : Bool := !F128.Fast.eq a b
def gt (a b : T) : Bool := F128.Fast.lt b a
def ge (a b : T) : Bool := F128.Fast.le b a
def cmpPred (p : CmpPred) (a b : T) : Bool := p.holds (F128.Fast.cmp a b)

/-- `LongDouble.convertEval` (the contract's conversions at round to nearest
even) through the fast conversion kernel. -/
def convertEval (src dst : Format) (a : Bits src) : Bits dst := (convG src dst .nearestEven a).1

end Fast
end C.LongDouble

namespace C
namespace LongDouble

open IEEEFloat

@[csimp] theorem fmin_eq_fast : @fmin = @C.LongDouble.Fast.fmin := by
  funext a b
  exact congrArg F128.ofBits (C.LongDouble.Fast.fminG_eq C.LongDouble.Fast.wf a.toBits b.toBits).symm
@[csimp] theorem fmax_eq_fast : @fmax = @C.LongDouble.Fast.fmax := by
  funext a b
  exact congrArg F128.ofBits (C.LongDouble.Fast.fmaxG_eq C.LongDouble.Fast.wf a.toBits b.toBits).symm
@[csimp] theorem copysign_eq_fast : @copysign = @C.LongDouble.Fast.copysign := by
  funext x y; exact (C.LongDouble.Fast.copysign_eq x y).symm
@[csimp] theorem neg_eq_fast : @neg = @F128.Fast.neg := by funext a; simp only [neg, F128.neg_eq_fast]
@[csimp] theorem fabs_eq_fast : @fabs = @F128.Fast.abs := by funext a; simp only [fabs, F128.abs_eq_fast]
@[csimp] theorem signbit_eq_fast : @signbit = @F128.Fast.sign := by
  funext a; exact congrFun F128.sign_eq_fast a
@[csimp] theorem isnan_eq_fast : @isnan = @F128.Fast.isNaN := by
  funext a; exact congrFun F128.isNaN_eq_fast a
@[csimp] theorem isinf_eq_fast : @isinf = @F128.Fast.isInf := by
  funext a; exact congrFun F128.isInf_eq_fast a
@[csimp] theorem isfinite_eq_fast : @isfinite = @F128.Fast.isFinite := by
  funext a; exact congrFun F128.isFinite_eq_fast a
@[csimp] theorem isnormal_eq_fast : @isnormal = @F128.Fast.isNormal := by
  funext a; exact congrFun F128.isNormal_eq_fast a
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @C.LongDouble.Fast.fpclassify := by
  funext a; simp only [C.LongDouble.Fast.fpclassify, ← F128.cls_eq_fast]; rfl

/-! ## The direct `F128` calls

A `long double` operation that is an `F128` call is compiled in
`AArch64Float/C/LongDouble/Basic.lean`, where the `F128` hooks are not
visible, and a caller that inlines it gets the unhooked `F128` call.  Each
gets its own hook, to the `F128` fast implementation. -/

@[csimp] theorem add_eq_fast : @add = @F128.Fast.add := by
  funext a b; show F128.add a b = _; rw [F128.add_eq_fast]
@[csimp] theorem sub_eq_fast : @sub = @F128.Fast.sub := by
  funext a b; show F128.sub a b = _; rw [F128.sub_eq_fast]
@[csimp] theorem mul_eq_fast : @mul = @F128.Fast.mul := by
  funext a b; show F128.mul a b = _; rw [F128.mul_eq_fast]
@[csimp] theorem div_eq_fast : @div = @F128.Fast.div := by
  funext a b; show F128.div a b = _; rw [F128.div_eq_fast]
@[csimp] theorem sqrt_eq_fast : @sqrt = @F128.Fast.sqrt := by
  funext a; show F128.sqrt a = _; rw [F128.sqrt_eq_fast]
@[csimp] theorem fma_eq_fast : @fma = @F128.Fast.fma := by
  funext a b c; show F128.fma a b c = _; rw [F128.fma_eq_fast]
@[csimp] theorem eq_eq_fast : @eq = @F128.Fast.eq := by
  funext a b; show F128.eq a b = _; rw [F128.eq_eq_fast]
@[csimp] theorem lt_eq_fast : @lt = @F128.Fast.lt := by
  funext a b; show F128.lt a b = _; rw [F128.lt_eq_fast]
@[csimp] theorem le_eq_fast : @le = @F128.Fast.le := by
  funext a b; show F128.le a b = _; rw [F128.le_eq_fast]
@[csimp] theorem toFloat_eq_fast : @toFloat = @F128.Fast.toF32 := by
  funext a; show F128.toF32 a = _; rw [F128.toF32_eq_fast]
@[csimp] theorem toDouble_eq_fast : @toDouble = @F128.Fast.toF64 := by
  funext a; show F128.toF64 a = _; rw [F128.toF64_eq_fast]
@[csimp] theorem ofFloat_eq_fast : @ofFloat = @F128.Fast.ofF32 := by
  funext a; show F128.ofF32 a = _; rw [F128.ofF32_eq_fast]
@[csimp] theorem ofDouble_eq_fast : @ofDouble = @F128.Fast.ofF64 := by
  funext a; show F128.ofF64 a = _; rw [F128.ofF64_eq_fast]
@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @F128.Fast.ofInt32 := by
  funext a; show F128.ofInt32 a = _; rw [F128.ofInt32_eq_fast]
@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @F128.Fast.ofInt64 := by
  funext a; show F128.ofInt64 a = _; rw [F128.ofInt64_eq_fast]
@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @F128.Fast.ofUInt32 := by
  funext a; show F128.ofUInt32 a = _; rw [F128.ofUInt32_eq_fast]
@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @F128.Fast.ofUInt64 := by
  funext a; show F128.ofUInt64 a = _; rw [F128.ofUInt64_eq_fast]
@[csimp] theorem ofInt128_eq_fast : @ofInt128 = @F128.Fast.ofInt128 := by
  funext a; show F128.ofInt128 a = _; rw [F128.ofInt128_eq_fast]
@[csimp] theorem ofUInt128_eq_fast : @ofUInt128 = @F128.Fast.ofUInt128 := by
  funext a; show F128.ofUInt128 a = _; rw [F128.ofUInt128_eq_fast]
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @F128.Fast.toInt32? := by
  funext a; show F128.toInt32? a = _; rw [F128.toInt32?_eq_fast]
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @F128.Fast.toInt64? := by
  funext a; show F128.toInt64? a = _; rw [F128.toInt64?_eq_fast]
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @F128.Fast.toUInt32? := by
  funext a; show F128.toUInt32? a = _; rw [F128.toUInt32?_eq_fast]
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @F128.Fast.toUInt64? := by
  funext a; show F128.toUInt64? a = _; rw [F128.toUInt64?_eq_fast]
@[csimp] theorem toInt128?_eq_fast : @toInt128? = @F128.Fast.toInt128? := by
  funext a; show F128.toInt128? a = _; rw [F128.toInt128?_eq_fast]
@[csimp] theorem toUInt128?_eq_fast : @toUInt128? = @F128.Fast.toUInt128? := by
  funext a; show F128.toUInt128? a = _; rw [F128.toUInt128?_eq_fast]
@[csimp] theorem toInt32AnnexF_eq_fast : @toInt32AnnexF = @F128.Fast.truncInt32With := by
  funext a; show F128.truncInt32With a = _; rw [F128.truncInt32With_eq_fast]
@[csimp] theorem toInt64AnnexF_eq_fast : @toInt64AnnexF = @F128.Fast.truncInt64With := by
  funext a; show F128.truncInt64With a = _; rw [F128.truncInt64With_eq_fast]
@[csimp] theorem toInt128AnnexF_eq_fast : @toInt128AnnexF = @F128.Fast.truncInt128With := by
  funext a; show F128.truncInt128With a = _; rw [F128.truncInt128With_eq_fast]
@[csimp] theorem toUInt32AnnexF_eq_fast : @toUInt32AnnexF = @F128.Fast.truncUInt32With := by
  funext a; show F128.truncUInt32With a = _; rw [F128.truncUInt32With_eq_fast]
@[csimp] theorem toUInt64AnnexF_eq_fast : @toUInt64AnnexF = @F128.Fast.truncUInt64With := by
  funext a; show F128.truncUInt64With a = _; rw [F128.truncUInt64With_eq_fast]
@[csimp] theorem toUInt128AnnexF_eq_fast : @toUInt128AnnexF = @F128.Fast.truncUInt128With := by
  funext a; show F128.truncUInt128With a = _; rw [F128.truncUInt128With_eq_fast]
@[csimp] theorem ne_eq_fast : @ne = @C.LongDouble.Fast.ne := by
  funext a b; show (!F128.eq a b) = _; rw [F128.eq_eq_fast]; rfl
@[csimp] theorem gt_eq_fast : @gt = @C.LongDouble.Fast.gt := by
  funext a b; show F128.lt b a = _; rw [F128.lt_eq_fast]; rfl
@[csimp] theorem ge_eq_fast : @ge = @C.LongDouble.Fast.ge := by
  funext a b; show F128.le b a = _; rw [F128.le_eq_fast]; rfl
@[csimp] theorem cmpPred_eq_fast : @cmpPred = @C.LongDouble.Fast.cmpPred := by
  funext p a b; show p.holds (F128.cmp a b) = _; rw [F128.cmp_eq_fast]; rfl

end LongDouble
end C
end AArch64Float
