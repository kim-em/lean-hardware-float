/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.Basic
public import IEEEFloat.Fast.ToIntOpt

open IEEEFloat

@[expose] public section

/-!
# Compiled code for the rest of the AArch64 C view

The C view's arithmetic, comparisons and conversions call the A64 API, whose
`@[csimp]` hooks (`AArch64Float/Csimp.lean`) run the fast implementation.
The ordinary-C float-to-integer conversions (`toInt32?`, …, `toUInt64?`,
defined as the target-neutral `Spec.toInt?`) and classification (`signbit`,
`isnan`, `isinf`, `isfinite`, `isnormal`, `fpclassify`, defined on the
decoded value) are not API calls, so they get their own hooks here: the
same operations on the `UInt64` image of the encoding
(`IEEEFloat.Fast.toInt32OptU`, `isNaNU`, …), each proved equal to the
C view's definition.
-/

namespace AArch64Float
namespace Fast
open IEEEFloat.Fast
namespace CView

open IEEEFloat IEEEFloat.Fast

variable {f : Format}

/-- `isfinite` on an encoding in `UInt64`. -/
@[inline] def isFiniteU (C : Consts) (u : UInt64) : Bool := bexpU C u != C.maxBE

/-- The class of an encoding. -/
@[inline] def clsU (C : Consts) (u : UInt64) : FpClass :=
  if isNaNU C u then (if isSNaNU C u then .snan else .qnan)
  else if isInfU C u then .infinite
  else if isZeroU C u then .zero
  else if isSubU C u then .subnormal
  else .normal

theorem isFiniteU_eq (hf : Good f) (a : Bits f) :
    isFiniteU (Consts.of f) a.toNat.toUInt64 = a.isFinite := by
  unfold isFiniteU
  rw [maxBE_eq hf]
  unfold Bits.isFinite; simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
  by_cases hm : a.bexp = f.maxBExp
  · simp only [hm, bne_self_eq_false, ite_true]; split <;> rfl
  · simp [hm, Value.isFinite]

theorem clsU_eq (hf : Good f) (a : Bits f) : clsU (Consts.of f) a.toNat.toUInt64 = a.cls := by
  unfold clsU
  rw [isNaNU_eq hf, isSNaNU_eq hf, isInfU_eq hf, isZeroU_eq hf, isSubU_eq hf]
  unfold Bits.cls Bits.isNaN Bits.isSNaN Bits.isSubnormal
  generalize decode a = v
  cases v with
  | nan s m =>
    simp only [Value.isNaN, Value.isSNaN, ite_true]
    simp only [Value.cls]
    split <;> rfl
  | inf s => rfl
  | finite s be m =>
    simp only [Value.isNaN, Value.isInf, Value.isZero, Value.isSubnormal, Value.cls]
    by_cases hb : be = 0 <;> by_cases hm : m = 0 <;> simp [hb, hm]

namespace Double

open AArch64Float.C.Double

/-- The binary64 constants. -/
def CD : Consts := Consts.of Format.binary64

def neg (a : T) : T := (a.toNat.toUInt64 ^^^ 0x8000000000000000).toBitVec
def fabs (a : T) : T := (a.toNat.toUInt64 &&& 0x7FFFFFFFFFFFFFFF).toBitVec
def toInt32? (a : T) : Option Int32 := toInt32OptU CD a.toNat.toUInt64
def toInt64? (a : T) : Option Int64 := toInt64OptU CD a.toNat.toUInt64
def toUInt32? (a : T) : Option UInt32 := toUInt32OptU CD a.toNat.toUInt64
def toUInt64? (a : T) : Option UInt64 := toUInt64OptU CD a.toNat.toUInt64
def signbit (a : T) : Bool := signU CD a.toNat.toUInt64
def isnan (a : T) : Bool := isNaNU CD a.toNat.toUInt64
def isinf (a : T) : Bool := isInfU CD a.toNat.toUInt64
def isfinite (a : T) : Bool := isFiniteU CD a.toNat.toUInt64
def isnormal (a : T) : Bool := clsU CD a.toNat.toUInt64 == .normal
def fpclassify (a : T) : C.FpCategory := C.FpCategory.ofClass (clsU CD a.toNat.toUInt64)

theorem neg_eq (a : T) : neg a = C.Double.neg a := by
  show _ = a ^^^ 0x8000000000000000#64
  rw [neg, UInt64.toBitVec_xor]; simp
theorem fabs_eq (a : T) : fabs a = C.Double.fabs a := by
  show _ = a &&& ~~~0x8000000000000000#64
  rw [fabs, UInt64.toBitVec_and]; simp
theorem toInt32?_eq (a : T) : toInt32? a = C.Double.toInt32? a := toInt32OptU_eq good_binary64 a
theorem toInt64?_eq (a : T) : toInt64? a = C.Double.toInt64? a := toInt64OptU_eq good_binary64 a
theorem toUInt32?_eq (a : T) : toUInt32? a = C.Double.toUInt32? a := toUInt32OptU_eq good_binary64 a
theorem toUInt64?_eq (a : T) : toUInt64? a = C.Double.toUInt64? a := toUInt64OptU_eq good_binary64 a
theorem signbit_eq (a : T) : signbit a = C.Double.signbit a := signU_eq good_binary64 a
theorem isnan_eq (a : T) : isnan a = C.Double.isnan a := isNaNU_eq good_binary64 a
theorem isinf_eq (a : T) : isinf a = C.Double.isinf a := isInfU_eq good_binary64 a
theorem isfinite_eq (a : T) : isfinite a = C.Double.isfinite a := isFiniteU_eq good_binary64 a
theorem isnormal_eq (a : T) : isnormal a = C.Double.isnormal a := by
  unfold isnormal; exact congrArg (· == FpClass.normal) (clsU_eq good_binary64 (f := Format.binary64) a)
theorem fpclassify_eq (a : T) : fpclassify a = C.Double.fpclassify a := by
  unfold fpclassify; exact congrArg C.FpCategory.ofClass (clsU_eq good_binary64 (f := Format.binary64) a)

end Double

namespace Single

open AArch64Float.C.Single

/-- The binary32 constants. -/
def CS : Consts := Consts.of Format.binary32

def neg (a : T) : T := (a.toNat.toUInt32 ^^^ 0x80000000).toBitVec
def fabs (a : T) : T := (a.toNat.toUInt32 &&& 0x7FFFFFFF).toBitVec
def toInt32? (a : T) : Option Int32 := toInt32OptU CS a.toNat.toUInt64
def toInt64? (a : T) : Option Int64 := toInt64OptU CS a.toNat.toUInt64
def toUInt32? (a : T) : Option UInt32 := toUInt32OptU CS a.toNat.toUInt64
def toUInt64? (a : T) : Option UInt64 := toUInt64OptU CS a.toNat.toUInt64
def signbit (a : T) : Bool := signU CS a.toNat.toUInt64
def isnan (a : T) : Bool := isNaNU CS a.toNat.toUInt64
def isinf (a : T) : Bool := isInfU CS a.toNat.toUInt64
def isfinite (a : T) : Bool := isFiniteU CS a.toNat.toUInt64
def isnormal (a : T) : Bool := clsU CS a.toNat.toUInt64 == .normal
def fpclassify (a : T) : C.FpCategory := C.FpCategory.ofClass (clsU CS a.toNat.toUInt64)

theorem neg_eq (a : T) : neg a = C.Single.neg a := by
  show _ = a ^^^ 0x80000000#32
  rw [neg, UInt32.toBitVec_xor]; simp
theorem fabs_eq (a : T) : fabs a = C.Single.fabs a := by
  show _ = a &&& ~~~0x80000000#32
  rw [fabs, UInt32.toBitVec_and]; simp
theorem toInt32?_eq (a : T) : toInt32? a = C.Single.toInt32? a := toInt32OptU_eq good_binary32 a
theorem toInt64?_eq (a : T) : toInt64? a = C.Single.toInt64? a := toInt64OptU_eq good_binary32 a
theorem toUInt32?_eq (a : T) : toUInt32? a = C.Single.toUInt32? a := toUInt32OptU_eq good_binary32 a
theorem toUInt64?_eq (a : T) : toUInt64? a = C.Single.toUInt64? a := toUInt64OptU_eq good_binary32 a
theorem signbit_eq (a : T) : signbit a = C.Single.signbit a := signU_eq good_binary32 a
theorem isnan_eq (a : T) : isnan a = C.Single.isnan a := isNaNU_eq good_binary32 a
theorem isinf_eq (a : T) : isinf a = C.Single.isinf a := isInfU_eq good_binary32 a
theorem isfinite_eq (a : T) : isfinite a = C.Single.isfinite a := isFiniteU_eq good_binary32 a
theorem isnormal_eq (a : T) : isnormal a = C.Single.isnormal a := by
  unfold isnormal; exact congrArg (· == FpClass.normal) (clsU_eq good_binary32 (f := Format.binary32) a)
theorem fpclassify_eq (a : T) : fpclassify a = C.Single.fpclassify a := by
  unfold fpclassify; exact congrArg C.FpCategory.ofClass (clsU_eq good_binary32 (f := Format.binary32) a)

end Single

end CView
end Fast

namespace C
open IEEEFloat.C

namespace Double

@[csimp] theorem neg_eq_fast : @neg = @Fast.CView.Double.neg := by
  funext a; exact (Fast.CView.Double.neg_eq a).symm
@[csimp] theorem fabs_eq_fast : @fabs = @Fast.CView.Double.fabs := by
  funext a; exact (Fast.CView.Double.fabs_eq a).symm
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.CView.Double.toInt32? := by
  funext a; exact (Fast.CView.Double.toInt32?_eq a).symm
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.CView.Double.toInt64? := by
  funext a; exact (Fast.CView.Double.toInt64?_eq a).symm
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.CView.Double.toUInt32? := by
  funext a; exact (Fast.CView.Double.toUInt32?_eq a).symm
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.CView.Double.toUInt64? := by
  funext a; exact (Fast.CView.Double.toUInt64?_eq a).symm
@[csimp] theorem signbit_eq_fast : @signbit = @Fast.CView.Double.signbit := by
  funext a; exact (Fast.CView.Double.signbit_eq a).symm
@[csimp] theorem isnan_eq_fast : @isnan = @Fast.CView.Double.isnan := by
  funext a; exact (Fast.CView.Double.isnan_eq a).symm
@[csimp] theorem isinf_eq_fast : @isinf = @Fast.CView.Double.isinf := by
  funext a; exact (Fast.CView.Double.isinf_eq a).symm
@[csimp] theorem isfinite_eq_fast : @isfinite = @Fast.CView.Double.isfinite := by
  funext a; exact (Fast.CView.Double.isfinite_eq a).symm
@[csimp] theorem isnormal_eq_fast : @isnormal = @Fast.CView.Double.isnormal := by
  funext a; exact (Fast.CView.Double.isnormal_eq a).symm
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.CView.Double.fpclassify := by
  funext a; exact (Fast.CView.Double.fpclassify_eq a).symm

end Double

namespace Single

@[csimp] theorem neg_eq_fast : @neg = @Fast.CView.Single.neg := by
  funext a; exact (Fast.CView.Single.neg_eq a).symm
@[csimp] theorem fabs_eq_fast : @fabs = @Fast.CView.Single.fabs := by
  funext a; exact (Fast.CView.Single.fabs_eq a).symm
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.CView.Single.toInt32? := by
  funext a; exact (Fast.CView.Single.toInt32?_eq a).symm
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.CView.Single.toInt64? := by
  funext a; exact (Fast.CView.Single.toInt64?_eq a).symm
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.CView.Single.toUInt32? := by
  funext a; exact (Fast.CView.Single.toUInt32?_eq a).symm
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.CView.Single.toUInt64? := by
  funext a; exact (Fast.CView.Single.toUInt64?_eq a).symm
@[csimp] theorem signbit_eq_fast : @signbit = @Fast.CView.Single.signbit := by
  funext a; exact (Fast.CView.Single.signbit_eq a).symm
@[csimp] theorem isnan_eq_fast : @isnan = @Fast.CView.Single.isnan := by
  funext a; exact (Fast.CView.Single.isnan_eq a).symm
@[csimp] theorem isinf_eq_fast : @isinf = @Fast.CView.Single.isinf := by
  funext a; exact (Fast.CView.Single.isinf_eq a).symm
@[csimp] theorem isfinite_eq_fast : @isfinite = @Fast.CView.Single.isfinite := by
  funext a; exact (Fast.CView.Single.isfinite_eq a).symm
@[csimp] theorem isnormal_eq_fast : @isnormal = @Fast.CView.Single.isnormal := by
  funext a; exact (Fast.CView.Single.isnormal_eq a).symm
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.CView.Single.fpclassify := by
  funext a; exact (Fast.CView.Single.fpclassify_eq a).symm

end Single

end C
end AArch64Float
