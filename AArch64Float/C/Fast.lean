/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.Basic
public import AArch64Float.Fast.Values
public import IEEEFloat.Fast.Bits
public import IEEEFloat.Fast.ToIntOpt

open IEEEFloat

@[expose] public section

/-!
# Compiled code for the rest of the AArch64 C view

The C view's arithmetic, comparisons and conversions call the A64 API, whose
`@[csimp]` hooks (`AArch64Float/Csimp.lean`) run the fast implementation.
The sign operations and classification (`neg`, `fabs`, `signbit`, `isnan`,
`isinf`, `isfinite`, `isnormal`, `fpclassify`) are those of the value types,
hooked here to their fast forms (`IEEEFloat.F64.Fast`); `copysign` gets a
version on the word, a mask of the two fields.  The ordinary-C
float-to-integer conversions (`toInt32?`, …, `toUInt64?`, defined as the
target-neutral `Spec.toInt?`) get their own versions on the word of the
encoding (`IEEEFloat.Fast.toInt32OptU`, …), each proved equal to the C
view's definition.

`Fast.C.Double` and `Fast.C.Single` use the names of `C.Double` and
`C.Single`, so with both `AArch64Float` and `AArch64Float.Fast` open,
`C.Double.toInt32?` and the rest are ambiguous; write
`AArch64Float.C.Double.toInt32?` or `Fast.C.Double.toInt32?`.
-/

namespace AArch64Float
namespace Fast
open IEEEFloat.Fast
namespace C

open IEEEFloat IEEEFloat.Fast

namespace Double

open AArch64Float.C.Double

/-- The binary64 constants. -/
def CD : Consts := Consts.of Format.binary64

def toInt32? (a : T) : Option Int32 := toInt32OptU CD a.bits
def toInt64? (a : T) : Option Int64 := toInt64OptU CD a.bits
def toUInt32? (a : T) : Option UInt32 := toUInt32OptU CD a.bits
def toUInt64? (a : T) : Option UInt64 := toUInt64OptU CD a.bits
def fpclassify (a : T) : C.FpCategory := C.FpCategory.ofClass (F64.Fast.cls a)
def copysign (x y : T) : T := ⟨(x.bits &&& 0x7FFFFFFFFFFFFFFF) ||| (y.bits &&& 0x8000000000000000)⟩
theorem copysign_eq (x y : T) : copysign x y = AArch64Float.C.Double.copysign x y := by
  apply F64.ext
  show _ = (x.toBits &&& ~~~0x8000000000000000#64) ||| (y.toBits &&& 0x8000000000000000#64)
  simp only [copysign, F64.toBits_mk, UInt64.toBitVec_or, UInt64.toBitVec_and]; simp
theorem toInt32?_eq (a : T) : toInt32? a = AArch64Float.C.Double.toInt32? a := by
  rw [toInt32?, ← AArch64Float.Fast.toU_f64 a]; exact toInt32OptU_eq good_binary64 a.toBits
theorem toInt64?_eq (a : T) : toInt64? a = AArch64Float.C.Double.toInt64? a := by
  rw [toInt64?, ← AArch64Float.Fast.toU_f64 a]; exact toInt64OptU_eq good_binary64 a.toBits
theorem toUInt32?_eq (a : T) : toUInt32? a = AArch64Float.C.Double.toUInt32? a := by
  rw [toUInt32?, ← AArch64Float.Fast.toU_f64 a]; exact toUInt32OptU_eq good_binary64 a.toBits
theorem toUInt64?_eq (a : T) : toUInt64? a = AArch64Float.C.Double.toUInt64? a := by
  rw [toUInt64?, ← AArch64Float.Fast.toU_f64 a]; exact toUInt64OptU_eq good_binary64 a.toBits

end Double

namespace Single

open AArch64Float.C.Single

/-- The binary32 constants. -/
def CS : Consts := Consts.of Format.binary32

def toInt32? (a : T) : Option Int32 := toInt32OptU CS (w32 a)
def toInt64? (a : T) : Option Int64 := toInt64OptU CS (w32 a)
def toUInt32? (a : T) : Option UInt32 := toUInt32OptU CS (w32 a)
def toUInt64? (a : T) : Option UInt64 := toUInt64OptU CS (w32 a)
def fpclassify (a : T) : C.FpCategory := C.FpCategory.ofClass (F32.Fast.cls a)
def copysign (x y : T) : T := ⟨(x.bits &&& 0x7FFFFFFF) ||| (y.bits &&& 0x80000000)⟩
theorem copysign_eq (x y : T) : copysign x y = AArch64Float.C.Single.copysign x y := by
  apply F32.ext
  show _ = (x.toBits &&& ~~~0x80000000#32) ||| (y.toBits &&& 0x80000000#32)
  simp only [copysign, F32.toBits_mk, UInt32.toBitVec_or, UInt32.toBitVec_and]; simp
theorem toInt32?_eq (a : T) : toInt32? a = AArch64Float.C.Single.toInt32? a := by
  rw [toInt32?, ← AArch64Float.Fast.toU_f32 a]; exact toInt32OptU_eq good_binary32 a.toBits
theorem toInt64?_eq (a : T) : toInt64? a = AArch64Float.C.Single.toInt64? a := by
  rw [toInt64?, ← AArch64Float.Fast.toU_f32 a]; exact toInt64OptU_eq good_binary32 a.toBits
theorem toUInt32?_eq (a : T) : toUInt32? a = AArch64Float.C.Single.toUInt32? a := by
  rw [toUInt32?, ← AArch64Float.Fast.toU_f32 a]; exact toUInt32OptU_eq good_binary32 a.toBits
theorem toUInt64?_eq (a : T) : toUInt64? a = AArch64Float.C.Single.toUInt64? a := by
  rw [toUInt64?, ← AArch64Float.Fast.toU_f32 a]; exact toUInt64OptU_eq good_binary32 a.toBits

end Single

end C
end Fast

namespace C
open IEEEFloat.C

namespace Double

@[csimp] theorem neg_eq_fast : @neg = @F64.Fast.neg := by funext a; simp only [neg, F64.neg_eq_fast]
@[csimp] theorem fabs_eq_fast : @fabs = @F64.Fast.abs := by funext a; simp only [fabs, F64.abs_eq_fast]
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.C.Double.toInt32? := by
  funext a; exact (Fast.C.Double.toInt32?_eq a).symm
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.C.Double.toInt64? := by
  funext a; exact (Fast.C.Double.toInt64?_eq a).symm
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.C.Double.toUInt32? := by
  funext a; exact (Fast.C.Double.toUInt32?_eq a).symm
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.C.Double.toUInt64? := by
  funext a; exact (Fast.C.Double.toUInt64?_eq a).symm
@[csimp] theorem signbit_eq_fast : @signbit = @F64.Fast.sign := by
  funext a; exact congrFun F64.sign_eq_fast a
@[csimp] theorem isnan_eq_fast : @isnan = @F64.Fast.isNaN := by
  funext a; exact congrFun F64.isNaN_eq_fast a
@[csimp] theorem isinf_eq_fast : @isinf = @F64.Fast.isInf := by
  funext a; exact congrFun F64.isInf_eq_fast a
@[csimp] theorem isfinite_eq_fast : @isfinite = @F64.Fast.isFinite := by
  funext a; exact congrFun F64.isFinite_eq_fast a
@[csimp] theorem isnormal_eq_fast : @isnormal = @F64.Fast.isNormal := by
  funext a; exact congrFun F64.isNormal_eq_fast a
@[csimp] theorem copysign_eq_fast : @copysign = @Fast.C.Double.copysign := by
  funext x y; exact (Fast.C.Double.copysign_eq x y).symm
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.C.Double.fpclassify := by
  funext a; simp only [Fast.C.Double.fpclassify, ← F64.cls_eq_fast]; rfl

end Double

namespace Single

@[csimp] theorem neg_eq_fast : @neg = @F32.Fast.neg := by funext a; simp only [neg, F32.neg_eq_fast]
@[csimp] theorem fabs_eq_fast : @fabs = @F32.Fast.abs := by funext a; simp only [fabs, F32.abs_eq_fast]
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.C.Single.toInt32? := by
  funext a; exact (Fast.C.Single.toInt32?_eq a).symm
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.C.Single.toInt64? := by
  funext a; exact (Fast.C.Single.toInt64?_eq a).symm
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.C.Single.toUInt32? := by
  funext a; exact (Fast.C.Single.toUInt32?_eq a).symm
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.C.Single.toUInt64? := by
  funext a; exact (Fast.C.Single.toUInt64?_eq a).symm
@[csimp] theorem signbit_eq_fast : @signbit = @F32.Fast.sign := by
  funext a; exact congrFun F32.sign_eq_fast a
@[csimp] theorem isnan_eq_fast : @isnan = @F32.Fast.isNaN := by
  funext a; exact congrFun F32.isNaN_eq_fast a
@[csimp] theorem isinf_eq_fast : @isinf = @F32.Fast.isInf := by
  funext a; exact congrFun F32.isInf_eq_fast a
@[csimp] theorem isfinite_eq_fast : @isfinite = @F32.Fast.isFinite := by
  funext a; exact congrFun F32.isFinite_eq_fast a
@[csimp] theorem isnormal_eq_fast : @isnormal = @F32.Fast.isNormal := by
  funext a; exact congrFun F32.isNormal_eq_fast a
@[csimp] theorem copysign_eq_fast : @copysign = @Fast.C.Single.copysign := by
  funext x y; exact (Fast.C.Single.copysign_eq x y).symm
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.C.Single.fpclassify := by
  funext a; simp only [Fast.C.Single.fpclassify, ← F32.cls_eq_fast]; rfl

end Single

end C
end AArch64Float
