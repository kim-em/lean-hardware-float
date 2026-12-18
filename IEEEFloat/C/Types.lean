/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.C.Basic
public import IEEEFloat.Types
public import IEEEFloat.Fast.ToIntOpt

open IEEEFloat

@[expose] public section

/-!
# C `double` and `float` on the value types: the target-independent part

The C view's functions on `double` (`IEEEFloat.F64`) and `float`
(`IEEEFloat.F32`) that are the same on every target: the sign-bit
operations `-x`, `fabs` and `copysign`; the classification `signbit`,
`isnan`, `isinf`, `isfinite`, `isnormal` and `fpclassify`; the
ordinary-C (6.3.1.4) conversions to integers `toInt32?`, …, `toUInt64?`,
`none` where C leaves the conversion undefined; and the two stricter
readings of C11 6.3.1.4p2 for `(float) n` of `unsigned __int128`.  The
architectures' C views (`X86Float.C`, `AArch64Float.C`) add the arithmetic,
the comparisons, the conversions and the Annex F conversions, which depend
on the target's instructions.

Each function has a `@[csimp]` hook to compiled code on the value's field:
the classification and sign-bit operations of the value types
(`IEEEFloat.F64.Fast`), and `Double.Fast`/`Single.Fast`: a mask of the two
fields for `copysign`, `fpclassify` from the fast classification, and the
`UInt64` conversion kernels `IEEEFloat.Fast.toInt32OptU`, … for the
conversions to integers.
-/

namespace IEEEFloat
namespace C
open IEEEFloat.Fast (toInt32OptU toInt64OptU toUInt32OptU toUInt64OptU toInt32OptU_eq
  toInt64OptU_eq toUInt32OptU_eq toUInt64OptU_eq good_binary32 good_binary64)

/-! ## `double` -/

namespace Double

/-- `-a`: flip the sign bit. -/
def neg (a : F64) : F64 := a.neg
/-- `fabs(a)`: clear the sign bit. -/
def fabs (a : F64) : F64 := a.abs
/-- `copysign(x, y)` (`IEEEFloat.C.copysign`). -/
def copysign (x y : F64) : F64 := F64.ofBits (C.copysign (f := Format.binary64) x.toBits y.toBits)
/-- `signbit(a)`. -/
def signbit (a : F64) : Bool := C.signbit (f := Format.binary64) a.toBits
/-- `isnan(a)`. -/
def isnan (a : F64) : Bool := C.isnan (f := Format.binary64) a.toBits
/-- `isinf(a)`. -/
def isinf (a : F64) : Bool := C.isinf (f := Format.binary64) a.toBits
/-- `isfinite(a)`. -/
def isfinite (a : F64) : Bool := C.isfinite (f := Format.binary64) a.toBits
/-- `isnormal(a)`. -/
def isnormal (a : F64) : Bool := C.isnormal (f := Format.binary64) a.toBits
/-- `fpclassify(a)`. -/
def fpclassify (a : F64) : FpCategory := C.fpclassify (f := Format.binary64) a.toBits

/-- Ordinary C (6.3.1.4): `(int32_t) d` truncates; `none` (undefined
behaviour) for NaN, infinity or an out-of-range value. -/
def toInt32? (a : F64) : Option Int32 :=
  (Spec.toInt? Format.binary64 (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits).map Int32.ofInt
/-- Ordinary C `(int64_t) d` (see `toInt32?`). -/
def toInt64? (a : F64) : Option Int64 :=
  (Spec.toInt? Format.binary64 (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits).map Int64.ofInt
/-- Ordinary C `(uint32_t) d` (see `toInt32?`). -/
def toUInt32? (a : F64) : Option UInt32 :=
  (Spec.toInt? Format.binary64 0 (2 ^ 32 - 1) a.toBits).map (fun t => UInt32.ofNat t.toNat)
/-- Ordinary C `(uint64_t) d` (see `toInt32?`). -/
def toUInt64? (a : F64) : Option UInt64 :=
  (Spec.toInt? Format.binary64 0 (2 ^ 64 - 1) a.toBits).map (fun t => UInt64.ofNat t.toNat)

/-! ### Compiled code on the field -/

namespace Fast

/-- `copysign` on the field: a mask of the two words. -/
def copysign (x y : F64) : F64 :=
  ⟨(x.bits &&& 0x7FFFFFFFFFFFFFFF) ||| (y.bits &&& 0x8000000000000000)⟩
/-- `fpclassify` from the fast classification. -/
def fpclassify (a : F64) : FpCategory := FpCategory.ofClass (F64.Fast.cls a)
/-- `toInt32?` on the word. -/
def toInt32? (a : F64) : Option Int32 := toInt32OptU F64.Fast.consts (F64.Fast.word a)
/-- `toInt64?` on the word. -/
def toInt64? (a : F64) : Option Int64 := toInt64OptU F64.Fast.consts (F64.Fast.word a)
/-- `toUInt32?` on the word. -/
def toUInt32? (a : F64) : Option UInt32 := toUInt32OptU F64.Fast.consts (F64.Fast.word a)
/-- `toUInt64?` on the word. -/
def toUInt64? (a : F64) : Option UInt64 := toUInt64OptU F64.Fast.consts (F64.Fast.word a)

end Fast

@[csimp] theorem neg_eq_fast : @neg = @F64.Fast.neg := by
  funext a; simp only [neg, F64.neg_eq_fast]
@[csimp] theorem fabs_eq_fast : @fabs = @F64.Fast.abs := by
  funext a; simp only [fabs, F64.abs_eq_fast]
@[csimp] theorem copysign_eq_fast : @copysign = @Fast.copysign := by
  funext x y
  apply F64.ext
  show (x.toBits &&& ~~~0x8000000000000000#64) ||| (y.toBits &&& 0x8000000000000000#64) = _
  simp only [Fast.copysign, F64.toBits_mk, UInt64.toBitVec_or, UInt64.toBitVec_and]; simp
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
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.fpclassify := by
  funext a; simp only [Fast.fpclassify, ← F64.cls_eq_fast]; rfl
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.toInt32? := by
  funext a; rw [Fast.toInt32?, ← F64.Fast.word_eq]
  exact (toInt32OptU_eq good_binary64 a.toBits).symm
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.toInt64? := by
  funext a; rw [Fast.toInt64?, ← F64.Fast.word_eq]
  exact (toInt64OptU_eq good_binary64 a.toBits).symm
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.toUInt32? := by
  funext a; rw [Fast.toUInt32?, ← F64.Fast.word_eq]
  exact (toUInt32OptU_eq good_binary64 a.toBits).symm
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.toUInt64? := by
  funext a; rw [Fast.toUInt64?, ← F64.Fast.word_eq]
  exact (toUInt64OptU_eq good_binary64 a.toBits).symm

end Double

/-! ## `float` (namespace `Single`, avoiding a clash with Lean's `Float`) -/

namespace Single

/-- `-a`: flip the sign bit. -/
def neg (a : F32) : F32 := a.neg
/-- `fabsf(a)`: clear the sign bit. -/
def fabs (a : F32) : F32 := a.abs
/-- `copysignf(x, y)` (`IEEEFloat.C.copysign`). -/
def copysign (x y : F32) : F32 := F32.ofBits (C.copysign (f := Format.binary32) x.toBits y.toBits)
/-- `signbit(a)`. -/
def signbit (a : F32) : Bool := C.signbit (f := Format.binary32) a.toBits
/-- `isnan(a)`. -/
def isnan (a : F32) : Bool := C.isnan (f := Format.binary32) a.toBits
/-- `isinf(a)`. -/
def isinf (a : F32) : Bool := C.isinf (f := Format.binary32) a.toBits
/-- `isfinite(a)`. -/
def isfinite (a : F32) : Bool := C.isfinite (f := Format.binary32) a.toBits
/-- `isnormal(a)`. -/
def isnormal (a : F32) : Bool := C.isnormal (f := Format.binary32) a.toBits
/-- `fpclassify(a)`. -/
def fpclassify (a : F32) : FpCategory := C.fpclassify (f := Format.binary32) a.toBits

/-- Ordinary C (6.3.1.4): `(int32_t) f` truncates; `none` (undefined
behaviour) for NaN, infinity or an out-of-range value. -/
def toInt32? (a : F32) : Option Int32 :=
  (Spec.toInt? Format.binary32 (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits).map Int32.ofInt
/-- Ordinary C `(int64_t) f` (see `toInt32?`). -/
def toInt64? (a : F32) : Option Int64 :=
  (Spec.toInt? Format.binary32 (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits).map Int64.ofInt
/-- Ordinary C `(uint32_t) f` (see `toInt32?`). -/
def toUInt32? (a : F32) : Option UInt32 :=
  (Spec.toInt? Format.binary32 0 (2 ^ 32 - 1) a.toBits).map (fun t => UInt32.ofNat t.toNat)
/-- Ordinary C `(uint64_t) f` (see `toInt32?`). -/
def toUInt64? (a : F32) : Option UInt64 :=
  (Spec.toInt? Format.binary32 0 (2 ^ 64 - 1) a.toBits).map (fun t => UInt64.ofNat t.toNat)

/-- C11 6.3.1.4p2 for `(float) n` of `unsigned __int128`, reading "the range
of values that can be represented" as `[-FLT_MAX, FLT_MAX]`: defined exactly
for `n ≤ FLT_MAX = 2^128 - 2^104` (`IEEEFloat.C.Int128.toFloatInRange`).  A
stricter reading than the C views', which treat every operand as in range
(C11 5.2.4.2.2p5, F.1). -/
def ofUInt128InRange (n : BitVec 128) : Bool := Int128.toFloatInRange n

/-- C11 6.3.1.4p2 for `(float) n` of `unsigned __int128`, reading the range
as the values that round to a finite `float`: defined exactly for
`n < 2^128 - 2^103` (`IEEEFloat.C.Int128.toFloatRoundsFinite`), where the
round-to-nearest conversion is finite.  A stricter reading than the C
views', which treat every operand as in range (C11 5.2.4.2.2p5, F.1). -/
def ofUInt128RoundsFinite (n : BitVec 128) : Bool := Int128.toFloatRoundsFinite n

/-! ### Compiled code on the field -/

namespace Fast

/-- `copysign` on the field: a mask of the two words. -/
def copysign (x y : F32) : F32 :=
  ⟨(x.bits &&& 0x7FFFFFFF) ||| (y.bits &&& 0x80000000)⟩
/-- `fpclassify` from the fast classification. -/
def fpclassify (a : F32) : FpCategory := FpCategory.ofClass (F32.Fast.cls a)
/-- `toInt32?` on the word. -/
def toInt32? (a : F32) : Option Int32 := toInt32OptU F32.Fast.consts (F32.Fast.word a)
/-- `toInt64?` on the word. -/
def toInt64? (a : F32) : Option Int64 := toInt64OptU F32.Fast.consts (F32.Fast.word a)
/-- `toUInt32?` on the word. -/
def toUInt32? (a : F32) : Option UInt32 := toUInt32OptU F32.Fast.consts (F32.Fast.word a)
/-- `toUInt64?` on the word. -/
def toUInt64? (a : F32) : Option UInt64 := toUInt64OptU F32.Fast.consts (F32.Fast.word a)

end Fast

@[csimp] theorem neg_eq_fast : @neg = @F32.Fast.neg := by
  funext a; simp only [neg, F32.neg_eq_fast]
@[csimp] theorem fabs_eq_fast : @fabs = @F32.Fast.abs := by
  funext a; simp only [fabs, F32.abs_eq_fast]
@[csimp] theorem copysign_eq_fast : @copysign = @Fast.copysign := by
  funext x y
  apply F32.ext
  show (x.toBits &&& ~~~0x80000000#32) ||| (y.toBits &&& 0x80000000#32) = _
  simp only [Fast.copysign, F32.toBits_mk, UInt32.toBitVec_or, UInt32.toBitVec_and]; simp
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
@[csimp] theorem fpclassify_eq_fast : @fpclassify = @Fast.fpclassify := by
  funext a; simp only [Fast.fpclassify, ← F32.cls_eq_fast]; rfl
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.toInt32? := by
  funext a; rw [Fast.toInt32?, ← F32.Fast.word_eq]
  exact (toInt32OptU_eq good_binary32 a.toBits).symm
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.toInt64? := by
  funext a; rw [Fast.toInt64?, ← F32.Fast.word_eq]
  exact (toInt64OptU_eq good_binary32 a.toBits).symm
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.toUInt32? := by
  funext a; rw [Fast.toUInt32?, ← F32.Fast.word_eq]
  exact (toUInt32OptU_eq good_binary32 a.toBits).symm
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.toUInt64? := by
  funext a; rw [Fast.toUInt64?, ← F32.Fast.word_eq]
  exact (toUInt64OptU_eq good_binary32 a.toBits).symm

end Single

end C
end IEEEFloat
