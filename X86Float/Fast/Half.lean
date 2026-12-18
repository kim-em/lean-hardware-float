/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.API
public import X86Float.APIHalf.Basic
public import IEEEFloat.Fast.ToIntOpt

open IEEEFloat

@[expose] public section

/-!
# Fast binary16 and bfloat16 operations on the value types

The same signatures as `X86Float.F16` / `X86Float.BF16`
(`X86Float/APIHalf/Basic.lean`), computed by the format-generic `UInt64`
operations of `X86Float.Fast` (`addS`, `sqrtSN`, `fmaU`, `convertU`,
`ofIntU`, `cmpU`, ...) at binary16 or bfloat16, on the `bits` field widened
to `UInt64`.  They are the ones the `F32`/`F64` API runs, on the core
kernels at the x86 rounding choices, and every case is integer code: NaN,
infinite and zero operands are handled on the word, and the square root
needs no reference fallback (`sqrtSN`; neither format has a tiny square
root).  Each is proved equal to the reference implementation (`*_eq_ref`)
or the specification (`*_eq_spec`).  The `@[csimp]` hooks replacing the
public API by these are in `X86Float/Fast/CsimpHalf.lean`.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

/-- The field of a binary16 value, as the `UInt64` the kernels read. -/
@[inline] def w16 (a : F16) : UInt64 := a.bits.toUInt64
/-- The field of a bfloat16 value, as the `UInt64` the kernels read. -/
@[inline] def wb16 (a : BF16) : UInt64 := a.bits.toUInt64

@[simp] theorem toNat_w16 (a : F16) : (@BitVec.toNat Format.binary16.width a.toBits).toUInt64 = w16 a :=
  F16.Fast.word_eq a
@[simp] theorem toNat_wb16 (a : BF16) : (@BitVec.toNat Format.bfloat16.width a.toBits).toUInt64 = wb16 a :=
  BF16.Fast.word_eq a

/-- A kernel result, as a binary16 value (the low 16 bits). -/
@[inline] def out16 (r : UInt64 × Flags) : F16 × Flags := (⟨r.1.toUInt16⟩, r.2)
/-- A kernel result, as a bfloat16 value (the low 16 bits). -/
@[inline] def outb16 (r : UInt64 × Flags) : BF16 × Flags := (⟨r.1.toUInt16⟩, r.2)

theorem out16_eq (r : UInt64 × Flags) : out16 r = F16.lift (BitVec.ofNat 16 r.1.toNat, r.2) := by
  simp only [out16, F16.lift, F16.ofBits, Prod.mk.injEq, and_true]
  congr
theorem outb16_eq (r : UInt64 × Flags) : outb16 r = BF16.lift (BitVec.ofNat 16 r.1.toNat, r.2) := by
  simp only [outb16, BF16.lift, BF16.ofBits, Prod.mk.injEq, and_true]
  congr

namespace F16

def addWith (rm : RoundingMode) (a b : F16) : F16 × Flags :=
  out16 (addS Format.binary16 F16.Fast.consts rm (w16 a) (w16 b))
def subWith (rm : RoundingMode) (a b : F16) : F16 × Flags :=
  out16 (subS Format.binary16 F16.Fast.consts rm (w16 a) (w16 b))
def mulWith (rm : RoundingMode) (a b : F16) : F16 × Flags :=
  out16 (mulS Format.binary16 F16.Fast.consts rm (w16 a) (w16 b))
def divWith (rm : RoundingMode) (a b : F16) : F16 × Flags :=
  out16 (divS Format.binary16 F16.Fast.consts rm (w16 a) (w16 b))
def sqrtWith (rm : RoundingMode) (a : F16) : F16 × Flags :=
  out16 (sqrtSN F16.Fast.consts rm (w16 a))
def fmaWith (rm : RoundingMode) (x y z : F16) : F16 × Flags :=
  out16 (fmaU Format.binary16 F16.Fast.consts rm (w16 x) (w16 y) (w16 z))
def ofIntWith (rm : RoundingMode) (n : Int) : F16 × Flags :=
  out16 (ofIntU Format.binary16 F16.Fast.consts rm n)
def toF32With (a : F16) : F32 × Flags :=
  out32 (convertU Format.binary16 Format.binary32 F16.Fast.consts C32 .nearestEven (w16 a))
def toF64With (a : F16) : F64 × Flags :=
  out64 (convertU Format.binary16 Format.binary64 F16.Fast.consts C64 .nearestEven (w16 a))
def ofF32With (rm : RoundingMode) (a : F32) : F16 × Flags :=
  out16 (convertU Format.binary32 Format.binary16 C32 F16.Fast.consts rm (w32 a))
def ofF64With (rm : RoundingMode) (a : F64) : F16 × Flags :=
  out16 (convertU Format.binary64 Format.binary16 C64 F16.Fast.consts rm a.bits)

theorem addWith_eq_ref (rm : RoundingMode) (a b : F16) :
    addWith rm a b = F16.lift (Ref.add x86Policy Format.binary16 rm a.toBits b.toBits) := by
  rw [← addS_eq good_binary16 rm a.toBits b.toBits, toNat_w16, toNat_w16, addWith, out16_eq]; rfl
theorem subWith_eq_ref (rm : RoundingMode) (a b : F16) :
    subWith rm a b = F16.lift (Ref.sub x86Policy Format.binary16 rm a.toBits b.toBits) := by
  rw [← subS_eq good_binary16 rm a.toBits b.toBits, toNat_w16, toNat_w16, subWith, out16_eq]; rfl
theorem mulWith_eq_ref (rm : RoundingMode) (a b : F16) :
    mulWith rm a b = F16.lift (Ref.mul x86Policy Format.binary16 rm a.toBits b.toBits) := by
  rw [← mulS_eq good_binary16 rm a.toBits b.toBits, toNat_w16, toNat_w16, mulWith, out16_eq]; rfl
theorem divWith_eq_ref (rm : RoundingMode) (a b : F16) :
    divWith rm a b = F16.lift (Ref.div x86Policy Format.binary16 rm a.toBits b.toBits) := by
  rw [← divS_eq good_binary16 rm a.toBits b.toBits, toNat_w16, toNat_w16, divWith, out16_eq]; rfl
theorem sqrtWith_eq_ref (rm : RoundingMode) (a : F16) :
    sqrtWith rm a = F16.lift (Ref.sqrt x86Policy Format.binary16 rm a.toBits) := by
  rw [← sqrtSN_eq good_binary16 (by decide) rm a.toBits, toNat_w16, sqrtWith, out16_eq]; rfl
theorem fmaWith_eq_ref (rm : RoundingMode) (x y z : F16) :
    fmaWith rm x y z = F16.lift (Ref.fma x86Policy Format.binary16 rm x.toBits y.toBits z.toBits) := by
  rw [← fmaU_eq good_binary16 rm x.toBits y.toBits z.toBits, toNat_w16, toNat_w16, toNat_w16, fmaWith, out16_eq]; rfl
theorem ofIntWith_eq_ref (rm : RoundingMode) (n : Int) :
    ofIntWith rm n = F16.lift (Ref.ofInt x86Policy Format.binary16 rm n) := by
  rw [← ofIntU_eq good_binary16 rm n, ofIntWith, out16_eq]; rfl
theorem toF32With_eq_ref (a : F16) :
    toF32With a = F32.lift (Ref.convert x86Policy .nearestEven Format.binary16 Format.binary32 a.toBits) := by
  rw [← convertU_eq good_binary16 good_binary32 .nearestEven a.toBits, toNat_w16, toF32With, out32_eq]; rfl
theorem toF64With_eq_ref (a : F16) :
    toF64With a = F64.lift (Ref.convert x86Policy .nearestEven Format.binary16 Format.binary64 a.toBits) := by
  rw [← convertU_eq good_binary16 good_binary64 .nearestEven a.toBits, toNat_w16, toF64With, out64_eq]; rfl
theorem ofF32With_eq_ref (rm : RoundingMode) (a : F32) :
    ofF32With rm a = F16.lift (Ref.convert x86Policy rm Format.binary32 Format.binary16 a.toBits) := by
  rw [← convertU_eq good_binary32 good_binary16 rm a.toBits, toNat_w32', ofF32With, out16_eq]; rfl
theorem ofF64With_eq_ref (rm : RoundingMode) (a : F64) :
    ofF64With rm a = F16.lift (Ref.convert x86Policy rm Format.binary64 Format.binary16 a.toBits) := by
  rw [← convertU_eq good_binary64 good_binary16 rm a.toBits, toNat_bits64, ofF64With, out16_eq]; rfl

def ofInt32With (rm : RoundingMode) (n : Int32) : F16 × Flags := ofIntWith rm n.toInt
def ofInt64With (rm : RoundingMode) (n : Int64) : F16 × Flags := ofIntWith rm n.toInt
def ofUInt32With (rm : RoundingMode) (n : UInt32) : F16 × Flags := ofIntWith rm n.toNat
def ofUInt64With (rm : RoundingMode) (n : UInt64) : F16 × Flags := ofIntWith rm n.toNat

/-! Comparisons -/

def cmp (a b : F16) : Spec.Cmp := cmpU F16.Fast.consts (w16 a) (w16 b)
def ucomi (a b : F16) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags F16.Fast.consts (isSNaNU F16.Fast.consts (w16 a) || isSNaNU F16.Fast.consts (w16 b)) (w16 a) (w16 b))
def comi (a b : F16) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags F16.Fast.consts (isNaNU F16.Fast.consts (w16 a) || isNaNU F16.Fast.consts (w16 b)) (w16 a) (w16 b))
def minWith (a b : F16) : F16 × Flags :=
  (if cmp a b == .lt then a else b,
    cmpFlags F16.Fast.consts (isNaNU F16.Fast.consts (w16 a) || isNaNU F16.Fast.consts (w16 b)) (w16 a) (w16 b))
def maxWith (a b : F16) : F16 × Flags :=
  (if cmp a b == .gt then a else b,
    cmpFlags F16.Fast.consts (isNaNU F16.Fast.consts (w16 a) || isNaNU F16.Fast.consts (w16 b)) (w16 a) (w16 b))
def eq (a b : F16) : Bool := cmp a b == .eq
def lt (a b : F16) : Bool := cmp a b == .lt
def le (a b : F16) : Bool := cmp a b == .lt || cmp a b == .eq
def unordered (a b : F16) : Bool := cmp a b == .unordered

theorem cmp_eq_ref (a b : F16) : cmp a b = Ref.cmp Format.binary16 a.toBits b.toBits := by
  rw [← cmpU_eq good_binary16 a.toBits b.toBits, toNat_w16, toNat_w16]; rfl
theorem cmp_eq_spec (a b : F16) : cmp a b = Spec.cmp Format.binary16 a.toBits b.toBits :=
  (cmp_eq_ref a b).trans (IEEEFloat.Ref.cmp_eq_spec _ _ _)
theorem ucomi_eq_spec (a b : F16) : ucomi a b = Spec.compare x86Policy Format.binary16 false a.toBits b.toBits := by
  rw [← ucomiU_eq_spec good_binary16 a.toBits b.toBits, toNat_w16, toNat_w16]; rfl
theorem comi_eq_spec (a b : F16) : comi a b = Spec.compare x86Policy Format.binary16 true a.toBits b.toBits := by
  rw [← comiU_eq_spec good_binary16 a.toBits b.toBits, toNat_w16, toNat_w16]; rfl
theorem minWith_eq_spec (a b : F16) : minWith a b = F16.lift (SSE.min Format.binary16 a.toBits b.toBits) := by
  have h := congrArg Prod.snd (minU_eq_spec good_binary16 a.toBits b.toBits)
  rw [toNat_w16, toNat_w16] at h
  refine Prod.ext ?_ h
  show (if cmp a b == .lt then a else b) =
    F16.ofBits (if Spec.cmp Format.binary16 a.toBits b.toBits == .lt then a.toBits else b.toBits)
  rw [cmp_eq_spec]; split <;> rfl
theorem maxWith_eq_spec (a b : F16) : maxWith a b = F16.lift (SSE.max Format.binary16 a.toBits b.toBits) := by
  have h := congrArg Prod.snd (maxU_eq_spec good_binary16 a.toBits b.toBits)
  rw [toNat_w16, toNat_w16] at h
  refine Prod.ext ?_ h
  show (if cmp a b == .gt then a else b) =
    F16.ofBits (if Spec.cmp Format.binary16 a.toBits b.toBits == .gt then a.toBits else b.toBits)
  rw [cmp_eq_spec]; split <;> rfl

/-! Float to integer -/

def toInt32? (a : F16) : Option Int32 := IEEEFloat.Fast.toInt32OptU F16.Fast.consts (w16 a)
def toInt64? (a : F16) : Option Int64 := IEEEFloat.Fast.toInt64OptU F16.Fast.consts (w16 a)
def toUInt32? (a : F16) : Option UInt32 := IEEEFloat.Fast.toUInt32OptU F16.Fast.consts (w16 a)
def toUInt64? (a : F16) : Option UInt64 := IEEEFloat.Fast.toUInt64OptU F16.Fast.consts (w16 a)

theorem toInt32?_eq (a : F16) : toInt32? a = X86Float.F16.toInt32? a := by
  rw [toInt32?, ← toNat_w16]; exact IEEEFloat.Fast.toInt32OptU_eq good_binary16 a.toBits
theorem toInt64?_eq (a : F16) : toInt64? a = X86Float.F16.toInt64? a := by
  rw [toInt64?, ← toNat_w16]; exact IEEEFloat.Fast.toInt64OptU_eq good_binary16 a.toBits
theorem toUInt32?_eq (a : F16) : toUInt32? a = X86Float.F16.toUInt32? a := by
  rw [toUInt32?, ← toNat_w16]; exact IEEEFloat.Fast.toUInt32OptU_eq good_binary16 a.toBits
theorem toUInt64?_eq (a : F16) : toUInt64? a = X86Float.F16.toUInt64? a := by
  rw [toUInt64?, ← toNat_w16]; exact IEEEFloat.Fast.toUInt64OptU_eq good_binary16 a.toBits

/-! The default-rounding projections -/

def add (a b : F16) : F16 := (addWith .nearestEven a b).1
def sub (a b : F16) : F16 := (subWith .nearestEven a b).1
def mul (a b : F16) : F16 := (mulWith .nearestEven a b).1
def div (a b : F16) : F16 := (divWith .nearestEven a b).1
def sqrt (a : F16) : F16 := (sqrtWith .nearestEven a).1
def fma (x y z : F16) : F16 := (fmaWith .nearestEven x y z).1
def min (a b : F16) : F16 := if cmp a b == .lt then a else b
def max (a b : F16) : F16 := if cmp a b == .gt then a else b
def cmpRflags (a b : F16) : UInt64 := UInt64.ofNat (X86Float.SSE.rflags (cmp a b))
def ofInt32 (n : Int32) : F16 := (ofIntWith .nearestEven n.toInt).1
def ofInt64 (n : Int64) : F16 := (ofIntWith .nearestEven n.toInt).1
def ofUInt32 (n : UInt32) : F16 := (ofIntWith .nearestEven n.toNat).1
def ofUInt64 (n : UInt64) : F16 := (ofIntWith .nearestEven n.toNat).1
def toF32 (a : F16) : F32 := (toF32With a).1
def toF64 (a : F16) : F64 := (toF64With a).1
def ofF32 (a : F32) : F16 := (ofF32With .nearestEven a).1
def ofF64 (a : F64) : F16 := (ofF64With .nearestEven a).1

end F16

namespace BF16

def addWith (rm : RoundingMode) (a b : BF16) : BF16 × Flags :=
  outb16 (addS Format.bfloat16 BF16.Fast.consts rm (wb16 a) (wb16 b))
def subWith (rm : RoundingMode) (a b : BF16) : BF16 × Flags :=
  outb16 (subS Format.bfloat16 BF16.Fast.consts rm (wb16 a) (wb16 b))
def mulWith (rm : RoundingMode) (a b : BF16) : BF16 × Flags :=
  outb16 (mulS Format.bfloat16 BF16.Fast.consts rm (wb16 a) (wb16 b))
def divWith (rm : RoundingMode) (a b : BF16) : BF16 × Flags :=
  outb16 (divS Format.bfloat16 BF16.Fast.consts rm (wb16 a) (wb16 b))
def sqrtWith (rm : RoundingMode) (a : BF16) : BF16 × Flags :=
  outb16 (sqrtSN BF16.Fast.consts rm (wb16 a))
def fmaWith (rm : RoundingMode) (x y z : BF16) : BF16 × Flags :=
  outb16 (fmaU Format.bfloat16 BF16.Fast.consts rm (wb16 x) (wb16 y) (wb16 z))
def ofIntWith (rm : RoundingMode) (n : Int) : BF16 × Flags :=
  outb16 (ofIntU Format.bfloat16 BF16.Fast.consts rm n)
def toF32With (a : BF16) : F32 × Flags :=
  out32 (convertU Format.bfloat16 Format.binary32 BF16.Fast.consts C32 .nearestEven (wb16 a))
def toF64With (a : BF16) : F64 × Flags :=
  out64 (convertU Format.bfloat16 Format.binary64 BF16.Fast.consts C64 .nearestEven (wb16 a))
def ofF32With (rm : RoundingMode) (a : F32) : BF16 × Flags :=
  outb16 (convertU Format.binary32 Format.bfloat16 C32 BF16.Fast.consts rm (w32 a))
def ofF64With (rm : RoundingMode) (a : F64) : BF16 × Flags :=
  outb16 (convertU Format.binary64 Format.bfloat16 C64 BF16.Fast.consts rm a.bits)

theorem addWith_eq_ref (rm : RoundingMode) (a b : BF16) :
    addWith rm a b = BF16.lift (Ref.add x86Policy Format.bfloat16 rm a.toBits b.toBits) := by
  rw [← addS_eq good_bfloat16 rm a.toBits b.toBits, toNat_wb16, toNat_wb16, addWith, outb16_eq]; rfl
theorem subWith_eq_ref (rm : RoundingMode) (a b : BF16) :
    subWith rm a b = BF16.lift (Ref.sub x86Policy Format.bfloat16 rm a.toBits b.toBits) := by
  rw [← subS_eq good_bfloat16 rm a.toBits b.toBits, toNat_wb16, toNat_wb16, subWith, outb16_eq]; rfl
theorem mulWith_eq_ref (rm : RoundingMode) (a b : BF16) :
    mulWith rm a b = BF16.lift (Ref.mul x86Policy Format.bfloat16 rm a.toBits b.toBits) := by
  rw [← mulS_eq good_bfloat16 rm a.toBits b.toBits, toNat_wb16, toNat_wb16, mulWith, outb16_eq]; rfl
theorem divWith_eq_ref (rm : RoundingMode) (a b : BF16) :
    divWith rm a b = BF16.lift (Ref.div x86Policy Format.bfloat16 rm a.toBits b.toBits) := by
  rw [← divS_eq good_bfloat16 rm a.toBits b.toBits, toNat_wb16, toNat_wb16, divWith, outb16_eq]; rfl
theorem sqrtWith_eq_ref (rm : RoundingMode) (a : BF16) :
    sqrtWith rm a = BF16.lift (Ref.sqrt x86Policy Format.bfloat16 rm a.toBits) := by
  rw [← sqrtSN_eq good_bfloat16 (by decide) rm a.toBits, toNat_wb16, sqrtWith, outb16_eq]; rfl
theorem fmaWith_eq_ref (rm : RoundingMode) (x y z : BF16) :
    fmaWith rm x y z = BF16.lift (Ref.fma x86Policy Format.bfloat16 rm x.toBits y.toBits z.toBits) := by
  rw [← fmaU_eq good_bfloat16 rm x.toBits y.toBits z.toBits, toNat_wb16, toNat_wb16, toNat_wb16, fmaWith, outb16_eq]; rfl
theorem ofIntWith_eq_ref (rm : RoundingMode) (n : Int) :
    ofIntWith rm n = BF16.lift (Ref.ofInt x86Policy Format.bfloat16 rm n) := by
  rw [← ofIntU_eq good_bfloat16 rm n, ofIntWith, outb16_eq]; rfl
theorem toF32With_eq_ref (a : BF16) :
    toF32With a = F32.lift (Ref.convert x86Policy .nearestEven Format.bfloat16 Format.binary32 a.toBits) := by
  rw [← convertU_eq good_bfloat16 good_binary32 .nearestEven a.toBits, toNat_wb16, toF32With, out32_eq]; rfl
theorem toF64With_eq_ref (a : BF16) :
    toF64With a = F64.lift (Ref.convert x86Policy .nearestEven Format.bfloat16 Format.binary64 a.toBits) := by
  rw [← convertU_eq good_bfloat16 good_binary64 .nearestEven a.toBits, toNat_wb16, toF64With, out64_eq]; rfl
theorem ofF32With_eq_ref (rm : RoundingMode) (a : F32) :
    ofF32With rm a = BF16.lift (Ref.convert x86Policy rm Format.binary32 Format.bfloat16 a.toBits) := by
  rw [← convertU_eq good_binary32 good_bfloat16 rm a.toBits, toNat_w32', ofF32With, outb16_eq]; rfl
theorem ofF64With_eq_ref (rm : RoundingMode) (a : F64) :
    ofF64With rm a = BF16.lift (Ref.convert x86Policy rm Format.binary64 Format.bfloat16 a.toBits) := by
  rw [← convertU_eq good_binary64 good_bfloat16 rm a.toBits, toNat_bits64, ofF64With, outb16_eq]; rfl

def ofInt32With (rm : RoundingMode) (n : Int32) : BF16 × Flags := ofIntWith rm n.toInt
def ofInt64With (rm : RoundingMode) (n : Int64) : BF16 × Flags := ofIntWith rm n.toInt
def ofUInt32With (rm : RoundingMode) (n : UInt32) : BF16 × Flags := ofIntWith rm n.toNat
def ofUInt64With (rm : RoundingMode) (n : UInt64) : BF16 × Flags := ofIntWith rm n.toNat

/-! Comparisons -/

def cmp (a b : BF16) : Spec.Cmp := cmpU BF16.Fast.consts (wb16 a) (wb16 b)
def ucomi (a b : BF16) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags BF16.Fast.consts (isSNaNU BF16.Fast.consts (wb16 a) || isSNaNU BF16.Fast.consts (wb16 b)) (wb16 a) (wb16 b))
def comi (a b : BF16) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags BF16.Fast.consts (isNaNU BF16.Fast.consts (wb16 a) || isNaNU BF16.Fast.consts (wb16 b)) (wb16 a) (wb16 b))
def minWith (a b : BF16) : BF16 × Flags :=
  (if cmp a b == .lt then a else b,
    cmpFlags BF16.Fast.consts (isNaNU BF16.Fast.consts (wb16 a) || isNaNU BF16.Fast.consts (wb16 b)) (wb16 a) (wb16 b))
def maxWith (a b : BF16) : BF16 × Flags :=
  (if cmp a b == .gt then a else b,
    cmpFlags BF16.Fast.consts (isNaNU BF16.Fast.consts (wb16 a) || isNaNU BF16.Fast.consts (wb16 b)) (wb16 a) (wb16 b))
def eq (a b : BF16) : Bool := cmp a b == .eq
def lt (a b : BF16) : Bool := cmp a b == .lt
def le (a b : BF16) : Bool := cmp a b == .lt || cmp a b == .eq
def unordered (a b : BF16) : Bool := cmp a b == .unordered

theorem cmp_eq_ref (a b : BF16) : cmp a b = Ref.cmp Format.bfloat16 a.toBits b.toBits := by
  rw [← cmpU_eq good_bfloat16 a.toBits b.toBits, toNat_wb16, toNat_wb16]; rfl
theorem cmp_eq_spec (a b : BF16) : cmp a b = Spec.cmp Format.bfloat16 a.toBits b.toBits :=
  (cmp_eq_ref a b).trans (IEEEFloat.Ref.cmp_eq_spec _ _ _)
theorem ucomi_eq_spec (a b : BF16) : ucomi a b = Spec.compare x86Policy Format.bfloat16 false a.toBits b.toBits := by
  rw [← ucomiU_eq_spec good_bfloat16 a.toBits b.toBits, toNat_wb16, toNat_wb16]; rfl
theorem comi_eq_spec (a b : BF16) : comi a b = Spec.compare x86Policy Format.bfloat16 true a.toBits b.toBits := by
  rw [← comiU_eq_spec good_bfloat16 a.toBits b.toBits, toNat_wb16, toNat_wb16]; rfl
theorem minWith_eq_spec (a b : BF16) : minWith a b = BF16.lift (SSE.min Format.bfloat16 a.toBits b.toBits) := by
  have h := congrArg Prod.snd (minU_eq_spec good_bfloat16 a.toBits b.toBits)
  rw [toNat_wb16, toNat_wb16] at h
  refine Prod.ext ?_ h
  show (if cmp a b == .lt then a else b) =
    BF16.ofBits (if Spec.cmp Format.bfloat16 a.toBits b.toBits == .lt then a.toBits else b.toBits)
  rw [cmp_eq_spec]; split <;> rfl
theorem maxWith_eq_spec (a b : BF16) : maxWith a b = BF16.lift (SSE.max Format.bfloat16 a.toBits b.toBits) := by
  have h := congrArg Prod.snd (maxU_eq_spec good_bfloat16 a.toBits b.toBits)
  rw [toNat_wb16, toNat_wb16] at h
  refine Prod.ext ?_ h
  show (if cmp a b == .gt then a else b) =
    BF16.ofBits (if Spec.cmp Format.bfloat16 a.toBits b.toBits == .gt then a.toBits else b.toBits)
  rw [cmp_eq_spec]; split <;> rfl

/-! Float to integer -/

def toInt32? (a : BF16) : Option Int32 := IEEEFloat.Fast.toInt32OptU BF16.Fast.consts (wb16 a)
def toInt64? (a : BF16) : Option Int64 := IEEEFloat.Fast.toInt64OptU BF16.Fast.consts (wb16 a)
def toUInt32? (a : BF16) : Option UInt32 := IEEEFloat.Fast.toUInt32OptU BF16.Fast.consts (wb16 a)
def toUInt64? (a : BF16) : Option UInt64 := IEEEFloat.Fast.toUInt64OptU BF16.Fast.consts (wb16 a)

theorem toInt32?_eq (a : BF16) : toInt32? a = X86Float.BF16.toInt32? a := by
  rw [toInt32?, ← toNat_wb16]; exact IEEEFloat.Fast.toInt32OptU_eq good_bfloat16 a.toBits
theorem toInt64?_eq (a : BF16) : toInt64? a = X86Float.BF16.toInt64? a := by
  rw [toInt64?, ← toNat_wb16]; exact IEEEFloat.Fast.toInt64OptU_eq good_bfloat16 a.toBits
theorem toUInt32?_eq (a : BF16) : toUInt32? a = X86Float.BF16.toUInt32? a := by
  rw [toUInt32?, ← toNat_wb16]; exact IEEEFloat.Fast.toUInt32OptU_eq good_bfloat16 a.toBits
theorem toUInt64?_eq (a : BF16) : toUInt64? a = X86Float.BF16.toUInt64? a := by
  rw [toUInt64?, ← toNat_wb16]; exact IEEEFloat.Fast.toUInt64OptU_eq good_bfloat16 a.toBits

/-! The default-rounding projections -/

def add (a b : BF16) : BF16 := (addWith .nearestEven a b).1
def sub (a b : BF16) : BF16 := (subWith .nearestEven a b).1
def mul (a b : BF16) : BF16 := (mulWith .nearestEven a b).1
def div (a b : BF16) : BF16 := (divWith .nearestEven a b).1
def sqrt (a : BF16) : BF16 := (sqrtWith .nearestEven a).1
def fma (x y z : BF16) : BF16 := (fmaWith .nearestEven x y z).1
def min (a b : BF16) : BF16 := if cmp a b == .lt then a else b
def max (a b : BF16) : BF16 := if cmp a b == .gt then a else b
def cmpRflags (a b : BF16) : UInt64 := UInt64.ofNat (X86Float.SSE.rflags (cmp a b))
def ofInt32 (n : Int32) : BF16 := (ofIntWith .nearestEven n.toInt).1
def ofInt64 (n : Int64) : BF16 := (ofIntWith .nearestEven n.toInt).1
def ofUInt32 (n : UInt32) : BF16 := (ofIntWith .nearestEven n.toNat).1
def ofUInt64 (n : UInt64) : BF16 := (ofIntWith .nearestEven n.toNat).1
def toF32 (a : BF16) : F32 := (toF32With a).1
def toF64 (a : BF16) : F64 := (toF64With a).1
def ofF32 (a : F32) : BF16 := (ofF32With .nearestEven a).1
def ofF64 (a : F64) : BF16 := (ofF64With .nearestEven a).1

end BF16

end Fast
end X86Float
