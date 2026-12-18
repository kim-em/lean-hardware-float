/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Add
public import X86Float.Fast.Div
public import X86Float.Fast.Sqrt
public import X86Float.Fast.Wrap
public import X86Float.Fast.Conv
public import X86Float.Fast.Cmp
public import X86Float.Fast.Cvtt
public import X86Float.Fast.Fma
public import X86Float.API.Basic

open IEEEFloat

@[expose] public section

/-!
# Fast binary32 and binary64 operations on the value types

The same signatures as `X86Float.F32` / `X86Float.F64` (`X86Float/API.lean`),
computed by the `UInt64` implementations of `X86Float.Fast` on the `bits`
field (a binary32 field is widened to `UInt64`), and proved equal to the
reference implementation (`*_eq_ref`) or the specification (`*_eq_spec`).
The `@[csimp]` hooks replacing the public API by these are in
`X86Float/Fast/Csimp.lean`.

The names are those of the API, so with both `X86Float` and
`X86Float.Fast` open, `F64.add` and the rest are ambiguous; write
`X86Float.F64.add` or `Fast.F64.add`.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

/-- binary64 constants (computed once). -/
def C64 : Consts := Consts.of Format.binary64
/-- binary32 constants (computed once). -/
def C32 : Consts := Consts.of Format.binary32

/-- The field of a binary32 value, as the `UInt64` the kernels read. -/
@[inline] def w32 (a : F32) : UInt64 := a.bits.toUInt64

@[simp] theorem toNat_w32 (a : F32) : a.toBits.toNat.toUInt64 = w32 a := F32.Fast.word_eq a
/-- `toNat_w32` with the bit pattern typed as the specification sees it. -/
@[simp] theorem toNat_w32' (a : F32) : (@BitVec.toNat Format.binary32.width a.toBits).toUInt64 = w32 a :=
  F32.Fast.word_eq a

/-- `F64.toNat_toUInt64` with the bit pattern typed as the specification sees it. -/
@[simp] theorem toNat_bits64 (a : F64) : (@BitVec.toNat Format.binary64.width a.toBits).toUInt64 = a.bits :=
  F64.toNat_toUInt64 a

/-- A kernel result, as a binary64 value. -/
@[inline] def out64 (r : UInt64 × Flags) : F64 × Flags := (⟨r.1⟩, r.2)
/-- A kernel result, as a binary32 value (the low 32 bits). -/
@[inline] def out32 (r : UInt64 × Flags) : F32 × Flags := (⟨r.1.toUInt32⟩, r.2)

theorem out64_eq (r : UInt64 × Flags) : out64 r = F64.lift (BitVec.ofNat 64 r.1.toNat, r.2) := by
  simp only [out64, F64.lift, F64.ofBits, Prod.mk.injEq, and_true]
  congr; apply UInt64.toBitVec_inj.1; simp
theorem out32_eq (r : UInt64 × Flags) : out32 r = F32.lift (BitVec.ofNat 32 r.1.toNat, r.2) := by
  simp only [out32, F32.lift, F32.ofBits, Prod.mk.injEq, and_true]
  congr

theorem pat32 (b : BitVec 32) : b.toNat.toUInt64.toUInt32.toInt32 = Int32.ofBitVec b := by
  apply Int32.toBitVec_inj.1; apply BitVec.eq_of_toNat_eq; simp
theorem pat64 (b : BitVec 64) : b.toNat.toUInt64.toInt64 = Int64.ofBitVec b := by
  apply Int64.toBitVec_inj.1; apply BitVec.eq_of_toNat_eq; simp

namespace F64

def addWith (rm : RoundingMode) (a b : F64) : F64 × Flags :=
  out64 (addS Format.binary64 C64 rm (a.bits) (b.bits))
def subWith (rm : RoundingMode) (a b : F64) : F64 × Flags :=
  out64 (subS Format.binary64 C64 rm (a.bits) (b.bits))
def mulWith (rm : RoundingMode) (a b : F64) : F64 × Flags :=
  out64 (mulS Format.binary64 C64 rm (a.bits) (b.bits))
def divWith (rm : RoundingMode) (a b : F64) : F64 × Flags :=
  out64 (divS Format.binary64 C64 rm (a.bits) (b.bits))
def sqrtWith (rm : RoundingMode) (a : F64) : F64 × Flags :=
  out64 (sqrtSN C64 rm (a.bits))
def ofIntWith (rm : RoundingMode) (n : Int) : F64 × Flags :=
  out64 (ofIntU Format.binary64 C64 rm n)
def toF32With (rm : RoundingMode) (a : F64) : F32 × Flags :=
  out32 (convertU Format.binary64 Format.binary32 C64 C32 rm a.bits)

theorem addWith_eq_ref (rm : RoundingMode) (a b : F64) :
    addWith rm a b = F64.lift (Ref.add x86Policy Format.binary64 rm a.toBits b.toBits) := by
  rw [← addS_eq good_binary64 rm a.toBits b.toBits, toNat_bits64, toNat_bits64, addWith, out64_eq]; rfl
theorem subWith_eq_ref (rm : RoundingMode) (a b : F64) :
    subWith rm a b = F64.lift (Ref.sub x86Policy Format.binary64 rm a.toBits b.toBits) := by
  rw [← subS_eq good_binary64 rm a.toBits b.toBits, toNat_bits64, toNat_bits64, subWith, out64_eq]; rfl
theorem mulWith_eq_ref (rm : RoundingMode) (a b : F64) :
    mulWith rm a b = F64.lift (Ref.mul x86Policy Format.binary64 rm a.toBits b.toBits) := by
  rw [← mulS_eq good_binary64 rm a.toBits b.toBits, toNat_bits64, toNat_bits64, mulWith, out64_eq]; rfl
theorem divWith_eq_ref (rm : RoundingMode) (a b : F64) :
    divWith rm a b = F64.lift (Ref.div x86Policy Format.binary64 rm a.toBits b.toBits) := by
  rw [← divS_eq good_binary64 rm a.toBits b.toBits, toNat_bits64, toNat_bits64, divWith, out64_eq]; rfl
theorem sqrtWith_eq_ref (rm : RoundingMode) (a : F64) :
    sqrtWith rm a = F64.lift (Ref.sqrt x86Policy Format.binary64 rm a.toBits) := by
  rw [← sqrtSN_eq good_binary64 (by decide) rm a.toBits, toNat_bits64, sqrtWith, out64_eq]; rfl
theorem ofIntWith_eq_ref (rm : RoundingMode) (n : Int) :
    ofIntWith rm n = F64.lift (Ref.ofInt x86Policy Format.binary64 rm n) := by
  rw [← ofIntU_eq good_binary64 rm n, ofIntWith, out64_eq]; rfl
theorem toF32With_eq_ref (rm : RoundingMode) (a : F64) :
    toF32With rm a = F32.lift (Ref.convert x86Policy rm Format.binary64 Format.binary32 a.toBits) := by
  rw [← convertU_eq good_binary64 good_binary32 rm a.toBits, toNat_bits64, toF32With, out32_eq]; rfl

def ofInt32With (rm : RoundingMode) (n : Int32) : F64 × Flags := ofIntWith rm n.toInt
def ofInt64With (rm : RoundingMode) (n : Int64) : F64 × Flags := ofIntWith rm n.toInt
def ofUInt32With (rm : RoundingMode) (n : UInt32) : F64 × Flags := ofIntWith rm n.toNat
def ofUInt64With (rm : RoundingMode) (n : UInt64) : F64 × Flags := ofIntWith rm n.toNat
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : F64 × Flags := ofIntWith rm n.toInt
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : F64 × Flags := ofIntWith rm n.toNat

/-! Comparisons -/

def cmp (a b : F64) : Spec.Cmp := cmpU C64 (a.bits) (b.bits)
def ucomi (a b : F64) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags C64 (isSNaNU C64 (a.bits) || isSNaNU C64 (b.bits)) (a.bits) (b.bits))
def comi (a b : F64) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags C64 (isNaNU C64 (a.bits) || isNaNU C64 (b.bits)) (a.bits) (b.bits))
def minWith (a b : F64) : F64 × Flags :=
  (if cmp a b == .lt then a else b,
    cmpFlags C64 (isNaNU C64 (a.bits) || isNaNU C64 (b.bits)) (a.bits) (b.bits))
def maxWith (a b : F64) : F64 × Flags :=
  (if cmp a b == .gt then a else b,
    cmpFlags C64 (isNaNU C64 (a.bits) || isNaNU C64 (b.bits)) (a.bits) (b.bits))
def eq (a b : F64) : Bool := cmp a b == .eq
def lt (a b : F64) : Bool := cmp a b == .lt
def le (a b : F64) : Bool := cmp a b == .lt || cmp a b == .eq
def unordered (a b : F64) : Bool := cmp a b == .unordered

theorem cmp_eq_ref (a b : F64) : cmp a b = Ref.cmp Format.binary64 a.toBits b.toBits := by
  rw [← cmpU_eq good_binary64 a.toBits b.toBits, toNat_bits64, toNat_bits64]; rfl
theorem cmp_eq_spec (a b : F64) : cmp a b = Spec.cmp Format.binary64 a.toBits b.toBits :=
  (cmp_eq_ref a b).trans (IEEEFloat.Ref.cmp_eq_spec _ _ _)
theorem ucomi_eq_spec (a b : F64) : ucomi a b = Spec.compare x86Policy Format.binary64 false a.toBits b.toBits := by
  rw [← ucomiU_eq_spec good_binary64 a.toBits b.toBits, toNat_bits64, toNat_bits64]; rfl
theorem comi_eq_spec (a b : F64) : comi a b = Spec.compare x86Policy Format.binary64 true a.toBits b.toBits := by
  rw [← comiU_eq_spec good_binary64 a.toBits b.toBits, toNat_bits64, toNat_bits64]; rfl
theorem minWith_eq_spec (a b : F64) : minWith a b = F64.lift (SSE.min Format.binary64 a.toBits b.toBits) := by
  have h := congrArg Prod.snd (minU_eq_spec good_binary64 a.toBits b.toBits)
  rw [toNat_bits64, toNat_bits64] at h
  refine Prod.ext ?_ h
  show (if cmp a b == .lt then a else b) =
    F64.ofBits (if Spec.cmp Format.binary64 a.toBits b.toBits == .lt then a.toBits else b.toBits)
  rw [cmp_eq_spec]; split <;> rfl
theorem maxWith_eq_spec (a b : F64) : maxWith a b = F64.lift (SSE.max Format.binary64 a.toBits b.toBits) := by
  have h := congrArg Prod.snd (maxU_eq_spec good_binary64 a.toBits b.toBits)
  rw [toNat_bits64, toNat_bits64] at h
  refine Prod.ext ?_ h
  show (if cmp a b == .gt then a else b) =
    F64.ofBits (if Spec.cmp Format.binary64 a.toBits b.toBits == .gt then a.toBits else b.toBits)
  rw [cmp_eq_spec]; split <;> rfl

/-! Truncation to integers (`cvtt*2si`), on the `UInt64` kernel `cvttW` -/

def cvtt32With (a : F64) : Int32 × Flags :=
  let r := cvttW C64 32 (a.bits); (r.1.toUInt32.toInt32, r.2)
def cvtt64With (a : F64) : Int64 × Flags :=
  let r := cvttW C64 64 (a.bits); (r.1.toInt64, r.2)
theorem cvtt32With_eq_spec (a : F64) : cvtt32With a = X86Float.F64.cvtt32With a := by
  have h := cvttW_eq_spec good_binary64 32 (by decide) (by decide) a.toBits
  rw [toNat_bits64] at h
  simp only [cvtt32With, X86Float.F64.cvtt32With, C64, h, pat32]
theorem cvtt64With_eq_spec (a : F64) : cvtt64With a = X86Float.F64.cvtt64With a := by
  have h := cvttW_eq_spec good_binary64 64 (by decide) (by decide) a.toBits
  rw [toNat_bits64] at h
  simp only [cvtt64With, X86Float.F64.cvtt64With, C64, h, pat64]

def fmaWith (rm : RoundingMode) (x y z : F64) : F64 × Flags :=
  out64 (fmaU Format.binary64 C64 rm (x.bits) (y.bits) (z.bits))
def fmadd132With (rm : RoundingMode) (a b c : F64) : F64 × Flags := fmaWith rm a c b
def fmadd213With (rm : RoundingMode) (a b c : F64) : F64 × Flags := fmaWith rm b a c
def fmadd231With (rm : RoundingMode) (a b c : F64) : F64 × Flags := fmaWith rm b c a
theorem fmaWith_eq_ref (rm : RoundingMode) (x y z : F64) :
    fmaWith rm x y z = F64.lift (Ref.fma x86Policy Format.binary64 rm x.toBits y.toBits z.toBits) := by
  rw [← fmaU_eq good_binary64 rm x.toBits y.toBits z.toBits, toNat_bits64, toNat_bits64, toNat_bits64, fmaWith, out64_eq]; rfl

end F64

namespace F32

def addWith (rm : RoundingMode) (a b : F32) : F32 × Flags :=
  out32 (addS Format.binary32 C32 rm (w32 a) (w32 b))
def subWith (rm : RoundingMode) (a b : F32) : F32 × Flags :=
  out32 (subS Format.binary32 C32 rm (w32 a) (w32 b))
def mulWith (rm : RoundingMode) (a b : F32) : F32 × Flags :=
  out32 (mulS Format.binary32 C32 rm (w32 a) (w32 b))
def divWith (rm : RoundingMode) (a b : F32) : F32 × Flags :=
  out32 (divS Format.binary32 C32 rm (w32 a) (w32 b))
def sqrtWith (rm : RoundingMode) (a : F32) : F32 × Flags :=
  out32 (sqrtSN C32 rm (w32 a))
def ofIntWith (rm : RoundingMode) (n : Int) : F32 × Flags :=
  out32 (ofIntU Format.binary32 C32 rm n)
def toF64With (a : F32) : F64 × Flags :=
  out64 (convertU Format.binary32 Format.binary64 C32 C64 .nearestEven (w32 a))

theorem addWith_eq_ref (rm : RoundingMode) (a b : F32) :
    addWith rm a b = F32.lift (Ref.add x86Policy Format.binary32 rm a.toBits b.toBits) := by
  rw [← addS_eq good_binary32 rm a.toBits b.toBits, toNat_w32', toNat_w32', addWith, out32_eq]; rfl
theorem subWith_eq_ref (rm : RoundingMode) (a b : F32) :
    subWith rm a b = F32.lift (Ref.sub x86Policy Format.binary32 rm a.toBits b.toBits) := by
  rw [← subS_eq good_binary32 rm a.toBits b.toBits, toNat_w32', toNat_w32', subWith, out32_eq]; rfl
theorem mulWith_eq_ref (rm : RoundingMode) (a b : F32) :
    mulWith rm a b = F32.lift (Ref.mul x86Policy Format.binary32 rm a.toBits b.toBits) := by
  rw [← mulS_eq good_binary32 rm a.toBits b.toBits, toNat_w32', toNat_w32', mulWith, out32_eq]; rfl
theorem divWith_eq_ref (rm : RoundingMode) (a b : F32) :
    divWith rm a b = F32.lift (Ref.div x86Policy Format.binary32 rm a.toBits b.toBits) := by
  rw [← divS_eq good_binary32 rm a.toBits b.toBits, toNat_w32', toNat_w32', divWith, out32_eq]; rfl
theorem sqrtWith_eq_ref (rm : RoundingMode) (a : F32) :
    sqrtWith rm a = F32.lift (Ref.sqrt x86Policy Format.binary32 rm a.toBits) := by
  rw [← sqrtSN_eq good_binary32 (by decide) rm a.toBits, toNat_w32', sqrtWith, out32_eq]; rfl
theorem ofIntWith_eq_ref (rm : RoundingMode) (n : Int) :
    ofIntWith rm n = F32.lift (Ref.ofInt x86Policy Format.binary32 rm n) := by
  rw [← ofIntU_eq good_binary32 rm n, ofIntWith, out32_eq]; rfl
theorem toF64With_eq_ref (a : F32) :
    toF64With a = F64.lift (Ref.convert x86Policy .nearestEven Format.binary32 Format.binary64 a.toBits) := by
  rw [← convertU_eq good_binary32 good_binary64 .nearestEven a.toBits, toNat_w32', toF64With, out64_eq]; rfl

def ofInt32With (rm : RoundingMode) (n : Int32) : F32 × Flags := ofIntWith rm n.toInt
def ofInt64With (rm : RoundingMode) (n : Int64) : F32 × Flags := ofIntWith rm n.toInt
def ofUInt32With (rm : RoundingMode) (n : UInt32) : F32 × Flags := ofIntWith rm n.toNat
def ofUInt64With (rm : RoundingMode) (n : UInt64) : F32 × Flags := ofIntWith rm n.toNat
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : F32 × Flags := ofIntWith rm n.toInt
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : F32 × Flags := ofIntWith rm n.toNat

/-! Comparisons -/

def cmp (a b : F32) : Spec.Cmp := cmpU C32 (w32 a) (w32 b)
def ucomi (a b : F32) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags C32 (isSNaNU C32 (w32 a) || isSNaNU C32 (w32 b)) (w32 a) (w32 b))
def comi (a b : F32) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags C32 (isNaNU C32 (w32 a) || isNaNU C32 (w32 b)) (w32 a) (w32 b))
def minWith (a b : F32) : F32 × Flags :=
  (if cmp a b == .lt then a else b,
    cmpFlags C32 (isNaNU C32 (w32 a) || isNaNU C32 (w32 b)) (w32 a) (w32 b))
def maxWith (a b : F32) : F32 × Flags :=
  (if cmp a b == .gt then a else b,
    cmpFlags C32 (isNaNU C32 (w32 a) || isNaNU C32 (w32 b)) (w32 a) (w32 b))
def eq (a b : F32) : Bool := cmp a b == .eq
def lt (a b : F32) : Bool := cmp a b == .lt
def le (a b : F32) : Bool := cmp a b == .lt || cmp a b == .eq
def unordered (a b : F32) : Bool := cmp a b == .unordered

theorem cmp_eq_ref (a b : F32) : cmp a b = Ref.cmp Format.binary32 a.toBits b.toBits := by
  rw [← cmpU_eq good_binary32 a.toBits b.toBits, toNat_w32', toNat_w32']; rfl
theorem cmp_eq_spec (a b : F32) : cmp a b = Spec.cmp Format.binary32 a.toBits b.toBits :=
  (cmp_eq_ref a b).trans (IEEEFloat.Ref.cmp_eq_spec _ _ _)
theorem ucomi_eq_spec (a b : F32) : ucomi a b = Spec.compare x86Policy Format.binary32 false a.toBits b.toBits := by
  rw [← ucomiU_eq_spec good_binary32 a.toBits b.toBits, toNat_w32', toNat_w32']; rfl
theorem comi_eq_spec (a b : F32) : comi a b = Spec.compare x86Policy Format.binary32 true a.toBits b.toBits := by
  rw [← comiU_eq_spec good_binary32 a.toBits b.toBits, toNat_w32', toNat_w32']; rfl
theorem minWith_eq_spec (a b : F32) : minWith a b = F32.lift (SSE.min Format.binary32 a.toBits b.toBits) := by
  have h := congrArg Prod.snd (minU_eq_spec good_binary32 a.toBits b.toBits)
  rw [toNat_w32', toNat_w32'] at h
  refine Prod.ext ?_ h
  show (if cmp a b == .lt then a else b) =
    F32.ofBits (if Spec.cmp Format.binary32 a.toBits b.toBits == .lt then a.toBits else b.toBits)
  rw [cmp_eq_spec]; split <;> rfl
theorem maxWith_eq_spec (a b : F32) : maxWith a b = F32.lift (SSE.max Format.binary32 a.toBits b.toBits) := by
  have h := congrArg Prod.snd (maxU_eq_spec good_binary32 a.toBits b.toBits)
  rw [toNat_w32', toNat_w32'] at h
  refine Prod.ext ?_ h
  show (if cmp a b == .gt then a else b) =
    F32.ofBits (if Spec.cmp Format.binary32 a.toBits b.toBits == .gt then a.toBits else b.toBits)
  rw [cmp_eq_spec]; split <;> rfl

/-! Truncation to integers (`cvtt*2si`), on the `UInt64` kernel `cvttW` -/

def cvtt32With (a : F32) : Int32 × Flags :=
  let r := cvttW C32 32 (w32 a); (r.1.toUInt32.toInt32, r.2)
def cvtt64With (a : F32) : Int64 × Flags :=
  let r := cvttW C32 64 (w32 a); (r.1.toInt64, r.2)
theorem cvtt32With_eq_spec (a : F32) : cvtt32With a = X86Float.F32.cvtt32With a := by
  have h := cvttW_eq_spec good_binary32 32 (by decide) (by decide) a.toBits
  rw [toNat_w32'] at h
  simp only [cvtt32With, X86Float.F32.cvtt32With, C32, h, pat32]
theorem cvtt64With_eq_spec (a : F32) : cvtt64With a = X86Float.F32.cvtt64With a := by
  have h := cvttW_eq_spec good_binary32 64 (by decide) (by decide) a.toBits
  rw [toNat_w32'] at h
  simp only [cvtt64With, X86Float.F32.cvtt64With, C32, h, pat64]

def fmaWith (rm : RoundingMode) (x y z : F32) : F32 × Flags :=
  out32 (fmaU Format.binary32 C32 rm (w32 x) (w32 y) (w32 z))
def fmadd132With (rm : RoundingMode) (a b c : F32) : F32 × Flags := fmaWith rm a c b
def fmadd213With (rm : RoundingMode) (a b c : F32) : F32 × Flags := fmaWith rm b a c
def fmadd231With (rm : RoundingMode) (a b c : F32) : F32 × Flags := fmaWith rm b c a
theorem fmaWith_eq_ref (rm : RoundingMode) (x y z : F32) :
    fmaWith rm x y z = F32.lift (Ref.fma x86Policy Format.binary32 rm x.toBits y.toBits z.toBits) := by
  rw [← fmaU_eq good_binary32 rm x.toBits y.toBits z.toBits, toNat_w32', toNat_w32', toNat_w32', fmaWith, out32_eq]; rfl

end F32

end Fast
end X86Float
