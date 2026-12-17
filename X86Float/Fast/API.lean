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
public import X86Float.API

open IEEEFloat

@[expose] public section

/-!
# Fast binary32 and binary64 operations on `BitVec`

The same signatures as `X86Float.F32` / `X86Float.F64` (`X86Float/API.lean`),
computed by the `UInt64` implementations of `X86Float.Fast`, and proved
equal to the reference implementation (`*_eq_ref`).  The `@[csimp]` hooks
replacing the public API by these are in `X86Float/Fast/Csimp.lean`.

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

theorem toBitVec_eq64 (r : UInt64) : r.toBitVec = BitVec.ofNat 64 r.toNat := by simp
theorem toBitVec_eq32 (r : UInt64) : r.toUInt32.toBitVec = BitVec.ofNat 32 r.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

namespace F64

@[inline] def out (r : UInt64 × Flags) : BitVec 64 × Flags := (r.1.toBitVec, r.2)
@[inline] def out32 (r : UInt64 × Flags) : BitVec 32 × Flags := (r.1.toUInt32.toBitVec, r.2)

def addWith (rm : RoundingMode) (a b : BitVec 64) : BitVec 64 × Flags :=
  out (addS Format.binary64 C64 rm a.toNat.toUInt64 b.toNat.toUInt64)
def subWith (rm : RoundingMode) (a b : BitVec 64) : BitVec 64 × Flags :=
  out (subS Format.binary64 C64 rm a.toNat.toUInt64 b.toNat.toUInt64)
def mulWith (rm : RoundingMode) (a b : BitVec 64) : BitVec 64 × Flags :=
  out (mulS Format.binary64 C64 rm a.toNat.toUInt64 b.toNat.toUInt64)
def divWith (rm : RoundingMode) (a b : BitVec 64) : BitVec 64 × Flags :=
  out (divS Format.binary64 C64 rm a.toNat.toUInt64 b.toNat.toUInt64)
def sqrtWith (rm : RoundingMode) (a : BitVec 64) : BitVec 64 × Flags :=
  out (sqrtSN C64 rm a.toNat.toUInt64)
def ofIntWith (rm : RoundingMode) (n : Int) : BitVec 64 × Flags :=
  out (ofIntU Format.binary64 C64 rm n)
def toF32With (rm : RoundingMode) (a : BitVec 64) : BitVec 32 × Flags :=
  out32 (convertU Format.binary64 Format.binary32 C64 C32 rm a.toNat.toUInt64)

theorem addWith_eq_ref (rm : RoundingMode) (a b : BitVec 64) :
    addWith rm a b = Ref.add x86Policy Format.binary64 rm a b := by
  rw [← addS_eq good_binary64 rm a b]; simp only [addWith, out, C64, toBitVec_eq64]; rfl
theorem subWith_eq_ref (rm : RoundingMode) (a b : BitVec 64) :
    subWith rm a b = Ref.sub x86Policy Format.binary64 rm a b := by
  rw [← subS_eq good_binary64 rm a b]; simp only [subWith, out, C64, toBitVec_eq64]; rfl
theorem mulWith_eq_ref (rm : RoundingMode) (a b : BitVec 64) :
    mulWith rm a b = Ref.mul x86Policy Format.binary64 rm a b := by
  rw [← mulS_eq good_binary64 rm a b]; simp only [mulWith, out, C64, toBitVec_eq64]; rfl
theorem divWith_eq_ref (rm : RoundingMode) (a b : BitVec 64) :
    divWith rm a b = Ref.div x86Policy Format.binary64 rm a b := by
  rw [← divS_eq good_binary64 rm a b]; simp only [divWith, out, C64, toBitVec_eq64]; rfl
theorem sqrtWith_eq_ref (rm : RoundingMode) (a : BitVec 64) :
    sqrtWith rm a = Ref.sqrt x86Policy Format.binary64 rm a := by
  rw [← sqrtSN_eq good_binary64 (by decide) rm a]; simp only [sqrtWith, out, C64, toBitVec_eq64]; rfl
theorem ofIntWith_eq_ref (rm : RoundingMode) (n : Int) :
    ofIntWith rm n = Ref.ofInt x86Policy Format.binary64 rm n := by
  rw [← ofIntU_eq good_binary64 rm n]; simp only [ofIntWith, out, C64, toBitVec_eq64]; rfl
theorem toF32With_eq_ref (rm : RoundingMode) (a : BitVec 64) :
    toF32With rm a = Ref.convert x86Policy rm Format.binary64 Format.binary32 a := by
  rw [← convertU_eq good_binary64 good_binary32 rm a]
  simp only [toF32With, out32, C64, C32, toBitVec_eq32]; rfl

def ofInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 64 × Flags := ofIntWith rm n.toInt
def ofInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 64 × Flags := ofIntWith rm n.toInt
def ofUInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 64 × Flags := ofIntWith rm n.toNat
def ofUInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 64 × Flags := ofIntWith rm n.toNat
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 64 × Flags := ofIntWith rm n.toInt
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 64 × Flags := ofIntWith rm n.toNat

/-! Comparisons -/

def cmp (a b : BitVec 64) : Spec.Cmp := cmpU C64 a.toNat.toUInt64 b.toNat.toUInt64
def ucomi (a b : BitVec 64) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags C64 (isSNaNU C64 a.toNat.toUInt64 || isSNaNU C64 b.toNat.toUInt64)
    a.toNat.toUInt64 b.toNat.toUInt64)
def comi (a b : BitVec 64) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags C64 (isNaNU C64 a.toNat.toUInt64 || isNaNU C64 b.toNat.toUInt64)
    a.toNat.toUInt64 b.toNat.toUInt64)
def minWith (a b : BitVec 64) : BitVec 64 × Flags :=
  (if cmp a b == .lt then a else b,
    cmpFlags C64 (isNaNU C64 a.toNat.toUInt64 || isNaNU C64 b.toNat.toUInt64)
      a.toNat.toUInt64 b.toNat.toUInt64)
def maxWith (a b : BitVec 64) : BitVec 64 × Flags :=
  (if cmp a b == .gt then a else b,
    cmpFlags C64 (isNaNU C64 a.toNat.toUInt64 || isNaNU C64 b.toNat.toUInt64)
      a.toNat.toUInt64 b.toNat.toUInt64)
def eq (a b : BitVec 64) : Bool := cmp a b == .eq
def lt (a b : BitVec 64) : Bool := cmp a b == .lt
def le (a b : BitVec 64) : Bool := cmp a b == .lt || cmp a b == .eq
def unordered (a b : BitVec 64) : Bool := cmp a b == .unordered

theorem cmp_eq_ref (a b : BitVec 64) : cmp a b = Ref.cmp Format.binary64 a b := cmpU_eq good_binary64 a b
theorem cmp_eq_spec (a b : BitVec 64) : cmp a b = Spec.cmp Format.binary64 a b :=
  (cmp_eq_ref a b).trans (IEEEFloat.Ref.cmp_eq_spec _ _ _)
theorem ucomi_eq_spec (a b : BitVec 64) : ucomi a b = Spec.compare x86Policy Format.binary64 false a b :=
  ucomiU_eq_spec good_binary64 a b
theorem comi_eq_spec (a b : BitVec 64) : comi a b = Spec.compare x86Policy Format.binary64 true a b :=
  comiU_eq_spec good_binary64 a b
theorem minWith_eq_spec (a b : BitVec 64) : minWith a b = SSE.min Format.binary64 a b :=
  minU_eq_spec good_binary64 a b
theorem maxWith_eq_spec (a b : BitVec 64) : maxWith a b = SSE.max Format.binary64 a b :=
  maxU_eq_spec good_binary64 a b

def cvtt32With (a : BitVec 64) : BitVec 32 × Flags := cvttU C64 32 a.toNat.toUInt64
def cvtt64With (a : BitVec 64) : BitVec 64 × Flags := cvttU C64 64 a.toNat.toUInt64
theorem cvtt32With_eq_spec (a : BitVec 64) : cvtt32With a = Spec.toInt x86Policy Format.binary64 .towardZero true 32 a :=
  cvttU_eq_spec good_binary64 32 (by decide) a
theorem cvtt64With_eq_spec (a : BitVec 64) : cvtt64With a = Spec.toInt x86Policy Format.binary64 .towardZero true 64 a :=
  cvttU_eq_spec good_binary64 64 (by decide) a

def fmaWith (rm : RoundingMode) (x y z : BitVec 64) : BitVec 64 × Flags :=
  out (fmaU Format.binary64 C64 rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64)
def fmadd132With (rm : RoundingMode) (a b c : BitVec 64) : BitVec 64 × Flags := fmaWith rm a c b
def fmadd213With (rm : RoundingMode) (a b c : BitVec 64) : BitVec 64 × Flags := fmaWith rm b a c
def fmadd231With (rm : RoundingMode) (a b c : BitVec 64) : BitVec 64 × Flags := fmaWith rm b c a
theorem fmaWith_eq_ref (rm : RoundingMode) (x y z : BitVec 64) :
    fmaWith rm x y z = Ref.fma x86Policy Format.binary64 rm x y z := by
  rw [← fmaU_eq good_binary64 rm x y z]; simp only [fmaWith, out, C64, toBitVec_eq64]; rfl

end F64

namespace F32

@[inline] def out (r : UInt64 × Flags) : BitVec 32 × Flags := (r.1.toUInt32.toBitVec, r.2)
@[inline] def out64 (r : UInt64 × Flags) : BitVec 64 × Flags := (r.1.toBitVec, r.2)

def addWith (rm : RoundingMode) (a b : BitVec 32) : BitVec 32 × Flags :=
  out (addS Format.binary32 C32 rm a.toNat.toUInt64 b.toNat.toUInt64)
def subWith (rm : RoundingMode) (a b : BitVec 32) : BitVec 32 × Flags :=
  out (subS Format.binary32 C32 rm a.toNat.toUInt64 b.toNat.toUInt64)
def mulWith (rm : RoundingMode) (a b : BitVec 32) : BitVec 32 × Flags :=
  out (mulS Format.binary32 C32 rm a.toNat.toUInt64 b.toNat.toUInt64)
def divWith (rm : RoundingMode) (a b : BitVec 32) : BitVec 32 × Flags :=
  out (divS Format.binary32 C32 rm a.toNat.toUInt64 b.toNat.toUInt64)
def sqrtWith (rm : RoundingMode) (a : BitVec 32) : BitVec 32 × Flags :=
  out (sqrtSN C32 rm a.toNat.toUInt64)
def ofIntWith (rm : RoundingMode) (n : Int) : BitVec 32 × Flags :=
  out (ofIntU Format.binary32 C32 rm n)
def toF64With (a : BitVec 32) : BitVec 64 × Flags :=
  out64 (convertU Format.binary32 Format.binary64 C32 C64 .nearestEven a.toNat.toUInt64)

theorem addWith_eq_ref (rm : RoundingMode) (a b : BitVec 32) :
    addWith rm a b = Ref.add x86Policy Format.binary32 rm a b := by
  rw [← addS_eq good_binary32 rm a b]; simp only [addWith, out, C32, toBitVec_eq32]; rfl
theorem subWith_eq_ref (rm : RoundingMode) (a b : BitVec 32) :
    subWith rm a b = Ref.sub x86Policy Format.binary32 rm a b := by
  rw [← subS_eq good_binary32 rm a b]; simp only [subWith, out, C32, toBitVec_eq32]; rfl
theorem mulWith_eq_ref (rm : RoundingMode) (a b : BitVec 32) :
    mulWith rm a b = Ref.mul x86Policy Format.binary32 rm a b := by
  rw [← mulS_eq good_binary32 rm a b]; simp only [mulWith, out, C32, toBitVec_eq32]; rfl
theorem divWith_eq_ref (rm : RoundingMode) (a b : BitVec 32) :
    divWith rm a b = Ref.div x86Policy Format.binary32 rm a b := by
  rw [← divS_eq good_binary32 rm a b]; simp only [divWith, out, C32, toBitVec_eq32]; rfl
theorem sqrtWith_eq_ref (rm : RoundingMode) (a : BitVec 32) :
    sqrtWith rm a = Ref.sqrt x86Policy Format.binary32 rm a := by
  rw [← sqrtSN_eq good_binary32 (by decide) rm a]; simp only [sqrtWith, out, C32, toBitVec_eq32]; rfl
theorem ofIntWith_eq_ref (rm : RoundingMode) (n : Int) :
    ofIntWith rm n = Ref.ofInt x86Policy Format.binary32 rm n := by
  rw [← ofIntU_eq good_binary32 rm n]; simp only [ofIntWith, out, C32, toBitVec_eq32]; rfl
theorem toF64With_eq_ref (a : BitVec 32) :
    toF64With a = Ref.convert x86Policy .nearestEven Format.binary32 Format.binary64 a := by
  rw [← convertU_eq good_binary32 good_binary64 .nearestEven a]
  simp only [toF64With, out64, C64, C32, toBitVec_eq64]; rfl

def ofInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 32 × Flags := ofIntWith rm n.toInt
def ofInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 32 × Flags := ofIntWith rm n.toInt
def ofUInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 32 × Flags := ofIntWith rm n.toNat
def ofUInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 32 × Flags := ofIntWith rm n.toNat
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 32 × Flags := ofIntWith rm n.toInt
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 32 × Flags := ofIntWith rm n.toNat

/-! Comparisons -/

def cmp (a b : BitVec 32) : Spec.Cmp := cmpU C32 a.toNat.toUInt64 b.toNat.toUInt64
def ucomi (a b : BitVec 32) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags C32 (isSNaNU C32 a.toNat.toUInt64 || isSNaNU C32 b.toNat.toUInt64)
    a.toNat.toUInt64 b.toNat.toUInt64)
def comi (a b : BitVec 32) : Spec.Cmp × Flags :=
  (cmp a b, cmpFlags C32 (isNaNU C32 a.toNat.toUInt64 || isNaNU C32 b.toNat.toUInt64)
    a.toNat.toUInt64 b.toNat.toUInt64)
def minWith (a b : BitVec 32) : BitVec 32 × Flags :=
  (if cmp a b == .lt then a else b,
    cmpFlags C32 (isNaNU C32 a.toNat.toUInt64 || isNaNU C32 b.toNat.toUInt64)
      a.toNat.toUInt64 b.toNat.toUInt64)
def maxWith (a b : BitVec 32) : BitVec 32 × Flags :=
  (if cmp a b == .gt then a else b,
    cmpFlags C32 (isNaNU C32 a.toNat.toUInt64 || isNaNU C32 b.toNat.toUInt64)
      a.toNat.toUInt64 b.toNat.toUInt64)
def eq (a b : BitVec 32) : Bool := cmp a b == .eq
def lt (a b : BitVec 32) : Bool := cmp a b == .lt
def le (a b : BitVec 32) : Bool := cmp a b == .lt || cmp a b == .eq
def unordered (a b : BitVec 32) : Bool := cmp a b == .unordered

theorem cmp_eq_ref (a b : BitVec 32) : cmp a b = Ref.cmp Format.binary32 a b := cmpU_eq good_binary32 a b
theorem cmp_eq_spec (a b : BitVec 32) : cmp a b = Spec.cmp Format.binary32 a b :=
  (cmp_eq_ref a b).trans (IEEEFloat.Ref.cmp_eq_spec _ _ _)
theorem ucomi_eq_spec (a b : BitVec 32) : ucomi a b = Spec.compare x86Policy Format.binary32 false a b :=
  ucomiU_eq_spec good_binary32 a b
theorem comi_eq_spec (a b : BitVec 32) : comi a b = Spec.compare x86Policy Format.binary32 true a b :=
  comiU_eq_spec good_binary32 a b
theorem minWith_eq_spec (a b : BitVec 32) : minWith a b = SSE.min Format.binary32 a b :=
  minU_eq_spec good_binary32 a b
theorem maxWith_eq_spec (a b : BitVec 32) : maxWith a b = SSE.max Format.binary32 a b :=
  maxU_eq_spec good_binary32 a b

def cvtt32With (a : BitVec 32) : BitVec 32 × Flags := cvttU C32 32 a.toNat.toUInt64
def cvtt64With (a : BitVec 32) : BitVec 64 × Flags := cvttU C32 64 a.toNat.toUInt64
theorem cvtt32With_eq_spec (a : BitVec 32) : cvtt32With a = Spec.toInt x86Policy Format.binary32 .towardZero true 32 a :=
  cvttU_eq_spec good_binary32 32 (by decide) a
theorem cvtt64With_eq_spec (a : BitVec 32) : cvtt64With a = Spec.toInt x86Policy Format.binary32 .towardZero true 64 a :=
  cvttU_eq_spec good_binary32 64 (by decide) a

def fmaWith (rm : RoundingMode) (x y z : BitVec 32) : BitVec 32 × Flags :=
  out (fmaU Format.binary32 C32 rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64)
def fmadd132With (rm : RoundingMode) (a b c : BitVec 32) : BitVec 32 × Flags := fmaWith rm a c b
def fmadd213With (rm : RoundingMode) (a b c : BitVec 32) : BitVec 32 × Flags := fmaWith rm b a c
def fmadd231With (rm : RoundingMode) (a b c : BitVec 32) : BitVec 32 × Flags := fmaWith rm b c a
theorem fmaWith_eq_ref (rm : RoundingMode) (x y z : BitVec 32) :
    fmaWith rm x y z = Ref.fma x86Policy Format.binary32 rm x y z := by
  rw [← fmaU_eq good_binary32 rm x y z]; simp only [fmaWith, out, C32, toBitVec_eq32]; rfl

end F32

end Fast
end X86Float
