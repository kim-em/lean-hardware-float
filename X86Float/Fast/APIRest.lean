/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.API
public import X86Float.Fast.Bits

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

/-!
# Fast versions of the rest of the `F32` / `F64` API

The default-rounding projections (`F64.add a b` is `(F64.addWith .nearestEven
a b).1`, and so on), the sign operations, classification and the
ordinary-C float-to-integer conversions and `toRat?`, on the `UInt64` implementations.
The projections need their own `@[csimp]` hooks: `F64.add` is compiled in
`X86Float/API.lean`, where the hook for `F64.addWith` is not visible, so
without one it runs the specification.  The hooks are in
`X86Float/Fast/Csimp.lean`.
-/

namespace X86Float
namespace Fast

namespace F64

def add (a b : BitVec 64) : BitVec 64 := (addWith .nearestEven a b).1
def sub (a b : BitVec 64) : BitVec 64 := (subWith .nearestEven a b).1
def mul (a b : BitVec 64) : BitVec 64 := (mulWith .nearestEven a b).1
def div (a b : BitVec 64) : BitVec 64 := (divWith .nearestEven a b).1
def sqrt (a : BitVec 64) : BitVec 64 := (sqrtWith .nearestEven a).1
def fma (x y z : BitVec 64) : BitVec 64 := (fmaWith .nearestEven x y z).1
def fmadd132 (a b c : BitVec 64) : BitVec 64 := (fmaWith .nearestEven a c b).1
def fmadd213 (a b c : BitVec 64) : BitVec 64 := (fmaWith .nearestEven b a c).1
def fmadd231 (a b c : BitVec 64) : BitVec 64 := (fmaWith .nearestEven b c a).1
def min (a b : BitVec 64) : BitVec 64 := if cmp a b == .lt then a else b
def max (a b : BitVec 64) : BitVec 64 := if cmp a b == .gt then a else b
def cmpRflags (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (cmp a b).rflags
def ofInt32 (n : BitVec 32) : BitVec 64 := (ofIntWith .nearestEven n.toInt).1
def ofInt64 (n : BitVec 64) : BitVec 64 := (ofIntWith .nearestEven n.toInt).1
def ofUInt32 (n : BitVec 32) : BitVec 64 := (ofIntWith .nearestEven n.toNat).1
def ofUInt64 (n : BitVec 64) : BitVec 64 := (ofIntWith .nearestEven n.toNat).1
def cvtt32 (a : BitVec 64) : BitVec 32 := (cvtt32With a).1
def cvtt64 (a : BitVec 64) : BitVec 64 := (cvtt64With a).1
def toF32 (a : BitVec 64) : BitVec 32 := (toF32With .nearestEven a).1

def neg (a : BitVec 64) : BitVec 64 := (a.toNat.toUInt64 ^^^ 0x8000000000000000).toBitVec
def abs (a : BitVec 64) : BitVec 64 := (a.toNat.toUInt64 &&& 0x7FFFFFFFFFFFFFFF).toBitVec

def cls (a : BitVec 64) : FpClass := clsU C64 a.toNat.toUInt64
def isNaN (a : BitVec 64) : Bool := isNaNU C64 a.toNat.toUInt64
def isSNaN (a : BitVec 64) : Bool := isSNaNU C64 a.toNat.toUInt64
def isInf (a : BitVec 64) : Bool := isInfU C64 a.toNat.toUInt64
def isZero (a : BitVec 64) : Bool := isZeroU C64 a.toNat.toUInt64
def isFinite (a : BitVec 64) : Bool := isFiniteU C64 a.toNat.toUInt64
def isSubnormal (a : BitVec 64) : Bool := isSubU C64 a.toNat.toUInt64
def signbit (a : BitVec 64) : Bool := signU C64 a.toNat.toUInt64

def toRat? (a : BitVec 64) : Option Rat := toRatU C64 a.toNat.toUInt64

def toInt32? (a : BitVec 64) : Option Int32 :=
  (toIntU C64 (-(2 ^ 31)) (2 ^ 31 - 1) a.toNat.toUInt64).map Int32.ofInt
def toInt64? (a : BitVec 64) : Option Int64 :=
  (toIntU C64 (-(2 ^ 63)) (2 ^ 63 - 1) a.toNat.toUInt64).map Int64.ofInt
def toUInt32? (a : BitVec 64) : Option UInt32 :=
  (toIntU C64 0 (2 ^ 32 - 1) a.toNat.toUInt64).map (fun t => UInt32.ofNat t.toNat)
def toUInt64? (a : BitVec 64) : Option UInt64 :=
  (toIntU C64 0 (2 ^ 64 - 1) a.toNat.toUInt64).map (fun t => UInt64.ofNat t.toNat)

theorem neg_eq (a : BitVec 64) : neg a = X86Float.F64.neg a := by
  show _ = a ^^^ 0x8000000000000000#64
  rw [neg, UInt64.toBitVec_xor]; simp
theorem abs_eq (a : BitVec 64) : abs a = X86Float.F64.abs a := by
  show _ = a &&& ~~~0x8000000000000000#64
  rw [abs, UInt64.toBitVec_and]; simp

theorem cls_eq (a : BitVec 64) : cls a = X86Float.F64.cls a := clsU_eq good_binary64 a
theorem isNaN_eq (a : BitVec 64) : isNaN a = X86Float.F64.isNaN a := isNaNU_eq good_binary64 a
theorem isSNaN_eq (a : BitVec 64) : isSNaN a = X86Float.F64.isSNaN a := isSNaNU_eq good_binary64 a
theorem isInf_eq (a : BitVec 64) : isInf a = X86Float.F64.isInf a := isInfU_eq good_binary64 a
theorem isZero_eq (a : BitVec 64) : isZero a = X86Float.F64.isZero a := isZeroU_eq good_binary64 a
theorem isFinite_eq (a : BitVec 64) : isFinite a = X86Float.F64.isFinite a := isFiniteU_eq good_binary64 a
theorem isSubnormal_eq (a : BitVec 64) : isSubnormal a = X86Float.F64.isSubnormal a :=
  isSubU_eq good_binary64 a
theorem signbit_eq (a : BitVec 64) : signbit a = Bits.sign (f := Format.binary64) a := signU_eq good_binary64 a

theorem toRat?_eq (a : BitVec 64) : toRat? a = X86Float.F64.toRat? a := toRatU_eq good_binary64 a

theorem toInt?_eq (lo hi : Int) (hlo : -(2 ^ 64 : Int) < lo) (hhi : hi < 2 ^ 64) (a : BitVec 64) :
    toIntU C64 lo hi a.toNat.toUInt64 = Spec.toInt? Format.binary64 lo hi a := by
  rw [← Ref.toInt?_eq_spec]; exact toIntU_eq good_binary64 lo hi hlo hhi a

theorem toInt32?_eq (a : BitVec 64) : toInt32? a = X86Float.F64.toInt32? a := by
  unfold toInt32? X86Float.F64.toInt32?; rw [toInt?_eq _ _ (by decide) (by decide)]
theorem toInt64?_eq (a : BitVec 64) : toInt64? a = X86Float.F64.toInt64? a := by
  unfold toInt64? X86Float.F64.toInt64?; rw [toInt?_eq _ _ (by decide) (by decide)]
theorem toUInt32?_eq (a : BitVec 64) : toUInt32? a = X86Float.F64.toUInt32? a := by
  unfold toUInt32? X86Float.F64.toUInt32?; rw [toInt?_eq _ _ (by decide) (by decide)]
theorem toUInt64?_eq (a : BitVec 64) : toUInt64? a = X86Float.F64.toUInt64? a := by
  unfold toUInt64? X86Float.F64.toUInt64?; rw [toInt?_eq _ _ (by decide) (by decide)]

end F64

namespace F32

def add (a b : BitVec 32) : BitVec 32 := (addWith .nearestEven a b).1
def sub (a b : BitVec 32) : BitVec 32 := (subWith .nearestEven a b).1
def mul (a b : BitVec 32) : BitVec 32 := (mulWith .nearestEven a b).1
def div (a b : BitVec 32) : BitVec 32 := (divWith .nearestEven a b).1
def sqrt (a : BitVec 32) : BitVec 32 := (sqrtWith .nearestEven a).1
def fma (x y z : BitVec 32) : BitVec 32 := (fmaWith .nearestEven x y z).1
def fmadd132 (a b c : BitVec 32) : BitVec 32 := (fmaWith .nearestEven a c b).1
def fmadd213 (a b c : BitVec 32) : BitVec 32 := (fmaWith .nearestEven b a c).1
def fmadd231 (a b c : BitVec 32) : BitVec 32 := (fmaWith .nearestEven b c a).1
def min (a b : BitVec 32) : BitVec 32 := if cmp a b == .lt then a else b
def max (a b : BitVec 32) : BitVec 32 := if cmp a b == .gt then a else b
def cmpRflags (a b : BitVec 32) : BitVec 64 := BitVec.ofNat 64 (cmp a b).rflags
def ofInt32 (n : BitVec 32) : BitVec 32 := (ofIntWith .nearestEven n.toInt).1
def ofInt64 (n : BitVec 64) : BitVec 32 := (ofIntWith .nearestEven n.toInt).1
def ofUInt32 (n : BitVec 32) : BitVec 32 := (ofIntWith .nearestEven n.toNat).1
def ofUInt64 (n : BitVec 64) : BitVec 32 := (ofIntWith .nearestEven n.toNat).1
def cvtt32 (a : BitVec 32) : BitVec 32 := (cvtt32With a).1
def cvtt64 (a : BitVec 32) : BitVec 64 := (cvtt64With a).1
def toF64 (a : BitVec 32) : BitVec 64 := (toF64With a).1

def neg (a : BitVec 32) : BitVec 32 := (a.toNat.toUInt32 ^^^ 0x80000000).toBitVec
def abs (a : BitVec 32) : BitVec 32 := (a.toNat.toUInt32 &&& 0x7FFFFFFF).toBitVec

def cls (a : BitVec 32) : FpClass := clsU C32 a.toNat.toUInt64
def isNaN (a : BitVec 32) : Bool := isNaNU C32 a.toNat.toUInt64
def isSNaN (a : BitVec 32) : Bool := isSNaNU C32 a.toNat.toUInt64
def isInf (a : BitVec 32) : Bool := isInfU C32 a.toNat.toUInt64
def isZero (a : BitVec 32) : Bool := isZeroU C32 a.toNat.toUInt64
def isFinite (a : BitVec 32) : Bool := isFiniteU C32 a.toNat.toUInt64
def isSubnormal (a : BitVec 32) : Bool := isSubU C32 a.toNat.toUInt64
def signbit (a : BitVec 32) : Bool := signU C32 a.toNat.toUInt64

def toRat? (a : BitVec 32) : Option Rat := toRatU C32 a.toNat.toUInt64

def toInt32? (a : BitVec 32) : Option Int32 :=
  (toIntU C32 (-(2 ^ 31)) (2 ^ 31 - 1) a.toNat.toUInt64).map Int32.ofInt
def toInt64? (a : BitVec 32) : Option Int64 :=
  (toIntU C32 (-(2 ^ 63)) (2 ^ 63 - 1) a.toNat.toUInt64).map Int64.ofInt
def toUInt32? (a : BitVec 32) : Option UInt32 :=
  (toIntU C32 0 (2 ^ 32 - 1) a.toNat.toUInt64).map (fun t => UInt32.ofNat t.toNat)
def toUInt64? (a : BitVec 32) : Option UInt64 :=
  (toIntU C32 0 (2 ^ 64 - 1) a.toNat.toUInt64).map (fun t => UInt64.ofNat t.toNat)

theorem neg_eq (a : BitVec 32) : neg a = X86Float.F32.neg a := by
  show _ = a ^^^ 0x80000000#32
  rw [neg, UInt32.toBitVec_xor]; simp
theorem abs_eq (a : BitVec 32) : abs a = X86Float.F32.abs a := by
  show _ = a &&& ~~~0x80000000#32
  rw [abs, UInt32.toBitVec_and]; simp

theorem cls_eq (a : BitVec 32) : cls a = X86Float.F32.cls a := clsU_eq good_binary32 a
theorem isNaN_eq (a : BitVec 32) : isNaN a = X86Float.F32.isNaN a := isNaNU_eq good_binary32 a
theorem isSNaN_eq (a : BitVec 32) : isSNaN a = X86Float.F32.isSNaN a := isSNaNU_eq good_binary32 a
theorem isInf_eq (a : BitVec 32) : isInf a = X86Float.F32.isInf a := isInfU_eq good_binary32 a
theorem isZero_eq (a : BitVec 32) : isZero a = X86Float.F32.isZero a := isZeroU_eq good_binary32 a
theorem isFinite_eq (a : BitVec 32) : isFinite a = X86Float.F32.isFinite a := isFiniteU_eq good_binary32 a
theorem isSubnormal_eq (a : BitVec 32) : isSubnormal a = X86Float.F32.isSubnormal a :=
  isSubU_eq good_binary32 a
theorem signbit_eq (a : BitVec 32) : signbit a = Bits.sign (f := Format.binary32) a := signU_eq good_binary32 a

theorem toRat?_eq (a : BitVec 32) : toRat? a = X86Float.F32.toRat? a := toRatU_eq good_binary32 a

theorem toInt?_eq (lo hi : Int) (hlo : -(2 ^ 64 : Int) < lo) (hhi : hi < 2 ^ 64) (a : BitVec 32) :
    toIntU C32 lo hi a.toNat.toUInt64 = Spec.toInt? Format.binary32 lo hi a := by
  rw [← Ref.toInt?_eq_spec]; exact toIntU_eq good_binary32 lo hi hlo hhi a

theorem toInt32?_eq (a : BitVec 32) : toInt32? a = X86Float.F32.toInt32? a := by
  unfold toInt32? X86Float.F32.toInt32?; rw [toInt?_eq _ _ (by decide) (by decide)]
theorem toInt64?_eq (a : BitVec 32) : toInt64? a = X86Float.F32.toInt64? a := by
  unfold toInt64? X86Float.F32.toInt64?; rw [toInt?_eq _ _ (by decide) (by decide)]
theorem toUInt32?_eq (a : BitVec 32) : toUInt32? a = X86Float.F32.toUInt32? a := by
  unfold toUInt32? X86Float.F32.toUInt32?; rw [toInt?_eq _ _ (by decide) (by decide)]
theorem toUInt64?_eq (a : BitVec 32) : toUInt64? a = X86Float.F32.toUInt64? a := by
  unfold toUInt64? X86Float.F32.toUInt64?; rw [toInt?_eq _ _ (by decide) (by decide)]

end F32

end Fast
end X86Float
