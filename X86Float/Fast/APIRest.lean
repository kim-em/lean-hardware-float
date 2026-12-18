/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.API
public import IEEEFloat.Fast.Bits
public import IEEEFloat.Fast.ToIntOpt

open IEEEFloat

@[expose] public section

/-!
# Fast versions of the rest of the `F32` / `F64` API

The default-rounding projections (`F64.add a b` is `(F64.addWith .nearestEven
a b).1`, and so on) and the ordinary-C float-to-integer conversions, on the
`UInt64` implementations.  The projections need their own `@[csimp]` hooks:
`F64.add` is compiled in `X86Float/API.lean`, where the hook for
`F64.addWith` is not visible, so without one it runs the specification.  The
hooks are in `X86Float/Fast/Csimp.lean`.  Classification, `sign`, `neg`,
`abs` and `toRat?` are the value types' own, with their hooks in
`IEEEFloat/Types.lean`.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

namespace F64

def add (a b : F64) : F64 := (addWith .nearestEven a b).1
def sub (a b : F64) : F64 := (subWith .nearestEven a b).1
def mul (a b : F64) : F64 := (mulWith .nearestEven a b).1
def div (a b : F64) : F64 := (divWith .nearestEven a b).1
def sqrt (a : F64) : F64 := (sqrtWith .nearestEven a).1
def fma (x y z : F64) : F64 := (fmaWith .nearestEven x y z).1
def fmadd132 (a b c : F64) : F64 := (fmaWith .nearestEven a c b).1
def fmadd213 (a b c : F64) : F64 := (fmaWith .nearestEven b a c).1
def fmadd231 (a b c : F64) : F64 := (fmaWith .nearestEven b c a).1
def min (a b : F64) : F64 := if cmp a b == .lt then a else b
def max (a b : F64) : F64 := if cmp a b == .gt then a else b
def cmpRflags (a b : F64) : UInt64 := UInt64.ofNat (X86Float.SSE.rflags (cmp a b))
def ofInt32 (n : Int32) : F64 := (ofIntWith .nearestEven n.toInt).1
def ofInt64 (n : Int64) : F64 := (ofIntWith .nearestEven n.toInt).1
def ofUInt32 (n : UInt32) : F64 := (ofIntWith .nearestEven n.toNat).1
def ofUInt64 (n : UInt64) : F64 := (ofIntWith .nearestEven n.toNat).1
def ofInt128 (n : BitVec 128) : F64 := (ofIntWith .nearestEven n.toInt).1
def ofUInt128 (n : BitVec 128) : F64 := (ofIntWith .nearestEven n.toNat).1
def cvtt32 (a : F64) : Int32 := (cvtt32With a).1
def cvtt64 (a : F64) : Int64 := (cvtt64With a).1
def toF32 (a : F64) : F32 := (toF32With .nearestEven a).1

def toInt32? (a : F64) : Option Int32 := IEEEFloat.Fast.toInt32OptU C64 a.bits
def toInt64? (a : F64) : Option Int64 := IEEEFloat.Fast.toInt64OptU C64 a.bits
def toUInt32? (a : F64) : Option UInt32 := IEEEFloat.Fast.toUInt32OptU C64 a.bits
def toUInt64? (a : F64) : Option UInt64 := IEEEFloat.Fast.toUInt64OptU C64 a.bits

theorem toInt?_eq (lo hi : Int) (hlo : -(2 ^ 64 : Int) < lo) (hhi : hi < 2 ^ 64) (a : F64) :
    toIntU C64 lo hi a.bits = Spec.toInt? Format.binary64 lo hi a.toBits := by
  rw [← toNat_bits64]
  exact (toIntU_eq good_binary64 lo hi hlo hhi a.toBits).trans (Ref.toInt?_eq_spec _ _ _ _)

theorem toInt32?_eq (a : F64) : toInt32? a = X86Float.F64.toInt32? a := by
  rw [toInt32?, ← toNat_bits64]; exact IEEEFloat.Fast.toInt32OptU_eq good_binary64 a.toBits
theorem toInt64?_eq (a : F64) : toInt64? a = X86Float.F64.toInt64? a := by
  rw [toInt64?, ← toNat_bits64]; exact IEEEFloat.Fast.toInt64OptU_eq good_binary64 a.toBits
theorem toUInt32?_eq (a : F64) : toUInt32? a = X86Float.F64.toUInt32? a := by
  rw [toUInt32?, ← toNat_bits64]; exact IEEEFloat.Fast.toUInt32OptU_eq good_binary64 a.toBits
theorem toUInt64?_eq (a : F64) : toUInt64? a = X86Float.F64.toUInt64? a := by
  rw [toUInt64?, ← toNat_bits64]; exact IEEEFloat.Fast.toUInt64OptU_eq good_binary64 a.toBits

end F64

namespace F32

def add (a b : F32) : F32 := (addWith .nearestEven a b).1
def sub (a b : F32) : F32 := (subWith .nearestEven a b).1
def mul (a b : F32) : F32 := (mulWith .nearestEven a b).1
def div (a b : F32) : F32 := (divWith .nearestEven a b).1
def sqrt (a : F32) : F32 := (sqrtWith .nearestEven a).1
def fma (x y z : F32) : F32 := (fmaWith .nearestEven x y z).1
def fmadd132 (a b c : F32) : F32 := (fmaWith .nearestEven a c b).1
def fmadd213 (a b c : F32) : F32 := (fmaWith .nearestEven b a c).1
def fmadd231 (a b c : F32) : F32 := (fmaWith .nearestEven b c a).1
def min (a b : F32) : F32 := if cmp a b == .lt then a else b
def max (a b : F32) : F32 := if cmp a b == .gt then a else b
def cmpRflags (a b : F32) : UInt64 := UInt64.ofNat (X86Float.SSE.rflags (cmp a b))
def ofInt32 (n : Int32) : F32 := (ofIntWith .nearestEven n.toInt).1
def ofInt64 (n : Int64) : F32 := (ofIntWith .nearestEven n.toInt).1
def ofUInt32 (n : UInt32) : F32 := (ofIntWith .nearestEven n.toNat).1
def ofUInt64 (n : UInt64) : F32 := (ofIntWith .nearestEven n.toNat).1
def ofInt128 (n : BitVec 128) : F32 := (ofIntWith .nearestEven n.toInt).1
def ofUInt128 (n : BitVec 128) : F32 := (ofIntWith .nearestEven n.toNat).1
def cvtt32 (a : F32) : Int32 := (cvtt32With a).1
def cvtt64 (a : F32) : Int64 := (cvtt64With a).1
def toF64 (a : F32) : F64 := (toF64With a).1

def toInt32? (a : F32) : Option Int32 := IEEEFloat.Fast.toInt32OptU C32 (w32 a)
def toInt64? (a : F32) : Option Int64 := IEEEFloat.Fast.toInt64OptU C32 (w32 a)
def toUInt32? (a : F32) : Option UInt32 := IEEEFloat.Fast.toUInt32OptU C32 (w32 a)
def toUInt64? (a : F32) : Option UInt64 := IEEEFloat.Fast.toUInt64OptU C32 (w32 a)

theorem toInt?_eq (lo hi : Int) (hlo : -(2 ^ 64 : Int) < lo) (hhi : hi < 2 ^ 64) (a : F32) :
    toIntU C32 lo hi (w32 a) = Spec.toInt? Format.binary32 lo hi a.toBits := by
  rw [← toNat_w32']
  exact (toIntU_eq good_binary32 lo hi hlo hhi a.toBits).trans (Ref.toInt?_eq_spec _ _ _ _)

theorem toInt32?_eq (a : F32) : toInt32? a = X86Float.F32.toInt32? a := by
  rw [toInt32?, ← toNat_w32']; exact IEEEFloat.Fast.toInt32OptU_eq good_binary32 a.toBits
theorem toInt64?_eq (a : F32) : toInt64? a = X86Float.F32.toInt64? a := by
  rw [toInt64?, ← toNat_w32']; exact IEEEFloat.Fast.toInt64OptU_eq good_binary32 a.toBits
theorem toUInt32?_eq (a : F32) : toUInt32? a = X86Float.F32.toUInt32? a := by
  rw [toUInt32?, ← toNat_w32']; exact IEEEFloat.Fast.toUInt32OptU_eq good_binary32 a.toBits
theorem toUInt64?_eq (a : F32) : toUInt64? a = X86Float.F32.toUInt64? a := by
  rw [toUInt64?, ← toNat_w32']; exact IEEEFloat.Fast.toUInt64OptU_eq good_binary32 a.toBits

end F32

end Fast
end X86Float
