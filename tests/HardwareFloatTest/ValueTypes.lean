/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Types
meta import IEEEFloat.Types

/-!
# The value types under a narrow import

A downstream `module` that imports only `IEEEFloat.Types` can build the
value types from bit patterns, compare, hash and print them, and use the
architecture-neutral functions with dot notation.  The `decide +kernel`
examples evaluate the instances and functions in the kernel; the `#guard`s
run the compiled code (the printer through its `@[csimp]` search on natural
numbers).  It is compiled as part of `lake -d tests build unittests` (imported by
`HardwareFloatTest.Main`).
-/

namespace HardwareFloatTest.ValueTypes

open IEEEFloat

/-! ## The boundary -/

example (b : BitVec 64) : (F64.ofBits b).toBits = b := by simp
example (x : F64) : F64.ofBits x.toBits = x := by simp
example (x y : F32) (h : x.toBits = y.toBits) : x = y := by ext1; exact h
example (x : F64) : x.toBits.toNat.toUInt64 = x.bits := by simp
example (x : F16) : x.toBits.toNat.toUInt16 = x.bits := F16.toNat_toUInt16 x
example : F64.ofBits 0x3ff0000000000000#64 = ⟨0x3ff0000000000000⟩ := by decide +kernel
example : (⟨0x3f80⟩ : BF16).toBits = 0x3f80#16 := by decide +kernel

/-! ## Equality is bitwise -/

-- +0 and -0 differ
example : F64.ofBits 0x0000000000000000#64 ≠ F64.ofBits 0x8000000000000000#64 := by decide +kernel
example : F32.ofBits 0x00000000#32 ≠ F32.ofBits 0x80000000#32 := by decide +kernel
-- a NaN equals itself, and NaNs with different payloads differ
example : F64.ofBits 0x7ff8000000000000#64 = F64.ofBits 0x7ff8000000000000#64 := by decide +kernel
example : F64.ofBits 0x7ff8000000000000#64 ≠ F64.ofBits 0x7ff8000000000001#64 := by decide +kernel
example : F16.ofBits 0x7e00#16 = F16.ofBits 0x7e00#16 := by decide +kernel
example : (default : F64) = F64.ofBits 0#64 := by decide +kernel
example : (default : BF16) = ⟨0⟩ := by decide +kernel
example : hash (F64.ofBits 0x3ff0000000000000#64) = hash (0x3ff0000000000000 : UInt64) := rfl

/-! `Repr` and its read-back are checked in `HardwareFloatTest.ValueTypesRepr`,
which opens no namespace. -/

/-! ## `ToString` -/

example : toString (F16.ofBits 0x3c00#16) = "1e0" := by decide +kernel
example : toString (F64.ofBits 0xfff0000000000000#64) = "-inf" := by decide +kernel
#guard toString (F64.ofBits 0x3ff0000000000000#64) = "1e0"
#guard toString (F64.ofBits 0x3fb999999999999a#64) = "1e-1"
#guard toString (F64.ofBits 0x400921fb54442d18#64) = "3.141592653589793e0"
#guard toString (F64.ofBits 0x8000000000000000#64) = "-0e0"
#guard toString (F64.ofBits 0x0000000000000001#64) = "5e-324"
#guard toString (F64.ofBits 0x7ff0000000000000#64) = "inf"
#guard toString (F64.ofBits 0x7ff8000000000000#64) = "qnan:0x0"
#guard toString (F64.ofBits 0xfff0000000000001#64) = "-snan:0x1"
#guard toString (F32.ofBits 0x3dcccccd#32) = "1e-1"
#guard toString (F32.ofBits 0x7f7fffff#32) = "3.4028235e38"
#guard toString (F16.ofBits 0x7bff#16) = "6.55e4"
#guard toString (BF16.ofBits 0x3f80#16) = "1e0"
#guard toString (BF16.ofBits 0x7fc0#16) = "qnan:0x0"

/-! ## Architecture-neutral functions, by dot notation -/

example : (F64.ofBits 0x7ff8000000000000#64).isNaN = true := by decide +kernel
example : (F64.ofBits 0x7ff8000000000000#64).isQNaN = true := by decide +kernel
example : (F64.ofBits 0x7ff0000000000001#64).isSNaN = true := by decide +kernel
example : (F64.ofBits 0x7ff0000000000000#64).isInf = true := by decide +kernel
example : (F64.ofBits 0x8000000000000000#64).isZero = true := by decide +kernel
example : (F64.ofBits 0x0000000000000001#64).isSubnormal = true := by decide +kernel
example : (F64.ofBits 0x3ff0000000000000#64).isNormal = true := by decide +kernel
example : (F64.ofBits 0x7ff0000000000000#64).isFinite = false := by decide +kernel
example : (F64.ofBits 0xbff0000000000000#64).sign = true := by decide +kernel
example : (F64.ofBits 0x3ff0000000000000#64).cls = .normal := by decide +kernel
example : (F64.ofBits 0xbff8000000000000#64).toRat? = some (-3/2) := by decide +kernel
example : (F64.ofBits 0x7ff0000000000000#64).toRat? = none := by decide +kernel
example : (F64.ofBits 0x3ff0000000000000#64).neg = F64.ofBits 0xbff0000000000000#64 := by
  decide +kernel
example : (F64.ofBits 0xfff8000000000001#64).abs = F64.ofBits 0x7ff8000000000001#64 := by
  decide +kernel
example : (F32.ofBits 0x7fc00000#32).isQNaN = true := by decide +kernel
example : (F32.ofBits 0x00000001#32).isSubnormal = true := by decide +kernel
example : (F32.ofBits 0x3f800000#32).neg = F32.ofBits 0xbf800000#32 := by decide +kernel
example : (F16.ofBits 0x7c01#16).isSNaN = true := by decide +kernel
example : (F16.ofBits 0x3c00#16).toRat? = some 1 := by decide +kernel
example : (F16.ofBits 0x8000#16).abs = F16.ofBits 0x0000#16 := by decide +kernel
example : (BF16.ofBits 0x0001#16).isSubnormal = true := by decide +kernel
example : (BF16.ofBits 0xbf80#16).sign = true := by decide +kernel
example : (BF16.ofBits 0x3f80#16).neg = BF16.ofBits 0xbf80#16 := by decide +kernel
#guard (F64.ofBits 0xbff0000000000000#64).abs = F64.ofBits 0x3ff0000000000000#64
#guard (F64.ofBits 0x0010000000000000#64).isNormal
#guard (F32.ofBits 0x40490fdb#32).toRat? = some (13176795 / 4194304)

/-! ## Compiled code against the decoder

Every binary16 and bfloat16 encoding, and binary32 and binary64 encodings
of both signs in every class: the compiled functions (the word-level
`@[csimp]` targets) against the `Bits` definitions on the decoded value. -/

/-- The compiled neutral functions of `x` agree with the `Bits` definitions. -/
def agree16 (x : F16) (y : BF16) : Bool :=
  x.cls == Bits.cls (f := Format.binary16) x.toBits &&
  x.isNaN == Bits.isNaN (f := Format.binary16) x.toBits &&
  x.isSNaN == Bits.isSNaN (f := Format.binary16) x.toBits &&
  x.isQNaN == Bits.isQNaN (f := Format.binary16) x.toBits &&
  x.isInf == Bits.isInf (f := Format.binary16) x.toBits &&
  x.isZero == Bits.isZero (f := Format.binary16) x.toBits &&
  x.isFinite == Bits.isFinite (f := Format.binary16) x.toBits &&
  x.isSubnormal == Bits.isSubnormal (f := Format.binary16) x.toBits &&
  x.isNormal == (Bits.cls (f := Format.binary16) x.toBits == .normal) &&
  x.sign == Bits.sign (f := Format.binary16) x.toBits &&
  x.toRat? == Bits.toRat? (f := Format.binary16) x.toBits &&
  x.neg.toBits == Spec.neg Format.binary16 x.toBits &&
  x.abs.toBits == Spec.abs Format.binary16 x.toBits &&
  y.cls == Bits.cls (f := Format.bfloat16) y.toBits &&
  y.isNaN == Bits.isNaN (f := Format.bfloat16) y.toBits &&
  y.isSNaN == Bits.isSNaN (f := Format.bfloat16) y.toBits &&
  y.isQNaN == Bits.isQNaN (f := Format.bfloat16) y.toBits &&
  y.isInf == Bits.isInf (f := Format.bfloat16) y.toBits &&
  y.isZero == Bits.isZero (f := Format.bfloat16) y.toBits &&
  y.isFinite == Bits.isFinite (f := Format.bfloat16) y.toBits &&
  y.isSubnormal == Bits.isSubnormal (f := Format.bfloat16) y.toBits &&
  y.isNormal == (Bits.cls (f := Format.bfloat16) y.toBits == .normal) &&
  y.sign == Bits.sign (f := Format.bfloat16) y.toBits &&
  y.toRat? == Bits.toRat? (f := Format.bfloat16) y.toBits &&
  y.neg.toBits == Spec.neg Format.bfloat16 y.toBits &&
  y.abs.toBits == Spec.abs Format.bfloat16 y.toBits

def agree32 (x : F32) : Bool :=
  x.cls == Bits.cls (f := Format.binary32) x.toBits &&
  x.isQNaN == Bits.isQNaN (f := Format.binary32) x.toBits &&
  x.isFinite == Bits.isFinite (f := Format.binary32) x.toBits &&
  x.isNormal == (Bits.cls (f := Format.binary32) x.toBits == .normal) &&
  x.sign == Bits.sign (f := Format.binary32) x.toBits &&
  x.toRat? == Bits.toRat? (f := Format.binary32) x.toBits &&
  x.neg.toBits == Spec.neg Format.binary32 x.toBits &&
  x.abs.toBits == Spec.abs Format.binary32 x.toBits

def agree64 (x : F64) : Bool :=
  x.cls == Bits.cls (f := Format.binary64) x.toBits &&
  x.isQNaN == Bits.isQNaN (f := Format.binary64) x.toBits &&
  x.isFinite == Bits.isFinite (f := Format.binary64) x.toBits &&
  x.isNormal == (Bits.cls (f := Format.binary64) x.toBits == .normal) &&
  x.sign == Bits.sign (f := Format.binary64) x.toBits &&
  x.toRat? == Bits.toRat? (f := Format.binary64) x.toBits &&
  x.neg.toBits == Spec.neg Format.binary64 x.toBits &&
  x.abs.toBits == Spec.abs Format.binary64 x.toBits

#guard (List.range 65536).all fun i => agree16 ⟨i.toUInt16⟩ ⟨i.toUInt16⟩
-- sign, every exponent, and fractions 0, 1, the quiet bit, the quiet bit + 1, all ones
#guard (List.range 512).all fun e => [0, 1, 0x400000, 0x400001, 0x7fffff].all fun m =>
  agree32 ⟨(e <<< 23 ||| m).toUInt32⟩
#guard (List.range 4096).all fun e =>
  [0, 1, 0x8000000000000, 0x8000000000001, 0xfffffffffffff].all fun m =>
    agree64 ⟨(e <<< 52 ||| m).toUInt64⟩

-- the equations
example (x : F64) : x.isNaN = Bits.isNaN (f := Format.binary64) x.toBits := F64.isNaN_def x
example (x : F32) : x.neg.toBits = Spec.neg Format.binary32 x.toBits := F32.toBits_neg x

end HardwareFloatTest.ValueTypes
