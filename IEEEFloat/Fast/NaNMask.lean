/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Bijection

@[expose] public section

/-!
# NaN tests on fixed-width encodings

`nan64 u` and `nan32 u` decide whether a `UInt64` (binary64) or `UInt32`
(binary32) encoding is a NaN with one mask and one comparison: the encoding
without its sign bit is above the infinity's.  `nan64_eq` and `nan32_eq` give
their meaning on `Bits`.  The native path (milestone 18) uses them to send a
NaN result of the host operation to the integer implementation.

`toU64 a` is `UInt64.ofBitVec a` (`toU64_eq`), computed more cheaply.  A
`BitVec 64` is a `Nat`, and a pattern at or above `2 ^ 63`, such as every
negative double, is a big (GMP) `Nat` at run time.  Core compiles
`UInt64.ofBitVec` to `lean_uint64_of_nat`, which reduces a big `Nat` modulo
`2 ^ 64` through three GMP temporaries (about 55 ns on x86-64).  On a 64-bit
host `toU64` reads it with `USize.ofNat` instead, whose runtime takes the low
word of the big `Nat` (about 1 ns).  The native path uses `toU64` for its
`BitVec 64` operands (issue #54).
-/

namespace IEEEFloat
namespace Fast

/-- `u` is a binary64 NaN: exponent field all ones and fraction nonzero. -/
@[inline] def nan64 (u : UInt64) : Bool := u &&& 0x7FFFFFFFFFFFFFFF > 0x7FF0000000000000

/-- `u` is a binary32 NaN: exponent field all ones and fraction nonzero. -/
@[inline] def nan32 (u : UInt32) : Bool := u &&& 0x7FFFFFFF > 0x7F800000

/-- `UInt64.ofBitVec a` (`toU64_eq`), read through `USize.ofNat` on a 64-bit host. -/
@[inline] def toU64 (a : BitVec 64) : UInt64 :=
  if System.Platform.numBits = 64 then (USize.ofNat a.toNat).toUInt64 else .ofBitVec a

theorem toU64_eq (a : BitVec 64) : toU64 a = .ofBitVec a := by
  unfold toU64
  split
  · next h =>
    apply UInt64.toNat_inj.1
    have hlt : a.toNat < 2 ^ 64 := a.isLt
    rw [USize.toNat_toUInt64, USize.toNat_ofNat', h, Nat.mod_eq_of_lt hlt]
    rfl
  · rfl

theorem nan64_eq (u : UInt64) : nan64 u = Bits.isNaN (f := Format.binary64) u.toBitVec := by
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (Bits.isNaN_iff (f := Format.binary64) u.toBitVec).symm
  have hlt : u.toNat < 2 ^ 64 := u.toNat_lt
  have hm : (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 := rfl
  simp only [nan64, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_and, hm,
    Nat.and_two_pow_sub_one_eq_mod, Bits.bexp, Bits.frac, Format.maxBExp, Format.fracBits,
    Format.binary64]
  change 0x7FF0000000000000 < u.toNat % 2 ^ 63 ↔
    u.toNat / 2 ^ (53 - 1) % 2 ^ 11 = 2 ^ 11 - 1 ∧ u.toNat % 2 ^ (53 - 1) ≠ 0
  rw [show (2 : Nat) ^ 63 = 2 ^ (53 - 1) * 2 ^ 11 from rfl, Nat.mod_mul]
  have he : u.toNat / 2 ^ (53 - 1) % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by decide)
  have hf : u.toNat % 2 ^ (53 - 1) < 2 ^ (53 - 1) := Nat.mod_lt _ (by decide)
  generalize u.toNat / 2 ^ (53 - 1) % 2 ^ 11 = e at *
  generalize u.toNat % 2 ^ (53 - 1) = f at *
  lia

theorem nan32_eq (u : UInt32) : nan32 u = Bits.isNaN (f := Format.binary32) u.toBitVec := by
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (Bits.isNaN_iff (f := Format.binary32) u.toBitVec).symm
  have hlt : u.toNat < 2 ^ 32 := u.toNat_lt
  have hm : (0x7FFFFFFF : UInt32).toNat = 2 ^ 31 - 1 := rfl
  simp only [nan32, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.toNat_and, hm,
    Nat.and_two_pow_sub_one_eq_mod, Bits.bexp, Bits.frac, Format.maxBExp, Format.fracBits,
    Format.binary32]
  change 0x7F800000 < u.toNat % 2 ^ 31 ↔
    u.toNat / 2 ^ (24 - 1) % 2 ^ 8 = 2 ^ 8 - 1 ∧ u.toNat % 2 ^ (24 - 1) ≠ 0
  rw [show (2 : Nat) ^ 31 = 2 ^ (24 - 1) * 2 ^ 8 from rfl, Nat.mod_mul]
  have he : u.toNat / 2 ^ (24 - 1) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  have hf : u.toNat % 2 ^ (24 - 1) < 2 ^ (24 - 1) := Nat.mod_lt _ (by decide)
  generalize u.toNat / 2 ^ (24 - 1) % 2 ^ 8 = e at *
  generalize u.toNat % 2 ^ (24 - 1) = f at *
  lia

end Fast
end IEEEFloat
