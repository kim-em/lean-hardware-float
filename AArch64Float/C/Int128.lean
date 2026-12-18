/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C
public import IEEEFloat.Theory.IntOverflow

open IEEEFloat

@[expose] public section

/-!
# 128-bit integer to `float` and `double` on AArch64: overflow

`C.Single.ofUInt128` (`(float) n` for `unsigned __int128`) rounds to nearest
even in the default environment (FPCR = 0), as on x86 (`X86Float/C/Int128.lean`), so it is finite exactly below `2^128 - 2^103`, the midpoint between
`FLT_MAX = 2^128 - 2^104` and `2^128` (`Single.ofUInt128_finite_iff`), and
`+∞` from there on (`Single.ofUInt128_eq_inf`).  The integers strictly
between `FLT_MAX` and that bound round to `FLT_MAX`
(`Single.ofUInt128_eq_fltMax`), `FLT_MAX + 1` among them.  The other three
128-bit conversions never overflow (`Single.ofInt128_finite`,
`Double.ofInt128_finite`, `Double.ofUInt128_finite`).

The C view treats every operand as in range, so these conversions are
always defined (C11 5.2.4.2.2p5, F.1).  The two stricter readings of C11
6.3.1.4p2's range, kept for consumers that adopt one, differ exactly on
`(FLT_MAX, 2^128 - 2^103)`: `ofUInt128RoundsFinite` is "the result is
finite" (`Single.ofUInt128RoundsFinite_iff`), and `ofUInt128InRange` implies
it (`Single.ofUInt128RoundsFinite_of_inRange`).
-/

namespace AArch64Float
namespace C

private theorem natAbs_toInt_le (n : BitVec 128) : n.toInt.natAbs ≤ 2 ^ 127 := by
  have h1 := BitVec.toInt_lt (x := n)
  have h2 := BitVec.le_toInt n
  simp only [show 128 - 1 = 127 from rfl] at h1 h2
  lia

namespace Single
open IEEEFloat.C.Single

/-- **The binary32 overflow threshold of `unsigned __int128`**: `(float) n` is
finite exactly when `n < 2^128 - 2^103`. -/
theorem ofUInt128_finite_iff (n : BitVec 128) :
    isfinite (ofUInt128 n) = true ↔ n.toNat < 2 ^ 128 - 2 ^ 103 := by
  have h := ofInt_nearestEven_isFinite_iff (aarch64Policy Env.default) rfl Format.binary32_wf (n.toNat : Int)
  rw [binary32_overflowThreshold, Int.natAbs_natCast] at h
  exact h.trans (by constructor <;> intro h' <;> exact_mod_cast h')

/-- From `2^128 - 2^103` on, `(float) n` is `+∞`. -/
theorem ofUInt128_eq_inf {n : BitVec 128} (h : 2 ^ 128 - 2 ^ 103 ≤ n.toNat) :
    ofUInt128 n = F32.ofBits 0x7F800000#32 := by
  have := ofInt_nearestEven_eq_inf (aarch64Policy Env.default) rfl Format.binary32_wf (n := (n.toNat : Int))
    (by rw [binary32_overflowThreshold, Int.natAbs_natCast]; exact_mod_cast h)
  apply F32.ext
  refine this.trans ?_
  simp only [show decide ((n.toNat : Int) < 0) = false from decide_eq_false (by lia)]
  rfl

/-- Between `FLT_MAX = 2^128 - 2^104` (exclusive) and `2^128 - 2^103`, `(float) n`
is `FLT_MAX`: these integers are outside `[-FLT_MAX, FLT_MAX]` but round to a
finite value. -/
theorem ofUInt128_eq_fltMax {n : BitVec 128} (h1 : 2 ^ 128 - 2 ^ 104 < n.toNat)
    (h2 : n.toNat < 2 ^ 128 - 2 ^ 103) : ofUInt128 n = F32.ofBits 0x7F7FFFFF#32 := by
  have hM : Format.binary32.maxFiniteRat = ((2 ^ 128 - 2 ^ 104 : Nat) : Rat) := by decide +kernel
  have := ofInt_nearestEven_eq_maxFinite (aarch64Policy Env.default) rfl Format.binary32_wf (n := n.toNat)
    (by rw [hM]; exact_mod_cast h1) (by rw [binary32_overflowThreshold]; exact_mod_cast h2)
  exact F32.ext (this.trans rfl)

/-- `(float) n` of `__int128` is always finite: `|n| ≤ 2^127 < FLT_MAX`. -/
theorem ofInt128_finite (n : BitVec 128) : isfinite (ofInt128 n) = true := by
  apply ofInt_nearestEven_isFinite (aarch64Policy Env.default) rfl Format.binary32_wf
  rw [binary32_overflowThreshold]
  have := natAbs_toInt_le n
  have : (n.toInt.natAbs : Rat) ≤ ((2 ^ 127 : Nat) : Rat) := by exact_mod_cast this
  have : ((2 ^ 127 : Nat) : Rat) < ((2 ^ 128 - 2 ^ 103 : Nat) : Rat) := by decide +kernel
  grind

/-- The "rounds to a finite value" reading is exactly finiteness of the result. -/
theorem ofUInt128RoundsFinite_iff (n : BitVec 128) :
    ofUInt128RoundsFinite n = isfinite (ofUInt128 n) := by
  rw [Bool.eq_iff_iff, ofUInt128_finite_iff]
  simp only [ofUInt128RoundsFinite, IEEEFloat.C.Int128.toFloatRoundsFinite,
    IEEEFloat.C.Int128.floatFiniteBound]
  exact decide_eq_true_iff

/-- The `[-FLT_MAX, FLT_MAX]` reading is the stricter one. -/
theorem ofUInt128RoundsFinite_of_inRange {n : BitVec 128} (h : ofUInt128InRange n = true) :
    ofUInt128RoundsFinite n = true := by
  simp only [ofUInt128InRange, IEEEFloat.C.Int128.toFloatInRange, IEEEFloat.C.Int128.fltMax] at h
  simp only [ofUInt128RoundsFinite, IEEEFloat.C.Int128.toFloatRoundsFinite,
    IEEEFloat.C.Int128.floatFiniteBound]
  lia

/-- The readings differ exactly on `(FLT_MAX, 2^128 - 2^103)`. -/
theorem ofUInt128_readings_differ_iff (n : BitVec 128) :
    (ofUInt128RoundsFinite n = true ∧ ofUInt128InRange n = false) ↔
      2 ^ 128 - 2 ^ 104 < n.toNat ∧ n.toNat < 2 ^ 128 - 2 ^ 103 := by
  simp only [ofUInt128RoundsFinite, IEEEFloat.C.Int128.toFloatRoundsFinite,
    IEEEFloat.C.Int128.floatFiniteBound, ofUInt128InRange, IEEEFloat.C.Int128.toFloatInRange, IEEEFloat.C.Int128.fltMax]
  lia

end Single

namespace Double
open IEEEFloat.C.Double

/-- `(double) n` of `__int128` is always finite. -/
theorem ofInt128_finite (n : BitVec 128) : isfinite (ofInt128 n) = true := by
  apply ofInt_nearestEven_isFinite (aarch64Policy Env.default) rfl Format.binary64_wf
  rw [binary64_overflowThreshold]
  have := natAbs_toInt_le n
  have : (n.toInt.natAbs : Rat) ≤ ((2 ^ 127 : Nat) : Rat) := by exact_mod_cast this
  have : ((2 ^ 127 : Nat) : Rat) < ((2 ^ 1024 - 2 ^ 970 : Nat) : Rat) := by decide +kernel
  grind

/-- `(double) n` of `unsigned __int128` is always finite. -/
theorem ofUInt128_finite (n : BitVec 128) : isfinite (ofUInt128 n) = true := by
  apply ofInt_nearestEven_isFinite (aarch64Policy Env.default) rfl Format.binary64_wf
  rw [binary64_overflowThreshold, Int.natAbs_natCast]
  have := n.isLt
  have : (n.toNat : Rat) < ((2 ^ 128 : Nat) : Rat) := by exact_mod_cast this
  have : ((2 ^ 128 : Nat) : Rat) < ((2 ^ 1024 - 2 ^ 970 : Nat) : Rat) := by decide +kernel
  grind

end Double

end C
end AArch64Float
