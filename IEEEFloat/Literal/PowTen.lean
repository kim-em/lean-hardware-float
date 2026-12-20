/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module


@[expose] public section

/-!
# Comparisons of powers of two and ten

The literal converters compare a power of two with a power of ten
(`twoPowLeTenPow S d`, that is `2^S ≤ 10^d`) and take the binary logarithm
of a power of ten (`log2TenPow k = ⌊log₂ 10^k⌋`).  Both are defined by the
powers themselves, and the proofs use them so.

Compiled code decides them from the convergents `13301/4004 < log₂ 10 <
28738/8651` (`two_pow_13301_le`, `ten_pow_8651_le`), without building `10^d`
(`twoPowLeTenPow_eq_fast`, `log2TenPow_eq_fast`); only a value in the
narrow band between the two bounds builds the power.
-/

namespace IEEEFloat
namespace LitConv

/-- `2^S ≤ 10^d`. -/
def twoPowLeTenPow (S d : Nat) : Bool := decide (2 ^ S ≤ 10 ^ d)

/-- `⌊log₂ 10^k⌋`. -/
def log2TenPow (k : Nat) : Nat := Nat.log2 (10 ^ k)

theorem two_pow_13301_le : 2 ^ 13301 ≤ 10 ^ 4004 := by decide +kernel

theorem ten_pow_8651_le : 10 ^ 8651 ≤ 2 ^ 28738 := by decide +kernel

/-- A rational bound `a^p ≤ b^q` on `log_a b` bounds every power. -/
theorem pow_le_pow_of_conv {a b p q S d : Nat} (ha : 0 < a) (hq : q ≠ 0) (hc : a ^ p ≤ b ^ q)
    (h : q * S ≤ p * d) : a ^ S ≤ b ^ d := by
  refine (Nat.pow_le_pow_iff_left (n := q) hq).1 ?_
  calc (a ^ S) ^ q = a ^ (q * S) := by rw [← Nat.pow_mul, Nat.mul_comm S q]
    _ ≤ a ^ (p * d) := Nat.pow_le_pow_right ha h
    _ = (a ^ p) ^ d := by rw [Nat.pow_mul]
    _ ≤ (b ^ q) ^ d := Nat.pow_le_pow_left hc d
    _ = (b ^ d) ^ q := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm q d]

/-- A rational bound `a^q ≤ b^p` bounds every power strictly. -/
theorem pow_lt_pow_of_conv {a b p q S d : Nat} (hb : 1 < b) (hq : q ≠ 0) (hc : a ^ q ≤ b ^ p)
    (h : p * d < q * S) : a ^ d < b ^ S := by
  refine (Nat.pow_lt_pow_iff_left (n := q) hq).1 ?_
  calc (a ^ d) ^ q = (a ^ q) ^ d := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d q]
    _ ≤ (b ^ p) ^ d := Nat.pow_le_pow_left hc d
    _ = b ^ (p * d) := by rw [← Nat.pow_mul]
    _ < b ^ (q * S) := Nat.pow_lt_pow_right hb h
    _ = (b ^ S) ^ q := by rw [← Nat.pow_mul, Nat.mul_comm S q]

/-- `4004·S ≤ 13301·d` gives `2^S ≤ 10^d`. -/
theorem two_pow_le_ten_pow_of {S d : Nat} (h : 4004 * S ≤ 13301 * d) : 2 ^ S ≤ 10 ^ d :=
  pow_le_pow_of_conv (a := 2) (b := 10) (p := 13301) (q := 4004) (by decide) (by decide)
    two_pow_13301_le h

/-- `28738·d < 8651·S` gives `10^d < 2^S`. -/
theorem ten_pow_lt_two_pow_of {S d : Nat} (h : 28738 * d < 8651 * S) : 10 ^ d < 2 ^ S :=
  pow_lt_pow_of_conv (a := 10) (b := 2) (p := 28738) (q := 8651) (by decide) (by decide)
    ten_pow_8651_le h

/-! ## The compiled forms

rc1 workaround: core `Nat.pow` is slow without GMP (lean4#16240); a power of
ten of the size of the x87 and binary128 exponent ranges costs tens of
microseconds.  Once core big-number multiplication is fast again, re-measure
litbench and delete this section (the two `Fast` definitions and their
`@[csimp]` lemmas) if the plain definitions are within budget. -/

/-- `twoPowLeTenPow` from the convergents of `log₂ 10`. -/
@[noinline] def twoPowLeTenPowFast (S d : Nat) : Bool :=
  if 4004 * S ≤ 13301 * d then true
  else if 28738 * d < 8651 * S then false
  else decide (2 ^ S ≤ 10 ^ d)

@[csimp] theorem twoPowLeTenPow_eq_fast : @twoPowLeTenPow = @twoPowLeTenPowFast := by
  funext S d
  unfold twoPowLeTenPow twoPowLeTenPowFast
  split
  · rename_i h; exact decide_eq_true (two_pow_le_ten_pow_of h)
  split
  · rename_i _ h; exact decide_eq_false (Nat.not_le.mpr (ten_pow_lt_two_pow_of h))
  · rfl

/-- `log2TenPow` from the convergents of `log₂ 10`: `⌊13301·k/4004⌋`
when `8651·(⌊13301·k/4004⌋ + 1) > 28738·k`. -/
@[noinline] def log2TenPowFast (k : Nat) : Nat :=
  let e := 13301 * k / 4004
  if 28738 * k < 8651 * (e + 1) then e else Nat.log2 (10 ^ k)

@[csimp] theorem log2TenPow_eq_fast : @log2TenPow = @log2TenPowFast := by
  funext k
  unfold log2TenPow log2TenPowFast
  dsimp only
  split
  · rename_i h
    refine ((Nat.log2_eq_iff (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (show 0 < 10 by decide)))).2
      ⟨?_, ?_⟩)
    · exact two_pow_le_ten_pow_of (Nat.mul_div_le (13301 * k) 4004)
    · exact ten_pow_lt_two_pow_of h
  · rfl

end LitConv
end IEEEFloat
