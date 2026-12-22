/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.HexPrint

@[expose] public section

/-!
# Shortest round-trip decimal printing

`toShortestDec b` is the decimal `(-1)^neg · m · 10^e` with the fewest
significant digits that reads back (nearest-even rounding of the
magnitude, then the sign) as the finite `b`, and among those the one
closest to `|b|`, exact ties going to the even multiplier on the grid.
`toShortestDecimal f b suffix` renders it as `[-]D[.DDD]e[-]X[f]`, the `f`
only when `suffix` is set (meant for binary32).  An infinity or NaN has no
decimal: `toShortestDecimal` prints it as `toHexString` does, `[-]inf`,
`[-]qnan:0xP` or `[-]snan:0xP`, never suffixed
(`toShortestDecimal_of_not_finite`), the same form as the value types'
`ToString`.

The round trip, minimality and closeness are `readSigned_toShortestDec`,
`toShortestDec_minimal` and `toShortestDec_closest`; the same facts for
strings read by the public C parser `F64/F32.ofSignedLiteral?` are in
`IEEEFloat/Literal/Bridge.lean`.
-/
namespace IEEEFloat
namespace Literal
open RoundInterval

/-! ## Decimal exponent -/

theorem ten_zpow_pos (z : Int) : 0 < (10 : Rat) ^ z := zpow_pos' (by decide) z
theorem ten_zpow_lt_iff {a b : Int} : (10 : Rat) ^ a < 10 ^ b ↔ a < b := zpow_lt_zpow_iff (by decide)
theorem ten_zpow_le_iff {a b : Int} : (10 : Rat) ^ a ≤ 10 ^ b ↔ a ≤ b := zpow_le_zpow_iff (by decide)

theorem ten_zpow_sub_nat (u v : Nat) :
    (10 : Rat) ^ ((u : Int) - v) = ((10 ^ u : Nat) : Rat) / ((10 ^ v : Nat) : Rat) := by
  rw [zpow_sub' (by decide), show (10 : Rat) = ((10 : Nat) : Rat) from rfl, zpow_natCast',
    zpow_natCast']

theorem ten_zpow_add_nat (z : Int) (n : Nat) :
    (10 : Rat) ^ (z + n) = ((10 ^ n : Nat) : Rat) * 10 ^ z := by
  rw [zpow_add' (by decide), show (10 : Rat) = ((10 : Nat) : Rat) from rfl, zpow_natCast',
    Rat.mul_comm]

theorem numDigits_lower {n : Nat} (hn : 0 < n) : 10 ^ (numDigits 10 n - 1) ≤ n := by
  obtain ⟨_, _, a3⟩ := numDigitsAux_spec (b := 10) (by decide) n n (Nat.le_refl _)
  change numDigits 10 n = 1 ∨ 10 ^ (numDigits 10 n - 1) ≤ n at a3
  rcases a3 with h | h
  · rw [h]; simp; lia
  · exact h

/-- `⌊log₁₀ x⌋` for `x > 0`, from the digit counts of the numerator and
denominator. -/
def decExp (x : Rat) : Int :=
  let k : Int := ((numDigits 10 x.num.toNat - 1 : Nat) : Int) - ((numDigits 10 x.den - 1 : Nat) : Int)
  if (10 : Rat) ^ k ≤ x then k else k - 1

theorem decExp_spec {x : Rat} (hx : 0 < x) :
    (10 : Rat) ^ decExp x ≤ x ∧ x < (10 : Rat) ^ (decExp x + 1) := by
  have hn := num_toNat_pos hx
  have hd := x.den_pos
  have ea := eq_natNum_div_den (Rat.le_of_lt hx)
  have hn1 := numDigits_lower hn
  have hn2 := lt_pow_numDigits (b := 10) (by decide) x.num.toNat
  have hd1 := numDigits_lower hd
  have hd2 := lt_pow_numDigits (b := 10) (by decide) x.den
  have pn := numDigits_pos (b := 10) (by decide) x.num.toNat
  have pd := numDigits_pos (b := 10) (by decide) x.den
  unfold decExp
  simp only
  generalize numDigits 10 x.num.toNat = a at hn1 hn2 pn ⊢
  generalize numDigits 10 x.den = c at hd1 hd2 pd ⊢
  have hp : ∀ k, 0 < 10 ^ k := fun k => Nat.pow_pos (by decide)
  have hup : x < (10 : Rat) ^ (((a - 1 : Nat) : Int) - ((c - 1 : Nat) : Int) + 1) := by
    rw [show ((a - 1 : Nat) : Int) - ((c - 1 : Nat) : Int) + 1 = ((a : Nat) : Int) - ((c - 1 : Nat) : Int)
      by lia, ten_zpow_sub_nat]
    conv => lhs; rw [ea]
    rw [natCast_div_lt_iff hd (hp _)]
    exact Nat.mul_lt_mul_of_lt_of_le hn2 hd1 hd
  have hlo : (10 : Rat) ^ (((a - 1 : Nat) : Int) - ((c - 1 : Nat) : Int) - 1) < x := by
    rw [show ((a - 1 : Nat) : Int) - ((c - 1 : Nat) : Int) - 1 = ((a - 1 : Nat) : Int) - ((c : Nat) : Int)
      by lia, ten_zpow_sub_nat]
    conv => rhs; rw [ea]
    rw [natCast_div_lt_iff (hp _) hd]
    exact Nat.mul_lt_mul_of_le_of_lt hn1 hd2 hn
  split
  · exact ⟨by assumption, hup⟩
  · rename_i h
    refine ⟨Rat.le_of_lt hlo, ?_⟩
    rw [Int.sub_add_cancel]
    exact Rat.not_le.mp h

end Literal
end IEEEFloat
namespace IEEEFloat
namespace Literal
open RoundInterval


/-- `|a - b|`. -/
def absDiff (a b : Rat) : Rat := if a ≤ b then b - a else a - b

theorem inInterval_convex {lo hi : Rat} {c : Bool} {a b w : Rat}
    (ha : inInterval lo hi c a = true) (hb : inInterval lo hi c b = true) (h1 : a ≤ w) (h2 : w ≤ b) :
    inInterval lo hi c w = true := by
  unfold inInterval at *
  cases c <;> simp at * <;> grind

/-- The candidate decimal on the grid `10^n` closest to `x` among the two
grid neighbours `d · 10^n ≤ x < (d+1) · 10^n` that lie in the interval:
ties go to the even multiplier. -/
def candAt (x lo hi : Rat) (closed : Bool) (n : Int) : Option Nat :=
  let g := (10 : Rat) ^ n
  let d := (x / g).floor.toNat
  let in1 := inInterval lo hi closed ((d : Rat) * g)
  let in2 := inInterval lo hi closed (((d + 1 : Nat) : Rat) * g)
  if in1 && in2 then
    if x - (d : Rat) * g < ((d + 1 : Nat) : Rat) * g - x then some d
    else if ((d + 1 : Nat) : Rat) * g - x < x - (d : Rat) * g then some (d + 1)
    else if d % 2 = 0 then some d else some (d + 1)
  else if in1 then some d
  else if in2 then some (d + 1)
  else none

theorem floor_grid {x : Rat} (hx : 0 ≤ x) (n : Int) :
    ((x / 10 ^ n).floor.toNat : Rat) * 10 ^ n ≤ x ∧
      x < (((x / 10 ^ n).floor.toNat + 1 : Nat) : Rat) * 10 ^ n := by
  have hg := ten_zpow_pos n
  have hxg : 0 ≤ x / 10 ^ n := by
    rw [Rat.div_def]; exact Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr hg))
  have h1 := floor_toNat_le hxg
  have h2 := lt_floor_toNat_add_one hxg
  have e : x / 10 ^ n * 10 ^ n = x := Rat.div_mul_cancel (Rat.ne_of_gt hg)
  constructor
  · have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hg); rwa [e] at this
  · have := Rat.mul_lt_mul_of_pos_right h2 hg; rw [e] at this
    rw [Rat.natCast_add]; exact this

structure CandSpec (x lo hi : Rat) (closed : Bool) (n : Int) (c : Nat) : Prop where
  in_c : inInterval lo hi closed ((c : Rat) * 10 ^ n) = true
  near1 : inInterval lo hi closed (((x / 10 ^ n).floor.toNat : Rat) * 10 ^ n) = true →
    absDiff ((c : Rat) * 10 ^ n) x ≤ x - ((x / 10 ^ n).floor.toNat : Rat) * 10 ^ n
  near2 : inInterval lo hi closed ((((x / 10 ^ n).floor.toNat + 1 : Nat) : Rat) * 10 ^ n) = true →
    absDiff ((c : Rat) * 10 ^ n) x ≤ (((x / 10 ^ n).floor.toNat + 1 : Nat) : Rat) * 10 ^ n - x
  tie : inInterval lo hi closed (((x / 10 ^ n).floor.toNat : Rat) * 10 ^ n) = true →
    inInterval lo hi closed ((((x / 10 ^ n).floor.toNat + 1 : Nat) : Rat) * 10 ^ n) = true →
    x - ((x / 10 ^ n).floor.toNat : Rat) * 10 ^ n =
      (((x / 10 ^ n).floor.toNat + 1 : Nat) : Rat) * 10 ^ n - x → c % 2 = 0
  which : c = (x / 10 ^ n).floor.toNat ∨ c = (x / 10 ^ n).floor.toNat + 1

theorem candAt_none {x lo hi : Rat} {closed : Bool} {n : Int} (h : candAt x lo hi closed n = none) :
    inInterval lo hi closed (((x / 10 ^ n).floor.toNat : Rat) * 10 ^ n) = false ∧
      inInterval lo hi closed ((((x / 10 ^ n).floor.toNat + 1 : Nat) : Rat) * 10 ^ n) = false := by
  unfold candAt at h
  simp only at h
  generalize inInterval lo hi closed (((x / 10 ^ n).floor.toNat : Rat) * 10 ^ n) = a at h ⊢
  generalize inInterval lo hi closed ((((x / 10 ^ n).floor.toNat + 1 : Nat) : Rat) * 10 ^ n) = b at h ⊢
  cases a <;> cases b <;> simp at h ⊢
  all_goals (repeat' split at h) <;> simp at h

theorem candAt_some {x lo hi : Rat} {closed : Bool} {n : Int} (hx : 0 ≤ x) {c : Nat}
    (h : candAt x lo hi closed n = some c) : CandSpec x lo hi closed n c := by
  obtain ⟨f1, f2⟩ := floor_grid hx n
  unfold candAt at h
  simp only at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  generalize (x / 10 ^ n).floor.toNat = d at * <;>
  generalize (10 : Rat) ^ n = g at * <;>
  (have ab1 : absDiff ((d : Rat) * g) x = x - d * g := by unfold absDiff; simp [f1]) <;>
  (have ab2 : absDiff (((d + 1 : Nat) : Rat) * g) x = ((d + 1 : Nat) : Rat) * g - x := by
    unfold absDiff; rw [ite_eq_right_iff.mpr (fun h => absurd h (Rat.not_le.mpr f2))]) <;>
  generalize hi1 : inInterval lo hi closed ((d : Rat) * g) = i1 at * <;>
  generalize hi2 : inInterval lo hi closed (((d + 1 : Nat) : Rat) * g) = i2 at * <;>
  cases i1 <;> cases i2 <;> simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true,
    ite_false, ite_true, reduceCtorEq, Option.some.injEq] at h <;>
  (repeat' split at h)
  all_goals (try simp only [Option.some.injEq] at h)
  all_goals (try subst h)
  all_goals (first | lia | (simp_all; done) | grind | (simp_all; grind))

end Literal
end IEEEFloat

namespace IEEEFloat
namespace Literal
open RoundInterval

theorem grid_multiple (m : Nat) {e n : Int} (h : n ≤ e) :
    (m : Rat) * 10 ^ e = ((m * 10 ^ (e - n).toNat : Nat) : Rat) * 10 ^ n := by
  have : e = n + ((e - n).toNat : Nat) := by lia
  conv => lhs; rw [this]
  rw [ten_zpow_add_nat, Rat.natCast_mul, Rat.mul_assoc]

theorem natCast_lt_of_mul_lt {a b : Nat} {g : Rat} (hg : 0 < g) (h : (a : Rat) * g < b * g) : a < b :=
  Rat.natCast_lt_natCast.mp ((Rat.mul_lt_mul_right hg).mp h)

theorem small_lt_pow {m k : Nat} (hm : m < 10 ^ k) (e : Int) :
    (m : Rat) * 10 ^ e < 10 ^ (e + k) := by
  rw [ten_zpow_add_nat]
  exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr hm) (ten_zpow_pos e)

variable {x : Rat} {j : Int} {k : Nat}

/-- A decimal with at most `k` digits above `x` is at or above the upper
grid neighbour of `x` on the `k`-digit grid of `x`'s decade. -/
theorem grid_above (hx : 0 ≤ x) (hj : (10 : Rat) ^ j ≤ x) {m : Nat} (hm : m < 10 ^ k) {e : Int}
    (hv : x < (m : Rat) * 10 ^ e) :
    ((((x / 10 ^ (j - k + 1)).floor.toNat + 1 : Nat) : Rat)) * 10 ^ (j - k + 1) ≤ (m : Rat) * 10 ^ e := by
  obtain ⟨f1, f2⟩ := floor_grid hx (j - k + 1)
  by_cases he : j - k + 1 ≤ e
  · rw [grid_multiple m he] at hv ⊢
    generalize (x / 10 ^ (j - k + 1)).floor.toNat = d at f1 f2 ⊢
    have := natCast_lt_of_mul_lt (ten_zpow_pos _) (Std.lt_of_le_of_lt f1 hv)
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr this) (Rat.le_of_lt (ten_zpow_pos _))
  · exfalso
    have h1 := small_lt_pow hm e
    have h2 : (10 : Rat) ^ (e + k) ≤ 10 ^ j := zpow_le_zpow (by decide) (by lia)
    have := Std.lt_of_lt_of_le (Std.lt_of_lt_of_le h1 h2) hj
    exact Rat.lt_irrefl (Std.lt_trans this hv)

/-- A decimal with at most `k` digits at or below `x` is at or below the
lower grid neighbour of `x`. -/
theorem grid_below (hx : 0 ≤ x) (hj : (10 : Rat) ^ j ≤ x) (hk : 1 ≤ k) {m : Nat} (hm : m < 10 ^ k)
    {e : Int} (hv : (m : Rat) * 10 ^ e ≤ x) :
    (m : Rat) * 10 ^ e ≤ ((x / 10 ^ (j - k + 1)).floor.toNat : Rat) * 10 ^ (j - k + 1) := by
  obtain ⟨f1, f2⟩ := floor_grid hx (j - k + 1)
  by_cases he : j - k + 1 ≤ e
  · rw [grid_multiple m he] at hv ⊢
    generalize (x / 10 ^ (j - k + 1)).floor.toNat = d at f1 f2 ⊢
    have := natCast_lt_of_mul_lt (ten_zpow_pos _) (Std.lt_of_le_of_lt hv f2)
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by lia))
      (Rat.le_of_lt (ten_zpow_pos _))
  · -- `v < 10^j = 10^(k-1) · 10^(j-k+1) ≤ d · 10^(j-k+1)`
    have h1 := small_lt_pow hm e
    have h2 : (10 : Rat) ^ (e + k) ≤ 10 ^ j := zpow_le_zpow (by decide) (by lia)
    have h3 : (10 : Rat) ^ j = ((10 ^ (k - 1) : Nat) : Rat) * 10 ^ (j - k + 1) := by
      rw [← ten_zpow_add_nat]; congr 1; lia
    generalize (x / 10 ^ (j - k + 1)).floor.toNat = d at f1 f2 ⊢
    rw [h3] at hj
    have := natCast_lt_of_mul_lt (ten_zpow_pos _) (Std.lt_of_le_of_lt hj f2)
    have h4 : ((10 ^ (k - 1) : Nat) : Rat) * 10 ^ (j - k + 1) ≤ (d : Rat) * 10 ^ (j - k + 1) :=
      Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by lia))
        (Rat.le_of_lt (ten_zpow_pos _))
    rw [← h3] at h4
    exact Rat.le_of_lt (Std.lt_of_lt_of_le (Std.lt_of_lt_of_le h1 h2) h4)

end Literal
end IEEEFloat

namespace IEEEFloat
namespace Literal
open RoundInterval

variable {x lo hi : Rat} {closed : Bool} {j : Int} {k : Nat}

/-- **Search completeness.** If some decimal with at most `k` digits lies in
the interval, the `k`-digit candidate exists. -/
theorem candAt_ne_none (hx : 0 ≤ x) (hxI : inInterval lo hi closed x = true)
    (hj : (10 : Rat) ^ j ≤ x) (hk : 1 ≤ k) {m : Nat} (hm : m < 10 ^ k) {e : Int}
    (hvI : inInterval lo hi closed ((m : Rat) * 10 ^ e) = true) :
    candAt x lo hi closed (j - k + 1) ≠ none := by
  intro h
  obtain ⟨n1, n2⟩ := candAt_none h
  obtain ⟨f1, f2⟩ := floor_grid hx (j - k + 1)
  by_cases hv : (m : Rat) * 10 ^ e ≤ x
  · have := inInterval_convex hvI hxI (grid_below hx hj hk hm hv) f1
    rw [this] at n1; exact absurd n1 (by decide)
  · have hv' := Rat.not_le.mp hv
    have := inInterval_convex hxI hvI (Rat.le_of_lt f2) (grid_above hx hj hm hv')
    rw [this] at n2; exact absurd n2 (by decide)

/-- **Closeness.** The candidate is at least as close to `x` as any decimal
with at most `k` digits in the interval; if another one is equally close,
the candidate's multiplier is even. -/
theorem candAt_closest (hx : 0 ≤ x) (hxI : inInterval lo hi closed x = true)
    (hj : (10 : Rat) ^ j ≤ x) (hk : 1 ≤ k) {c : Nat} (hc : candAt x lo hi closed (j - k + 1) = some c)
    {m : Nat} (hm : m < 10 ^ k) {e : Int} (hvI : inInterval lo hi closed ((m : Rat) * 10 ^ e) = true) :
    absDiff ((c : Rat) * 10 ^ (j - k + 1)) x ≤ absDiff ((m : Rat) * 10 ^ e) x ∧
      (absDiff ((m : Rat) * 10 ^ e) x = absDiff ((c : Rat) * 10 ^ (j - k + 1)) x →
        (m : Rat) * 10 ^ e ≠ (c : Rat) * 10 ^ (j - k + 1) → c % 2 = 0) := by
  have sp := candAt_some hx hc
  obtain ⟨f1, f2⟩ := floor_grid hx (j - k + 1)
  by_cases hv : (m : Rat) * 10 ^ e ≤ x
  · have gb := grid_below hx hj hk hm hv
    have in1 := inInterval_convex hvI hxI gb f1
    have n1 := sp.near1 in1
    have av : absDiff ((m : Rat) * 10 ^ e) x = x - (m : Rat) * 10 ^ e := by
      unfold absDiff; simp [hv]
    rw [av]
    refine ⟨by grind, fun heq hne => ?_⟩
    have tie := sp.tie in1
    have inc := sp.in_c
    have hab : 0 ≤ absDiff ((c : Rat) * 10 ^ (j - k + 1)) x := by unfold absDiff; split <;> grind
    rcases sp.which with hcd | hcd
    · subst hcd
      have : absDiff (((x / 10 ^ (j - k + 1)).floor.toNat : Rat) * 10 ^ (j - k + 1)) x =
          x - ((x / 10 ^ (j - k + 1)).floor.toNat : Rat) * 10 ^ (j - k + 1) := by
        unfold absDiff; simp [f1]
      exact absurd (by grind) hne
    · rw [hcd] at inc
      have : absDiff ((c : Rat) * 10 ^ (j - k + 1)) x =
          ((((x / 10 ^ (j - k + 1)).floor.toNat + 1 : Nat) : Rat)) * 10 ^ (j - k + 1) - x := by
        rw [hcd]; unfold absDiff; rw [ite_eq_right (Rat.not_le.mpr f2)]
      exact tie inc (by grind)
  · have hv' := Rat.not_le.mp hv
    have ga := grid_above hx hj hm hv'
    have in2 := inInterval_convex hxI hvI (Rat.le_of_lt f2) ga
    have n2 := sp.near2 in2
    have av : absDiff ((m : Rat) * 10 ^ e) x = (m : Rat) * 10 ^ e - x := by
      unfold absDiff; rw [ite_eq_right hv]
    rw [av]
    refine ⟨by grind, fun heq hne => ?_⟩
    have tie := sp.tie
    have inc := sp.in_c
    rcases sp.which with hcd | hcd
    · rw [hcd] at inc
      have : absDiff ((c : Rat) * 10 ^ (j - k + 1)) x =
          x - ((x / 10 ^ (j - k + 1)).floor.toNat : Rat) * 10 ^ (j - k + 1) := by
        rw [hcd]; unfold absDiff; simp [f1]
      exact tie inc in2 (by grind)
    · have : absDiff ((c : Rat) * 10 ^ (j - k + 1)) x =
          ((((x / 10 ^ (j - k + 1)).floor.toNat + 1 : Nat) : Rat)) * 10 ^ (j - k + 1) - x := by
        rw [hcd]; unfold absDiff; rw [ite_eq_right (Rat.not_le.mpr f2)]
      rw [hcd] at hne
      exact absurd (by grind) hne

end Literal
end IEEEFloat

namespace IEEEFloat
namespace Literal
open RoundInterval

/-- Try `k, k+1, …, k+fuel` digits; return the first candidate and its
digit count. -/
def searchK (x lo hi : Rat) (closed : Bool) (j : Int) : Nat → Nat → Option (Nat × Nat)
  | k, 0 => (candAt x lo hi closed (j - k + 1)).map (·, k)
  | k, fuel + 1 =>
    match candAt x lo hi closed (j - k + 1) with
    | some c => some (c, k)
    | none => searchK x lo hi closed j (k + 1) fuel

variable {x lo hi : Rat} {closed : Bool} {j : Int}

theorem searchK_spec {k0 fuel c k : Nat} (h : searchK x lo hi closed j k0 fuel = some (c, k)) :
    k0 ≤ k ∧ candAt x lo hi closed (j - k + 1) = some c ∧
      ∀ k', k0 ≤ k' → k' < k → candAt x lo hi closed (j - k' + 1) = none := by
  induction fuel generalizing k0 with
  | zero =>
    simp only [searchK] at h
    cases hc : candAt x lo hi closed (j - k0 + 1) with
    | none => rw [hc] at h; simp at h
    | some c' =>
      rw [hc] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, hc, fun k' h1 h2 => absurd h2 (by lia)⟩
  | succ fuel ih =>
    simp only [searchK] at h
    cases hc : candAt x lo hi closed (j - k0 + 1) with
    | some c' =>
      rw [hc] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, hc, fun k' h1 h2 => absurd h2 (by lia)⟩
    | none =>
      rw [hc] at h; simp only at h
      obtain ⟨a1, a2, a3⟩ := ih h
      refine ⟨by lia, a2, fun k' h1 h2 => ?_⟩
      by_cases hk : k' = k0
      · subst hk; exact hc
      · exact a3 k' (by lia) h2

theorem searchK_ne_none {k0 fuel K : Nat} (hK1 : k0 ≤ K) (hK2 : K ≤ k0 + fuel)
    (hK : candAt x lo hi closed (j - K + 1) ≠ none) : searchK x lo hi closed j k0 fuel ≠ none := by
  induction fuel generalizing k0 with
  | zero =>
    have : K = k0 := by lia
    subst this
    simp only [searchK]
    cases hc : candAt x lo hi closed (j - K + 1) with
    | none => exact absurd hc hK
    | some c => simp
  | succ fuel ih =>
    simp only [searchK]
    cases hc : candAt x lo hi closed (j - k0 + 1) with
    | some c => simp
    | none =>
      simp only
      apply ih (by
        refine Nat.lt_of_le_of_ne hK1 fun he => ?_
        subst he; exact hK hc) (by lia)

/-- Remove trailing zeros: `(c, n) ↦ (c / 10^z, n + z)`. -/
def strip10 : Nat → Nat → Int → Nat × Int
  | 0, c, n => (c, n)
  | fuel + 1, c, n => if c ≠ 0 ∧ c % 10 = 0 then strip10 fuel (c / 10) (n + 1) else (c, n)

theorem strip10_spec (fuel c : Nat) (n : Int) (hf : c ≤ fuel) :
    ((strip10 fuel c n).1 : Rat) * 10 ^ (strip10 fuel c n).2 = (c : Rat) * 10 ^ n ∧
      (strip10 fuel c n).1 ≤ c ∧
      (c ≠ 0 → (strip10 fuel c n).1 ≠ 0 ∧ (strip10 fuel c n).1 % 10 ≠ 0) := by
  induction fuel generalizing c n with
  | zero =>
    have : c = 0 := by lia
    subst this; simp [strip10]
  | succ fuel ih =>
    unfold strip10
    split
    · rename_i h
      obtain ⟨a1, a2, a3⟩ := ih (c / 10) (n + 1) (by lia)
      refine ⟨?_, by lia, fun _ => a3 (by lia)⟩
      rw [a1, zpow_add' (by decide), Rat.zpow_one]
      have : (c : Rat) = ((c / 10 : Nat) : Rat) * 10 := by
        rw [show (10 : Rat) = ((10 : Nat) : Rat) from rfl, ← Rat.natCast_mul]
        congr 1; lia
      rw [this]; grind
    · rename_i h
      refine ⟨rfl, Nat.le_refl _, fun hc => ⟨hc, by lia⟩⟩

end Literal
end IEEEFloat
namespace IEEEFloat
namespace Literal
open RoundInterval

theorem ten_zpow_le_two_zpow {z : Int} (hz : z ≤ 0) : (10 : Rat) ^ z ≤ 2 ^ z := by
  have : z = -(((-z).toNat : Nat) : Int) := by lia
  rw [this, show (10 : Rat) = ((10 : Nat) : Rat) from rfl, show (2 : Rat) = ((2 : Nat) : Rat) from rfl,
    zpow_neg_natCast, zpow_neg_natCast]
  have h1 : 0 < 10 ^ (-z).toNat := Nat.pow_pos (by decide)
  have h2 : 0 < 2 ^ (-z).toNat := Nat.pow_pos (by decide)
  rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, natCast_div_le_iff h1 h2]
  have := Nat.pow_le_pow_left (show 2 ≤ 10 by decide) (-z).toNat
  lia

/-- A dyadic `S · 2^Q` is an integer multiple of `10^n` for
`n = min Q 0`. -/
theorem dyadic_grid (S : Nat) (Q : Int) :
    (S : Rat) * 2 ^ Q =
      ((S * 2 ^ (Q - min Q 0).toNat * 5 ^ (-(min Q 0)).toNat : Nat) : Rat) * 10 ^ (min Q 0) := by
  generalize ha : (Q - min Q 0).toNat = a
  generalize ht : (-(min Q 0)).toNat = t
  have hQ : Q = (a : Int) - t := by lia
  have hn : min Q 0 = -(t : Int) := by lia
  rw [hn, hQ, two_zpow_sub_nat, show (10 : Rat) = ((10 : Nat) : Rat) from rfl, zpow_neg_natCast,
    show 10 ^ t = 2 ^ t * 5 ^ t from Nat.mul_pow 2 5 t]
  simp only [Rat.natCast_mul]
  have h2 : ((2 ^ t : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos t))
  have h5 : ((5 ^ t : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pow_pos (by decide)))
  grind

end Literal
end IEEEFloat
namespace IEEEFloat
namespace Literal
open RoundInterval

/-- The positive value with the fields of `b`. -/
def absValue {f : Format} (b : Bits f) : Value f := .finite false b.bexp b.frac

/-- The exact magnitude `|b|` of a finite `b`. -/
def magnitude {f : Format} (b : Bits f) : Rat := ((absValue b).sig : Rat) * 2 ^ (absValue b).qexp

/-- The shortest-printing search: significand and exponent of the
decimal. -/
def shortestCore {f : Format} (b : Bits f) : Nat × Int :=
  let v := absValue b
  let x := magnitude b
  if v.sig = 0 then (0, 0) else
  let j := decExp x
  let K := (j - min v.qexp 0 + 1).toNat
  match searchK x v.roundLo v.roundHi v.roundClosed j 1 (K - 1) with
  | some (c, k) => strip10 c c (j - k + 1)
  | none => (0, 0)

theorem magnitude_pos {f : Format} {b : Bits f} (h : (absValue b).sig ≠ 0) : 0 < magnitude b :=
  Rat.mul_pos (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h)) (RatPow.two_zpow_pos _)

theorem absValue_nz {f : Format} {b : Bits f} (h : (absValue b).sig ≠ 0) :
    b.bexp ≠ 0 ∨ b.frac ≠ 0 := by
  simp only [absValue, Value.sig] at h; split at h <;> lia

theorem magnitude_in {f : Format} {b : Bits f} :
    inInterval (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed (magnitude b) = true :=
  inInterval_self

/-- The search succeeds; this is its result. -/
theorem shortestCore_spec {f : Format} (b : Bits f) (hnz : (absValue b).sig ≠ 0) :
    ∃ c k : Nat, shortestCore b = strip10 c c (decExp (magnitude b) - k + 1) ∧ 1 ≤ k ∧
      candAt (magnitude b) (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed
        (decExp (magnitude b) - k + 1) = some c ∧
      ∀ k' : Nat, 1 ≤ k' → k' < k →
        candAt (magnitude b) (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed
          (decExp (magnitude b) - k' + 1) = none := by
  have hx := magnitude_pos hnz
  have hxI := magnitude_in (b := b)
  obtain ⟨d1, d2⟩ := decExp_spec hx
  generalize hj : decExp (magnitude b) = j at d1 d2
  -- the exact grid `10^(min Q 0)` is at most `x`
  have hQ : (10 : Rat) ^ (min (absValue b).qexp 0) ≤ magnitude b := by
    have h1 : (10 : Rat) ^ (min (absValue b).qexp 0) ≤ 2 ^ (min (absValue b).qexp 0) :=
      ten_zpow_le_two_zpow (by lia)
    have h2 : (2 : Rat) ^ (min (absValue b).qexp 0) ≤ 2 ^ (absValue b).qexp :=
      RatPow.two_zpow_le_iff.mpr (by lia)
    have h3 : (2 : Rat) ^ (absValue b).qexp ≤ magnitude b := by
      unfold magnitude
      have : (1 : Rat) ≤ ((absValue b).sig : Rat) := by
        have := Rat.natCast_le_natCast.mpr (show 1 ≤ (absValue b).sig by lia); simpa using this
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (RatPow.two_zpow_pos (absValue b).qexp))
      simpa using this
    exact Rat.le_trans h1 (Rat.le_trans h2 h3)
  have hnj : min (absValue b).qexp 0 ≤ j :=
    Int.lt_add_one_iff.mp (ten_zpow_lt_iff.mp (Std.lt_of_le_of_lt hQ d2))
  -- at the exact grid the lower neighbour is `x` itself
  have hfin : candAt (magnitude b) (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed
      (min (absValue b).qexp 0) ≠ none := by
    intro h
    obtain ⟨n1, _⟩ := candAt_none h
    have e := dyadic_grid (absValue b).sig (absValue b).qexp
    generalize (absValue b).sig * 2 ^ ((absValue b).qexp - min (absValue b).qexp 0).toNat *
      5 ^ (-min (absValue b).qexp 0).toNat = N at e
    have hx' : magnitude b = (N : Rat) * 10 ^ (min (absValue b).qexp 0) := e
    have hfl : (magnitude b / 10 ^ (min (absValue b).qexp 0)).floor.toNat = N := by
      rw [hx', Rat.mul_div_cancel (Rat.ne_of_gt (ten_zpow_pos _)), ← Rat.intCast_natCast,
        Rat.floor_intCast]
      simp
    rw [hfl, ← hx', hxI] at n1
    exact absurd n1 (by decide)
  have hK : (j - min (absValue b).qexp 0 + 1).toNat ≥ 1 := by lia
  have hKe : j - ((j - min (absValue b).qexp 0 + 1).toNat : Nat) + 1 = min (absValue b).qexp 0 := by
    lia
  rw [← hKe] at hfin
  have hs := searchK_ne_none (k0 := 1) (fuel := (j - min (absValue b).qexp 0 + 1).toNat - 1) hK
    (by lia) hfin
  unfold shortestCore
  simp only [hnz, ite_false]
  rw [hj]
  revert hs
  cases hr : searchK (magnitude b) (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed j 1
      ((j - min (absValue b).qexp 0 + 1).toNat - 1) with
  | none => intro h; exact absurd rfl h
  | some r =>
    intro _
    obtain ⟨c, k⟩ := r
    obtain ⟨a1, a2, a3⟩ := searchK_spec hr
    exact ⟨c, k, rfl, a1, a2, fun k' h1 h2 => a3 k' h1 h2⟩

end Literal
end IEEEFloat

namespace IEEEFloat
namespace Literal
open RoundInterval

theorem encode_absValue_sign {f : Format} {b : Bits f} (hfin : b.bexp ≠ f.maxBExp) :
    (if b.sign then Spec.neg f (encode (absValue b)) else encode (absValue b)) = b := by
  have hv := decode_valid b
  rw [decode_of_finite hfin] at hv
  have hva : (absValue b).Valid := hv
  have hb : encode (Value.finite b.sign b.bexp b.frac : Value f) = b := by
    rw [← decode_of_finite hfin, encode_decode]
  cases hs : b.sign
  · simp only [Bool.false_eq_true, ite_false]; rw [hs] at hb; exact hb
  · simp only [ite_true]; rw [← encode_negate hva]; rw [hs] at hb; exact hb

theorem readSigned_iff {f : Format} (hf : f.WF) {b : Bits f} (hfin : b.bexp ≠ f.maxBExp)
    (hnz : (absValue b).sig ≠ 0) (q : Rat) :
    readSigned f b.sign q = b ↔
      inInterval (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed q = true := by
  have hv := decode_valid b
  rw [decode_of_finite hfin] at hv
  have key : (roundBits f .nearestEven q).1 = encode (absValue b) ↔
      inInterval (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed q = true := by
    rw [roundBits_eq_iff_round_eq hf, decode_encode (v := absValue b) hv]
    exact round_ne_eq_iff hf hv.1 hv.2 (absValue_nz hnz) q
  rw [← key]
  have hb := encode_absValue_sign hfin
  unfold readSigned
  cases hs : b.sign
  · simp only [Bool.false_eq_true, ite_false]; rw [hs] at hb; simp at hb; rw [hb]
  · simp only [ite_true]; rw [hs] at hb; simp at hb
    constructor
    · intro h; rw [← hb] at h
      have := congrArg (Spec.neg f) h; rwa [neg_neg, neg_neg] at this
    · intro h; rw [h, hb]

theorem roundLo_pos {f : Format} {b : Bits f} (hnz : (absValue b).sig ≠ 0) :
    0 < (absValue b).roundLo := by
  unfold Value.roundLo
  apply Rat.mul_pos _ (RatPow.two_zpow_pos _)
  have : (1 : Rat) ≤ ((absValue b).sig : Rat) := by
    have := Rat.natCast_le_natCast.mpr (show 1 ≤ (absValue b).sig by lia); simpa using this
  split <;> grind

theorem not_inInterval_of_le {lo hi q : Rat} {cl : Bool} (hlo : 0 < lo) (hq : q ≤ 0) :
    inInterval lo hi cl q = false := by
  unfold inInterval; cases cl <;> simp <;> intro h <;> grind

theorem decimalValue_nonneg (m : Nat) (e : Int) : 0 ≤ decimalValue m e :=
  Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (ten_zpow_pos e))

theorem decimalValue_zero (e : Int) : decimalValue 0 e = 0 := by simp [decimalValue]

/-- Everything the search establishes for a nonzero finite `b`. -/
theorem core_facts {f : Format} {b : Bits f} (hnz : (absValue b).sig ≠ 0) :
    ∃ c k : Nat, shortestCore b = strip10 c c (decExp (magnitude b) - k + 1) ∧ 1 ≤ k ∧
      CandSpec (magnitude b) (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed
        (decExp (magnitude b) - k + 1) c ∧
      candAt (magnitude b) (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed
        (decExp (magnitude b) - k + 1) = some c ∧
      (∀ m e, inInterval (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed
        (decimalValue m e) = true → k ≤ numDigits 10 m) ∧
      1 ≤ c ∧ c ≤ 10 ^ k := by
  obtain ⟨c, k, h1, h2, h3, h4⟩ := shortestCore_spec b hnz
  have hx := magnitude_pos hnz
  have hxI := magnitude_in (b := b)
  obtain ⟨d1, d2⟩ := decExp_spec hx
  have sp := candAt_some (Rat.le_of_lt hx) h3
  refine ⟨c, k, h1, h2, sp, h3, ?_, ?_⟩
  · intro m e hv
    have hm0 : m ≠ 0 := by
      intro h; subst h
      rw [decimalValue_zero, not_inInterval_of_le (roundLo_pos hnz) (Rat.le_refl)] at hv
      exact absurd hv (by decide)
    have hk1 := numDigits_pos (b := 10) (by decide) m
    have hlt := lt_pow_numDigits (b := 10) (by decide) m
    refine Nat.not_lt.mp fun hlt' => ?_
    exact candAt_ne_none (Rat.le_of_lt hx) hxI d1 hk1 hlt hv (h4 _ hk1 hlt')
  · obtain ⟨f1, f2⟩ := floor_grid (Rat.le_of_lt hx) (decExp (magnitude b) - k + 1)
    generalize hd : (magnitude b / 10 ^ (decExp (magnitude b) - k + 1)).floor.toNat = d at f1 f2
    have hw := sp.which
    rw [hd] at hw
    -- `10^(j-k+1) ≤ 10^j ≤ x < (d+1) · 10^(j-k+1)` and `x < 10^(j+1) = 10^k · 10^(j-k+1)`
    have g1 : (10 : Rat) ^ (decExp (magnitude b) - k + 1) ≤ 10 ^ decExp (magnitude b) :=
      zpow_le_zpow (by decide) (by lia)
    have hd1 : 1 ≤ d := by
      have h := Std.lt_of_le_of_lt (Rat.le_trans g1 d1) f2
      have : ((1 : Nat) : Rat) * 10 ^ (decExp (magnitude b) - k + 1) <
          ((d + 1 : Nat) : Rat) * 10 ^ (decExp (magnitude b) - k + 1) := by
        rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]; exact h
      have := natCast_lt_of_mul_lt (ten_zpow_pos _) this
      lia
    have e2 : (10 : Rat) ^ (decExp (magnitude b) + 1) =
        ((10 ^ k : Nat) : Rat) * 10 ^ (decExp (magnitude b) - k + 1) := by
      rw [← ten_zpow_add_nat]; congr 1; lia
    have hdk : d < 10 ^ k := by
      rw [e2] at d2
      exact natCast_lt_of_mul_lt (ten_zpow_pos _) (Std.lt_of_le_of_lt f1 d2)
    lia

end Literal
end IEEEFloat

namespace IEEEFloat
namespace Literal
open RoundInterval

/-- A signed decimal `(-1)^neg · m · 10^e`. -/
structure Decimal where
  neg : Bool
  m : Nat
  e : Int
deriving DecidableEq, Repr

/-- The magnitude `m · 10^e`. -/
def Decimal.magnitude (d : Decimal) : Rat := decimalValue d.m d.e

/-- The signed value. -/
def Decimal.value (d : Decimal) : Rat := if d.neg then -d.magnitude else d.magnitude

/-- The shortest round-trip decimal of a finite `b`. -/
def toShortestDec {f : Format} (b : Bits f) : Decimal :=
  ⟨b.sign, (shortestCore b).1, (shortestCore b).2⟩

private theorem shortestCore_zero {f : Format} {b : Bits f} (h : (absValue b).sig = 0) :
    shortestCore b = (0, 0) := by
  unfold shortestCore; simp [h]

/-- Facts about the output for nonzero `b`. -/
theorem out_facts {f : Format} {b : Bits f} (hnz : (absValue b).sig ≠ 0) :
    ∃ c : Nat,
      decimalValue (toShortestDec b).m (toShortestDec b).e =
        (c : Rat) * 10 ^ (decExp (magnitude b) - numDigits 10 (toShortestDec b).m + 1) ∧
      CandSpec (magnitude b) (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed
        (decExp (magnitude b) - numDigits 10 (toShortestDec b).m + 1) c ∧
      candAt (magnitude b) (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed
        (decExp (magnitude b) - numDigits 10 (toShortestDec b).m + 1) = some c ∧
      1 ≤ numDigits 10 (toShortestDec b).m ∧
      (∀ m e, inInterval (absValue b).roundLo (absValue b).roundHi (absValue b).roundClosed
        (decimalValue m e) = true → numDigits 10 (toShortestDec b).m ≤ numDigits 10 m) ∧
      (toShortestDec b).m ≠ 0 ∧ (toShortestDec b).m % 10 ≠ 0 := by
  obtain ⟨c, k, h1, hk, sp, hc, hmin, hc1, hck⟩ := core_facts hnz
  obtain ⟨s1, s2, s3⟩ := strip10_spec c c (decExp (magnitude b) - k + 1) (Nat.le_refl _)
  have hm : (toShortestDec b).m = (strip10 c c (decExp (magnitude b) - k + 1)).1 := by
    simp [toShortestDec, h1]
  have he : (toShortestDec b).e = (strip10 c c (decExp (magnitude b) - k + 1)).2 := by
    simp [toShortestDec, h1]
  obtain ⟨s3a, s3b⟩ := s3 (by lia)
  rw [← hm, ← he] at s1
  rw [← hm] at s2 s3a s3b
  have hval : decimalValue (toShortestDec b).m (toShortestDec b).e =
      (c : Rat) * 10 ^ (decExp (magnitude b) - k + 1) := s1
  -- the output has exactly `k` digits
  have hlt : (toShortestDec b).m < 10 ^ k := by
    refine Nat.lt_of_le_of_ne (Nat.le_trans s2 hck) fun h => s3b ?_
    rw [h]; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by lia⟩
    rw [Nat.pow_succ]; exact Nat.mul_mod_left _ _
  have hle := (lt_pow_iff_numDigits_le (b := 10) (by decide) _ hk).mp hlt
  have hge := hmin (toShortestDec b).m (toShortestDec b).e (by rw [hval]; exact sp.in_c)
  have hk' : numDigits 10 (toShortestDec b).m = k := Nat.le_antisymm hle hge
  rw [hk']
  exact ⟨c, hval, sp, hc, hk, hmin, s3a, s3b⟩

/-- **Round trip.** Reading the shortest decimal back (nearest-even, then
the sign) gives `b`, for every finite `b`, including both zeros. -/
theorem readSigned_toShortestDec {f : Format} (hf : f.WF) (b : Bits f) (hfin : b.bexp ≠ f.maxBExp) :
    readSigned f (toShortestDec b).neg (decimalValue (toShortestDec b).m (toShortestDec b).e) = b := by
  by_cases hnz : (absValue b).sig = 0
  · have hz : b.bexp = 0 ∧ b.frac = 0 := by
      simp only [absValue, Value.sig] at hnz; have := Nat.two_pow_pos f.fracBits; split at hnz <;> lia
    simp only [toShortestDec, shortestCore_zero hnz, decimalValue_zero]
    have h := readSigned_exact hf b hfin
    rw [decode_of_finite hfin] at h
    have : ((Value.finite b.sign b.bexp b.frac : Value f).sig : Rat) = 0 := by
      simp [Value.sig, hz.1, hz.2]
    rw [this, Rat.zero_mul] at h
    exact h
  · obtain ⟨c, hval, sp, _, _, _, _, _⟩ := out_facts hnz
    rw [show (toShortestDec b).neg = b.sign from rfl, readSigned_iff hf hfin hnz, hval]
    exact sp.in_c

/-- **Minimality.** No decimal with fewer significant digits reads back as
`b`.  Over strings accepted by the public parser, see
`F64/F32.sigDigits_toShortestDecimal_le` (`IEEEFloat/Literal/Bridge.lean`). -/
theorem toShortestDec_minimal {f : Format} (hf : f.WF) (b : Bits f) (hfin : b.bexp ≠ f.maxBExp)
    (m : Nat) (e : Int) (h : readSigned f b.sign (decimalValue m e) = b) :
    numDigits 10 (toShortestDec b).m ≤ numDigits 10 m := by
  by_cases hnz : (absValue b).sig = 0
  · simp only [toShortestDec, shortestCore_zero hnz]
    exact Nat.le_trans (by decide) (numDigits_pos (b := 10) (by decide) m)
  · obtain ⟨c, _, _, _, _, hmin, _, _⟩ := out_facts hnz
    exact hmin m e ((readSigned_iff hf hfin hnz _).mp h)

/-- **Closeness, with the tie rule.** Among decimals with at most as many
digits that read back as `b`, the output is closest to the exact magnitude
of `b`.  If another one is equally close, the output's significand on the
`k`-digit grid of the exact value's decade (`k` the output's digit count)
is even.  Over strings accepted by the public parser, see
`F64/F32.toShortestDecimal_closest` (`IEEEFloat/Literal/Bridge.lean`). -/
theorem toShortestDec_closest {f : Format} (hf : f.WF) (b : Bits f) (hfin : b.bexp ≠ f.maxBExp)
    (m : Nat) (e : Int) (hd : numDigits 10 m ≤ numDigits 10 (toShortestDec b).m)
    (h : readSigned f b.sign (decimalValue m e) = b) :
    absDiff (toShortestDec b).magnitude (magnitude b) ≤ absDiff (decimalValue m e) (magnitude b) ∧
      (absDiff (decimalValue m e) (magnitude b) = absDiff (toShortestDec b).magnitude (magnitude b) →
        decimalValue m e ≠ (toShortestDec b).magnitude →
        ∃ c : Nat, c % 2 = 0 ∧ (toShortestDec b).magnitude =
          (c : Rat) * 10 ^ (decExp (magnitude b) - numDigits 10 (toShortestDec b).m + 1)) := by
  unfold Decimal.magnitude
  by_cases hnz : (absValue b).sig = 0
  · have hx : magnitude b = 0 := by unfold magnitude; rw [hnz]; simp
    simp only [toShortestDec, shortestCore_zero hnz, decimalValue_zero, hx]
    have hv := decimalValue_nonneg m e
    have h0 : absDiff (0 : Rat) 0 = 0 := by unfold absDiff; simp; exact Rat.sub_self
    have h1 : absDiff (decimalValue m e) 0 = decimalValue m e := by
      unfold absDiff; split <;> grind
    rw [h0, h1]
    exact ⟨hv, fun he hne => absurd he hne⟩
  · obtain ⟨c, hval, sp, hc, hk1, _, _, _⟩ := out_facts hnz
    have hx := magnitude_pos hnz
    obtain ⟨d1, _⟩ := decExp_spec hx
    have hm : m < 10 ^ numDigits 10 (toShortestDec b).m :=
      (lt_pow_iff_numDigits_le (b := 10) (by decide) m hk1).mpr hd
    have hvI := (readSigned_iff hf hfin hnz _).mp h
    obtain ⟨c1, c2⟩ := candAt_closest (Rat.le_of_lt hx) magnitude_in d1 hk1 hc hm hvI
    rw [hval]
    exact ⟨c1, fun he hne => ⟨c, c2 he hne, rfl⟩⟩

/-- The output significand has no trailing zeros, and is `0` only for
zeros. -/
theorem toShortestDec_m {f : Format} (b : Bits f) :
    ((toShortestDec b).m = 0 ↔ b.bexp = 0 ∧ b.frac = 0) ∧
      ((toShortestDec b).m ≠ 0 → (toShortestDec b).m % 10 ≠ 0) := by
  by_cases hnz : (absValue b).sig = 0
  · have hz : b.bexp = 0 ∧ b.frac = 0 := by
      simp only [absValue, Value.sig] at hnz; have := Nat.two_pow_pos f.fracBits; split at hnz <;> lia
    simp [toShortestDec, shortestCore_zero hnz, hz]
  · obtain ⟨c, _, _, _, _, _, hm0, hm10⟩ := out_facts hnz
    refine ⟨⟨fun h => absurd h hm0, fun h => absurd ?_ hnz⟩, fun _ => hm10⟩
    simp [absValue, Value.sig, h.1, h.2]

/-- The magnitude is the absolute value of `toRat?`. -/
theorem toRat?_eq_magnitude {f : Format} (b : Bits f) (hfin : b.bexp ≠ f.maxBExp) :
    b.toRat? = some (if b.sign then -magnitude b else magnitude b) := by
  unfold Bits.toRat?
  rw [decode_of_finite hfin]
  simp only [Value.toRat?, Value.signRat, magnitude, absValue]
  have hs : (Value.finite b.sign b.bexp b.frac : Value f).sig = (Value.finite false b.bexp b.frac : Value f).sig := rfl
  have hq : (Value.finite b.sign b.bexp b.frac : Value f).qexp = (Value.finite false b.bexp b.frac : Value f).qexp := rfl
  rw [hs, hq]
  cases b.sign <;> simp <;> grind

/-- **Round trip on signed values.** For nonzero finite `b`, rounding the
signed value of the shortest decimal gives `b`. -/
theorem roundBits_toShortestDec {f : Format} (hf : f.WF) (b : Bits f) (hfin : b.bexp ≠ f.maxBExp)
    (hnz : b.bexp ≠ 0 ∨ b.frac ≠ 0) :
    (roundBits f .nearestEven (toShortestDec b).value).1 = b := by
  have hsig : (absValue b).sig ≠ 0 := by
    simp only [absValue, Value.sig]; have := Nat.two_pow_pos f.fracBits; split <;> lia
  have h := readSigned_toShortestDec hf b hfin
  obtain ⟨_, _, _, _, _, _, hm0, _⟩ := out_facts hsig
  have hpos : decimalValue (toShortestDec b).m (toShortestDec b).e ≠ 0 := by
    intro h0
    rcases Rat.mul_eq_zero.mp h0 with h0 | h0
    · exact hm0 (Rat.natCast_eq_zero_iff.mp h0)
    · exact Rat.ne_of_gt (ten_zpow_pos _) h0
  unfold readSigned at h
  unfold Decimal.value Decimal.magnitude
  split
  · rename_i hneg
    rw [roundBits_ne_neg hf hpos]
    simpa [hneg] using h
  · rename_i hneg
    simpa [hneg] using h

end Literal
end IEEEFloat
namespace IEEEFloat
namespace Literal
open RoundInterval

/-! ## The decimal string -/

/-- A decimal exponent: `-` for negative ones, then decimal digits. -/
def decExpChars (E : Int) : List Char := (if E < 0 then ['-'] else []) ++ natChars 10 E.natAbs

/-- Render `d` as `[-]D[.DDD]e[-]X[f]`. -/
def Decimal.render (d : Decimal) (suffix : Bool) : List Char :=
  let ds := digitsW 10 (numDigits 10 d.m) d.m
  let E := d.e + ((ds.length - 1 : Nat) : Int)
  (if d.neg then ['-'] else []) ++
    (match ds with
     | d0 :: rest => digitChar d0 :: (if rest = [] then [] else '.' :: rest.map digitChar)
     | [] => []) ++
    'e' :: decExpChars E ++ (if suffix then ['f'] else [])

/-- Shortest round-trip decimal printing of a finite encoding (see the
module documentation for the grammar); `suffix` appends C's `f` (meant for
binary32).  An infinity or NaN prints in the hex printer's form (`[-]inf`,
`[-]qnan:0xP`, `[-]snan:0xP`), never suffixed. -/
def toShortestDecimal (f : Format) (b : Bits f) (suffix : Bool := false) : String :=
  String.ofList (if b.bexp = f.maxBExp then toHexChars b else (toShortestDec b).render suffix)

/-- A finite encoding prints as its shortest decimal. -/
theorem toShortestDecimal_of_finite {f : Format} {b : Bits f} (hfin : b.bexp ≠ f.maxBExp)
    (sfx : Bool) : toShortestDecimal f b sfx = String.ofList ((toShortestDec b).render sfx) := by
  simp [toShortestDecimal, hfin]

/-- An infinity or NaN prints as `toHexString` prints it: `[-]inf`,
`[-]qnan:0xP` or `[-]snan:0xP`, with no suffix. -/
theorem toShortestDecimal_of_not_finite {f : Format} {b : Bits f} (h : b.bexp = f.maxBExp)
    (sfx : Bool) : toShortestDecimal f b sfx = toHexString f b := by
  simp [toShortestDecimal, toHexString, hexSuffixChars, h]

/-- `parseHexOutput` reads an infinity or NaN back from `toShortestDecimal`. -/
theorem parseHexOutput_toShortestDecimal_of_not_finite {f : Format} (hf : f.WF) {b : Bits f}
    (h : b.bexp = f.maxBExp) (sfx : Bool) : parseHexOutput f (toShortestDecimal f b sfx) = some b := by
  rw [toShortestDecimal_of_not_finite h]; exact parseHexOutput_toHexString hf b

def parseExpTail (cs : List Char) : Option (Int × Bool) :=
  let (negE, r) := match cs with
    | c :: r => if c = '-' then (true, r) else (false, c :: r)
    | [] => (false, [])
  let s := spanDigits 10 r
  if s.1 = [] then none else
  let E : Int := if negE then -((ofDigits 10 s.1 : Nat) : Int) else ((ofDigits 10 s.1 : Nat) : Int)
  if s.2 = [] then some (E, false) else if s.2 = ['f'] then some (E, true) else none

def parseAfterMantissa (neg : Bool) (ds1 ds2 : List Nat) : List Char → Option (Decimal × Bool)
  | c :: r =>
    if c = 'e' then
      (parseExpTail r).map fun (E, sfx) => (⟨neg, ofDigits 10 (ds1 ++ ds2), E - (ds2.length : Int)⟩, sfx)
    else none
  | [] => none

/-- Parse `[-]D…[.D…]e[-]X[f]`; returns the decimal and whether the `f`
suffix is present. -/
def parseDecimalChars (cs : List Char) : Option (Decimal × Bool) :=
  let (neg, body) := splitSign cs
  let s1 := spanDigits 10 body
  if s1.1 = [] then none else
  match s1.2 with
  | c :: r =>
    if c = '.' then
      let s2 := spanDigits 10 r
      if s2.1 = [] then none else parseAfterMantissa neg s1.1 s2.1 s2.2
    else parseAfterMantissa neg s1.1 [] (c :: r)
  | [] => none

/-- Parse the output of `toShortestDecimal`. -/
def parseDecimalOutput (s : String) : Option (Decimal × Bool) := parseDecimalChars s.toList

theorem noDigitStart_e (r : List Char) : NoDigitStart 10 ('e' :: r) := by
  show charVal 10 'e' = none; decide

theorem noDigitStart_dot (r : List Char) : NoDigitStart 10 ('.' :: r) := by
  show charVal 10 '.' = none; decide

theorem noDigitStart_sfx (sfx : Bool) : NoDigitStart 10 (if sfx then ['f'] else []) := by
  cases sfx
  · trivial
  · show charVal 10 'f' = none; decide

theorem digitsW_ne_nil (n : Nat) : digitsW 10 (numDigits 10 n) n ≠ [] := by
  have hl := length_digitsW 10 (numDigits 10 n) n
  have h1 := numDigits_pos (b := 10) (by decide) n
  intro h; rw [h] at hl; simp at hl; lia

theorem parseExpTail_render (E : Int) (sfx : Bool) :
    parseExpTail (decExpChars E ++ (if sfx then ['f'] else [])) = some (E, sfx) := by
  have hds := digitsW_lt (b := 10) (by decide) (numDigits 10 E.natAbs) E.natAbs
  have hne := digitsW_ne_nil E.natAbs
  have hof := ofDigits_natChars_aux (b := 10) (by decide) E.natAbs
  have hsp := spanDigits_map (base := 10) (by decide) _ hds _ (noDigitStart_sfx sfx)
  unfold decExpChars natChars
  by_cases hE : E < 0
  · simp only [hE, ite_true, List.cons_append, List.nil_append, parseExpTail]
    simp only [hsp, hne, ite_false, hof]
    cases sfx <;> simp <;> lia
  · simp only [hE, ite_false, List.nil_append, parseExpTail]
    have hcons : ∃ c r, List.map digitChar (digitsW 10 (numDigits 10 E.natAbs) E.natAbs) ++
        (if sfx = true then ['f'] else []) = c :: r ∧ c ≠ '-' := by
      cases hds' : digitsW 10 (numDigits 10 E.natAbs) E.natAbs with
      | nil => exact absurd hds' hne
      | cons d0 rest =>
        refine ⟨digitChar d0, _, rfl, ?_⟩
        have : d0 < 10 := hds d0 (by rw [hds']; simp)
        intro h
        have := charVal_digitChar (base := 16) (by decide) (show d0 < 16 by lia)
        have hm : charVal 16 '-' = none := by decide
        rw [h, hm] at this; exact absurd this (by simp)
    obtain ⟨c, r, hcr, hc⟩ := hcons
    rw [hcr]
    simp only [hc, ite_false]
    rw [← hcr, hsp]
    simp only [hne, ite_false, hof]
    cases sfx <;> simp <;> lia

theorem parseDecimalChars_render (d : Decimal) (sfx : Bool) :
    parseDecimalChars (d.render sfx) = some (d, sfx) := by
  have hds := digitsW_lt (b := 10) (by decide) (numDigits 10 d.m) d.m
  have hne := digitsW_ne_nil d.m
  have hof := ofDigits_natChars_aux (b := 10) (by decide) d.m
  have hpe := parseExpTail_render (d.e + (((digitsW 10 (numDigits 10 d.m) d.m).length - 1 : Nat) : Int)) sfx
  unfold Decimal.render
  simp only
  generalize digitsW 10 (numDigits 10 d.m) d.m = ds at hds hne hof hpe
  cases ds with
  | nil => exact absurd rfl hne
  | cons d0 rest =>
    have h0 : d0 < 10 := hds d0 (by simp)
    have hr : ∀ x ∈ rest, x < 10 := fun x hx => hds x (by simp [hx])
    have hc0 : digitChar d0 ≠ '-' := by
      intro h
      have := charVal_digitChar (base := 16) (by decide) (show d0 < 16 by lia)
      have hm : charVal 16 '-' = none := by decide
      rw [h, hm] at this; exact absurd this (by simp)
    unfold parseDecimalChars
    simp only [List.cons_append, List.append_assoc]
    rw [splitSign_signed _ _ _ hc0]
    simp only
    by_cases hrest : rest = []
    · subst hrest
      simp only [ite_true, List.nil_append]
      have := fun X => spanDigits_map (base := 10) (by decide) [d0] (by simpa using h0) ('e' :: X)
        (noDigitStart_e X)
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at this
      simp only [this, reduceCtorEq, ite_false, parseAfterMantissa, ite_true]
      rw [ite_eq_right (by decide : ¬ ('e' = '.')), hpe]
      simp only [Option.map_some, List.append_nil, List.length_nil, Option.some.injEq, Prod.mk.injEq,
        and_true]
      obtain ⟨neg, m, e⟩ := d
      simp at hof ⊢
      exact hof
    · simp only [hrest, ite_false]
      have h1 := fun X => spanDigits_map (base := 10) (by decide) [d0] (by simpa using h0) ('.' :: X)
        (noDigitStart_dot X)
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h1
      simp only [List.cons_append, h1, reduceCtorEq, ite_false, ite_true]
      rw [spanDigits_map (by decide) _ hr _ (noDigitStart_e _)]
      simp only [hrest, ite_false, parseAfterMantissa, ite_true]
      rw [hpe]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      obtain ⟨neg, m, e⟩ := d
      simp only [List.length_cons] at hof ⊢
      have : ([d0] ++ rest) = d0 :: rest := rfl
      rw [this, hof]
      simp only [Decimal.mk.injEq, true_and]
      lia

/-- **The string renders the decimal faithfully.** -/
theorem parseDecimalOutput_toShortestDecimal {f : Format} {b : Bits f} (hfin : b.bexp ≠ f.maxBExp)
    (sfx : Bool) : parseDecimalOutput (toShortestDecimal f b sfx) = some (toShortestDec b, sfx) := by
  rw [toShortestDecimal_of_finite hfin]
  unfold parseDecimalOutput
  rw [String.toList_ofList]
  exact parseDecimalChars_render _ sfx

/-- Read a decimal string of the output grammar as a C literal would be
(nearest-even rounding of the magnitude, then the sign). -/
def readDecimalString (f : Format) (s : String) : Option (Bits f) :=
  (parseDecimalOutput s).map fun (d, _) => readSigned f d.neg (decimalValue d.m d.e)

/-- **Round trip, on strings.**  For the same statement through the public
C parser `F64/F32.ofSignedLiteral?`, see
`F64.ofSignedLiteral?_toShortestDecimal` and
`F32.ofSignedLiteral?_toShortestDecimal` (`IEEEFloat/Literal/Bridge.lean`). -/
theorem readDecimalString_toShortestDecimal {f : Format} (hf : f.WF) (b : Bits f)
    (hfin : b.bexp ≠ f.maxBExp) (sfx : Bool) :
    readDecimalString f (toShortestDecimal f b sfx) = some b := by
  unfold readDecimalString
  rw [parseDecimalOutput_toShortestDecimal hfin]
  simp only [Option.map_some]
  rw [readSigned_toShortestDec hf b hfin]

end Literal
end IEEEFloat
