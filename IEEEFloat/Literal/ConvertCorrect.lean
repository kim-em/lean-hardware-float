/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Convert
public import IEEEFloat.Literal.RoundNatCorrect

@[expose] public section

/-!
# Literal conversion: the implementation equals the specification

* `LitConv.exactDec_eq`: the exact quotient path computes `ofDecimal`;
* `LitConv.ofDecimalImpl_eq`: `ofDecimalImpl = ofDecimal`, covering the
  overflow and tininess short cuts (`round_of_huge`, `round_of_tiny`) and
  sticky digit folding (`round_eq_of_cell`);
* `LitConv.ofHexImpl_eq`: `ofHexImpl = ofHex`;
* `@[csimp]` for `ofDecimal` and `ofHex`, so compiled code runs the bounded
  `ofDecimalImpl` and `ofHexImpl`, and `CLiteral.toBits`, defined after them.
  Code compiled after `IEEEFloat/Literal/Clinger.lean` runs `ofDecimal` as
  `ofDecimalFast` (the Clinger fast path, then `ofDecimalImpl`) and
  `CLiteral.toBits` as `LitConv.toBitsFast`.
-/

namespace IEEEFloat

open RatPow
namespace LitConv

/-! ## Powers of ten -/

theorem ten_ne_zero : (10 : Rat) ≠ 0 := by decide

theorem ten_zpow_pos (k : Int) : 0 < (10 : Rat) ^ k := Rat.zpow_pos (by decide)

theorem ten_zpow_natCast (n : Nat) : (10 : Rat) ^ (n : Int) = ((10 ^ n : Nat) : Rat) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]; rfl

theorem ten_zpow_add (j k : Int) : (10 : Rat) ^ (j + k) = 10 ^ j * 10 ^ k := Rat.zpow_add ten_ne_zero j k

theorem ten_pow_split (n : Nat) : 10 ^ n = 5 ^ n * 2 ^ n := by
  rw [show 10 = 5 * 2 from rfl, Nat.mul_pow]

theorem eight_pow_le_ten_pow (n : Nat) : 2 ^ (3 * n) ≤ 10 ^ n := by
  rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) n

theorem WF.one_le_p {f : Format} (h : f.WF) : 1 ≤ f.p := by unfold Format.WF at h; lia

theorem WF.emin_le_emax {f : Format} (h : f.WF) : f.emin ≤ f.emax := by
  unfold Format.WF at h
  unfold Format.emin Format.emax Format.bias
  have : 2 ^ 1 ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by lia)
  lia

theorem tinyShift_eq {f : Format} (h : f.WF) : (tinyShift f : Int) = f.p - f.emin := by
  unfold tinyShift
  have := WF.emin_le_emax h
  unfold Format.WF at h
  have : f.emin ≤ 1 := by unfold Format.emin; lia
  lia

/-- The exact value of a decimal `m · 10^e`, for `e ≥ 0`, as `m·5^e / 1 · 2^e`. -/
theorem dec_val_nonneg (m : Nat) (t : Nat) :
    (m : Rat) * (10 : Rat) ^ (t : Int) = ((m * 5 ^ t : Nat) : Rat) / ((1 : Nat) : Rat) * (2 : Rat) ^ (t : Int) := by
  rw [ten_zpow_natCast, two_zpow_natCast, show ((1 : Nat) : Rat) = 1 from rfl, Rat.div_def,
    show (1 : Rat)⁻¹ = 1 from Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1), Rat.mul_one, ← Rat.natCast_mul, ← Rat.natCast_mul,
    ten_pow_split, Nat.mul_assoc]

/-- The exact value of a decimal `m · 10^(-t)` as `m / 5^t · 2^(-t)`. -/
theorem dec_val_neg (m : Nat) (t : Nat) :
    (m : Rat) * (10 : Rat) ^ (-(t : Int)) = (m : Rat) / ((5 ^ t : Nat) : Rat) * (2 : Rat) ^ (-(t : Int)) := by
  rw [Rat.zpow_neg, Rat.zpow_neg, ten_zpow_natCast, two_zpow_natCast, ten_pow_split, Rat.natCast_mul,
    Rat.inv_mul_rev, Rat.div_def, Rat.mul_assoc, Rat.mul_comm (((2 ^ t : Nat) : Rat))⁻¹]

theorem exactDec_eq (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) (hp : 1 ≤ f.p) :
    exactDec f rm m e = ofDecimal f rm m e := by
  unfold exactDec ofDecimal
  split
  · rename_i h
    rw [roundQBits_eq_roundBits f rm false _ (by decide) e hp]
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [dec_val_nonneg]; rfl
  · rename_i h
    rw [roundQBits_eq_roundBits f rm false _ (Nat.pow_pos (by decide)) e hp]
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -e by lia)
    rw [show e = -(t : Int) by lia, show (-(-(t : Int))).toNat = t by lia, dec_val_neg]; rfl

/-! ## The short cuts -/

theorem ofDecimal_of_huge (f : Format) (rm : RoundingMode) {m : Nat} {e : Int}
    (h : (2 : Rat) ^ (f.emax + 1) ≤ (m : Rat) * (10 : Rat) ^ e) :
    ofDecimal f rm m e = overflowBits f rm := by
  unfold ofDecimal; rw [roundBits_def]
  rw [round_pos, round_of_huge f rm false h]; rfl

private theorem cellRound_zero_eq_tinyMant (rm : RoundingMode) : cellRound rm false 0 = tinyMant rm := by
  cases rm <;> rfl

theorem ofDecimal_of_tiny (f : Format) (rm : RoundingMode) (hf : f.WF) {m : Nat} {e : Int} (hm : m ≠ 0)
    (h : (m : Rat) * (10 : Rat) ^ e < (2 : Rat) ^ (f.emin - f.p)) :
    ofDecimal f rm m e = tinyBits f rm := by
  have ha : 0 < (m : Rat) * (10 : Rat) ^ e :=
    Rat.mul_pos (by exact_mod_cast (show 0 < m by lia)) (ten_zpow_pos e)
  have hp : 2 ≤ f.p := by unfold Format.WF at hf; lia
  unfold ofDecimal; rw [roundBits_def]
  rw [round_pos, round_of_tiny f rm false hp (WF.emin_le_emax hf) ha h, cellRound_zero_eq_tinyMant]; rfl

/-- `m · 10^t ≥ 2^lm · 8^t`. -/
theorem huge_of_estimate {f : Format} {m t : Nat} (hm : m ≠ 0)
    (h : f.emax + 1 ≤ (Nat.log2 m : Int) + 3 * (t : Int)) :
    (2 : Rat) ^ (f.emax + 1) ≤ (m : Rat) * (10 : Rat) ^ (t : Int) := by
  apply Rat.le_trans (two_zpow_le_two_zpow h)
  rw [show (Nat.log2 m : Int) + 3 * (t : Int) = ((Nat.log2 m + 3 * t : Nat) : Int) by lia,
    two_zpow_natCast, ten_zpow_natCast, ← Rat.natCast_mul]
  apply Rat.natCast_le_natCast.mpr
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.log2_self_le hm) (eight_pow_le_ten_pow t)

/-- `m / 10^t < 2^(emin - p)` from a natural-number comparison. -/
theorem tiny_of_nat {f : Format} (hf : f.WF) {m t : Nat} (h : m * 2 ^ tinyShift f < 10 ^ t) :
    (m : Rat) * (10 : Rat) ^ (-(t : Int)) < (2 : Rat) ^ (f.emin - f.p) := by
  rw [show f.emin - (f.p : Int) = -((tinyShift f : Nat) : Int) by rw [tinyShift_eq hf]; lia,
    Rat.zpow_neg, Rat.zpow_neg, ten_zpow_natCast, two_zpow_natCast]
  have h10 : (0 : Rat) < ((10 ^ t : Nat) : Rat) := by exact_mod_cast Nat.pow_pos (by decide)
  have h2 : (0 : Rat) < ((2 ^ tinyShift f : Nat) : Rat) := by exact_mod_cast Nat.pow_pos (by decide)
  rw [← Rat.div_def, Rat.div_lt_iff h10, Rat.mul_comm, ← Rat.div_def, Rat.lt_div_iff h2, ← Rat.natCast_mul]
  exact Rat.natCast_lt_natCast.mpr h

/-! ## Sticky digit folding -/

/-- Dropping trailing zero digits is exact. -/
theorem ofDecimal_drop_zeros (f : Format) (rm : RoundingMode) {m t r : Nat} (hlo : m % 10 ^ r = 0) :
    ofDecimal f rm m (-(t : Int)) = ofDecimal f rm (m / 10 ^ r) ((r : Int) - t) := by
  unfold ofDecimal
  have hm : m = m / 10 ^ r * 10 ^ r := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hlo)).symm
  have : (m : Rat) * (10 : Rat) ^ (-(t : Int)) = ((m / 10 ^ r : Nat) : Rat) * (10 : Rat) ^ ((r : Int) - t) := by
    conv => lhs; rw [hm]
    rw [Rat.natCast_mul, show (r : Int) - t = (r : Int) + -(t : Int) by lia, ten_zpow_add,
      ten_zpow_natCast, Rat.mul_assoc]
  rw [this]

theorem natCast_div_ten_pow_bounds {m r : Nat} (hlo : m % 10 ^ r ≠ 0) :
    ((m / 10 ^ r : Nat) : Rat) < (m : Rat) / ((10 ^ r : Nat) : Rat) ∧
      (m : Rat) / ((10 ^ r : Nat) : Rat) < ((m / 10 ^ r : Nat) : Rat) + 1 := by
  have hP : 0 < 10 ^ r := Nat.pow_pos (by decide)
  have hP' : (0 : Rat) < ((10 ^ r : Nat) : Rat) := by exact_mod_cast hP
  have e := Nat.div_add_mod m (10 ^ r)
  have hlt := Nat.mod_lt m hP
  constructor
  · rw [Rat.lt_div_iff hP', ← Rat.natCast_mul]
    apply Rat.natCast_lt_natCast.mpr
    rw [Nat.mul_comm]; lia
  · rw [Rat.div_lt_iff hP', show ((m / 10 ^ r : Nat) : Rat) + 1 = ((m / 10 ^ r + 1 : Nat) : Rat) by
      rw [Rat.natCast_add]; rfl, ← Rat.natCast_mul]
    apply Rat.natCast_lt_natCast.mpr
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; lia

/-- Replacing nonzero digits below position `10^(r-t)` by a single sticky
digit `1` one position lower does not change the rounding, provided the
value is at least `2^((r-t) + p)`, so that every rounding boundary of its
binade is a multiple of `10^(r-t)`. -/
theorem ofDecimal_fold (f : Format) (rm : RoundingMode) (hf : f.WF) {m t r : Nat} (hrt : r ≤ t)
    (hlow : (2 : Rat) ^ ((r : Int) - t + f.p) ≤ (m : Rat) * (10 : Rat) ^ (-(t : Int)))
    (hlo : m % 10 ^ r ≠ 0) :
    ofDecimal f rm m (-(t : Int)) = ofDecimal f rm (10 * (m / 10 ^ r) + 1) ((r : Int) - t - 1) := by
  have hp := WF.one_le_p hf
  generalize hhi : m / 10 ^ r = hi
  generalize ha1 : (m : Rat) * (10 : Rat) ^ (-(t : Int)) = a₁ at hlow
  have ha1p : 0 < a₁ := Std.lt_of_lt_of_le (two_zpow_pos _) hlow
  obtain ⟨l1, l2⟩ := floorLog2_spec ha1p
  generalize hE : floorLog2 a₁ = E at l1 l2
  have hsE : (r : Int) - t + f.p ≤ E := by
    have := two_zpow_lt_two_zpow_iff.mp (Std.lt_of_le_of_lt hlow l2); lia
  -- scaling by `S = 10^v`, `v = t - r`
  let v := t - r
  let u := (E - f.p + v).toNat
  let G := 2 ^ u * 5 ^ v
  have hu : (u : Int) = E - f.p + v := by simp only [u, v]; lia
  have hS : (0 : Rat) < ((10 ^ v : Nat) : Rat) := by exact_mod_cast Nat.pow_pos (by decide)
  have F1 : (2 : Rat) ^ (E - f.p) * ((10 ^ v : Nat) : Rat) = (G : Rat) := by
    simp only [G]
    rw [ten_pow_split, Rat.natCast_mul, Rat.natCast_mul, ← two_zpow_natCast v, ← two_zpow_natCast u, hu,
      Rat.mul_comm (((5 ^ v : Nat) : Rat)), ← Rat.mul_assoc, ← two_zpow_add]
  have F2 : a₁ * ((10 ^ v : Nat) : Rat) = (m : Rat) / ((10 ^ r : Nat) : Rat) := by
    rw [← ha1, ← ten_zpow_natCast, Rat.mul_assoc, ← ten_zpow_add,
      show -(t : Int) + ((t - r : Nat) : Int) = -(r : Int) by lia, Rat.zpow_neg, ten_zpow_natCast,
      Rat.div_def]
  generalize ha2 : ((10 * hi + 1 : Nat) : Rat) * (10 : Rat) ^ ((r : Int) - t - 1) = a₂
  have F3 : a₂ * ((10 ^ v : Nat) : Rat) = ((10 * hi + 1 : Nat) : Rat) / 10 := by
    rw [← ha2, ← ten_zpow_natCast, Rat.mul_assoc, ← ten_zpow_add,
      show (r : Int) - t - 1 + ((t - r : Nat) : Int) = -1 by lia, Rat.zpow_neg, Rat.zpow_one, Rat.div_def]
  obtain ⟨b1l, b1u⟩ := natCast_div_ten_pow_bounds hlo
  rw [hhi, ← F2] at b1l b1u
  have b2l : (hi : Rat) < a₂ * ((10 ^ v : Nat) : Rat) := by
    rw [F3, Rat.lt_div_iff (by decide), Rat.natCast_add, Rat.natCast_mul]
    generalize (hi : Rat) = H; rw [show ((10 : Nat) : Rat) = 10 from rfl, show ((1 : Nat) : Rat) = 1 from rfl]
    grind
  have b2u : a₂ * ((10 ^ v : Nat) : Rat) < (hi : Rat) + 1 := by
    rw [F3, Rat.div_lt_iff (by decide), Rat.natCast_add, Rat.natCast_mul]
    generalize (hi : Rat) = H; rw [show ((10 : Nat) : Rat) = 10 from rfl, show ((1 : Nat) : Rat) = 1 from rfl]
    grind
  -- the grid cell `k = ⌊hi / G⌋`
  have hG : 0 < G := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  have n1 : (hi / G) * G ≤ hi := Nat.div_mul_le_self hi G
  have n2 : hi + 1 ≤ (hi / G + 1) * G := by
    have := Nat.div_add_mod hi G; have := Nat.mod_lt hi hG
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; lia
  have r1 : (((hi / G) * G : Nat) : Rat) ≤ (hi : Rat) := by exact_mod_cast n1
  have r2 : ((hi + 1 : Nat) : Rat) ≤ (((hi / G + 1) * G : Nat) : Rat) := by exact_mod_cast n2
  rw [Rat.natCast_mul, ← F1, ← Rat.mul_assoc] at r1 r2
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at r2
  rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at r2
  have cell : ∀ a : Rat, (hi : Rat) < a * ((10 ^ v : Nat) : Rat) → a * ((10 ^ v : Nat) : Rat) < (hi : Rat) + 1 →
      ((hi / G : Nat) : Rat) * (2 : Rat) ^ (E - f.p) < a ∧ a < (((hi / G : Nat) : Rat) + 1) * (2 : Rat) ^ (E - f.p) := by
    intro a hl hu'
    constructor
    · exact (Rat.mul_lt_mul_right hS).mp (Std.lt_of_le_of_lt r1 hl)
    · exact (Rat.mul_lt_mul_right hS).mp (Std.lt_of_lt_of_le hu' r2)
  obtain ⟨c1l, c1u⟩ := cell a₁ b1l b1u
  obtain ⟨c2l, c2u⟩ := cell a₂ b2l b2u
  unfold ofDecimal; simp only [roundBits_def]
  rw [ha1, ha2, round_pos f rm a₁, round_pos f rm a₂, round_eq_of_cell f rm false hp l1 l2 c1l c1u c2l c2u]

/-! ## Main theorems -/

private theorem lower_of_log2 {m t : Nat} (hm : m ≠ 0) :
    (2 : Rat) ^ ((Nat.log2 m : Int) - ((Nat.log2 (10 ^ t) : Int) + 1)) ≤ (m : Rat) * (10 : Rat) ^ (-(t : Int)) := by
  rw [Rat.zpow_neg, ten_zpow_natCast, ← Rat.div_def,
    le_div_iff_mul_le (by exact_mod_cast Nat.pow_pos (by decide))]
  have hP := (natCast_bounds_log2 (n := 10 ^ t) (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide)))).2
  have hm' := (natCast_bounds_log2 hm).1
  have := Rat.mul_lt_mul_of_pos_left hP (two_zpow_pos ((Nat.log2 m : Int) - ((Nat.log2 (10 ^ t) : Int) + 1)))
  rw [← two_zpow_add, show (Nat.log2 m : Int) - ((Nat.log2 (10 ^ t) : Int) + 1) + ((Nat.log2 (10 ^ t) : Int) + 1) =
    Nat.log2 m by lia] at this
  exact Rat.le_of_lt (Std.lt_of_lt_of_le this hm')

private theorem tiny_nat_of_shift {f : Format} {m t : Nat}
    (h : 2 ^ (Nat.log2 m + 1 + tinyShift f) ≤ 10 ^ t) : m * 2 ^ tinyShift f < 10 ^ t := by
  have := @Nat.lt_log2_self m
  have : m * 2 ^ tinyShift f < 2 ^ (Nat.log2 m + 1) * 2 ^ tinyShift f :=
    Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
  rw [← Nat.pow_add] at this
  lia

/-- The implementation computes the specification, for every format,
rounding mode, significand and exponent. -/
theorem ofDecimalImpl_eq (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) :
    ofDecimalImpl f rm m e = ofDecimal f rm m e := by
  unfold ofDecimalImpl wfB ofDecimalWF ofDecimalDegen
  simp only [log2TenPow, decide_eq_true_eq]
  by_cases hf : f.WF
  case neg => simp only [hf, ↓reduceIte]; rfl
  simp only [hf, ↓reduceIte]
  have hp := WF.one_le_p hf
  split
  · rename_i hm; subst hm
    unfold ofDecimal; rw [roundBits_def]; unfold round roundWith
    simp
  rename_i hm
  split
  · exact exactDec_eq f rm m e hp
  split
  · rename_i he
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le he
    split
    · rename_i hov
      exact (ofDecimal_of_huge f rm (huge_of_estimate hm hov)).symm
    · exact exactDec_eq f rm m _ hp
  rename_i he
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -e by lia)
  have het : e = -(t : Int) := by lia
  subst het
  have htn : (-(-(t : Int))).toNat = t := by lia
  simp only [htn]
  split
  · rename_i h3
    refine (ofDecimal_of_tiny f rm hf hm (tiny_of_nat hf (tiny_nat_of_shift ?_))).symm
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h3) (eight_pow_le_ten_pow t)
  split
  · rename_i hP
    have hP := (Nat.le_log2 (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (show 0 < 10 by decide)))).1 hP
    exact (ofDecimal_of_tiny f rm hf hm (tiny_of_nat hf (tiny_nat_of_shift hP))).symm
  generalize hElow : (Nat.log2 m : Int) - ((Nat.log2 (10 ^ t) : Int) + 1) = Elow
  have hlow := lower_of_log2 (t := t) hm
  rw [hElow] at hlow
  split
  · rename_i hov
    exact (ofDecimal_of_huge f rm (Rat.le_trans (two_zpow_le_two_zpow hov) hlow)).symm
  split
  · exact exactDec_eq f rm m _ hp
  rename_i hr
  obtain ⟨r, hr'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ min 0 (Elow - f.p) + t by lia)
  have hs : min 0 (Elow - f.p) = (r : Int) - t := by lia
  rw [hs]
  have hrn : ((r : Int) - t + t).toNat = r := by lia
  simp only [hrn]
  have hrt : r ≤ t := by lia
  split
  · rename_i hlo
    rw [exactDec_eq f rm _ _ hp, ofDecimal_drop_zeros f rm hlo]
  · rename_i hlo
    rw [exactDec_eq f rm _ _ hp, ofDecimal_fold f rm hf hrt _ hlo]
    exact Rat.le_trans (two_zpow_le_two_zpow (by lia)) hlow

theorem ofHexImpl_eq (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) :
    ofHexImpl f rm m e = ofHex f rm m e := by
  unfold ofHexImpl wfB ofHexWF ofHexDegen
  by_cases hf : f.WF
  case neg => simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  simp only [hf, decide_true, ↓reduceIte]
  have hp := WF.one_le_p hf
  split
  · rename_i hm; subst hm
    unfold ofHex; rw [roundBits_def]; unfold round roundWith
    simp
  rename_i hm
  have hb := natCast_bounds_log2 hm
  split
  · rename_i hov
    unfold ofHex; rw [roundBits_def]
    rw [round_pos, round_of_huge f rm false]
    · rfl
    · exact Rat.le_trans (two_zpow_le_two_zpow hov)
        (by rw [two_zpow_add]; exact Rat.mul_le_mul_of_nonneg_right hb.1 (Rat.le_of_lt (two_zpow_pos e)))
  split
  · rename_i hti
    have ha : 0 < (m : Rat) * (2 : Rat) ^ e :=
      Rat.mul_pos (by exact_mod_cast (show 0 < m by lia)) (two_zpow_pos e)
    have hp2 : 2 ≤ f.p := by unfold Format.WF at hf; lia
    unfold ofHex; rw [roundBits_def]
    rw [round_pos, round_of_tiny f rm false hp2 (WF.emin_le_emax hf) ha, cellRound_zero_eq_tinyMant]
    · rfl
    · apply Std.lt_of_lt_of_le _ (two_zpow_le_two_zpow hti)
      rw [two_zpow_add]; exact Rat.mul_lt_mul_of_pos_right hb.2 (two_zpow_pos e)
  · unfold ofHex
    rw [roundQBits_eq_roundBits f rm false m (by decide) e hp]
    congr 2
    simp [signed, Rat.div_def, show (1 : Rat)⁻¹ = 1 from Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)]

/-- Compiled code runs the bounded implementation `ofDecimalImpl` (no power
of ten that grows with a written exponent far outside the format's range).
`IEEEFloat/Literal/Clinger.lean` replaces this, for code compiled after it,
by `ofDecimalFast`, which adds the Clinger fast path. -/
@[csimp] theorem ofDecimal_eq_ofDecimalImpl : @ofDecimal = @ofDecimalImpl := by
  funext f rm m e; exact (ofDecimalImpl_eq f rm m e).symm

/-- Compiled code runs the implementation. -/
@[csimp] theorem ofHex_eq_ofHexImpl : @ofHex = @ofHexImpl := by
  funext f rm m e; exact (ofHexImpl_eq f rm m e).symm

end LitConv

/-- Round a literal's exact value to format `f`.  Defined after the
`@[csimp]` lemmas above, so its compiled code runs `ofDecimalImpl` and
`ofHexImpl`; `IEEEFloat/Literal/Clinger.lean` routes it through the Clinger
fast path for code compiled after it (`LitConv.toBits_eq_toBitsFast`). -/
def CLiteral.toBits (f : Format) (rm : RoundingMode) (l : CLiteral) : Bits f × Flags :=
  match l.kind with
  | .decimal => ofDecimal f rm l.mant l.exp
  | .hex => ofHex f rm l.mant l.exp

end IEEEFloat
