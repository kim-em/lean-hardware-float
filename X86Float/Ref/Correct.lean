/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Ref.Ops

@[expose] public section

/-!
# Correctness of the reference implementation

The reference implementation (`X86Float.Ref`) computes in exact `Nat`/`Int`
arithmetic; here it is proved equal to the rational specification.
-/

namespace X86Float

/-! ## Powers of two in `Rat` -/

namespace RatPow

theorem two_zpow_pos (k : Int) : 0 < (2 : Rat) ^ k := Rat.zpow_pos (by decide)

theorem two_zpow_ne_zero (k : Int) : (2 : Rat) ^ k ≠ 0 := by
  have := two_zpow_pos k; intro h; rw [h] at this; exact Rat.lt_irrefl this

theorem two_zpow_add (a b : Int) : (2 : Rat) ^ (a + b) = 2 ^ a * 2 ^ b :=
  Rat.zpow_add (by decide) a b

theorem two_zpow_sub (a b : Int) : (2 : Rat) ^ (a - b) = 2 ^ a / 2 ^ b := by
  have h := two_zpow_add (a - b) b
  have hb := two_zpow_ne_zero b
  rw [Int.sub_add_cancel] at h
  rw [h]; grind

theorem two_zpow_natCast (n : Nat) : (2 : Rat) ^ (n : Int) = ((2 ^ n : Nat) : Rat) := by
  rw [Rat.zpow_natCast, Rat.natCast_pow]; rfl

theorem two_zpow_toNat {s : Int} (h : 0 ≤ s) : ((2 ^ s.toNat : Nat) : Rat) = (2 : Rat) ^ s := by
  rw [← two_zpow_natCast, Int.toNat_of_nonneg h]

theorem one_le_two_zpow {s : Int} (h : 0 ≤ s) : 1 ≤ (2 : Rat) ^ s := by
  rw [← two_zpow_toNat h]
  have : 1 ≤ 2 ^ s.toNat := Nat.one_le_two_pow
  exact_mod_cast this

theorem two_zpow_le {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := by
  have e : b = a + (b - a) := by omega
  rw [e, two_zpow_add]
  have h1 := one_le_two_zpow (s := b - a) (by omega)
  have h2 := two_zpow_pos a
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt h2)
  grind

theorem two_zpow_lt {a b : Int} (h : a < b) : (2 : Rat) ^ a < 2 ^ b := by
  have e : b = (a + 1) + (b - (a + 1)) := by omega
  have h1 := two_zpow_le (a := a + 1) (b := b) (by omega)
  rw [two_zpow_add] at h1
  have := two_zpow_pos a
  grind

theorem two_zpow_lt_iff {a b : Int} : (2 : Rat) ^ a < 2 ^ b ↔ a < b := by
  constructor
  · intro h; false_or_by_contra
    have := two_zpow_le (a := b) (b := a) (by omega); grind
  · exact two_zpow_lt

theorem two_zpow_le_iff {a b : Int} : (2 : Rat) ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h; false_or_by_contra
    have := two_zpow_lt (a := b) (b := a) (by omega); grind
  · exact two_zpow_le

end RatPow
end X86Float

namespace X86Float

/-! ## Floors of quotients of naturals -/

namespace RatPow

theorem floor_eq_of_bounds {a : Rat} {t : Int} (h1 : (t : Rat) ≤ a) (h2 : a < (t : Rat) + 1) :
    a.floor = t := by
  have e1 : t ≤ a.floor := Rat.le_floor_iff.mpr h1
  have e2 : a.floor < t + 1 := Rat.floor_lt_iff.mpr (by rw [Rat.intCast_add]; exact h2)
  omega

theorem natDiv_decomp (N D : Nat) (hD : 0 < D) :
    (N : Rat) / D = ((N / D : Nat) : Rat) + ((N % D : Nat) : Rat) / D := by
  have h := Nat.div_add_mod N D
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  have : (N : Rat) = (D : Rat) * ((N / D : Nat) : Rat) + ((N % D : Nat) : Rat) := by
    exact_mod_cast h.symm
  rw [this]; grind

theorem mod_div_lt_one (N D : Nat) (hD : 0 < D) : ((N % D : Nat) : Rat) / D < 1 := by
  have h := Nat.mod_lt N hD
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  have : ((N % D : Nat) : Rat) < D := by exact_mod_cast h
  rw [Rat.div_lt_iff hD']; grind

theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  false_or_by_contra
  have h : a / b < 0 := by grind
  rw [Rat.div_lt_iff hb] at h; grind

theorem mod_div_nonneg (N D : Nat) (hD : 0 < D) : 0 ≤ ((N % D : Nat) : Rat) / D :=
  div_nonneg' Rat.natCast_nonneg (by exact_mod_cast hD)

theorem floor_natDiv (N D : Nat) (hD : 0 < D) : ((N : Rat) / D).floor = ((N / D : Nat) : Int) := by
  have h := natDiv_decomp N D hD
  have h1 := mod_div_lt_one N D hD
  have h2 := mod_div_nonneg N D hD
  apply floor_eq_of_bounds <;> rw [h, Rat.intCast_natCast] <;> grind

end RatPow
end X86Float

namespace X86Float
namespace Ref

open RatPow

/-! ## `Ref.scale` -/

theorem scale_den_pos (n d : Nat) (s : Int) (hd : 0 < d) : 0 < (scale n d s).2 := by
  unfold scale; split
  · exact hd
  · exact Nat.mul_pos hd (Nat.two_pow_pos _)

theorem scale_val (n d : Nat) (s : Int) (hd : 0 < d) :
    ((scale n d s).1 : Rat) / (scale n d s).2 = (n : Rat) / d * 2 ^ s := by
  have hd' : (0 : Rat) < d := by exact_mod_cast hd
  unfold scale; split
  · rename_i h
    simp only [Rat.natCast_mul, two_zpow_toNat h]
    grind
  · rename_i h
    simp only [Rat.natCast_mul, two_zpow_toNat (s := -s) (by omega), Rat.zpow_neg]
    have := two_zpow_pos s
    grind

/-! ## `Ref.roundDiv` -/

theorem half_lt_iff (r D : Nat) (hD : 0 < D) : (1 / 2 : Rat) < (r : Rat) / D ↔ D < 2 * r := by
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  rw [Rat.lt_div_iff hD']
  constructor
  · intro h; have : (D : Rat) < ((2 * r : Nat) : Rat) := by rw [Rat.natCast_mul]; grind
    exact_mod_cast this
  · intro h; have : (D : Rat) < ((2 * r : Nat) : Rat) := by exact_mod_cast h
    rw [Rat.natCast_mul] at this; grind

theorem lt_half_iff (r D : Nat) (hD : 0 < D) : (r : Rat) / D < 1 / 2 ↔ 2 * r < D := by
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  rw [Rat.div_lt_iff hD']
  constructor
  · intro h; have : ((2 * r : Nat) : Rat) < (D : Rat) := by rw [Rat.natCast_mul]; grind
    exact_mod_cast this
  · intro h; have : ((2 * r : Nat) : Rat) < (D : Rat) := by exact_mod_cast h
    rw [Rat.natCast_mul] at this; grind

theorem div_eq_zero_iff' (r D : Nat) (hD : 0 < D) : (r : Rat) / D = 0 ↔ r = 0 := by
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  constructor
  · intro h
    have : (r : Rat) = 0 := by
      have e : (r : Rat) = (r : Rat) / D * D := by grind
      rw [e, h]; grind
    exact_mod_cast this
  · intro h; subst h; grind

theorem roundDiv_fst (rm : RoundingMode) (neg : Bool) (N D : Nat) (hD : 0 < D) :
    (roundDiv rm neg N D).1 = roundToInt rm neg ((N : Rat) / D) := by
  have hfl : ((N : Rat) / D).floor.toNat = N / D := by rw [floor_natDiv N D hD, Int.toNat_natCast]
  have hr : (N : Rat) / D - ((N / D : Nat) : Rat) = ((N % D : Nat) : Rat) / D := by
    rw [natDiv_decomp N D hD]; grind
  simp only [roundToInt, roundDiv, hfl, hr, lt_half_iff _ _ hD, half_lt_iff _ _ hD,
    div_eq_zero_iff' _ _ hD]
  cases rm <;> rfl

/-- The rounded quotient is `t` or `t + 1` where `t = N / D`. -/
theorem roundDiv_fst_cases (rm : RoundingMode) (neg : Bool) (N D : Nat) :
    (roundDiv rm neg N D).1 = N / D ∨ (roundDiv rm neg N D).1 = N / D + 1 := by
  unfold roundDiv; cases rm <;> dsimp only <;> (repeat' split) <;> omega

theorem roundDiv_fst_of_exact (rm : RoundingMode) (neg : Bool) (N D : Nat) (hD : 0 < D)
    (h : N % D = 0) : (roundDiv rm neg N D).1 = N / D := by
  unfold roundDiv; cases rm <;> simp [h] <;> omega

/-- The rounded quotient equals the exact quotient iff the division is exact. -/
theorem roundDiv_exact_iff (rm : RoundingMode) (neg : Bool) (N D : Nat) (hD : 0 < D) :
    ((roundDiv rm neg N D).1 : Rat) = (N : Rat) / D ↔ N % D = 0 := by
  have hdec := natDiv_decomp N D hD
  constructor
  · intro h
    false_or_by_contra
    rename_i hne
    have hpos : 0 < ((N % D : Nat) : Rat) / D := by
      have := mod_div_nonneg N D hD
      have : ((N % D : Nat) : Rat) / D ≠ 0 := fun h' => hne ((div_eq_zero_iff' _ _ hD).mp h')
      grind
    have hlt := mod_div_lt_one N D hD
    rcases roundDiv_fst_cases rm neg N D with h' | h' <;> rw [h'] at h
    · grind
    · rw [Rat.natCast_add] at h; grind
  · intro h
    rw [roundDiv_fst_of_exact rm neg N D hD h, hdec, h]
    grind

theorem roundDiv_snd (rm : RoundingMode) (neg : Bool) (N D : Nat) (hD : 0 < D) :
    (roundDiv rm neg N D).2 = decide (((roundDiv rm neg N D).1 : Rat) ≠ (N : Rat) / D) := by
  have : (roundDiv rm neg N D).2 = (N % D != 0) := by unfold roundDiv; cases rm <;> rfl
  rw [this]; simp only [ne_eq, roundDiv_exact_iff rm neg N D hD]
  cases N % D <;> rfl

end Ref
end X86Float

namespace X86Float

/-! ## Binary logarithms -/

namespace RatPow

theorem natCast_two_pow (n : Nat) : ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ (n : Int) :=
  (two_zpow_natCast n).symm

/-- For `n, d > 0` and `l = log₂ n - log₂ d` (integer logs), `2^(l-1) < n/d < 2^(l+1)`. -/
theorem natLog2_bounds (n d : Nat) (hn : 0 < n) (hd : 0 < d) :
    (2 : Rat) ^ ((Nat.log2 n : Int) - Nat.log2 d - 1) < (n : Rat) / d ∧
    (n : Rat) / d < (2 : Rat) ^ ((Nat.log2 n : Int) - Nat.log2 d + 1) := by
  have hn1 : ((2 ^ Nat.log2 n : Nat) : Rat) ≤ n := by
    exact_mod_cast Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hn)
  have hn2 : (n : Rat) < ((2 ^ (Nat.log2 n + 1) : Nat) : Rat) := by exact_mod_cast Nat.lt_log2_self
  have hd1 : ((2 ^ Nat.log2 d : Nat) : Rat) ≤ d := by
    exact_mod_cast Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hd)
  have hd2 : (d : Rat) < ((2 ^ (Nat.log2 d + 1) : Nat) : Rat) := by exact_mod_cast Nat.lt_log2_self
  rw [natCast_two_pow] at hn1 hn2 hd1 hd2
  have hd' : (0 : Rat) < d := by exact_mod_cast hd
  constructor
  · rw [Rat.lt_div_iff hd']
    have hp := two_zpow_pos ((Nat.log2 n : Int) - Nat.log2 d - 1)
    have := Rat.mul_lt_mul_of_pos_left hd2 hp
    rw [← two_zpow_add] at this
    have e : (Nat.log2 n : Int) - Nat.log2 d - 1 + ((Nat.log2 d + 1 : Nat) : Int) = Nat.log2 n := by
      omega
    rw [e] at this
    grind
  · rw [Rat.div_lt_iff hd']
    have hp := two_zpow_pos ((Nat.log2 n : Int) - Nat.log2 d + 1)
    have := Rat.mul_le_mul_of_nonneg_left hd1 (Rat.le_of_lt hp)
    rw [← two_zpow_add] at this
    have e : (Nat.log2 n : Int) - Nat.log2 d + 1 + ((Nat.log2 d : Nat) : Int) =
        ((Nat.log2 n + 1 : Nat) : Int) := by omega
    rw [e] at this
    grind

/-- The binade of `a` determines its exponent. -/
theorem zpow_binade_unique {a : Rat} {E E' : Int} (h1 : (2 : Rat) ^ E ≤ a) (h2 : a < 2 ^ (E + 1))
    (h1' : (2 : Rat) ^ E' ≤ a) (h2' : a < 2 ^ (E' + 1)) : E = E' := by
  have : E < E' + 1 := two_zpow_lt_iff.mp (by grind)
  have : E' < E + 1 := two_zpow_lt_iff.mp (by grind)
  omega

end RatPow

open RatPow

namespace Rat'

theorem num_div_den' (a : Rat) : (a.num : Rat) / (a.den : Rat) = a := by
  have := Rat.num_divInt_den a
  rw [Rat.divInt_eq_div] at this
  exact this

/-- `Rat'.log2 a` is the exponent of the binade of `a > 0`. -/
theorem log2_spec {a : Rat} (ha : 0 < a) :
    (2 : Rat) ^ log2 a ≤ a ∧ a < (2 : Rat) ^ (log2 a + 1) := by
  have hnum : 0 < a.num := by
    have h0 : 0 ≤ a.num := Rat.num_nonneg.mpr (Rat.le_of_lt ha)
    have : a.num ≠ 0 := by
      intro h; have := num_div_den' a; rw [h] at this; grind
    omega
  have hden := Rat.den_pos a
  have e : ((a.num.toNat : Nat) : Rat) / (a.den : Rat) = a := by
    have : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg (by omega)
    rw [← Rat.intCast_natCast, this]; exact num_div_den' a
  have hb := natLog2_bounds a.num.toNat a.den (by omega) hden
  rw [e] at hb
  unfold log2
  simp only
  split
  · rename_i h; refine ⟨h, hb.2⟩
  · rename_i h
    refine ⟨Rat.le_of_lt hb.1, ?_⟩
    rw [Int.sub_add_cancel]; grind

theorem log2_eq_iff {a : Rat} (ha : 0 < a) (E : Int) :
    log2 a = E ↔ (2 : Rat) ^ E ≤ a ∧ a < (2 : Rat) ^ (E + 1) := by
  have hs := log2_spec ha
  constructor
  · intro h; subst h; exact hs
  · intro h; exact zpow_binade_unique hs.1 hs.2 h.1 h.2

end Rat'

namespace Ref

theorem natDiv_pos {n d : Nat} (hn : 0 < n) (hd : 0 < d) : (0 : Rat) < (n : Rat) / d := by
  have hd' : (0 : Rat) < d := by exact_mod_cast hd
  have hn' : (0 : Rat) < n := by exact_mod_cast hn
  rw [Rat.lt_div_iff hd']; grind

theorem log2_eq (n d : Nat) (k : Int) (hn : 0 < n) (hd : 0 < d) :
    log2 n d k = Rat'.log2 ((n : Rat) / d * 2 ^ k) := by
  have hpos := natDiv_pos hn hd
  have hk := two_zpow_pos k
  symm
  have := Rat.mul_lt_mul_of_pos_right hpos hk
  rw [Rat'.log2_eq_iff (by grind)]
  have hb := natLog2_bounds n d hn hd
  unfold log2
  simp only
  generalize hl : (Nat.log2 n : Int) - Nat.log2 d = l at hb
  have hD := scale_den_pos n d (-l) hd
  have hv := scale_val n d (-l) hd
  have hD' : (0 : Rat) < (scale n d (-l)).2 := by exact_mod_cast hD
  -- `D ≤ N ↔ 2^l ≤ n/d`
  have key : (scale n d (-l)).2 ≤ (scale n d (-l)).1 ↔ (2 : Rat) ^ l ≤ (n : Rat) / d := by
    have e1 : (2 : Rat) ^ (-l) * 2 ^ l = 1 := by
      rw [← two_zpow_add, Int.add_left_neg]; rfl
    constructor
    · intro h
      have h' : ((scale n d (-l)).2 : Rat) ≤ (scale n d (-l)).1 := by exact_mod_cast h
      have : (1 : Rat) ≤ ((scale n d (-l)).1 : Rat) / (scale n d (-l)).2 := by
        false_or_by_contra
        rename_i hc
        have : ((scale n d (-l)).1 : Rat) / (scale n d (-l)).2 < 1 := by grind
        rw [Rat.div_lt_iff hD'] at this; grind
      rw [hv] at this
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (two_zpow_pos l))
      grind
    · intro h
      have : (1 : Rat) ≤ ((scale n d (-l)).1 : Rat) / (scale n d (-l)).2 := by
        rw [hv]
        have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (two_zpow_pos (-l)))
        grind
      have : ((scale n d (-l)).2 : Rat) ≤ (scale n d (-l)).1 := by
        false_or_by_contra
        rename_i hc
        have : ((scale n d (-l)).1 : Rat) < (scale n d (-l)).2 := by grind
        have : ((scale n d (-l)).1 : Rat) / (scale n d (-l)).2 < 1 := by
          rw [Rat.div_lt_iff hD']; grind
        grind
      exact_mod_cast this
  -- the binade of `n/d`
  have hbin : ∀ E : Int, (2 : Rat) ^ E ≤ (n : Rat) / d → (n : Rat) / d < 2 ^ (E + 1) →
      (2 : Rat) ^ (E + k) ≤ (n : Rat) / d * 2 ^ k ∧ (n : Rat) / d * 2 ^ k < 2 ^ (E + k + 1) := by
    intro E h1 h2
    rw [two_zpow_add, show E + k + 1 = (E + 1) + k by omega, two_zpow_add]
    exact ⟨Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hk), Rat.mul_lt_mul_of_pos_right h2 hk⟩
  split
  · rename_i h
    exact hbin l (key.mp h) (by grind)
  · rename_i h
    have h' : ¬ (2 : Rat) ^ l ≤ (n : Rat) / d := fun h' => h (key.mpr h')
    exact hbin (l - 1) (Rat.le_of_lt hb.1) (by rw [Int.sub_add_cancel]; grind)

end Ref
end X86Float

namespace X86Float
namespace Ref

open RatPow

theorem signed_facts (neg : Bool) {a : Rat} (ha : 0 < a) :
    Value.signRat neg * a ≠ 0 ∧ decide (Value.signRat neg * a < 0) = neg ∧
    (if neg then -(Value.signRat neg * a) else Value.signRat neg * a) = a := by
  cases neg <;> simp [Value.signRat] <;> grind

theorem quot_eq_scale (n d : Nat) (k Q : Int) (hd : 0 < d) :
    (n : Rat) / d * 2 ^ k / 2 ^ Q = ((scale n d (k - Q)).1 : Rat) / (scale n d (k - Q)).2 := by
  rw [scale_val n d _ hd, two_zpow_sub]
  have := two_zpow_pos Q
  grind

theorem natDiv_ge_of_le {N D M : Nat} (hD : 0 < D) (h : (M : Rat) ≤ (N : Rat) / D) : M ≤ N / D := by
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  rw [Nat.le_div_iff_mul_le hD]
  have : (M : Rat) * D ≤ N := by
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hD')
    rw [Rat.div_mul_cancel (by grind)] at this; exact this
  exact_mod_cast this

theorem isTiny_eq (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int)
    (hd : 0 < d) (hn : 0 < n) :
    isTiny f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) =
      (if log2 n d k - f.fracBits < f.emin then
        decide ((roundDiv rm neg (scale n d (k - (log2 n d k - f.fracBits))).1
          (scale n d (k - (log2 n d k - f.fracBits))).2).1 <
            2 ^ (f.emin - (log2 n d k - f.fracBits)).toNat)
      else false) := by
  have hpos := natDiv_pos hn hd
  have hk := two_zpow_pos k
  have hapos : 0 < (n : Rat) / d * 2 ^ k := by
    have := Rat.mul_lt_mul_of_pos_right hpos hk; grind
  obtain ⟨_, hneg, ha⟩ := signed_facts neg hapos
  rw [Rat.mul_assoc]
  unfold isTiny
  simp only [hneg, ha]
  rw [← log2_eq n d k hn hd]
  generalize hE : log2 n d k = E
  have hspec : (2 : Rat) ^ E ≤ (n : Rat) / d * 2 ^ k := by
    have := (Rat'.log2_spec hapos).1; rw [← log2_eq n d k hn hd, hE] at this; exact this
  generalize hQu : E - (f.fracBits : Int) = Qu
  have hD := scale_den_pos n d (k - Qu) hd
  rw [quot_eq_scale n d k Qu hd, ← roundDiv_fst rm neg _ _ hD]
  generalize hmu : (roundDiv rm neg (scale n d (k - Qu)).1 (scale n d (k - Qu)).2).1 = mu
  have hQ := two_zpow_pos Qu
  split
  · rename_i h
    simp only [decide_eq_decide]
    constructor
    · intro h'
      have : (mu : Rat) < ((2 ^ (f.emin - Qu).toNat : Nat) : Rat) := by
        rw [two_zpow_toNat (by omega), two_zpow_sub, Rat.lt_div_iff hQ]; exact h'
      exact_mod_cast this
    · intro h'
      have : (mu : Rat) < ((2 ^ (f.emin - Qu).toNat : Nat) : Rat) := by exact_mod_cast h'
      rw [two_zpow_toNat (by omega), two_zpow_sub, Rat.lt_div_iff hQ] at this; exact this
  · rename_i h
    simp only [decide_eq_false_iff_not]
    intro hlt
    -- `a / 2^Qu ≥ 2^fracBits`, so `mu ≥ 2^fracBits`
    have hge : ((2 ^ f.fracBits : Nat) : Rat) ≤
        ((scale n d (k - Qu)).1 : Rat) / (scale n d (k - Qu)).2 := by
      rw [← quot_eq_scale n d k Qu hd, natCast_two_pow,
        show ((f.fracBits : Nat) : Int) = E - Qu by omega, two_zpow_sub]
      have := Rat.mul_le_mul_of_nonneg_right hspec (Rat.le_of_lt (Rat.inv_pos.mpr hQ))
      simpa [Rat.div_def] using this
    have h1 := natDiv_ge_of_le hD hge
    have h2 : 2 ^ f.fracBits ≤ mu := by
      rcases roundDiv_fst_cases rm neg (scale n d (k - Qu)).1 (scale n d (k - Qu)).2 with h' | h' <;>
        omega
    have h3 : ((2 ^ f.fracBits : Nat) : Rat) ≤ mu := by exact_mod_cast h2
    rw [natCast_two_pow] at h3
    have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt hQ)
    rw [← two_zpow_add] at h4
    have h5 : (2 : Rat) ^ f.emin ≤ 2 ^ ((f.fracBits : Nat) + Qu : Int) :=
      two_zpow_le (by omega)
    grind

end Ref
end X86Float

namespace X86Float
namespace Ref

open RatPow

theorem round_eq (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int)
    (hd : 0 < d) :
    Ref.round f rm neg n d k = X86Float.round f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : Value.signRat neg * (((0 : Nat) : Rat) / d) * 2 ^ k = 0 := by simp [Rat.div_def]
    rw [h0]; simp [Ref.round, X86Float.round]
  have hpos := natDiv_pos hn hd
  have hk := two_zpow_pos k
  have hapos : 0 < (n : Rat) / d * 2 ^ k := by
    have := Rat.mul_lt_mul_of_pos_right hpos hk; grind
  have htiny := isTiny_eq f rm neg n d k hd hn
  rw [Rat.mul_assoc] at htiny ⊢
  obtain ⟨hq0, hneg, ha⟩ := signed_facts neg hapos
  have hn0 : n ≠ 0 := by omega
  simp only [Ref.round, X86Float.round, hq0, hn0, hneg, ha, ite_false, htiny]
  rw [← log2_eq n d k hn hd]
  generalize log2 n d k = E
  have hD := scale_den_pos n d (k - f.quantumExp E) hd
  have hm := roundDiv_fst rm neg (scale n d (k - f.quantumExp E)).1 _ hD
  have hi := roundDiv_snd rm neg (scale n d (k - f.quantumExp E)).1 _ hD
  rw [← quot_eq_scale n d k _ hd] at hm hi
  generalize roundDiv rm neg (scale n d (k - f.quantumExp E)).1 (scale n d (k - f.quantumExp E)).2 = R
    at hm hi ⊢
  have hinex : decide ((R.1 : Rat) * 2 ^ f.quantumExp E ≠ (n : Rat) / d * 2 ^ k) = R.2 := by
    rw [hi]
    have := two_zpow_pos (f.quantumExp E)
    simp only [decide_eq_decide]
    constructor
    · intro h h'; apply h; rw [h']; grind
    · intro h h'; apply h; rw [← h']; grind
  simp only [← hm, hinex]

theorem roundBits_eq (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int)
    (hd : 0 < d) :
    Ref.roundBits f rm neg n d k =
      X86Float.roundBits f rm (Value.signRat neg * ((n : Rat) / d) * 2 ^ k) := by
  simp only [Ref.roundBits, X86Float.roundBits, round_eq f rm neg n d k hd]

end Ref
end X86Float

namespace X86Float
namespace Ref
open RatPow

variable {f : Format}

theorem signRat_mul_signRat (s t : Bool) :
    Value.signRat s * Value.signRat t = Value.signRat (s != t) := by
  cases s <;> cases t <;> simp [Value.signRat] <;> grind

theorem rat_eq (v : Value f) : v.rat = Value.signRat v.sign * v.sig * 2 ^ v.qexp := by
  cases v <;> simp [Value.rat, Value.toRat?, Value.sig, Value.sign]

theorem rat_eq_sint (v : Value f) : v.rat = (sint f v : Rat) * 2 ^ v.qexp := by
  rw [rat_eq]; unfold sint; cases v.sign <;> simp [Value.signRat, Rat.intCast_natCast] <;> grind

theorem decode_sign (a : Bits f) : (decode a).sign = a.sign := by
  unfold decode; split
  · split <;> rfl
  · rfl

theorem finiteInt_eq (f : Format) (rm : RoundingMode) (s k : Int) (zs : Bool) :
    finiteInt f rm s k zs = Spec.finite f rm ((s : Rat) * 2 ^ k) zs := by
  unfold finiteInt Spec.finite
  have hk := two_zpow_pos k
  by_cases hs : s = 0
  · subst hs; simp
  · have hq : (s : Rat) * 2 ^ k ≠ 0 := by
      intro h
      have : (s : Rat) = 0 := by
        have := Rat.mul_div_cancel (a := (s : Rat)) (two_zpow_ne_zero k)
        rw [h] at this; grind
      exact hs (by exact_mod_cast this)
    simp only [hs, hq, ite_false]
    rw [roundBits_eq f rm _ _ _ _ Nat.one_pos]
    congr 1
    have : (s.natAbs : Rat) = if s < 0 then -(s : Rat) else s := by
      split
      · rename_i h
        have : ((s.natAbs : Int) : Rat) = ((-s : Int) : Rat) := by congr 1; omega
        rw [Rat.intCast_natCast] at this; rw [this, Rat.intCast_neg]
      · rename_i h
        have : ((s.natAbs : Int) : Rat) = (s : Rat) := by congr 1; omega
        rw [Rat.intCast_natCast] at this; exact this
    rw [this]
    by_cases h : s < 0 <;> simp [h, Value.signRat] <;> grind

theorem sumExact_val (x y : Value f) :
    ((sumExact f x y).1 : Rat) * 2 ^ (sumExact f x y).2 = x.rat + y.rat := by
  unfold sumExact
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, rat_eq_sint x, rat_eq_sint y]
  have e : ∀ q : Int, Min.min x.qexp y.qexp ≤ q →
      ((2 : Int) : Rat) ^ (q - Min.min x.qexp y.qexp).toNat * 2 ^ Min.min x.qexp y.qexp = 2 ^ q := by
    intro q hq
    rw [Rat.intCast_ofNat, ← Rat.zpow_natCast, Int.toNat_of_nonneg (by omega), ← two_zpow_add]
    congr 1; omega
  have e1 := e x.qexp (Int.min_le_left _ _)
  have e2 := e y.qexp (Int.min_le_right _ _)
  rw [Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc, e1, e2]


theorem add_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.add f rm a b = Spec.add f rm a b := by
  unfold Ref.add Spec.add
  cases NaN.propagate [a, b] with
  | some r => rfl
  | none =>
    simp only
    generalize decode a = x
    generalize decode b = y
    cases x <;> cases y <;> simp only [finiteInt_eq, sumExact_val]

theorem rat_finite_not (s : Bool) (be m : Nat) :
    (Value.finite (!s) be m : Value f).rat = -(Value.finite s be m : Value f).rat := by
  simp only [rat_eq, Value.sign, Value.sig, Value.qexp]
  cases s <;> simp [Value.signRat] <;> grind

theorem sub_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.sub f rm a b = Spec.sub f rm a b := by
  unfold Ref.sub Spec.sub
  cases NaN.propagate [a, b] with
  | some r => rfl
  | none =>
    simp only
    generalize decode a = x
    generalize decode b = y
    cases x <;> cases y <;> simp only [finiteInt_eq, sumExact_val, rat_finite_not, Rat.sub_eq_add_neg] <;>
      simp [Value.rat, Value.toRat?]

/-- Rounding `±p · 2^k` with a zero check, as the reference `mul`/`convert` do. -/
theorem roundBits_or_zero_eq (f : Format) (rm : RoundingMode) (s : Bool) (p : Nat) (k : Int) :
    (if p = 0 then (encode (Value.zero s : Value f), ({} : Flags)) else roundBits f rm s p 1 k) =
      Spec.finite f rm (Value.signRat s * p * 2 ^ k) s := by
  unfold Spec.finite
  by_cases hp : p = 0
  · subst hp; simp
  · have hk := two_zpow_pos k
    have hq : Value.signRat s * p * 2 ^ k ≠ 0 := by
      have : (0 : Rat) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
      have := Rat.mul_lt_mul_of_pos_right this hk
      cases s <;> simp [Value.signRat] <;> grind
    simp only [hp, hq, ite_false]
    rw [roundBits_eq f rm _ _ _ _ Nat.one_pos]
    congr 2; grind

theorem rat_mul_rat (x y : Value f) :
    x.rat * y.rat = Value.signRat (x.sign != y.sign) * ((x.sig * y.sig : Nat) : Rat) *
      2 ^ (x.qexp + y.qexp) := by
  rw [rat_eq, rat_eq, ← signRat_mul_signRat, Rat.natCast_mul, two_zpow_add]
  grind

theorem mul_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.mul f rm a b = Spec.mul f rm a b := by
  unfold Ref.mul Spec.mul
  cases NaN.propagate [a, b] with
  | some r => rfl
  | none =>
    simp only
    rw [← decode_sign a, ← decode_sign b]
    generalize decode a = x
    generalize decode b = y
    cases x <;> cases y <;> simp only [roundBits_or_zero_eq, rat_mul_rat]

theorem propagate_none {ops : List (Bits f)} (h : NaN.propagate ops = none) :
    ∀ x ∈ ops, x.isNaN = false := by
  unfold NaN.propagate at h
  split at h
  · rename_i hf
    intro x hx
    have := List.find?_eq_none.mp hf x hx
    simpa using this
  · cases h

theorem sig_ne_zero_of_not_isZero {s : Bool} {be m : Nat}
    (h : (Value.finite s be m : Value f).isZero = false) : (Value.finite s be m : Value f).sig ≠ 0 := by
  simp only [Value.isZero, Value.cls] at h
  simp only [Value.sig]
  split <;> split at h <;> (try split at h) <;> simp_all <;> omega

theorem rat_div_rat (x y : Value f) (hy : y.sig ≠ 0) :
    x.rat / y.rat = Value.signRat (x.sign != y.sign) * ((x.sig : Rat) / (y.sig : Rat)) *
      2 ^ (x.qexp - y.qexp) := by
  rw [rat_eq, rat_eq, ← signRat_mul_signRat, two_zpow_sub]
  have : (y.sig : Rat) ≠ 0 := by exact_mod_cast hy
  have := two_zpow_ne_zero y.qexp
  cases x.sign <;> cases y.sign <;> simp [Value.signRat] <;> grind

theorem div_core (f : Format) (rm : RoundingMode) (x y : Value f) (hy : y.sig ≠ 0) :
    (if x.sig = 0 then (encode (Value.zero (x.sign != y.sign) : Value f), ({} : Flags))
      else roundBits f rm (x.sign != y.sign) x.sig y.sig (x.qexp - y.qexp)) =
      Spec.finite f rm (x.rat / y.rat) (x.sign != y.sign) := by
  unfold Spec.finite
  rw [rat_div_rat x y hy]
  by_cases hx : x.sig = 0
  · simp [hx, Rat.div_def]
  · have hk := two_zpow_pos (x.qexp - y.qexp)
    have hq : Value.signRat (x.sign != y.sign) * ((x.sig : Rat) / (y.sig : Rat)) *
        2 ^ (x.qexp - y.qexp) ≠ 0 := by
      have := natDiv_pos (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)
      have := Rat.mul_lt_mul_of_pos_right this hk
      cases (x.sign != y.sign) <;> simp [Value.signRat] <;> grind
    simp only [hx, hq, ite_false]
    rw [roundBits_eq f rm _ _ _ _ (Nat.pos_of_ne_zero hy)]

theorem div_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.div f rm a b = Spec.div f rm a b := by
  unfold Ref.div Spec.div
  cases hp : NaN.propagate [a, b] with
  | some r => rfl
  | none =>
    have hb : (decode b).isNaN = false := propagate_none hp b (by simp)
    simp only
    rw [← decode_sign a, ← decode_sign b]
    generalize decode a = x at *
    generalize decode b = y at *
    cases y with
    | nan => simp [Value.isNaN] at hb
    | inf => cases x <;> rfl
    | finite s be m =>
      cases x <;> simp only
      all_goals
        split
        · rfl
        · rename_i hz
          rw [div_core f rm _ _ (sig_ne_zero_of_not_isZero (by simpa using hz))]
end Ref
end X86Float

namespace X86Float
namespace Ref
open RatPow

variable {f : Format}

theorem convert_eq (src dst : Format) (rm : RoundingMode) (a : Bits src) :
    Ref.convert src dst rm a = Spec.convert src dst rm a := by
  unfold Ref.convert Spec.convert
  generalize decode a = x
  cases x with
  | nan => rfl
  | inf => rfl
  | finite s be m => simp only [roundBits_or_zero_eq, ← rat_eq]

theorem ofInt_eq (f : Format) (rm : RoundingMode) (n : Int) :
    Ref.ofInt f rm n = Spec.ofInt f rm n := by
  unfold Ref.ofInt Spec.ofInt
  rw [finiteInt_eq, Rat.zpow_zero, Rat.mul_one]

theorem pow_shift (q k : Int) (h : k ≤ q) :
    ((2 ^ (q - k).toNat : Int) : Rat) * 2 ^ k = 2 ^ q := by
  rw [Rat.intCast_pow, Rat.intCast_ofNat, ← Rat.zpow_natCast, Int.toNat_of_nonneg (by omega),
    ← two_zpow_add]
  congr 1; omega

theorem fma_sum_val (vx vy vz : Value f) :
    let p : Int := (if vx.sign != vy.sign then -1 else 1) * ((vx.sig * vy.sig : Nat) : Int)
    let kp := vx.qexp + vy.qexp
    let k := Min.min kp vz.qexp
    ((p * 2 ^ (kp - k).toNat + sint f vz * 2 ^ (vz.qexp - k).toNat : Int) : Rat) * 2 ^ k =
      vx.rat * vy.rat + vz.rat := by
  intro p kp k
  have e1 := pow_shift kp k (Int.min_le_left _ _)
  have e2 := pow_shift vz.qexp k (Int.min_le_right _ _)
  have hp : vx.rat * vy.rat = (p : Rat) * 2 ^ kp := by
    rw [rat_mul_rat]
    simp only [p]
    cases (vx.sign != vy.sign) <;> simp [Value.signRat, Rat.intCast_natCast] <;> grind
  rw [hp, rat_eq_sint vz]
  simp only [p, Rat.intCast_add, Rat.intCast_mul]
  generalize ((2 ^ (kp - k).toNat : Int) : Rat) = A at *
  generalize ((2 ^ (vz.qexp - k).toNat : Int) : Rat) = B at *
  generalize (vx.sign != vy.sign) = b
  cases b <;> simp <;> rw [Rat.add_mul, Rat.mul_assoc _ A, Rat.mul_assoc _ B, e1, e2]

theorem fma_p_zero (vx vy : Value f) :
    ((if vx.sign != vy.sign then -1 else 1) * ((vx.sig * vy.sig : Nat) : Int) = 0) ↔
      vx.rat * vy.rat = 0 := by
  rw [rat_mul_rat]
  have hk := two_zpow_pos (vx.qexp + vy.qexp)
  generalize vx.sig * vy.sig = P
  generalize (vx.sign != vy.sign) = b
  constructor
  · intro h
    have : P = 0 := by
      cases b <;> simp at h <;> omega
    rw [this]; simp
  · intro h
    have : P = 0 := by
      false_or_by_contra
      rename_i hne
      have : (0 : Rat) < ((P : Nat) : Rat) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have := Rat.mul_lt_mul_of_pos_right this hk
      cases b <;> simp [Value.signRat] at h <;> grind
    rw [this]; simp

theorem fma_eq (f : Format) (rm : RoundingMode) (x y z : Bits f) :
    Ref.fma f rm x y z = Spec.fma f rm x y z := by
  unfold Ref.fma Spec.fma
  generalize decode x = vx
  generalize decode y = vy
  generalize decode z = vz
  cases NaN.propagate [x, y, z] with
  | some r => rfl
  | none =>
    simp only [finiteInt_eq, fma_sum_val, fma_p_zero]

theorem floor_sig_pow (sig : Nat) (q : Int) :
    ((sig : Rat) * 2 ^ q).floor =
      ((if 0 ≤ q then sig * 2 ^ q.toNat else sig / 2 ^ (-q).toNat : Nat) : Int) := by
  split
  · rename_i h
    rw [← two_zpow_toNat h, ← Rat.natCast_mul, ← Rat.intCast_natCast, Rat.floor_intCast]
  · rename_i h
    have e : (sig : Rat) * 2 ^ q = (sig : Rat) / ((2 ^ (-q).toNat : Nat) : Rat) := by
      rw [two_zpow_toNat (by omega), Rat.zpow_neg, Rat.div_def, Rat.inv_inv]
    rw [e, floor_natDiv _ _ (Nat.two_pow_pos _)]

theorem truncate_eq (f : Format) (v : Value f) : Ref.truncate f v = Spec.truncate f v := by
  unfold Ref.truncate Spec.truncate
  rw [rat_eq]
  have e1 : -(Value.signRat true * (v.sig : Rat) * 2 ^ v.qexp) = (v.sig : Rat) * 2 ^ v.qexp := by
    simp [Value.signRat]; grind
  have e2 : Value.signRat false * (v.sig : Rat) * 2 ^ v.qexp = (v.sig : Rat) * 2 ^ v.qexp := by
    simp [Value.signRat]
  cases v.sign <;> simp only [e1, e2, floor_sig_pow] <;> simp

theorem toInt?_eq (f : Format) (lo hi : Int) (a : Bits f) :
    Ref.toInt? f lo hi a = Spec.toInt? f lo hi a := by
  unfold Ref.toInt? Spec.toInt?
  rw [truncate_eq]
  generalize decode a = v
  cases v <;> rfl

theorem floor_sig_pow_exact (sig : Nat) (q : Int) :
    (((sig : Rat) * 2 ^ q).floor : Rat) = (sig : Rat) * 2 ^ q ↔
      (0 ≤ q || sig % 2 ^ (-q).toNat = 0) = true := by
  rw [floor_sig_pow]
  split
  · rename_i h
    simp only [h, decide_true, Bool.true_or, iff_true]
    rw [Rat.intCast_natCast, Rat.natCast_mul, two_zpow_toNat h]
  · rename_i h
    simp only [h, decide_false, Bool.false_or, decide_eq_true_eq]
    have hD : 0 < 2 ^ (-q).toNat := Nat.two_pow_pos _
    have e : (sig : Rat) * 2 ^ q = (sig : Rat) / ((2 ^ (-q).toNat : Nat) : Rat) := by
      rw [two_zpow_toNat (by omega), Rat.zpow_neg, Rat.div_def, Rat.inv_inv]
    rw [e, Rat.intCast_natCast, natDiv_decomp _ _ hD, ← div_eq_zero_iff' _ _ hD]
    grind

theorem truncate_exact_iff (f : Format) (v : Value f) :
    ((Spec.truncate f v : Int) : Rat) = v.rat ↔
      (0 ≤ v.qexp || v.sig % 2 ^ (-v.qexp).toNat = 0) = true := by
  rw [← floor_sig_pow_exact]
  unfold Spec.truncate
  rw [rat_eq]
  have e1 : -(Value.signRat true * (v.sig : Rat) * 2 ^ v.qexp) = (v.sig : Rat) * 2 ^ v.qexp := by
    simp [Value.signRat]; grind
  have e2 : Value.signRat false * (v.sig : Rat) * 2 ^ v.qexp = (v.sig : Rat) * 2 ^ v.qexp := by
    simp [Value.signRat]
  cases v.sign
  · simp only [e2]; simp
  · simp only [e1]
    simp [Value.signRat]
    constructor <;> intro h <;> grind

theorem cvtt_eq (f : Format) (w : Nat) (a : Bits f) : Ref.cvtt f w a = Spec.cvtt f w a := by
  unfold Ref.cvtt Spec.cvtt
  rw [toInt?_eq]
  cases h : Spec.toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => rfl
  | some t =>
    simp only
    have ht : t = Spec.truncate f (decode a) := by
      unfold Spec.toInt? at h
      split at h
      · simp only at h; split at h
        · cases h; rfl
        · cases h
      · cases h
    subst ht
    congr
    have := truncate_exact_iff f (decode a)
    cases hb : (0 ≤ (decode a).qexp || (decode a).sig % 2 ^ (-(decode a).qexp).toNat = 0) <;>
      rw [hb] at this <;> simp_all

end Ref
end X86Float

namespace X86Float
namespace Ref
open RatPow

variable {f : Format}

theorem rat_eq_shift (v : Value f) (k : Int) (h : k ≤ v.qexp) :
    v.rat = ((sint f v * 2 ^ (v.qexp - k).toNat : Int) : Rat) * 2 ^ k := by
  rw [Rat.intCast_mul, Rat.mul_assoc, pow_shift _ _ h, rat_eq_sint]

theorem rat_lt_iff_shift (x y : Value f) :
    x.rat < y.rat ↔
      sint f x * 2 ^ (x.qexp - Min.min x.qexp y.qexp).toNat <
        sint f y * 2 ^ (y.qexp - Min.min x.qexp y.qexp).toNat := by
  rw [rat_eq_shift x _ (Int.min_le_left _ _), rat_eq_shift y _ (Int.min_le_right _ _),
    Rat.mul_lt_mul_right (two_zpow_pos _), Rat.intCast_lt_intCast]

theorem rat_lt_iff_shift' (x y : Value f) :
    y.rat < x.rat ↔
      sint f y * 2 ^ (y.qexp - Min.min x.qexp y.qexp).toNat <
        sint f x * 2 ^ (x.qexp - Min.min x.qexp y.qexp).toNat := by
  rw [rat_eq_shift x _ (Int.min_le_left _ _), rat_eq_shift y _ (Int.min_le_right _ _),
    Rat.mul_lt_mul_right (two_zpow_pos _), Rat.intCast_lt_intCast]

theorem cmp_eq (f : Format) (a b : Bits f) : Ref.cmp f a b = Spec.cmp f a b := by
  unfold Ref.cmp Spec.cmp
  generalize decode a = x
  generalize decode b = y
  rcases x with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩ <;> rcases y with ⟨s', be', m'⟩ | (_ | _) | ⟨s', m'⟩ <;>
    simp only [Value.isNaN, Value.isInf, ← rat_lt_iff_shift, ← rat_lt_iff_shift'] <;> simp


theorem ucomi_eq (f : Format) (a b : Bits f) : Ref.ucomi f a b = Spec.ucomi f a b := by
  unfold Ref.ucomi Spec.ucomi; rw [cmp_eq]

theorem comi_eq (f : Format) (a b : Bits f) : Ref.comi f a b = Spec.comi f a b := by
  unfold Ref.comi Spec.comi; rw [cmp_eq]

theorem min_eq (f : Format) (a b : Bits f) : Ref.min f a b = Spec.min f a b := by
  unfold Ref.min Spec.min; rw [cmp_eq]

theorem max_eq (f : Format) (a b : Bits f) : Ref.max f a b = Spec.max f a b := by
  unfold Ref.max Spec.max; rw [cmp_eq]

end Ref
end X86Float

namespace X86Float
namespace Ref
open RatPow

variable {f : Format}

theorem le_natSqrt {k n : Nat} (h : k * k ≤ n) : k ≤ Nat.sqrt n := by
  false_or_by_contra
  rename_i hc
  have h1 : Nat.sqrt n + 1 ≤ k := by omega
  have h2 := Nat.mul_le_mul h1 h1
  have h3 := Nat.lt_succ_sqrt n
  simp only [Nat.succ_eq_add_one] at h3
  omega

/-- The reference square-root choice at quantum `2^Q` computes the specification's, scaled. -/
theorem sqrtChoose_eq (rm : RoundingMode) (sig : Nat) (qexp Q : Int) :
    Spec.sqrtChoose rm ((sig : Rat) * 2 ^ qexp) Q =
      (((sqrtChoose rm sig qexp Q).1 : Rat) * 2 ^ Q, (sqrtChoose rm sig qexp Q).2) := by
  have hD := scale_den_pos sig 1 (qexp - 2 * Q) Nat.one_pos
  have hv := scale_val sig 1 (qexp - 2 * Q) Nat.one_pos
  have hQ := two_zpow_pos Q
  have h2Q : (2 : Rat) ^ (2 * Q) = 2 ^ Q * 2 ^ Q := by
    rw [← two_zpow_add]; congr 1; omega
  have hx : (sig : Rat) * 2 ^ qexp / 2 ^ (2 * Q) =
      ((scale sig 1 (qexp - 2 * Q)).1 : Rat) / (scale sig 1 (qexp - 2 * Q)).2 := by
    rw [hv, two_zpow_sub]; have := two_zpow_pos (2 * Q); grind
  unfold Spec.sqrtChoose Spec.sqrtCandidates sqrtChoose
  simp only
  rw [hx, floor_natDiv _ _ hD, Int.toNat_natCast]
  generalize scale sig 1 (qexp - 2 * Q) = ND at hD hv hx
  obtain ⟨N, D⟩ := ND
  simp only at hD hv hx ⊢
  generalize Nat.sqrt (N / D) = m
  have hD' : (0 : Rat) < D := by exact_mod_cast hD
  -- the value is `N / D * 4^Q`
  have hxv : (sig : Rat) * 2 ^ qexp = (N : Rat) / D * (2 ^ Q * 2 ^ Q) := by
    rw [← h2Q, ← hx]; have := two_zpow_pos (2 * Q); grind
  rw [hxv]
  have hex : ((m : Rat) * 2 ^ Q * ((m : Rat) * 2 ^ Q) = (N : Rat) / D * (2 ^ Q * 2 ^ Q)) ↔
      m * m * D = N := by
    have e : (m : Rat) * 2 ^ Q * ((m : Rat) * 2 ^ Q) = ((m * m : Nat) : Rat) * (2 ^ Q * 2 ^ Q) := by
      rw [Rat.natCast_mul]; grind
    rw [e]
    have hQQ : (0 : Rat) < 2 ^ Q * 2 ^ Q := by
      have := Rat.mul_lt_mul_of_pos_right hQ hQ; grind
    constructor
    · intro h
      have h' : ((m * m : Nat) : Rat) = (N : Rat) / D := by
        have := congrArg (· / (2 ^ Q * 2 ^ Q)) h
        rwa [Rat.mul_div_cancel (by grind), Rat.mul_div_cancel (by grind)] at this
      have : ((m * m * D : Nat) : Rat) = (N : Rat) := by
        rw [Rat.natCast_mul, h', Rat.div_mul_cancel (by grind)]
      exact_mod_cast this
    · intro h
      have : ((m * m : Nat) : Rat) = (N : Rat) / D := by
        rw [← h, Rat.natCast_mul (m * m), Rat.mul_div_cancel (by grind)]
      rw [this]
  have hnear : ((N : Rat) / D * (2 ^ Q * 2 ^ Q) <
      ((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2 *
        (((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2)) ↔
      4 * N < (2 * m + 1) * (2 * m + 1) * D := by
    have hP : (0 : Rat) < 2 ^ Q * 2 ^ Q := by
      have := Rat.mul_lt_mul_of_pos_right hQ hQ; grind
    have e : ((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2 *
        (((m : Rat) * 2 ^ Q + ((m : Rat) + 1) * 2 ^ Q) / 2) =
        (((2 * m + 1) * (2 * m + 1) : Nat) : Rat) / 4 * (2 ^ Q * 2 ^ Q) := by
      simp only [Rat.natCast_mul, Rat.natCast_add]
      grind
    rw [e, Rat.mul_lt_mul_right hP, Rat.div_lt_iff hD']
    generalize (2 * m + 1) * (2 * m + 1) = c
    rw [← Rat.natCast_lt_natCast (a := 4 * N)]
    have e1 : ((4 * N : Nat) : Rat) = 4 * (N : Rat) := by rw [Rat.natCast_mul]; rfl
    have e2 : ((c * D : Nat) : Rat) = (c : Rat) * (D : Rat) := Rat.natCast_mul _ _
    rw [e1, e2]
    grind
  simp only [hex, hnear]
  cases rm <;> simp only <;> (repeat' split) <;> simp_all [Rat.natCast_add]


theorem sqrtChoose_fst_ge (rm : RoundingMode) (sig : Nat) (qexp Q : Int) :
    Nat.sqrt ((scale sig 1 (qexp - 2 * Q)).1 / (scale sig 1 (qexp - 2 * Q)).2) ≤
      (sqrtChoose rm sig qexp Q).1 := by
  unfold sqrtChoose
  generalize scale sig 1 (qexp - 2 * Q) = ND
  obtain ⟨N, D⟩ := ND
  simp only
  cases rm <;> simp only <;> (repeat' split) <;> omega

theorem sqrt_tiny_eq (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int) (hs : 0 < sig)
    (E : Int) (hE : Int.fdiv (Rat'.log2 ((sig : Rat) * 2 ^ qexp)) 2 = E) :
    (decide (E - (f.fracBits : Int) < f.emin) &&
      decide ((sqrtChoose rm sig qexp (E - f.fracBits)).1 < 2 ^ (f.emin - (E - f.fracBits)).toNat)) =
      decide (((sqrtChoose rm sig qexp (E - f.fracBits)).1 : Rat) * 2 ^ (E - (f.fracBits : Int)) <
        2 ^ f.emin) := by
  generalize hQu : E - (f.fracBits : Int) = Qu
  generalize hru : (sqrtChoose rm sig qexp Qu).1 = ru
  have hQ := two_zpow_pos Qu
  by_cases h : Qu < f.emin
  · simp only [h, decide_true, Bool.true_and, decide_eq_decide]
    constructor
    · intro h'
      have : (ru : Rat) < ((2 ^ (f.emin - Qu).toNat : Nat) : Rat) := by exact_mod_cast h'
      rw [two_zpow_toNat (by omega), two_zpow_sub, Rat.lt_div_iff hQ] at this; exact this
    · intro h'
      have : (ru : Rat) < ((2 ^ (f.emin - Qu).toNat : Nat) : Rat) := by
        rw [two_zpow_toNat (by omega), two_zpow_sub, Rat.lt_div_iff hQ]; exact h'
      exact_mod_cast this
  · simp only [h, decide_false, Bool.false_and, false_eq_decide_iff]
    intro hlt
    have hxpos : (0 : Rat) < (sig : Rat) * 2 ^ qexp := by
      have : (0 : Rat) < sig := by exact_mod_cast hs
      have := Rat.mul_lt_mul_of_pos_right this (two_zpow_pos qexp); grind
    have hL := (Rat'.log2_spec hxpos).1
    have h2E : 2 * E ≤ Rat'.log2 ((sig : Rat) * 2 ^ qexp) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)] at hE; omega
    have hx2E : (2 : Rat) ^ (2 * E) ≤ (sig : Rat) * 2 ^ qexp :=
      Rat.le_trans (two_zpow_le h2E) hL
    have hD := scale_den_pos sig 1 (qexp - 2 * Qu) Nat.one_pos
    have hv := scale_val sig 1 (qexp - 2 * Qu) Nat.one_pos
    have hge : ((2 ^ f.fracBits * 2 ^ f.fracBits : Nat) : Rat) ≤
        ((scale sig 1 (qexp - 2 * Qu)).1 : Rat) / (scale sig 1 (qexp - 2 * Qu)).2 := by
      rw [hv, Rat.natCast_mul, natCast_two_pow, ← two_zpow_add,
        show ((f.fracBits : Nat) : Int) + ((f.fracBits : Nat) : Int) = 2 * E - 2 * Qu by omega,
        two_zpow_sub, two_zpow_sub, show ((1 : Nat) : Rat) = 1 from rfl]
      have := Rat.mul_le_mul_of_nonneg_right hx2E
        (Rat.le_of_lt (Rat.inv_pos.mpr (two_zpow_pos (2 * Qu))))
      simp only [Rat.div_def] at this ⊢
      grind
    have h1 := le_natSqrt (natDiv_ge_of_le hD hge)
    have h2 := sqrtChoose_fst_ge rm sig qexp Qu
    rw [hru] at h2
    have h3 : ((2 ^ f.fracBits : Nat) : Rat) ≤ ru := by exact_mod_cast (Nat.le_trans h1 h2)
    rw [natCast_two_pow] at h3
    have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt hQ)
    rw [← two_zpow_add] at h4
    have h5 : (2 : Rat) ^ f.emin ≤ 2 ^ ((f.fracBits : Nat) + Qu : Int) := two_zpow_le (by omega)
    grind

theorem sqrtPos_eq (f : Format) (rm : RoundingMode) (sig : Nat) (qexp : Int) (hs : 0 < sig) :
    Ref.sqrtPos f rm sig qexp = Spec.sqrtPos f rm ((sig : Rat) * 2 ^ qexp) := by
  have hx1 : (sig : Rat) * 2 ^ qexp = (sig : Rat) / ((1 : Nat) : Rat) * 2 ^ qexp := by
    rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  have hL := log2_eq sig 1 qexp hs Nat.one_pos
  rw [← hx1] at hL
  unfold Ref.sqrtPos Spec.sqrtPos
  simp only [sqrtChoose_eq, ← hL]
  generalize hE : Int.fdiv (log2 sig 1 qexp) 2 = E
  rw [roundBits_eq f rm _ _ _ _ Nat.one_pos]
  have hL' : Int.fdiv (Rat'.log2 ((sig : Rat) * 2 ^ qexp)) 2 = E := by rw [← hL]; exact hE
  rw [sqrt_tiny_eq f rm sig qexp hs E hL']
  have e : ∀ (r : Nat) (Q : Int),
      Value.signRat false * ((r : Rat) / ((1 : Nat) : Rat)) * 2 ^ Q = (r : Rat) * 2 ^ Q := by
    intro r Q; simp [Value.signRat, show ((1 : Nat) : Rat) = 1 from rfl]; grind
  rw [e]


theorem sqrt_eq (f : Format) (rm : RoundingMode) (a : Bits f) :
    Ref.sqrt f rm a = Spec.sqrt f rm a := by
  unfold Ref.sqrt Spec.sqrt
  cases hp : NaN.propagate [a] with
  | some r => rfl
  | none =>
    have ha : (decode a).isNaN = false := propagate_none hp a (by simp)
    simp only
    generalize decode a = x at *
    rcases x with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩
    · simp only
      split
      · rfl
      · rename_i hz
        cases s
        · have hsig := sig_ne_zero_of_not_isZero (f := f) (s := false) (be := be) (m := m)
            (by simpa using hz)
          simp only [Value.sign, Bool.false_eq_true, ite_false]
          rw [sqrtPos_eq f rm _ _ (Nat.pos_of_ne_zero hsig), rat_eq]
          simp [Value.sign, Value.signRat]
        · rfl
    · rfl
    · rfl
    · simp [Value.isNaN] at ha

end Ref
end X86Float

/-! ## Function-level equalities (for `@[csimp]`) -/

namespace X86Float
namespace Ref

theorem add_eq_spec : @Ref.add = @Spec.add := by funext f rm a b; exact add_eq f rm a b
theorem sub_eq_spec : @Ref.sub = @Spec.sub := by funext f rm a b; exact sub_eq f rm a b
theorem mul_eq_spec : @Ref.mul = @Spec.mul := by funext f rm a b; exact mul_eq f rm a b
theorem div_eq_spec : @Ref.div = @Spec.div := by funext f rm a b; exact div_eq f rm a b
theorem sqrt_eq_spec : @Ref.sqrt = @Spec.sqrt := by funext f rm a; exact sqrt_eq f rm a
theorem fma_eq_spec : @Ref.fma = @Spec.fma := by funext f rm x y z; exact fma_eq f rm x y z
theorem convert_eq_spec : @Ref.convert = @Spec.convert := by
  funext src dst rm a; exact convert_eq src dst rm a
theorem ofInt_eq_spec : @Ref.ofInt = @Spec.ofInt := by funext f rm n; exact ofInt_eq f rm n
theorem truncate_eq_spec : @Ref.truncate = @Spec.truncate := by funext f v; exact truncate_eq f v
theorem toInt?_eq_spec : @Ref.toInt? = @Spec.toInt? := by
  funext f lo hi a; exact toInt?_eq f lo hi a
theorem cvtt_eq_spec : @Ref.cvtt = @Spec.cvtt := by funext f w a; exact cvtt_eq f w a
theorem cmp_eq_spec : @Ref.cmp = @Spec.cmp := by funext f a b; exact cmp_eq f a b
theorem ucomi_eq_spec : @Ref.ucomi = @Spec.ucomi := by funext f a b; exact ucomi_eq f a b
theorem comi_eq_spec : @Ref.comi = @Spec.comi := by funext f a b; exact comi_eq f a b
theorem min_eq_spec : @Ref.min = @Spec.min := by funext f a b; exact min_eq f a b
theorem max_eq_spec : @Ref.max = @Spec.max := by funext f a b; exact max_eq f a b

end Ref
end X86Float
