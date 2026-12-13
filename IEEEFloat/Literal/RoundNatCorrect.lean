/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.RoundNat

@[expose] public section

/-!
# The exact `Nat` rounder equals `round`

`LitConv.roundQ_eq_round`: for `d > 0`,
`roundQ f rm neg n d k = round f rm (±(n/d) · 2^k)`.
-/

namespace IEEEFloat
namespace LitConv

/-! ## `scale` -/

theorem scale_snd_pos {n d : Nat} (hd : 0 < d) (s : Int) : 0 < (scale n d s).2 := by
  unfold scale; split
  · exact hd
  · exact Nat.mul_pos hd (Nat.two_pow_pos _)

theorem scale_val (n d : Nat) (s : Int) :
    ((scale n d s).1 : Rat) / ((scale n d s).2 : Rat) = (n : Rat) / (d : Rat) * (2 : Rat) ^ s := by
  unfold scale; split
  · rename_i h
    simp only
    rw [Rat.natCast_mul, ← two_zpow_natCast, Int.toNat_of_nonneg h, Rat.div_def, Rat.div_def,
      Rat.mul_assoc, Rat.mul_comm _ (d : Rat)⁻¹, ← Rat.mul_assoc]
  · rename_i h
    simp only
    rw [Rat.natCast_mul, ← two_zpow_natCast, Int.toNat_of_nonneg (by omega), div_mul_eq_div_div,
      show s = -(-s) by omega, Rat.zpow_neg, Int.neg_neg, Rat.div_def (n / d), Rat.inv_inv]

theorem le_div_iff_mul_le {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h; apply Rat.not_lt.mp; intro h'
    exact absurd h (Rat.not_le.mpr ((Rat.div_lt_iff hc).mpr h'))
  · intro h; apply Rat.not_lt.mp; intro h'
    exact absurd h (Rat.not_le.mpr ((Rat.div_lt_iff hc).mp h'))

/-! ## `divRound` is `roundToInt` of the quotient -/

theorem floor_toNat_natDiv {N D : Nat} (hD : 0 < D) : ((N : Rat) / (D : Rat)).floor.toNat = N / D := by
  have hD' : (0 : Rat) < (D : Rat) := by exact_mod_cast hD
  have e : ((N : Rat) / (D : Rat)).floor = ((N / D : Nat) : Int) := by
    apply Int.le_antisymm
    · have : ((N : Rat) / (D : Rat)).floor < ((N / D : Nat) : Int) + 1 := by
        rw [Rat.floor_lt_iff, Rat.div_lt_iff hD']
        have h : N < (N / D + 1) * D := by
          have := Nat.div_add_mod N D; have := Nat.mod_lt N hD
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
        have : (N : Rat) < (((N / D + 1) * D : Nat) : Rat) := by exact_mod_cast h
        rw [Rat.natCast_mul, Rat.natCast_add] at this
        rw [Rat.intCast_add, Rat.intCast_natCast]; exact this
      omega
    · rw [Rat.le_floor_iff, Rat.intCast_natCast, le_div_iff_mul_le hD']
      have : (((N / D) * D : Nat) : Rat) ≤ (N : Rat) := by exact_mod_cast Nat.div_mul_le_self N D
      rwa [Rat.natCast_mul] at this
  rw [e]; rfl

theorem natDiv_sub_floor {N D : Nat} (hD : 0 < D) :
    (N : Rat) / (D : Rat) - ((N / D : Nat) : Rat) = ((N % D : Nat) : Rat) / (D : Rat) := by
  have hD' : (D : Rat) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have h : (N : Rat) = (D : Rat) * ((N / D : Nat) : Rat) + ((N % D : Nat) : Rat) := by
    have := Nat.div_add_mod N D
    have : ((D * (N / D) + N % D : Nat) : Rat) = (N : Rat) := by rw [this]
    rw [← this, Rat.natCast_add, Rat.natCast_mul]
  generalize ((N / D : Nat) : Rat) = T at *
  generalize ((N % D : Nat) : Rat) = R at *
  generalize (N : Rat) = NN at *
  generalize (D : Rat) = DD at *
  grind

theorem roundToInt_natDiv (rm : RoundingMode) (neg : Bool) {N D : Nat} (hD : 0 < D) :
    roundToInt rm neg ((N : Rat) / (D : Rat)) = (divRound rm neg N D).1 := by
  have hD' : (0 : Rat) < (D : Rat) := by exact_mod_cast hD
  unfold roundToInt divRound
  simp only [floor_toNat_natDiv hD, natDiv_sub_floor hD]
  have e1 : ((N % D : Nat) : Rat) / (D : Rat) < 1 / 2 ↔ 2 * (N % D) < D := by
    rw [Rat.div_lt_iff hD']
    have : ((N % D : Nat) : Rat) < 1 / 2 * (D : Rat) ↔ ((2 * (N % D) : Nat) : Rat) < (D : Rat) := by
      rw [Rat.natCast_mul]
      generalize ((N % D : Nat) : Rat) = R; generalize (D : Rat) = DD
      rw [show ((2 : Nat) : Rat) = 2 from rfl]; grind
    rw [this]; exact Rat.natCast_lt_natCast
  have e2 : 1 / 2 < ((N % D : Nat) : Rat) / (D : Rat) ↔ D < 2 * (N % D) := by
    rw [Rat.lt_div_iff hD']
    have : 1 / 2 * (D : Rat) < ((N % D : Nat) : Rat) ↔ (D : Rat) < ((2 * (N % D) : Nat) : Rat) := by
      rw [Rat.natCast_mul]
      generalize ((N % D : Nat) : Rat) = R; generalize (D : Rat) = DD
      rw [show ((2 : Nat) : Rat) = 2 from rfl]; grind
    rw [this]; exact Rat.natCast_lt_natCast
  have e3 : ((N % D : Nat) : Rat) / (D : Rat) = 0 ↔ N % D = 0 := by
    constructor
    · intro h
      have := congrArg (· * (D : Rat)) h
      simp only [Rat.div_mul_cancel (Rat.ne_of_gt hD'), Rat.zero_mul] at this
      exact_mod_cast this
    · intro h; rw [h]; simp [Rat.div_def]
  cases rm <;> simp only [e1, e2, e3]

theorem divRound_inexact (rm : RoundingMode) (neg : Bool) {N D : Nat} (hD : 0 < D) :
    (divRound rm neg N D).2 = decide (((divRound rm neg N D).1 : Rat) ≠ (N : Rat) / (D : Rat)) := by
  have hD' : (0 : Rat) < (D : Rat) := by exact_mod_cast hD
  have hs := natDiv_sub_floor (N := N) hD
  by_cases h : N % D = 0
  · have hm : (divRound rm neg N D).1 = N / D := by
      unfold divRound; cases rm <;> simp [h, hD]
    have hx : ((N / D : Nat) : Rat) = (N : Rat) / (D : Rat) := by
      rw [h, show ((0 : Nat) : Rat) = 0 from rfl, show (0 : Rat) / (D : Rat) = 0 by
        rw [Rat.div_def, Rat.zero_mul]] at hs
      generalize (N : Rat) / (D : Rat) = X at *; generalize ((N / D : Nat) : Rat) = T at *; grind
    rw [hm, hx]; simp [divRound, h]
  · have hr : (divRound rm neg N D).2 = true := by simp [divRound, h]
    rw [hr]; symm; simp only [decide_eq_true_eq]
    intro hm
    have lo : (0 : Rat) < ((N % D : Nat) : Rat) / (D : Rat) := by
      rw [Rat.lt_div_iff hD', Rat.zero_mul]; exact_mod_cast (show 0 < N % D by omega)
    have hi : ((N % D : Nat) : Rat) / (D : Rat) < 1 := by
      rw [Rat.div_lt_iff hD', Rat.one_mul]; exact_mod_cast Nat.mod_lt N hD
    rw [← hm] at hs
    rcases Nat.lt_or_ge (N / D) (divRound rm neg N D).1 with h1 | h1
    · have : ((N / D + 1 : Nat) : Rat) ≤ ((divRound rm neg N D).1 : Rat) := by exact_mod_cast h1
      rw [Rat.natCast_add] at this
      generalize ((divRound rm neg N D).1 : Rat) = M at *; generalize ((N / D : Nat) : Rat) = T at *
      generalize ((N % D : Nat) : Rat) / (D : Rat) = X at *
      rw [show ((1 : Nat) : Rat) = 1 from rfl] at this; grind
    · have : ((divRound rm neg N D).1 : Rat) ≤ ((N / D : Nat) : Rat) := by exact_mod_cast h1
      generalize ((divRound rm neg N D).1 : Rat) = M at *; generalize ((N / D : Nat) : Rat) = T at *
      generalize ((N % D : Nat) : Rat) / (D : Rat) = X at *; grind

/-! ## `log2Q` is the binade -/

theorem natDiv_bounds_log2 {n d : Nat} (hn : n ≠ 0) (hd : 0 < d) :
    (2 : Rat) ^ ((Nat.log2 n : Int) - Nat.log2 d - 1) < (n : Rat) / (d : Rat) ∧
      (n : Rat) / (d : Rat) < (2 : Rat) ^ ((Nat.log2 n : Int) - Nat.log2 d + 1) := by
  have hd' : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  have had : (n : Rat) / (d : Rat) * (d : Rat) = (n : Rat) := Rat.div_mul_cancel (Rat.ne_of_gt hd')
  obtain ⟨n1, n2⟩ := natCast_bounds_log2 hn
  obtain ⟨d1, d2⟩ := natCast_bounds_log2 (n := d) (by omega)
  generalize Nat.log2 n = ln at n1 n2 ⊢
  generalize Nat.log2 d = ld at d1 d2 ⊢
  constructor
  · apply Rat.lt_of_mul_lt_mul_right (c := (d : Rat)) _ (Rat.le_of_lt hd')
    rw [had]
    have : (2 : Rat) ^ ((ln : Int) - ld - 1) * (d : Rat) < 2 ^ ((ln : Int) - ld - 1) * 2 ^ ((ld : Int) + 1) :=
      Rat.mul_lt_mul_of_pos_left d2 (two_zpow_pos _)
    rw [← two_zpow_add, show (ln : Int) - ld - 1 + (ld + 1) = ln by omega] at this
    exact Std.lt_of_lt_of_le this n1
  · apply Rat.lt_of_mul_lt_mul_right (c := (d : Rat)) _ (Rat.le_of_lt hd')
    rw [had]
    have : (2 : Rat) ^ ((ln : Int) - ld + 1) * 2 ^ (ld : Int) ≤ 2 ^ ((ln : Int) - ld + 1) * (d : Rat) :=
      Rat.mul_le_mul_of_nonneg_left d1 (Rat.le_of_lt (two_zpow_pos _))
    rw [← two_zpow_add, show (ln : Int) - ld + 1 + ld = ln + 1 by omega] at this
    exact Std.lt_of_lt_of_le n2 this

theorem le_mul_two_zpow {x : Rat} {A : Int} (h : (2 : Rat) ^ A ≤ x) (k : Int) :
    (2 : Rat) ^ (A + k) ≤ x * (2 : Rat) ^ k := by
  rw [two_zpow_add]; exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (two_zpow_pos k))

theorem mul_two_zpow_lt {x : Rat} {A : Int} (h : x < (2 : Rat) ^ A) (k : Int) :
    x * (2 : Rat) ^ k < (2 : Rat) ^ (A + k) := by
  rw [two_zpow_add]; exact Rat.mul_lt_mul_of_pos_right h (two_zpow_pos k)

theorem log2Q_eq {n d : Nat} (hn : n ≠ 0) (hd : 0 < d) (k : Int) :
    log2Q n d k = Rat'.log2 ((n : Rat) / (d : Rat) * (2 : Rat) ^ k) := by
  obtain ⟨b1, b2⟩ := natDiv_bounds_log2 hn hd
  have hs := scale_val n d (-((Nat.log2 n : Int) - Nat.log2 d))
  have hD := scale_snd_pos (n := n) hd (-((Nat.log2 n : Int) - Nat.log2 d))
  have hD' : (0 : Rat) < ((scale n d (-((Nat.log2 n : Int) - Nat.log2 d))).2 : Rat) := by exact_mod_cast hD
  unfold log2Q
  simp only
  generalize (Nat.log2 n : Int) - Nat.log2 d = l at *
  generalize (n : Rat) / (d : Rat) = x at *
  generalize scale n d (-l) = ND at *
  obtain ⟨N, D⟩ := ND
  simp only at hs hD hD' ⊢
  symm
  split
  · rename_i h
    -- `x · 2^(-l) ≥ 1`, so `x ≥ 2^l`
    have h1 : (1 : Rat) ≤ (N : Rat) / (D : Rat) := by
      rw [le_div_iff_mul_le hD', Rat.one_mul]; exact_mod_cast h
    rw [hs] at h1
    have : (2 : Rat) ^ l ≤ x := by
      have := le_mul_two_zpow (A := 0) (by rw [Rat.zpow_zero]; exact h1) l
      rwa [Int.zero_add, Rat.mul_assoc, ← two_zpow_add, Int.add_left_neg, Rat.zpow_zero, Rat.mul_one] at this
    apply Rat'.log2_eq_of_bounds
    · exact le_mul_two_zpow this k
    · rw [show l + k + 1 = (l + 1) + k by omega]; exact mul_two_zpow_lt b2 k
  · rename_i h
    have h1 : (N : Rat) / (D : Rat) < 1 := by
      rw [Rat.div_lt_iff hD', Rat.one_mul]; exact_mod_cast (Nat.lt_of_not_le h)
    rw [hs] at h1
    have : x < (2 : Rat) ^ l := by
      have := mul_two_zpow_lt (A := 0) (by rw [Rat.zpow_zero]; exact h1) l
      rwa [Int.zero_add, Rat.mul_assoc, ← two_zpow_add, Int.add_left_neg, Rat.zpow_zero, Rat.mul_one] at this
    apply Rat'.log2_eq_of_bounds
    · exact le_mul_two_zpow (Rat.le_of_lt b1) k
    · rw [show l - 1 + k + 1 = l + k by omega]; exact mul_two_zpow_lt this k

/-! ## Main theorem -/

theorem scale_val_div (n d : Nat) (k Q : Int) :
    ((scale n d (k - Q)).1 : Rat) / ((scale n d (k - Q)).2 : Rat) =
      (n : Rat) / (d : Rat) * (2 : Rat) ^ k / (2 : Rat) ^ Q := by
  rw [scale_val, two_zpow_sub, Rat.div_def, Rat.div_def, Rat.div_def]
  simp only [Rat.mul_assoc]

theorem mul_two_zpow_eq_iff {m a : Rat} {Q : Int} : m * (2 : Rat) ^ Q = a ↔ m = a / (2 : Rat) ^ Q := by
  constructor
  · intro h; rw [← h, Rat.mul_div_cancel (two_zpow_ne_zero Q)]
  · intro h; rw [h, Rat.div_mul_cancel (two_zpow_ne_zero Q)]

theorem tinyQ_eq (f : Format) (rm : RoundingMode) (neg : Bool) {n d : Nat} (hn : n ≠ 0) (hd : 0 < d)
    (k : Int) (hp : 1 ≤ f.p) :
    tinyQ f rm neg n d k (log2Q n d k) = tinyOf f rm neg ((n : Rat) / (d : Rat) * (2 : Rat) ^ k) := by
  have ha : 0 < (n : Rat) / (d : Rat) * (2 : Rat) ^ k := by
    apply Rat.mul_pos _ (two_zpow_pos k)
    rw [Rat.lt_div_iff (by exact_mod_cast hd), Rat.zero_mul]; exact_mod_cast (show 0 < n by omega)
  have hE := log2Q_eq hn hd k
  unfold tinyQ tinyOf
  rw [← hE]
  generalize hx : (n : Rat) / (d : Rat) * (2 : Rat) ^ k = a at ha
  have hfb := fracBits_int f hp
  obtain ⟨l1, l2⟩ := Rat'.log2_spec ha
  rw [hx] at hE
  rw [← hE] at l1 l2
  split
  · rename_i hlt
    simp only
    have hq := scale_val_div n d k (log2Q n d k - f.fracBits)
    rw [hx] at hq
    rw [roundToInt_natDiv rm neg (scale_snd_pos hd _) |>.symm, hq]
    generalize roundToInt rm neg (a / (2 : Rat) ^ (log2Q n d k - f.fracBits)) = mu
    apply decide_eq_decide.mpr
    rw [← Rat.natCast_lt_natCast, ← two_zpow_natCast, Int.toNat_of_nonneg (by omega), two_zpow_sub,
      lt_div_two_zpow_iff]
  · rename_i hge
    symm; simp only [decide_eq_false_iff_not]
    apply Rat.not_lt.mpr
    have hy : (2 : Rat) ^ (f.fracBits : Int) ≤ a / (2 : Rat) ^ (log2Q n d k - f.fracBits) := by
      have := two_zpow_le_div (Q := log2Q n d k - f.fracBits) l1
      rwa [show log2Q n d k - (log2Q n d k - f.fracBits) = (f.fracBits : Int) by omega] at this
    rw [two_zpow_natCast] at hy
    have hfl : 2 ^ f.fracBits ≤ (a / (2 : Rat) ^ (log2Q n d k - f.fracBits)).floor.toNat := by
      have : ((2 ^ f.fracBits : Nat) : Int) ≤ (a / (2 : Rat) ^ (log2Q n d k - f.fracBits)).floor := by
        rw [Rat.le_floor_iff, Rat.intCast_natCast]; exact hy
      omega
    have hmu := Nat.le_trans hfl (floor_toNat_le_roundToInt rm neg _)
    have hmu' : ((2 ^ f.fracBits : Nat) : Rat) ≤
        ((roundToInt rm neg (a / (2 : Rat) ^ (log2Q n d k - f.fracBits)) : Nat) : Rat) := by
      exact_mod_cast hmu
    have := Rat.mul_le_mul_of_nonneg_right hmu' (Rat.le_of_lt (two_zpow_pos (log2Q n d k - f.fracBits)))
    rw [← two_zpow_natCast, ← two_zpow_add, show (f.fracBits : Int) + (log2Q n d k - f.fracBits) =
      log2Q n d k by omega] at this
    exact Rat.le_trans (two_zpow_le_two_zpow (by omega)) this

/-- The exact `Nat` rounder computes `round`. -/
theorem roundQ_eq_round (f : Format) (rm : RoundingMode) (neg : Bool) (n : Nat) {d : Nat}
    (hd : 0 < d) (k : Int) (hp : 1 ≤ f.p) :
    roundQ f rm neg n d k = round f rm (signed neg ((n : Rat) / (d : Rat) * (2 : Rat) ^ k)) := by
  by_cases hn : n = 0
  · subst hn
    have : signed neg (((0 : Nat) : Rat) / (d : Rat) * (2 : Rat) ^ k) = 0 := by
      cases neg <;> simp [signed, Rat.div_def]
    rw [this]; unfold roundQ round; simp
  have ha : 0 < (n : Rat) / (d : Rat) * (2 : Rat) ^ k := by
    apply Rat.mul_pos _ (two_zpow_pos k)
    rw [Rat.lt_div_iff (by exact_mod_cast hd), Rat.zero_mul]; exact_mod_cast (show 0 < n by omega)
  rw [round_signed f rm neg ha, ← tinyQ_eq f rm neg hn hd k hp, ← log2Q_eq hn hd k]
  unfold roundQ
  simp only [hn, ite_false]
  have hq := scale_val_div n d k (f.quantumExp (log2Q n d k))
  have hD := scale_snd_pos (n := n) hd (k - f.quantumExp (log2Q n d k))
  rw [← hq, roundToInt_natDiv rm neg hD]
  have hi := divRound_inexact rm neg (N := (scale n d (k - f.quantumExp (log2Q n d k))).1) hD
  rw [hq] at hi
  have : decide (((divRound rm neg (scale n d (k - f.quantumExp (log2Q n d k))).1
        (scale n d (k - f.quantumExp (log2Q n d k))).2).1 : Rat) * (2 : Rat) ^ f.quantumExp (log2Q n d k) ≠
      (n : Rat) / (d : Rat) * (2 : Rat) ^ k) =
      (divRound rm neg (scale n d (k - f.quantumExp (log2Q n d k))).1
        (scale n d (k - f.quantumExp (log2Q n d k))).2).2 := by
    rw [hi]; simp only [ne_eq, mul_two_zpow_eq_iff]
  rw [this]

/-- `roundQ`, then encode. -/
theorem roundQBits_eq_roundBits (f : Format) (rm : RoundingMode) (neg : Bool) (n : Nat) {d : Nat}
    (hd : 0 < d) (k : Int) (hp : 1 ≤ f.p) :
    roundQBits f rm neg n d k = roundBits f rm (signed neg ((n : Rat) / (d : Rat) * (2 : Rat) ^ k)) := by
  unfold roundQBits roundBits; rw [roundQ_eq_round f rm neg n hd k hp]

end LitConv
end IEEEFloat
