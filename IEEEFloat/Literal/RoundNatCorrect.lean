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

open RatPow
namespace LitConv

theorem le_div_iff_mul_le {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h; apply Rat.not_lt.mp; intro h'
    exact absurd h (Rat.not_le.mpr ((Rat.div_lt_iff hc).mpr h'))
  · intro h; apply Rat.not_lt.mp; intro h'
    exact absurd h (Rat.not_le.mpr ((Rat.div_lt_iff hc).mp h'))

theorem floor_toNat_natDiv {N D : Nat} (hD : 0 < D) : ((N : Rat) / (D : Rat)).floor.toNat = N / D := by
  have hD' : (0 : Rat) < (D : Rat) := by exact_mod_cast hD
  have e : ((N : Rat) / (D : Rat)).floor = ((N / D : Nat) : Int) := by
    apply Int.le_antisymm
    · have : ((N : Rat) / (D : Rat)).floor < ((N / D : Nat) : Int) + 1 := by
        rw [Rat.floor_lt_iff, Rat.div_lt_iff hD']
        have h : N < (N / D + 1) * D := by
          have := Nat.div_add_mod N D; have := Nat.mod_lt N hD
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; lia
        have : (N : Rat) < (((N / D + 1) * D : Nat) : Rat) := by exact_mod_cast h
        rw [Rat.natCast_mul, Rat.natCast_add] at this
        rw [Rat.intCast_add, Rat.intCast_natCast]; exact this
      lia
    · rw [Rat.le_floor_iff, Rat.intCast_natCast, le_div_iff_mul_le hD']
      have : (((N / D) * D : Nat) : Rat) ≤ (N : Rat) := by exact_mod_cast Nat.div_mul_le_self N D
      rwa [Rat.natCast_mul] at this
  rw [e]; rfl

/-! ## Main theorem -/

theorem mul_two_zpow_eq_iff {m a : Rat} {Q : Int} : m * (2 : Rat) ^ Q = a ↔ m = a / (2 : Rat) ^ Q := by
  constructor
  · intro h; rw [← h, Rat.mul_div_cancel (two_zpow_ne_zero Q)]
  · intro h; rw [h, Rat.div_mul_cancel (two_zpow_ne_zero Q)]

private theorem tinyQ_eq (f : Format) (rm : RoundingMode) (neg : Bool) {n d : Nat} (hn : n ≠ 0) (hd : 0 < d)
    (k : Int) (hp : 1 ≤ f.p) :
    tinyQ f rm neg n d k (Ref.log2 n d k) = tinyOf f rm neg ((n : Rat) / (d : Rat) * (2 : Rat) ^ k) := by
  have ha : 0 < (n : Rat) / (d : Rat) * (2 : Rat) ^ k := by
    apply Rat.mul_pos _ (two_zpow_pos k)
    rw [Rat.lt_div_iff (by exact_mod_cast hd), Rat.zero_mul]; exact_mod_cast (show 0 < n by lia)
  have hE := Ref.log2_eq n d k (Nat.pos_of_ne_zero hn) hd
  unfold tinyQ tinyOf
  rw [← hE]
  generalize hx : (n : Rat) / (d : Rat) * (2 : Rat) ^ k = a at ha
  have hfb := fracBits_int f hp
  obtain ⟨l1, l2⟩ := floorLog2_spec ha
  rw [hx] at hE
  rw [← hE] at l1 l2
  split
  · rename_i hlt
    simp only
    have hq := (Ref.quot_eq_scale n d k (Ref.log2 n d k - f.fracBits) hd).symm
    rw [hx] at hq
    rw [Ref.roundDiv_fst rm neg _ _ (Ref.scale_den_pos n d _ hd), hq]
    generalize roundToInt rm neg (a / (2 : Rat) ^ (Ref.log2 n d k - f.fracBits)) = mu
    apply decide_eq_decide.mpr
    rw [← Rat.natCast_lt_natCast, ← two_zpow_natCast, Int.toNat_of_nonneg (by lia), two_zpow_sub,
      lt_div_two_zpow_iff]
  · rename_i hge
    symm; simp only [decide_eq_false_iff_not]
    apply Rat.not_lt.mpr
    have hy : (2 : Rat) ^ (f.fracBits : Int) ≤ a / (2 : Rat) ^ (Ref.log2 n d k - f.fracBits) := by
      have := two_zpow_le_div (Q := Ref.log2 n d k - f.fracBits) l1
      rwa [show Ref.log2 n d k - (Ref.log2 n d k - f.fracBits) = (f.fracBits : Int) by lia] at this
    rw [two_zpow_natCast] at hy
    have hfl : 2 ^ f.fracBits ≤ (a / (2 : Rat) ^ (Ref.log2 n d k - f.fracBits)).floor.toNat := by
      have : ((2 ^ f.fracBits : Nat) : Int) ≤ (a / (2 : Rat) ^ (Ref.log2 n d k - f.fracBits)).floor := by
        rw [Rat.le_floor_iff, Rat.intCast_natCast]; exact hy
      lia
    have hmu := Nat.le_trans hfl (floor_toNat_le_roundToInt rm neg _)
    have hmu' : ((2 ^ f.fracBits : Nat) : Rat) ≤
        ((roundToInt rm neg (a / (2 : Rat) ^ (Ref.log2 n d k - f.fracBits)) : Nat) : Rat) := by
      exact_mod_cast hmu
    have := Rat.mul_le_mul_of_nonneg_right hmu' (Rat.le_of_lt (two_zpow_pos (Ref.log2 n d k - f.fracBits)))
    rw [← two_zpow_natCast, ← two_zpow_add, show (f.fracBits : Int) + (Ref.log2 n d k - f.fracBits) =
      Ref.log2 n d k by lia] at this
    exact Rat.le_trans (two_zpow_le_two_zpow (by lia)) this

/-- The exact `Nat` rounder computes `round`. -/
theorem roundQ_eq_round (f : Format) (rm : RoundingMode) (neg : Bool) (n : Nat) {d : Nat}
    (hd : 0 < d) (k : Int) (hp : 1 ≤ f.p) :
    roundQ f rm neg n d k = round f rm (signed neg ((n : Rat) / (d : Rat) * (2 : Rat) ^ k)) := by
  by_cases hn : n = 0
  · subst hn
    have : signed neg (((0 : Nat) : Rat) / (d : Rat) * (2 : Rat) ^ k) = 0 := by
      cases neg <;> simp [signed, Rat.div_def]
    rw [this]; unfold roundQ round roundWith; simp
  have ha : 0 < (n : Rat) / (d : Rat) * (2 : Rat) ^ k := by
    apply Rat.mul_pos _ (two_zpow_pos k)
    rw [Rat.lt_div_iff (by exact_mod_cast hd), Rat.zero_mul]; exact_mod_cast (show 0 < n by lia)
  rw [round_signed f rm neg ha, ← tinyQ_eq f rm neg hn hd k hp, ← Ref.log2_eq n d k (Nat.pos_of_ne_zero hn) hd]
  unfold roundQ
  simp only [hn, ite_false]
  have hq := (Ref.quot_eq_scale n d k (f.quantumExp (Ref.log2 n d k)) hd).symm
  have hD := Ref.scale_den_pos n d (k - f.quantumExp (Ref.log2 n d k)) hd
  rw [← hq, ← Ref.roundDiv_fst rm neg _ _ hD]
  have hi := Ref.roundDiv_snd rm neg (Ref.scale n d (k - f.quantumExp (Ref.log2 n d k))).1 _ hD
  rw [hq] at hi
  have : decide (((Ref.roundDiv rm neg (Ref.scale n d (k - f.quantumExp (Ref.log2 n d k))).1
        (Ref.scale n d (k - f.quantumExp (Ref.log2 n d k))).2).1 : Rat) * (2 : Rat) ^ f.quantumExp (Ref.log2 n d k) ≠
      (n : Rat) / (d : Rat) * (2 : Rat) ^ k) =
      (Ref.roundDiv rm neg (Ref.scale n d (k - f.quantumExp (Ref.log2 n d k))).1
        (Ref.scale n d (k - f.quantumExp (Ref.log2 n d k))).2).2 := by
    rw [hi]; simp only [ne_eq, mul_two_zpow_eq_iff]
  rw [this]

/-- `roundQ`, then encode. -/
theorem roundQBits_eq_roundBits (f : Format) (rm : RoundingMode) (neg : Bool) (n : Nat) {d : Nat}
    (hd : 0 < d) (k : Int) (hp : 1 ≤ f.p) :
    roundQBits f rm neg n d k = roundBits f rm (signed neg ((n : Rat) / (d : Rat) * (2 : Rat) ^ k)) := by
  unfold roundQBits; rw [roundBits_def]; rw [roundQ_eq_round f rm neg n hd k hp]

end LitConv
end IEEEFloat
