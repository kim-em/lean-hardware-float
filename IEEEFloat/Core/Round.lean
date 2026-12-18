/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.BitFields

@[expose] public section

/-!
# Lean core's rounding is round-to-nearest-even

Core rounds a finite `(sign, mantissa, exponent)` with an `Accuracy` datum
(`roundWithAccuracy`): it shifts the mantissa right to the target exponent,
collecting a round bit and a sticky bit, rounds to nearest even, and shifts
once more if the rounding carried.  `pack` then overflows a too-large
exponent to infinity.

`Core.pack_roundWithAccuracy` proves that, for the exact value
`(-1)^neg · n/d · 2^k` (`n, d > 0`) given to core as the mantissa
`⌊n/d⌋` at exponent `k` with the accuracy of the fraction `(n mod d)/d`,
the packed result is this library's round-to-nearest-even result
`Ref.round f .nearestEven neg n d k` (equal to `IEEEFloat.round` of that
rational, `Ref.round_eq`), whenever `k` is at most the quantum exponent of
the value.  `Core.pack_round` is the exact case (`Float.Model`'s `round`,
which first lowers the exponent).
-/

namespace IEEEFloat
namespace Core

open Float.Model UnpackedFloat

/-! ## Round and sticky bits -/

/-- `em` is the integer part of `N / D` with the round and sticky bits of
its fraction `(N mod D) / D`. -/
def Describes (em : ExtendedMantissa) (N D : Nat) : Prop :=
  em.mantissa = N / D ∧ em.roundBit = decide (D ≤ 2 * (N % D)) ∧
    em.stickyBit = decide (N % D ≠ 0 ∧ 2 * (N % D) ≠ D)

theorem describes_shiftRightOne {em : ExtendedMantissa} {N D : Nat} (hD : 0 < D)
    (h : Describes em N D) : Describes em.shiftRightOne N (D * 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm : N % (D * 2) = N % D + D * (N / D % 2) := Nat.mod_mul
  have hr := Nat.mod_lt N hD
  have hq := Nat.mod_lt (N / D) (show 0 < 2 by decide)
  refine ⟨?_, ?_, ?_⟩
  · simp only [ExtendedMantissa.shiftRightOne, h1, Nat.div_div_eq_div_mul]
  · simp only [ExtendedMantissa.shiftRightOne, h1, hm]
    rcases Nat.mod_two_eq_zero_or_one (N / D) with h | h <;> simp [h] <;> lia
  · simp only [ExtendedMantissa.shiftRightOne, h2, h3, hm]
    rcases Nat.mod_two_eq_zero_or_one (N / D) with h | h <;> simp [h] <;>
      by_cases hz : N % D = 0 <;> simp [hz] <;> lia

theorem describes_shiftRight {em : ExtendedMantissa} {N D : Nat} (hD : 0 < D)
    (h : Describes em N D) (k : Nat) : Describes (em >>> k) N (D * 2 ^ k) := by
  induction k with
  | zero =>
    show Describes em N (D * 2 ^ 0)
    simpa using h
  | succ k ih =>
    show Describes (ExtendedMantissa.shiftRightOne (em >>> k)) N (D * 2 ^ (k + 1))
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact describes_shiftRightOne (Nat.mul_pos hD (Nat.two_pow_pos k)) ih

theorem describes_ofMantissaAndAccuracy {n d : Nat} (hd : 0 < d) :
    Describes (ExtendedMantissa.ofMantissaAndAccuracy (n / d) (accuracyOfFraction (n % d) d)) n d := by
  have hr := Nat.mod_lt n hd
  unfold accuracyOfFraction
  by_cases hz : n % d = 0
  · simp only [hz, ite_true]
    refine ⟨rfl, ?_, ?_⟩ <;> simp [ExtendedMantissa.ofMantissaAndAccuracy, hz] <;> lia
  · simp only [hz, ite_false]
    rcases Nat.lt_trichotomy (2 * (n % d)) d with h | h | h
    · have : compare (2 * (n % d)) d = .lt := Nat.compare_eq_lt.mpr h
      rw [this]; refine ⟨rfl, ?_, ?_⟩ <;> simp [ExtendedMantissa.ofMantissaAndAccuracy, hz] <;> lia
    · have : compare (2 * (n % d)) d = .eq := Nat.compare_eq_eq.mpr h
      rw [this]; refine ⟨rfl, ?_, ?_⟩ <;> simp [ExtendedMantissa.ofMantissaAndAccuracy, hz] <;> lia
    · have : compare (2 * (n % d)) d = .gt := Nat.compare_eq_gt.mpr h
      rw [this]; refine ⟨rfl, ?_, ?_⟩ <;> simp [ExtendedMantissa.ofMantissaAndAccuracy, hz] <;> lia

/-- Core's round-to-nearest-even of a described mantissa is `Ref.roundDiv`. -/
theorem roundedMantissa_eq {em : ExtendedMantissa} {N D : Nat} (hD : 0 < D) (h : Describes em N D)
    (neg : Bool) : em.roundedMantissa = (Ref.roundDiv .nearestEven neg N D).1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr := Nat.mod_lt N hD
  obtain ⟨m, rb, st⟩ := em
  simp only at h1 h2 h3
  subst h1 h2 h3
  unfold ExtendedMantissa.roundedMantissa ExtendedMantissa.accuracy Ref.roundDiv
  by_cases hz : N % D = 0
  · simp [hz, Accuracy.roundToNearestEven, Nat.pos_iff_ne_zero.mp hD]
  · rcases Nat.lt_trichotomy (2 * (N % D)) D with h | h | h
    · have a : decide (D ≤ 2 * (N % D)) = false := by simp; lia
      have b : decide (N % D ≠ 0 ∧ 2 * (N % D) ≠ D) = true := by simp; lia
      simp only [a, b, Accuracy.roundToNearestEven, h, ite_true]
    · have a : decide (D ≤ 2 * (N % D)) = true := by simp; lia
      have b : decide (N % D ≠ 0 ∧ 2 * (N % D) ≠ D) = false := by simp; lia
      simp only [a, b, Accuracy.roundToNearestEven]
      have : ¬ 2 * (N % D) < D := by lia
      have : ¬ D < 2 * (N % D) := by lia
      simp only [*]
      rcases Nat.mod_two_eq_zero_or_one (N / D) with e | e <;> simp [e]
    · have a : decide (D ≤ 2 * (N % D)) = true := by simp; lia
      have b : decide (N % D ≠ 0 ∧ 2 * (N % D) ≠ D) = true := by simp; lia
      have : ¬ 2 * (N % D) < D := by lia
      simp only [a, b, Accuracy.roundToNearestEven, h, ite_true, this, ite_false]

/-! ## Exponents -/

variable {f : Format} [hf : f.IsWF]

open RatPow

/-- `pack` of a finite core value at a quantum exponent of the format. -/
theorem pack_finite_eq (neg : Bool) {m : Nat} {Q : Int} (hm0 : 0 < m) (hm : m < 2 ^ f.p)
    (hQ : f.minQuantumExp ≤ Q) :
    (pack f.toCore (.finite (sgn neg) m Q hm0) : Bits f) =
      encode (if f.maxQuantumExp < Q then Value.inf neg
        else if m < 2 ^ f.fracBits then .finite neg 0 m
        else .finite neg (Q - (f.emin - f.fracBits) + 1).toNat (m - 2 ^ f.fracBits)) := by
  have hb := Grid.bias_eq hf.wf
  have hp := Grid.two_pow_p hf.wf
  have hQe : f.minQuantumExp = 1 - (f.bias : Int) - f.fracBits := rfl
  have hQx : f.maxQuantumExp = (f.bias : Int) - f.fracBits := rfl
  have hemin : f.emin = 1 - (f.bias : Int) := rfl
  have hmaxB : f.maxBExp = 2 ^ f.e - 1 := rfl
  rw [UnpackedFloat.pack]
  have hbias : f.toCore.exponentBias = f.bias := rfl
  rw [hbias]
  have hB : (((Q + f.bias + f.fracBits).toNat : Nat) : Int) = Q + f.bias + f.fracBits := by
    rw [Int.toNat_of_nonneg]; lia
  have hmB : f.toCore.mantissaBits = 1 + f.fracBits := rfl
  by_cases ho : f.maxQuantumExp < Q
  · rw [ite_eq_left ho, ite_eq_left (by simp only [Format.toCore_exponentBits, Format.toCore_mantissaBitsWithoutImplicit]; lia)]
    exact pack_infinity_eq neg
  · rw [ite_eq_right ho, ite_eq_right (by simp only [Format.toCore_exponentBits, Format.toCore_mantissaBitsWithoutImplicit]; lia)]
    have hBlt : (Q + f.bias + f.fracBits).toNat < 2 ^ f.e := by lia
    by_cases hs : m < 2 ^ f.fracBits
    · rw [ite_eq_right (by
          have := (Nat.log2_lt (Nat.pos_iff_ne_zero.mp hm0)).2 hs; rw [hmB]; lia), ite_eq_left hs]
      rw [encode_eq_encodeFields, encodeFields]; exact packComponents_eq neg (Nat.two_pow_pos _) hs
    · have hm' : m - 2 ^ f.fracBits < 2 ^ f.fracBits := by lia
      have hl : m.log2 = f.fracBits :=
        (Nat.log2_eq_iff (Nat.pos_iff_ne_zero.mp hm0)).2 ⟨by lia, by rw [Nat.pow_succ]; lia⟩
      rw [ite_eq_left (by rw [hmB]; lia), ite_eq_right hs]
      have e1 : (BitVec.ofNat f.toCore.mantissaBitsWithoutImplicit m) =
          BitVec.ofNat _ (m - 2 ^ f.fracBits) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Format.toCore_mantissaBitsWithoutImplicit, Nat.mod_eq_of_lt hm']
        rw [show m = (m - 2 ^ f.fracBits) + 2 ^ f.fracBits * 1 by lia, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hm']
        lia
      have e2 : (Q - (f.emin - f.fracBits) + 1).toNat = (Q + f.bias + f.fracBits).toNat := by lia
      rw [e1, e2, encode_eq_encodeFields, encodeFields]
      exact packComponents_eq neg hBlt hm'


/-- Core's target exponent for a total exponent `t` (the position of the
leading digit plus one) is the quantum exponent of the binade `t - 1`. -/
theorem targetExponent_eq (t : Int) : f.toCore.targetExponent t = f.quantumExp (t - 1) := by
  unfold Float.Model.Format.targetExponent Float.Model.Format.minExponent
    Float.Model.Format.mantissaBits Format.quantumExp Format.emin Format.bias
  have h1 : 1 ≤ 2 ^ (f.e - 1) := Nat.one_le_two_pow
  have h2 : (((2 ^ (f.e - 1) - 1 : Nat)) : Int) = ((2 ^ (f.e - 1) : Nat) : Int) - 1 := Int.ofNat_sub h1
  have h3 : ((2 ^ (f.e - 1) : Nat) : Int) = (2 : Int) ^ (f.e - 1) := Int.natCast_pow 2 _
  rw [h2, h3]
  show max (t - ((1 + f.fracBits : Nat) : Int)) (3 - 2 ^ (f.e - 1) - ((1 + f.fracBits : Nat) : Int)) = _
  lia

theorem totalExponent_zero (k : Int) : totalExponent 0 k = k + 1 := by
  unfold totalExponent; simp; lia

/-- The binade of `n/d · 2^k` (`n, d > 0`) and the integer part of `n / d`. -/
theorem log2_of_div {n d : Nat} (hn : 0 < n) (hd : 0 < d) (k : Int) (h : 0 < n / d) :
    Ref.log2 n d k = ((n / d).log2 : Int) + k := by
  rw [Ref.log2_eq n d k hn hd, floorLog2_eq_iff (by
    have := Ref.natDiv_pos hn hd; have := two_zpow_pos k
    exact Rat.mul_pos (by assumption) (by assumption))]
  have hdec := natDiv_decomp n d hd
  have hlt := mod_div_lt_one n d hd
  have hnn := mod_div_nonneg n d hd
  have hL1 : 2 ^ (n / d).log2 ≤ n / d := Nat.log2_self_le (by lia)
  have hL2 : n / d < 2 ^ ((n / d).log2 + 1) := Nat.lt_log2_self
  have r1 : ((2 ^ (n / d).log2 : Nat) : Rat) ≤ ((n / d : Nat) : Rat) := by exact_mod_cast hL1
  have r2 : ((n / d : Nat) : Rat) + 1 ≤ ((2 ^ ((n / d).log2 + 1) : Nat) : Rat) := by
    exact_mod_cast hL2
  rw [natCast_two_pow] at r1 r2
  have hk := two_zpow_pos k
  constructor
  · rw [two_zpow_add]
    apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt hk)
    rw [hdec]; grind
  · rw [show ((n / d).log2 : Int) + k + 1 = (((n / d).log2 + 1 : Nat) : Int) + k by lia, two_zpow_add]
    apply Rat.mul_lt_mul_of_pos_right _ hk
    rw [hdec]; grind

theorem log2_lt_of_div_zero {n d : Nat} (hn : 0 < n) (hd : 0 < d) (k : Int) (h : n / d = 0) :
    Ref.log2 n d k < k := by
  have ha : 0 < (n : Rat) / d * 2 ^ k :=
    Rat.mul_pos (Ref.natDiv_pos hn hd) (two_zpow_pos k)
  rw [Ref.log2_eq n d k hn hd]
  have hs := (floorLog2_spec ha).1
  have hlt : (n : Rat) / d < 1 := by
    have := natDiv_decomp n d hd; have := mod_div_lt_one n d hd; rw [h] at *; grind
  have : (n : Rat) / d * 2 ^ k < 2 ^ k := by
    have := Rat.mul_lt_mul_of_pos_right hlt (two_zpow_pos k); grind
  exact two_zpow_lt_iff.mp (Std.lt_of_le_of_lt hs this)

/-- Core's first target exponent is the quantum exponent of the value. -/
theorem target_first {n d : Nat} (hn : 0 < n) (hd : 0 < d) {k : Int}
    (hk : k ≤ f.quantumExp (Ref.log2 n d k)) :
    f.toCore.targetExponent (totalExponent (n / d) k) = f.quantumExp (Ref.log2 n d k) := by
  rw [targetExponent_eq]
  rcases Nat.eq_zero_or_pos (n / d) with h | h
  · rw [h, totalExponent_zero]
    have hl := log2_lt_of_div_zero hn hd k h
    have hfb := Grid.one_le_fracBits hf.wf
    unfold Format.quantumExp at *
    lia
  · rw [log2_of_div hn hd k h]
    unfold totalExponent
    congr 1; lia

theorem div_scale_eq {n d : Nat} (k Q : Int) (hk : k ≤ Q) :
    (n : Rat) / ((d * 2 ^ (Q - k).toNat : Nat) : Rat) = (n : Rat) / d * 2 ^ k / 2 ^ Q := by
  have e : (2 : Rat) ^ Q = 2 ^ k * ((2 ^ (Q - k).toNat : Nat) : Rat) := by
    rw [two_zpow_toNat (by lia), ← two_zpow_add]; congr 1; lia
  rw [e, Rat.natCast_mul]
  have h1 := two_zpow_ne_zero k
  generalize ((2 ^ (Q - k).toNat : Nat) : Rat) = P
  generalize (2 : Rat) ^ k = K at *
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_mul_rev]
  have hK := Rat.mul_inv_cancel K h1
  grind

/-- The integer part `t` of the value at its quantum exponent has at most `p`
bits, and at least `p` bits unless the quantum is the subnormal one. -/
theorem cell_bounds {n d : Nat} (hn : 0 < n) (hd : 0 < d) {k : Int}
    (hk : k ≤ f.quantumExp (Ref.log2 n d k)) :
    n / (d * 2 ^ (f.quantumExp (Ref.log2 n d k) - k).toNat) < 2 ^ f.p ∧
      (f.quantumExp (Ref.log2 n d k) ≠ f.minQuantumExp →
        2 ^ f.fracBits ≤ n / (d * 2 ^ (f.quantumExp (Ref.log2 n d k) - k).toNat)) := by
  have ha : 0 < (n : Rat) / d * 2 ^ k :=
    Rat.mul_pos (Ref.natDiv_pos hn hd) (two_zpow_pos k)
  have hs := floorLog2_spec ha
  rw [← Ref.log2_eq n d k hn hd] at hs
  generalize Ref.log2 n d k = E at hs hk ⊢
  generalize hQ : f.quantumExp E = Q at hk ⊢
  have hD : 0 < d * 2 ^ (Q - k).toNat := Nat.mul_pos hd (Nat.two_pow_pos _)
  have hdec := natDiv_decomp n _ hD
  have hlt := mod_div_lt_one n _ hD
  have hnn := mod_div_nonneg n _ hD
  rw [div_scale_eq k Q hk] at hdec
  generalize n / (d * 2 ^ (Q - k).toNat) = t at hdec ⊢
  generalize (n : Rat) / d * 2 ^ k = a at hs hdec ha
  have hfb := Grid.fracBits_add_one hf.wf
  have hQ2 := hQ
  unfold Format.quantumExp at hQ2
  constructor
  · have h1 : a / 2 ^ Q < 2 ^ ((E + 1) - Q) := by
      rw [Rat.div_lt_iff (two_zpow_pos Q), ← two_zpow_add]
      rw [show E + 1 - Q + Q = E + 1 by lia]; exact hs.2
    have h2 : (2 : Rat) ^ ((E + 1) - Q) ≤ 2 ^ ((f.p : Nat) : Int) := two_zpow_le (by lia)
    have : (t : Rat) < ((2 ^ f.p : Nat) : Rat) := by
      rw [natCast_two_pow]; grind
    exact_mod_cast this
  · intro hne
    have hE : f.emin ≤ E := by
      false_or_by_contra
      apply hne; rw [← hQ]; unfold Format.quantumExp Format.minQuantumExp; lia
    have h1 : (2 : Rat) ^ (E - Q) ≤ a / 2 ^ Q := by
      apply Rat.not_lt.mp; intro h
      rw [Rat.div_lt_iff (two_zpow_pos Q), ← two_zpow_add, show E - Q + Q = E by lia] at h
      exact absurd hs.1 (Rat.not_le.mpr h)
    rw [show E - Q = ((f.fracBits : Nat) : Int) by lia, two_zpow_natCast] at h1
    have : ((2 ^ f.fracBits : Nat) : Rat) < ((t + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add]; grind
    have := Rat.natCast_lt_natCast.mp this
    lia

theorem describes_exact (m : Nat) : Describes (ExtendedMantissa.ofMantissaAndAccuracy m .exact) m 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ExtendedMantissa.ofMantissaAndAccuracy, Nat.mod_one]

/-- Core's second shift, after rounding: a carry to `2^p` moves to the next
binade; otherwise nothing changes. -/
theorem second_shift {r : Nat} {Q : Int} (hr : r ≤ 2 ^ f.p) (hQ : f.minQuantumExp ≤ Q)
    (hn : Q ≠ f.minQuantumExp → 2 ^ f.fracBits ≤ r) :
    (shiftToTargetExponent f.toCore r Q .exact).1.mantissa = (if r = 2 ^ f.p then 2 ^ f.fracBits else r) ∧
      (shiftToTargetExponent f.toCore r Q .exact).2 = (if r = 2 ^ f.p then Q + 1 else Q) := by
  unfold shiftToTargetExponent shiftToExponent
  simp only
  rw [targetExponent_eq]
  have hd := describes_shiftRight (Nat.one_pos) (describes_exact r)
  have hp := Grid.two_pow_p hf.wf
  have hfb := Grid.fracBits_add_one hf.wf
  have hfb1 := Grid.one_le_fracBits hf.wf
  have hQe : f.minQuantumExp = f.emin - f.fracBits := rfl
  have htot : totalExponent r Q - 1 = (r.log2 : Int) + Q := by unfold totalExponent; lia
  rw [htot]
  by_cases h1 : r = 2 ^ f.p
  · have hl : r.log2 = f.fracBits + 1 := by rw [h1, Grid.p_eq hf.wf, Nat.log2_two_pow]
    have hs : (f.quantumExp ((r.log2 : Int) + Q) - Q).toNat = 1 := by
      unfold Format.quantumExp; rw [hl]; lia
    rw [hs, (hd 1).1, ite_eq_left h1, ite_eq_left h1]
    refine ⟨?_, by lia⟩
    rw [h1, hp]; simp
  · rw [ite_eq_right h1, ite_eq_right h1]
    have hs : (f.quantumExp ((r.log2 : Int) + Q) - Q).toNat = 0 := by
      unfold Format.quantumExp
      by_cases h2 : 2 ^ f.fracBits ≤ r
      · have hl : r.log2 = f.fracBits := by
          rcases Nat.eq_zero_or_pos r with h | h
          · lia
          · exact (Nat.log2_eq_iff (by lia)).2 ⟨h2, by rw [Nat.pow_succ]; lia⟩
        rw [hl]; lia
      · have hQ' : Q = f.minQuantumExp := by false_or_by_contra; rename_i h; exact h2 (hn h)
        have hl : r.log2 < f.fracBits := by
          rcases Nat.eq_zero_or_pos r with h | h
          · subst h; simp; lia
          · exact (Nat.log2_lt (by lia)).2 (by lia)
        lia
    rw [hs, (hd 0).1]
    simp

theorem scale_of_le (n d : Nat) {k Q : Int} (hk : k ≤ Q) :
    Ref.scale n d (k - Q) = (n, d * 2 ^ (Q - k).toNat) := by
  unfold Ref.scale
  by_cases h : 0 ≤ k - Q
  · rw [ite_eq_left h, show (k - Q).toNat = 0 by lia, show (Q - k).toNat = 0 by lia]; simp
  · rw [ite_eq_right h, show (-(k - Q)).toNat = (Q - k).toNat by lia]

/-- Core's final step: zero, or a finite value. -/
private def mkU (s : Sign) (m : Nat) (e : Int) : UnpackedFloat :=
  if h : m = 0 then .zero s else .finite s m e (Nat.pos_of_ne_zero h)

omit hf in
private theorem roundWithAccuracy_eq (spec : Float.Model.Format) (s : Sign) (m : Nat) (e : Int) (acc : Accuracy) :
    roundWithAccuracy spec s m e acc =
      mkU s (shiftToTargetExponent spec (shiftToTargetExponent spec m e acc).1.roundedMantissa
          (shiftToTargetExponent spec m e acc).2 .exact).1.mantissa
        (shiftToTargetExponent spec (shiftToTargetExponent spec m e acc).1.roundedMantissa
          (shiftToTargetExponent spec m e acc).2 .exact).2 := rfl

private theorem pack_mkU (neg : Bool) {m : Nat} {e : Int} (hm : m < 2 ^ f.p) (he : f.minQuantumExp ≤ e)
    (hz : m = 0 → e ≤ f.maxQuantumExp) :
    (pack f.toCore (mkU (sgn neg) m e) : Bits f) =
      encode (if f.maxQuantumExp < e then Value.inf neg
        else if m < 2 ^ f.fracBits then .finite neg 0 m
        else .finite neg (e - (f.emin - f.fracBits) + 1).toNat (m - 2 ^ f.fracBits)) := by
  unfold mkU
  split
  · rename_i h; subst h
    rw [pack_zero_eq, ite_eq_right (by have := hz rfl; lia), ite_eq_left (Nat.two_pow_pos _)]; rfl
  · exact pack_finite_eq neg _ hm he

theorem first_shift {n d : Nat} (hn : 0 < n) (hd : 0 < d) {k : Int}
    (hk : k ≤ f.quantumExp (Ref.log2 n d k)) :
    Describes (shiftToTargetExponent f.toCore (n / d) k (accuracyOfFraction (n % d) d)).1 n
        (d * 2 ^ (f.quantumExp (Ref.log2 n d k) - k).toNat) ∧
      (shiftToTargetExponent f.toCore (n / d) k (accuracyOfFraction (n % d) d)).2 =
        f.quantumExp (Ref.log2 n d k) := by
  unfold shiftToTargetExponent shiftToExponent
  simp only
  rw [target_first hn hd hk]
  exact ⟨describes_shiftRight hd (describes_ofMantissaAndAccuracy hd) _, by lia⟩

/-- **Core's rounding is round-to-nearest-even.**  The exact value
`(-1)^neg · n/d · 2^k`, given to core as the mantissa `⌊n/d⌋` at exponent `k`
with the accuracy of the fraction `(n mod d)/d`, packs to this library's
rounding of it, provided `k` is at most the quantum exponent of the value. -/
theorem pack_roundWithAccuracy (neg : Bool) {n d : Nat} (hn : 0 < n) (hd : 0 < d) {k : Int}
    (hk : k ≤ f.quantumExp (Ref.log2 n d k)) :
    (pack f.toCore (roundWithAccuracy f.toCore (sgn neg) (n / d) k (accuracyOfFraction (n % d) d))
      : Bits f) = encode (Ref.round f .nearestEven neg n d k).1 := by
  have hb := cell_bounds hn hd hk
  obtain ⟨hdesc, hQ1⟩ := first_shift hn hd hk
  have hn0 : n ≠ 0 := by lia
  rw [roundWithAccuracy_eq]
  simp only [Ref.round, hn0, ite_false]
  generalize shiftToTargetExponent f.toCore (n / d) k (accuracyOfFraction (n % d) d) = P1 at hdesc hQ1 ⊢
  generalize hE : Ref.log2 n d k = E at hb hk hdesc hQ1 ⊢
  generalize hQ : f.quantumExp E = Q at hb hk hdesc hQ1 ⊢
  rw [scale_of_le n d hk]
  simp only
  rw [hQ1, roundedMantissa_eq (Nat.mul_pos hd (Nat.two_pow_pos _)) hdesc neg]
  have hQmin : f.minQuantumExp ≤ Q := by rw [← hQ]; exact Grid.minQuantumExp_le E
  have hrd := Ref.roundDiv_fst_cases .nearestEven neg n (d * 2 ^ (Q - k).toNat)
  generalize Ref.roundDiv .nearestEven neg n (d * 2 ^ (Q - k).toNat) = R at hrd ⊢
  obtain ⟨r, ix⟩ := R
  simp only at hrd ⊢
  generalize n / (d * 2 ^ (Q - k).toNat) = t at hb hrd
  have hr1 : r ≤ 2 ^ f.p := by lia
  have hr2 : Q ≠ f.minQuantumExp → 2 ^ f.fracBits ≤ r := fun h => by have := hb.2 h; lia
  obtain ⟨hm, he⟩ := second_shift hr1 hQmin hr2
  have hp := Grid.two_pow_p hf.wf
  have hfb := Nat.two_pow_pos f.fracBits
  have hmm := Grid.minQuantumExp_le_maxQuantumExp hf.wf
  rw [pack_mkU neg (by rw [hm]; split <;> lia) (by rw [he]; split <;> lia) (by
      rw [hm, he]; intro h0
      have hr0 : r = 0 := by split at h0 <;> lia
      have : Q = f.minQuantumExp := by false_or_by_contra; rename_i h; have := hr2 h; lia
      split <;> lia), hm, he]
  by_cases hc : r = 2 ^ f.p
  · simp only [hc, ite_true]
    (repeat' split) <;> rfl
  · simp only [hc, ite_false]
    (repeat' split) <;> rfl

theorem accuracyOfFraction_zero (d : Nat) : accuracyOfFraction 0 d = .exact := rfl

theorem rat_shift (m sh : Nat) (e : Int) :
    (((m <<< sh : Nat) : Rat) / ((1 : Nat) : Rat)) * 2 ^ (e - (sh : Int)) = (m : Rat) / ((1 : Nat) : Rat) * 2 ^ e := by
  rw [Nat.shiftLeft_eq, Rat.natCast_mul, natCast_two_pow]
  have : (2 : Rat) ^ ((sh : Nat) : Int) * 2 ^ (e - (sh : Int)) = 2 ^ e := by
    rw [← two_zpow_add]; congr 1; lia
  grind

/-- `UnpackedFloat.round`, core's rounding of an exact `±m · 2^e`, is
round-to-nearest-even. -/
theorem pack_round (neg : Bool) {m : Nat} (hm : 0 < m) (e : Int) :
    (pack f.toCore (UnpackedFloat.round f.toCore (sgn neg) m e) : Bits f) =
      encode (Ref.round f .nearestEven neg m 1 e).1 := by
  unfold UnpackedFloat.round decreaseExponent
  simp only
  generalize hsh : (e - f.toCore.targetExponent (totalExponent m e)).toNat = sh
  have hT : f.toCore.targetExponent (totalExponent m e) = f.quantumExp (Ref.log2 m 1 e) := by
    rw [targetExponent_eq, log2_of_div hm Nat.one_pos e (by simpa using hm)]
    unfold totalExponent; simp only [Nat.div_one]; congr 1; lia
  have hpos : 0 < m <<< sh := by rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hm (Nat.two_pow_pos _)
  have hl : Ref.log2 (m <<< sh) 1 (e - sh) = Ref.log2 m 1 e := by
    rw [Ref.log2_eq _ _ _ hpos Nat.one_pos, Ref.log2_eq _ _ _ hm Nat.one_pos]
    exact congrArg floorLog2 (rat_shift m sh e)
  have hk : e - (sh : Int) ≤ f.quantumExp (Ref.log2 (m <<< sh) 1 (e - sh)) := by
    rw [hl, ← hT]; lia
  have h := pack_roundWithAccuracy (f := f) neg hpos Nat.one_pos hk
  rw [Nat.div_one, Nat.mod_one, accuracyOfFraction_zero] at h
  rw [h, Ref.round_eq _ _ _ _ _ _ Nat.one_pos, Ref.round_eq _ _ _ _ _ _ Nat.one_pos, Rat.mul_assoc,
    Rat.mul_assoc, rat_shift]

/-- `UnpackedFloat.normalize` of an exact `N · 2^e` is this library's finite
result in round-to-nearest-even, with zero sign `zs` for `N = 0`. -/
theorem pack_normalize (N e : Int) (zs : Bool) :
    (pack f.toCore (normalize f.toCore N e (sgn zs)) : Bits f) =
      (Spec.finite f .nearestEven ((N : Rat) * 2 ^ e) zs).1 := by
  rw [← Ref.finiteInt_eq]
  unfold normalize Ref.finiteInt
  rcases Int.lt_trichotomy N 0 with h | h | h
  · have : compare N 0 = .lt := Int.compare_eq_lt.mpr h
    rw [this, ite_eq_right (by lia)]
    have hp : 0 < (-N).toNat := by lia
    rw [show (Sign.negative) = sgn true from rfl, pack_round true hp e]
    simp only [Ref.roundBits, decide_eq_true h, show (-N).toNat = N.natAbs by lia]; rfl
  · subst h
    rw [show compare (0 : Int) 0 = .eq from rfl, ite_eq_left rfl]
    exact pack_zero_eq zs
  · have : compare N 0 = .gt := Int.compare_eq_gt.mpr h
    rw [this, ite_eq_right (by lia)]
    have hp : 0 < N.toNat := by lia
    rw [show (Sign.positive) = sgn false from rfl, pack_round false hp e]
    simp only [Ref.roundBits, decide_eq_false (show ¬ N < 0 by lia), show N.toNat = N.natAbs by lia]; rfl

end Core
end IEEEFloat