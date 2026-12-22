/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.RoundIntegral
public import IEEEFloat.Theory.ToInt

@[expose] public section

/-!
# Rounding to an integral value: characterization

The facts IEEE 754-2019 §5.9 states of `roundToIntegral…`, proved of
`Spec.roundIntegral P f rm exact` for every policy that does not flush the
operand and whose NaN rules are lawful, on every format with
`fracBits ≤ bias` (every named format):

* `roundIntegral_finite`: a finite operand gives the integer `roundInt f rm`
  rounds its value to, with no flag but inexact, and inexact exactly when
  `exact` is set and the value changed (§5.9, §7.6);
* `roundIntegral_of_integral`: an integral operand (zeros included) is
  returned unchanged, with no flags;
* `roundIntegral_of_isInf`: an infinity is returned unchanged;
* `roundIntegral_sign`: a nonzero operand's result has its sign, and a zero
  result has the operand's sign (§6.3);
* `roundIntegral_toIntRound?`: where the conversion to an integer is
  defined, the result is that integer.
-/

namespace IEEEFloat
namespace Spec

open Fast

variable {f : Format}

/-- Rounding a representable rational gives it exactly, with no flags. -/
theorem finite_of_representable (hf : f.WF) (rm : RoundingMode) {q : Rat} (h : Representable f q)
    (s : Bool) : (decode (Spec.finite f rm q s).1).toRat? = some q ∧ (Spec.finite f rm q s).2 = {} := by
  unfold Spec.finite
  split
  · rename_i hq
    subst hq
    refine ⟨?_, rfl⟩
    have hv : (Value.zero s : Value f).Valid := by
      have := hf.1
      have h1 : 0 < f.maxBExp := by
        unfold Format.maxBExp; have := Nat.one_lt_two_pow (n := f.e) (by lia); lia
      exact ⟨h1, Nat.two_pow_pos _⟩
    rw [decode_encode hv]
    simp [Value.zero, Value.toRat?, Value.sig]
  · rename_i hq
    obtain ⟨be, m, h1, h2, h3, h4⟩ := round_of_representable hf rm h hq
    rw [roundBits_def]
    generalize hR : round f rm q = R at h1 h3 h4
    obtain ⟨R1, R2⟩ := R
    simp only at h1 h3 h4 ⊢
    refine ⟨?_, h4⟩
    rw [h1, decode_encode h2, ← h1, h3]

variable (P : Policy) (hf : f.WF) (hpe : f.fracBits ≤ f.bias) (hfl : P.flushInput f = none)
  (hN : P.nan.Lawful)
include hf hpe hfl hN

omit hf hpe in
theorem roundIntegral_eq_core (rm : RoundingMode) (exact : Bool) (a : Bits f) (ha : a.isNaN = false) :
    roundIntegral P f rm exact a = roundIntegralCore f rm exact a := by
  unfold roundIntegral Policy.unpack1
  rw [hfl]
  dsimp only
  rw [hN.nan1_none a ha]

/-- **A finite operand rounds to `roundInt`**: the result is the integer
`roundInt f rm` gives, and the only flag is inexact, raised exactly when
`exact` is set and the value changed. -/
theorem roundIntegral_finite (rm : RoundingMode) (exact : Bool) (a : Bits f) (ha : a.isFinite = true) :
    (roundIntegral P f rm exact a).1.toRat? = some (roundInt f rm (decode a) : Rat) ∧
      (roundIntegral P f rm exact a).2 =
        { precision := exact && decide ((roundInt f rm (decode a) : Rat) ≠ (decode a).rat) } := by
  have hm : a.bexp ≠ f.maxBExp := (Bits.isFinite_iff a).1 ha
  have hnan : a.isNaN = false := by
    unfold Bits.isNaN; unfold Bits.isFinite at ha
    generalize decode a = v at ha; cases v <;> simp_all [Value.isNaN, Value.isFinite]
  rw [roundIntegral_eq_core P hfl hN rm exact a hnan]
  have hrep := roundInt_representable hf hpe rm a hm
  unfold roundIntegralCore
  unfold Bits.isFinite at ha
  revert hrep
  generalize decode a = v at ha
  cases v with
  | finite s be m =>
    intro hrep
    dsimp only
    obtain ⟨h1, h2⟩ := finite_of_representable hf rm hrep s
    exact ⟨h1, by rw [h2, Flags.empty_or]⟩
  | inf => simp [Value.isFinite] at ha
  | nan => simp [Value.isFinite] at ha

omit hf hpe in
/-- An infinity is returned unchanged, with no flags. -/
theorem roundIntegral_of_isInf (rm : RoundingMode) (exact : Bool) (a : Bits f) (ha : a.isInf = true) :
    roundIntegral P f rm exact a = (a, {}) := by
  have hnan : a.isNaN = false := by
    unfold Bits.isNaN; unfold Bits.isInf at ha
    generalize decode a = v at ha; cases v <;> simp_all [Value.isNaN, Value.isInf]
  rw [roundIntegral_eq_core P hfl hN rm exact a hnan]
  unfold roundIntegralCore
  unfold Bits.isInf at ha
  generalize decode a = v at ha
  cases v <;> simp_all [Value.isInf]

omit hpe in
/-- **An integral operand is returned unchanged**, with no flags (zeros
keep their sign). -/
theorem roundIntegral_of_integral (rm : RoundingMode) (exact : Bool) (a : Bits f)
    (ha : a.isFinite = true) {n : Int} (hn : (decode a).rat = n) :
    roundIntegral P f rm exact a = (a, {}) := by
  have hm : a.bexp ≠ f.maxBExp := (Bits.isFinite_iff a).1 ha
  have hnan : a.isNaN = false := by
    unfold Bits.isNaN; unfold Bits.isFinite at ha
    generalize decode a = v at ha; cases v <;> simp_all [Value.isNaN, Value.isFinite]
  rw [roundIntegral_eq_core P hfl hN rm exact a hnan]
  have hfin : (decode a).isFinite = true := ha
  have hint : Ref.isIntI f (decode a) = true := by
    rw [← Ref.isIntI_iff f .towardZero, Ref.roundIntI_eq]
    show ((truncate f (decode a) : Int) : Rat) = _
    rw [truncate_of_rat_eq_int hn, hn]
  have hI : (roundInt f rm (decode a) : Rat) = (decode a).rat := by
    rw [← Ref.roundIntI_eq]; exact (Ref.isIntI_iff f rm (decode a)).2 hint
  unfold roundIntegralCore
  have hd : decode a = decode a := rfl
  revert hd
  generalize hv : decode a = v at hfin
  cases v with
  | inf => simp [Value.isFinite] at hfin
  | nan => simp [Value.isFinite] at hfin
  | finite s be m =>
    intro _
    dsimp only
    rw [← hv, hI]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false]
    unfold Spec.finite
    by_cases h0 : (decode a).rat = 0
    · rw [ite_eq_left h0]
      have hs : (Value.finite s be m : Value f).sig = 0 := by
        refine Classical.byContradiction fun hc => ?_
        exact value_rat_ne_zero s be m hc (by rw [← hv]; exact h0)
      have hbe : be = 0 := by
        refine Classical.byContradiction fun hc => ?_
        simp [Value.sig, hc] at hs
      have hm0 : m = 0 := by simpa [Value.sig, hbe] using hs
      have : encode (Value.zero s : Value f) = a := by
        rw [show (Value.zero s : Value f) = decode a by rw [hv, hbe, hm0]; rfl, encode_decode]
      rw [this]; rfl
    · rw [ite_eq_right h0, roundBits_rat hf rm a (by rw [hv]; exact hfin) h0]
      simp [Flags.or_empty]

/-- **The result keeps the operand's sign**, zeros included (IEEE 754-2019
§6.3: `roundToIntegral` of a value in `(-1, 0)` is `-0`). -/
theorem roundIntegral_sign (rm : RoundingMode) (exact : Bool) (a : Bits f) (ha : a.isFinite = true) :
    (roundIntegral P f rm exact a).1.sign = a.sign := by
  have hm : a.bexp ≠ f.maxBExp := (Bits.isFinite_iff a).1 ha
  have hnan : a.isNaN = false := by
    unfold Bits.isNaN; unfold Bits.isFinite at ha
    generalize decode a = v at ha; cases v <;> simp_all [Value.isNaN, Value.isFinite]
  rw [roundIntegral_eq_core P hfl hN rm exact a hnan]
  have hrep := roundInt_representable hf hpe rm a hm
  have hsa := Ref.decode_sign a
  have hpos := roundInt_nonneg (f := f) rm (v := decode a)
  have hneg := roundInt_nonpos (f := f) rm (v := decode a)
  unfold roundIntegralCore
  unfold Bits.isFinite at ha
  revert hrep hsa hpos hneg
  generalize decode a = v at ha
  cases v with
  | inf => simp [Value.isFinite] at ha
  | nan => simp [Value.isFinite] at ha
  | finite s be m =>
    intro hrep hsa hpos hneg
    dsimp only
    rw [← hsa]
    unfold Spec.finite
    split
    · rw [← Ref.decode_sign, decode_encode]; · rfl
      have := hf.1
      have h1 : 0 < f.maxBExp := by
        unfold Format.maxBExp; have := Nat.one_lt_two_pow (n := f.e) (by lia); lia
      exact ⟨h1, Nat.two_pow_pos _⟩
    · rename_i hq
      obtain ⟨be', m', h1, h2, -, -⟩ := round_of_representable hf rm hrep hq
      rw [roundBits_def]
      generalize hR : round f rm _ = R at h1
      obtain ⟨R1, R2⟩ := R
      simp only at h1 ⊢
      rw [← Ref.decode_sign, h1, decode_encode h2]
      show decide _ = s
      have hq' : roundInt f rm (Value.finite s be m : Value f) ≠ 0 := by
        intro h; apply hq; rw [h]; rfl
      cases s
      · have := hpos rfl
        simp only [decide_eq_false_iff_not, Rat.not_lt]
        exact_mod_cast this
      · have := hneg rfl
        simp only [decide_eq_true_eq]
        have : roundInt f rm (Value.finite true be m : Value f) < 0 := by lia
        exact_mod_cast this

/-- **Agreement with the conversion to integers**: where `toIntRound?`
gives an integer, the result is that integer. -/
theorem roundIntegral_toIntRound? (rm : RoundingMode) (exact : Bool) (lo hi : Int) (a : Bits f)
    {t : Int} (h : Spec.toIntRound? f rm lo hi a = some t) :
    (roundIntegral P f rm exact a).1.toRat? = some (t : Rat) := by
  obtain ⟨ha, ht, -⟩ := (toIntRound?_eq_some_iff rm lo hi a t).1 h
  rw [(roundIntegral_finite P hf hpe hfl hN rm exact a ha).1, ht]

end Spec
end IEEEFloat
