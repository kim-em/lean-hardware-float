/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Characterisation
public import IEEEFloat.Theory.Tininess

@[expose] public section

/-!
# Overflow of integer-to-float conversion, round to nearest even

Under round to nearest even an integer `n` converts to a finite value exactly
when `|n|` is below the format's overflow threshold
`Format.overflowThreshold = maxFinite + 2^(emax - p)` (the midpoint between
the largest finite value and `2^(emax+1)`, `overflowThreshold_eq`), and to
the infinity of its sign from there on (`ofInt_nearestEven_isFinite_iff`,
`ofInt_nearestEven_eq_inf`).  This holds under every policy without output
flushing (`Policy.flushOutput f = none`): the tininess rule and the
exact-tiny underflow choice change only flags.

For binary32 the threshold is `2^128 - 2^103`
(`binary32_overflowThreshold`), which is what makes `unsigned __int128` to
`float` overflow: `FLT_MAX = 2^128 - 2^104`, and `FLT_MAX + 1` still rounds
to `FLT_MAX`.
-/

namespace IEEEFloat

open Grid

variable {f : Format}

/-- Without output flushing, the value of `Policy.round` is that of `round`. -/
theorem Policy.round_fst_of_flushOutput (P : Policy) (hP : P.flushOutput f = none)
    (rm : RoundingMode) (q : Rat) : (P.round f rm q).1 = (IEEEFloat.round f rm q).1 := by
  unfold Policy.round
  rw [hP]
  simp only
  cases P.exactTinyUnderflow && P.isTiny f rm q <;> simp [roundWith_fst]

/-- `Spec.ofInt` is the encoding of `round` of the integer, or `+0`. -/
theorem ofInt_fst_eq (P : Policy) (hP : P.flushOutput f = none) (rm : RoundingMode) (n : Int) :
    (Spec.ofInt P f rm n).1 = encode (round f rm (n : Rat)).1 := by
  unfold Spec.ofInt Policy.finite Policy.roundBits
  by_cases h : (n : Rat) = 0
  · rw [ite_eq_left h, h, round_zero]
  · rw [ite_eq_right h, ← Policy.round_fst_of_flushOutput P hP]

/-- **Overflow**: from the threshold on, round to nearest even gives the
infinity of the integer's sign. -/
theorem ofInt_nearestEven_eq_inf (P : Policy) (hP : P.flushOutput f = none) (hf : f.WF)
    {n : Int} (h : f.overflowThreshold ≤ (n.natAbs : Rat)) :
    (Spec.ofInt P f .nearestEven n).1 = encode (Value.inf (decide (n < 0))) := by
  rw [ofInt_fst_eq P hP]
  have := (round_nearestEven_spec hf).overflow (n : Rat) (by rw [Grid.abs_intCast]; exact h)
  rw [this]
  congr 3
  exact propext ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- **No overflow**: below the threshold, round to nearest even gives a
finite value. -/
theorem ofInt_nearestEven_isFinite (P : Policy) (hP : P.flushOutput f = none) (hf : f.WF)
    {n : Int} (h : (n.natAbs : Rat) < f.overflowThreshold) :
    (Spec.ofInt P f .nearestEven n).1.isFinite = true := by
  rw [ofInt_fst_eq P hP]
  obtain ⟨r, hr, -⟩ := (round_nearestEven_spec hf).finite (n : Rat) (by rw [Grid.abs_intCast]; exact h)
  have hv := round_valid hf .nearestEven (n : Rat)
  unfold Bits.isFinite
  rw [decode_encode hv]
  generalize (round f .nearestEven (n : Rat)).1 = v at hr
  cases v <;> simp_all [Value.toRat?, Value.isFinite]

/-- **The overflow threshold** of integer-to-float conversion under round
to nearest even. -/
theorem ofInt_nearestEven_isFinite_iff (P : Policy) (hP : P.flushOutput f = none) (hf : f.WF)
    (n : Int) :
    (Spec.ofInt P f .nearestEven n).1.isFinite = true ↔ (n.natAbs : Rat) < f.overflowThreshold := by
  constructor
  · intro h
    false_or_by_contra; rename_i hn
    have hle : f.overflowThreshold ≤ (n.natAbs : Rat) := by
      rcases Grid.rat_lt_or_le (n.natAbs : Rat) f.overflowThreshold with h' | h'
      · exact absurd h' hn
      · exact h'
    rw [ofInt_nearestEven_eq_inf P hP hf hle] at h
    unfold Bits.isFinite at h
    rw [decode_encode (show (Value.inf (decide (n < 0)) : Value f).Valid from trivial)] at h
    simp [Value.isFinite] at h
  · exact ofInt_nearestEven_isFinite P hP hf

/-- **Just above the largest finite value**: an integer strictly between
`maxFinite` and the overflow threshold rounds to `maxFinite`. -/
theorem ofInt_nearestEven_eq_maxFinite (P : Policy) (hP : P.flushOutput f = none) (hf : f.WF)
    {n : Nat} (h1 : f.maxFiniteRat < (n : Rat)) (h2 : (n : Rat) < f.overflowThreshold) :
    (Spec.ofInt P f .nearestEven (n : Int)).1 = encode (Value.maxFinite f false) := by
  rw [ofInt_fst_eq P hP]
  have hq : ((n : Int) : Rat) = (n : Rat) := Rat.intCast_natCast n
  rw [hq]
  have hM := maxFiniteRat_pos hf
  have hpos : (0 : Rat) < n := by grind
  obtain ⟨r, hr, hnear, -⟩ := (round_nearestEven_spec hf).finite (n : Rat)
    (by rw [Rat.abs_of_nonneg (Rat.le_of_lt hpos)]; exact h2)
  have hle := Representable.le_maxFiniteRat hf hnear.1
  have hd := hnear.2 _ (Grid.representable_maxFiniteRat hf)
  rw [Grid.abs_sub_of_le' (show r ≤ (n : Rat) by grind),
    Grid.abs_sub_of_le' (show f.maxFiniteRat ≤ (n : Rat) by grind)] at hd
  have hrM : r = f.maxFiniteRat := by grind
  congr 1
  refine Value.eq_of_toRat?_eq hf (round_valid hf _ _) (maxFinite_valid hf false) hr ?_ ?_
  · rw [maxFinite_toRat? hf, hrM, signRat_false_mul]
  · rw [round_sign hf _ (by grind)]
    simp only [Value.maxFinite, Value.sign]
    exact decide_eq_false (by grind)

/-- The binary32 overflow threshold: `2^128 - 2^103`. -/
theorem binary32_overflowThreshold :
    Format.binary32.overflowThreshold = ((2 ^ 128 - 2 ^ 103 : Nat) : Rat) := by
  decide +kernel

/-- The binary64 overflow threshold: `2^1024 - 2^970`. -/
theorem binary64_overflowThreshold :
    Format.binary64.overflowThreshold = ((2 ^ 1024 - 2 ^ 970 : Nat) : Rat) := by
  decide +kernel

end IEEEFloat
