/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Representable

@[expose] public section

/-!
# Characterisation and uniqueness of `round`

Each rounding mode is characterised without reference to `round`'s definition, by a
specification structure on functions `g : Rat → Value f`:

* `DownSpec`, `UpSpec`: the largest (smallest) representable value `≤ q` (`≥ q`), with
  `∓∞` beyond the range;
* `TowardZeroSpec`: round down for `q ≥ 0` and up for `q ≤ 0`, never infinite;
* `NearestEvenSpec`, `NearestAwaySpec`: a representable value with no representable value
  strictly closer, ties to the even significand (away from zero), and infinity at and beyond
  the overflow threshold `maxFinite + 2^(emax - p)` (= `2^emax · (2 - 2^(-p))`);
* `OddSpec`: `q` itself when representable, otherwise one of the two neighbouring
  representable values, the one with the odd significand.

All specifications share the zero-sign rule (`g 0 = +0`, and for `q ≠ 0` the result has the
sign of `q`, so a nonzero value rounding to zero keeps its sign).  For each mode
`round_*_spec` shows that `round` satisfies it and `*Spec.eq_round` that it is the only
function that does.

`FlagSpec` characterises the flags in the same way (precision iff the value differs from `q`,
overflow by the unbounded-exponent rounded magnitude, underflow iff tiny after rounding and
inexact, no other flags); `round_flagSpec` and `*Spec.eq_round_flags` give uniqueness of the full
pair `(Value, Flags)`.
-/

namespace IEEEFloat

open RatPow Grid

variable {f : Format}

/-! ## General facts about `round` -/

theorem overflowValue_sign (rm : RoundingMode) (neg : Bool) :
    (overflowValue f rm neg).sign = neg := by
  cases rm <;> cases neg <;> rfl

theorem maxFinite_valid (hf : f.WF) (s : Bool) : (Value.maxFinite f s).Valid := by
  have := bias_eq hf
  refine ⟨?_, ?_⟩
  · unfold Format.maxBExp; lia
  · have := Nat.two_pow_pos f.fracBits; lia

theorem maxFinite_toRat? (hf : f.WF) (s : Bool) :
    (Value.maxFinite f s).toRat? = some (Value.signRat s * f.maxFiniteRat) := by
  have hb := bias_eq hf
  have h4 : 4 ≤ 2 ^ f.e := by
    have := Nat.pow_le_pow_right (n := 2) (by lia) hf.1; simpa using this
  have hne : f.maxBExp - 1 ≠ 0 := by unfold Format.maxBExp; lia
  unfold Value.maxFinite
  rw [Value.toRat?_finite, Value.sig_finite_pos _ _ hne, Value.qexp_finite_pos _ _ hne,
    Rat.mul_assoc]
  unfold Format.maxFiniteRat
  have hmaxB : f.maxBExp = 2 ^ f.e - 1 := rfl
  have e1 : 2 ^ f.fracBits + (2 ^ f.fracBits - 1) = 2 ^ f.p - 1 := by
    rw [two_pow_p hf]; have := Nat.two_pow_pos f.fracBits; lia
  have e2 : (((f.maxBExp - 1 : Nat) : Nat) : Int) - f.bias - f.fracBits = f.maxQuantumExp := by
    unfold Format.maxQuantumExp Format.emax; lia
  rw [e1, e2]

theorem overflowValue_valid (hf : f.WF) (rm : RoundingMode) (neg : Bool) :
    (overflowValue f rm neg).Valid := by
  cases rm <;> cases neg <;> first | trivial | exact maxFinite_valid hf _

/-- The result of `round` is valid. -/
theorem round_valid (hf : f.WF) (rm : RoundingMode) (q : Rat) : (round f rm q).1.Valid := by
  by_cases hq : q = 0
  · subst hq; rw [round_zero]
    have := bias_eq hf
    exact ⟨by unfold Format.maxBExp; lia, Nat.two_pow_pos _⟩
  have C := round_cases hf rm hq
  rcases rat_lt_or_le f.maxFiniteRat (rmag f rm (decide (q < 0)) q.abs) with h | h
  · rw [C.1 h]; exact overflowValue_valid hf rm _
  · obtain ⟨be, m, h1, h2, -⟩ := C.2 h
    rw [h1]; exact h2

/-- **Zero-sign rule**: for `q ≠ 0` the result of `round` has the sign of `q` (also when it is
zero or an overflow value). -/
theorem round_sign (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) :
    (round f rm q).1.sign = decide (q < 0) := by
  have C := round_cases hf rm hq
  rcases rat_lt_or_le f.maxFiniteRat (rmag f rm (decide (q < 0)) q.abs) with h | h
  · rw [C.1 h]; exact overflowValue_sign rm _
  · obtain ⟨be, m, h1, -⟩ := C.2 h
    rw [h1]; rfl

/-- `round` never produces a NaN. -/
theorem round_not_nan (hf : f.WF) (rm : RoundingMode) (q : Rat) : (round f rm q).1.isNaN = false := by
  by_cases hq : q = 0
  · subst hq; rw [round_zero]; rfl
  have C := round_cases hf rm hq
  rcases rat_lt_or_le f.maxFiniteRat (rmag f rm (decide (q < 0)) q.abs) with h | h
  · rw [C.1 h]; cases rm <;> cases (decide (q < 0)) <;> rfl
  · obtain ⟨be, m, h1, -⟩ := C.2 h
    rw [h1]; rfl

/-- Valid values with the same sign and the same rational value are equal. -/
theorem Value.eq_of_toRat?_eq (hf : f.WF) {v w : Value f} {r : Rat} (hv : v.Valid) (hw : w.Valid)
    (h1 : v.toRat? = some r) (h2 : w.toRat? = some r) (hs : v.sign = w.sign) : v = w := by
  cases v with
  | inf _ => simp [Value.toRat?] at h1
  | nan _ _ => simp [Value.toRat?] at h1
  | finite s be m =>
  cases w with
  | inf _ => simp [Value.toRat?] at h2
  | nan _ _ => simp [Value.toRat?] at h2
  | finite s' be' m' =>
    exact Value.finite_eq_of_toRat? hf hv hw hs (by rw [h1, h2])

/-! ## Signed rounding: the rounded value as a rational -/

/-- For `q ≠ 0`, if the rounded magnitude does not overflow, the rational value of the result
is `± rmag`. -/
theorem round_toRat?_eq (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (h : rmag f rm (decide (q < 0)) q.abs ≤ f.maxFiniteRat) :
    (round f rm q).1.toRat? = some (Value.signRat (decide (q < 0)) * rmag f rm (decide (q < 0)) q.abs) := by
  obtain ⟨be, m, -, -, h3, -⟩ := (round_cases hf rm hq).2 h
  exact h3

theorem signRat_of_pos {q : Rat} (hq : 0 < q) : decide (q < 0) = false := by
  simp; grind

theorem signRat_of_neg {q : Rat} (hq : q < 0) : decide (q < 0) = true := by
  simp; exact hq

theorem abs_of_neg' {q : Rat} (hq : q < 0) : q.abs = -q := Rat.abs_of_nonpos (Rat.le_of_lt hq)

/-! ## Grid points around the top of the range -/

theorem Grid.maxFiniteRat_onGrid (hf : f.WF) : OnGrid f f.maxFiniteRat :=
  onGrid_natMul hf (Nat.sub_le _ _) (minQuantumExp_le_maxQuantumExp hf)

theorem Grid.representable_maxFiniteRat (hf : f.WF) : Representable f f.maxFiniteRat := by
  refine representable_of_onGrid hf (maxFiniteRat_onGrid hf) ?_
  rw [Rat.abs_of_nonneg (Rat.le_of_lt (maxFiniteRat_pos hf))]; exact Rat.le_refl

/-- Grid points beyond `maxFiniteRat` are at least `2^(emax+1)`. -/
theorem Grid.pow_le_of_onGrid_gt (hf : f.WF) {z : Rat} (hz : OnGrid f z)
    (h : f.maxFiniteRat < z) : 2 ^ (f.emax + 1) ≤ z := by
  have := maxFiniteRat_pos hf
  rcases rat_lt_or_le z (2 ^ (f.emax + 1)) with h' | h'
  · have := le_maxFiniteRat_of_onGrid hf hz (by grind) h'; grind
  · exact h'

theorem Grid.pow_onGrid (hf : f.WF) {E : Int} (hE : f.emin ≤ E) : OnGrid f (2 ^ E) := by
  have e : (2 : Rat) ^ E = ((2 ^ f.fracBits : Nat) : Rat) * 2 ^ (E - f.fracBits) := by
    rw [← pow_add_nat]; congr 1; lia
  rw [e]
  exact onGrid_natMul hf (Nat.le_of_lt (Nat.pow_lt_pow_right (by lia) (by rw [p_eq hf]; lia)))
    (by unfold Format.minQuantumExp; lia)

theorem Grid.pow_emax_succ_sub (hf : f.WF) :
    (2 : Rat) ^ (f.emax + 1) - f.maxFiniteRat = 2 ^ f.maxQuantumExp := by
  unfold Format.maxFiniteRat
  have e : f.emax + 1 = f.maxQuantumExp + (f.p : Nat) := by
    unfold Format.maxQuantumExp; have := fracBits_add_one hf; lia
  rw [e, pow_add_nat]
  have h0 : 2 ^ f.p - 1 + 1 = 2 ^ f.p := by have := Nat.two_pow_pos f.p; lia
  have h1 : ((2 ^ f.p - 1 : Nat) : Rat) = ((2 ^ f.p : Nat) : Rat) - 1 := by
    have : ((2 ^ f.p - 1 + 1 : Nat) : Rat) = ((2 ^ f.p - 1 : Nat) : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    rw [h0] at this; rw [this]; grind
  rw [h1]; grind

/-! ## The upper neighbour -/

/-- The smallest grid point `≥ x` (for `x > 0`). -/
def Grid.ru (f : Format) (x : Rat) : Rat := if lo f x = x then lo f x else hi f x

section ru

variable {x : Rat}

theorem Grid.le_ru (hx : 0 < x) : x ≤ ru f x := by
  unfold ru; split
  · rename_i h; rw [h]; exact Rat.le_refl
  · exact Rat.le_of_lt (lt_hi hx)

theorem Grid.onGrid_ru (hf : f.WF) (hx : 0 < x) : OnGrid f (ru f x) := by
  unfold ru; split
  · exact onGrid_lo hf
  · exact onGrid_hi hf hx

theorem Grid.ru_le (hf : f.WF) (hx : 0 < x) {z : Rat} (hz : OnGrid f z) (h : x ≤ z) : ru f x ≤ z := by
  unfold ru; split
  · rename_i h'; rw [h']; exact h
  · rename_i h'
    apply hi_le hf hx hz
    rcases rat_lt_or_le x z with h'' | h''
    · exact h''
    · have : z = x := Rat.le_antisymm h'' h
      subst this; exact absurd ((lo_eq_iff hf hx).mpr hz) h'

theorem Grid.ru_pos (hx : 0 < x) : 0 < ru f x := by have := le_ru (f := f) hx; grind

theorem Grid.rmag_up_false_eq : rmag f .up false x = ru f x := rmag_up_false

theorem Grid.rmag_down_true_eq : rmag f .down true x = ru f x := rmag_down_true

/-- `ru x` overflows iff `x` does. -/
theorem Grid.maxFiniteRat_lt_ru_iff (hf : f.WF) (hx : 0 < x) :
    f.maxFiniteRat < ru f x ↔ f.maxFiniteRat < x := by
  constructor
  · intro h
    false_or_by_contra
    rename_i h'
    have := ru_le hf hx (maxFiniteRat_onGrid hf) (by grind)
    grind
  · intro h; have := le_ru (f := f) hx; grind

end ru

/-! ## Largest and smallest representable neighbours -/

/-- `r` is the largest representable value `≤ q`. -/
def IsDown (f : Format) (q r : Rat) : Prop :=
  Representable f r ∧ r ≤ q ∧ ∀ y, Representable f y → y ≤ q → y ≤ r

/-- `r` is the smallest representable value `≥ q`. -/
def IsUp (f : Format) (q r : Rat) : Prop :=
  Representable f r ∧ q ≤ r ∧ ∀ y, Representable f y → q ≤ y → r ≤ y

theorem IsDown.unique {q r r' : Rat} (h : IsDown f q r) (h' : IsDown f q r') : r = r' :=
  Rat.le_antisymm (h'.2.2 r h.1 h.2.1) (h.2.2 r' h'.1 h'.2.1)

theorem IsUp.unique {q r r' : Rat} (h : IsUp f q r) (h' : IsUp f q r') : r = r' :=
  Rat.le_antisymm (h.2.2 r' h'.1 h'.2.1) (h'.2.2 r h.1 h.2.1)

theorem isDown_neg {q r : Rat} : IsDown f (-q) (-r) ↔ IsUp f q r := by
  unfold IsDown IsUp
  rw [representable_neg]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by grind, fun y hy hy' => ?_⟩
    have := h3 (-y) (representable_neg.mpr hy) (by grind); grind
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by grind, fun y hy hy' => ?_⟩
    have := h3 (-y) (representable_neg.mpr hy) (by grind); grind

theorem isUp_neg {q r : Rat} : IsUp f (-q) (-r) ↔ IsDown f q r := by
  rw [← isDown_neg, Rat.neg_neg, Rat.neg_neg]

theorem Grid.representable_of_onGrid_nonneg (hf : f.WF) {z : Rat} (hz : OnGrid f z) (h0 : 0 ≤ z)
    (hb : z ≤ f.maxFiniteRat) : Representable f z :=
  representable_of_onGrid hf hz (by rw [Rat.abs_of_nonneg h0]; exact hb)

theorem Representable.le_maxFiniteRat (hf : f.WF) {y : Rat} (hy : Representable f y) :
    y ≤ f.maxFiniteRat := by
  have := (hy.onGrid hf).2
  unfold Rat.abs at this; split at this <;> grind

theorem Representable.neg_maxFiniteRat_le (hf : f.WF) {y : Rat} (hy : Representable f y) :
    -f.maxFiniteRat ≤ y := by
  have := (hy.onGrid hf).2
  unfold Rat.abs at this; split at this <;> grind

theorem Representable.onGrid_pos (hf : f.WF) {y : Rat} (hy : Representable f y) : OnGrid f y :=
  (hy.onGrid hf).1

/-- For `x > 0` with `lo x ≤ maxFinite`, `lo x` is the largest representable value `≤ x`. -/
theorem isDown_lo (hf : f.WF) {x : Rat} (hx : 0 < x) (hb : lo f x ≤ f.maxFiniteRat) :
    IsDown f x (lo f x) :=
  ⟨representable_of_onGrid_nonneg hf (onGrid_lo hf) lo_nonneg hb, lo_le hx,
    fun _ hy h => le_lo hf hx (hy.onGrid_pos hf) h⟩

/-- Beyond the range, `maxFinite` is the largest representable value `≤ x`. -/
theorem isDown_maxFiniteRat (hf : f.WF) {x : Rat} (hx : f.maxFiniteRat ≤ x) :
    IsDown f x f.maxFiniteRat :=
  ⟨representable_maxFiniteRat hf, hx, fun _ hy _ => hy.le_maxFiniteRat hf⟩

/-- For `x > 0` with `ru x ≤ maxFinite`, `ru x` is the smallest representable value `≥ x`. -/
theorem isUp_ru (hf : f.WF) {x : Rat} (hx : 0 < x) (hb : ru f x ≤ f.maxFiniteRat) :
    IsUp f x (ru f x) :=
  ⟨representable_of_onGrid_nonneg hf (onGrid_ru hf hx) (Rat.le_of_lt (ru_pos hx)) hb, le_ru hx,
    fun _ hy h => ru_le hf hx (hy.onGrid_pos hf) h⟩

theorem isDown_zero (hf : f.WF) : IsDown f 0 0 :=
  ⟨representable_zero hf, Rat.le_refl, fun _ _ h => h⟩

theorem isUp_zero (hf : f.WF) : IsUp f 0 0 :=
  ⟨representable_zero hf, Rat.le_refl, fun _ _ h => h⟩

/-- No representable value lies at or above `q` beyond the range. -/
theorem not_representable_ge (hf : f.WF) {q y : Rat} (hq : f.maxFiniteRat < q)
    (hy : Representable f y) : ¬ q ≤ y := by
  have := hy.le_maxFiniteRat hf; grind


/-! ## The two kinds of directed rounding of a magnitude -/

theorem signRat_false_mul (x : Rat) : Value.signRat false * x = x := by simp [Value.signRat]

theorem signRat_true_mul (x : Rat) : Value.signRat true * x = -x := by
  simp only [Value.signRat, ↓reduceIte]; grind

/-- Truncating directions (magnitude rounded to `lo`, overflow to `maxFinite`). -/
theorem round_lo_case (hf : f.WF) {rm : RoundingMode} {q : Rat} (hq : q ≠ 0)
    (hr : rmag f rm (decide (q < 0)) q.abs = lo f q.abs)
    (ho : overflowValue f rm (decide (q < 0)) = Value.maxFinite f (decide (q < 0))) :
    ∃ r, (round f rm q).1.toRat? = some (Value.signRat (decide (q < 0)) * r) ∧ IsDown f q.abs r := by
  have ha := abs_pos_of_ne hq
  have C := round_cases hf rm hq
  rcases rat_lt_or_le f.maxFiniteRat (lo f q.abs) with h | h
  · refine ⟨f.maxFiniteRat, ?_, isDown_maxFiniteRat hf (by have := lo_le (f := f) ha; grind)⟩
    rw [C.1 (by rw [hr]; exact h), ho, maxFinite_toRat? hf]
  · refine ⟨lo f q.abs, ?_, isDown_lo hf ha h⟩
    rw [round_toRat?_eq hf rm hq (by rw [hr]; exact h), hr]

/-- Rounding-away directions (magnitude rounded to `ru`, overflow to infinity). -/
theorem round_ru_case (hf : f.WF) {rm : RoundingMode} {q : Rat} (hq : q ≠ 0)
    (hr : rmag f rm (decide (q < 0)) q.abs = ru f q.abs)
    (ho : overflowValue f rm (decide (q < 0)) = .inf (decide (q < 0))) :
    (f.maxFiniteRat < q.abs → (round f rm q).1 = .inf (decide (q < 0))) ∧
    (q.abs ≤ f.maxFiniteRat →
      ∃ r, (round f rm q).1.toRat? = some (Value.signRat (decide (q < 0)) * r) ∧ IsUp f q.abs r) := by
  have ha := abs_pos_of_ne hq
  have C := round_cases hf rm hq
  constructor
  · intro h
    rw [C.1 (by rw [hr]; exact (maxFiniteRat_lt_ru_iff hf ha).mpr h), ho]
  · intro h
    have h' : ru f q.abs ≤ f.maxFiniteRat := by
      false_or_by_contra
      have := (maxFiniteRat_lt_ru_iff hf ha).mp (by grind); grind
    refine ⟨ru f q.abs, ?_, isUp_ru hf ha h'⟩
    rw [round_toRat?_eq hf rm hq (by rw [hr]; exact h'), hr]

theorem isUp_of_neg {q r : Rat} (hq : q < 0) (h : IsDown f q.abs r) : IsUp f q (-r) := by
  rw [abs_of_neg' hq] at h
  have := isUp_neg.mpr h; rwa [Rat.neg_neg] at this

theorem isDown_of_neg {q r : Rat} (hq : q < 0) (h : IsUp f q.abs r) : IsDown f q (-r) := by
  rw [abs_of_neg' hq] at h
  have := isDown_neg.mpr h; rwa [Rat.neg_neg] at this

theorem abs_lt_of_neg {q : Rat} (hq : q < 0) {M : Rat} : M < q.abs ↔ q < -M := by
  rw [abs_of_neg' hq]; constructor <;> intro h <;> grind

theorem round_zero_toRat? (rm : RoundingMode) : (round f rm 0).1.toRat? = some 0 := by
  simp [round_zero, Value.zero, Value.toRat?, Value.sig]

/-! ## Uniqueness helper -/

theorem eq_of_same_toRat (hf : f.WF) {v w : Value f} {r r' : Rat} (hv : v.Valid) (hw : w.Valid)
    (h1 : v.toRat? = some r) (h2 : w.toRat? = some r') (hr : r = r') (hs : v.sign = w.sign) :
    v = w := by
  subst hr; exact Value.eq_of_toRat?_eq hf hv hw h1 h2 hs

/-! ## Round toward negative -/

/-- Specification of roundTowardNegative: the largest representable value `≤ q`, and `-∞`
below `-maxFinite`. -/
structure DownSpec (f : Format) (g : Rat → Value f) : Prop where
  zero : g 0 = Value.zero false
  sign : ∀ q, q ≠ 0 → (g q).sign = decide (q < 0)
  valid : ∀ q, (g q).Valid
  overflow : ∀ q, q < -f.maxFiniteRat → g q = .inf true
  finite : ∀ q, -f.maxFiniteRat ≤ q → ∃ r, (g q).toRat? = some r ∧ IsDown f q r

/-- `round` toward negative meets `DownSpec`. -/
theorem round_down_spec (hf : f.WF) : DownSpec f (fun q => (round f .down q).1) := by
  refine ⟨by rw [round_zero], fun q hq => round_sign hf _ hq, round_valid hf _, ?_, ?_⟩
  · intro q hq
    have hq0 : q < 0 := by have := maxFiniteRat_pos hf; grind
    have hs := signRat_of_neg hq0
    have C := round_ru_case hf (rm := .down) (Rat.ne_of_lt hq0) (by rw [hs]; exact rmag_down_true)
      (by rw [hs]; rfl)
    rw [hs] at C
    exact C.1 ((abs_lt_of_neg hq0).mpr hq)
  · intro q hq
    rcases rat_lt_or_le 0 q with hpos | hnpos
    · have hs := signRat_of_pos hpos
      obtain ⟨r, h1, h2⟩ := round_lo_case hf (rm := .down) (Rat.ne_of_gt hpos)
        (by rw [hs]; exact rmag_down_false) (by rw [hs]; rfl)
      rw [hs, signRat_false_mul] at h1
      rw [abs_of_pos hpos] at h2
      exact ⟨r, h1, h2⟩
    · by_cases h0 : q = 0
      · subst h0; exact ⟨0, round_zero_toRat? _, isDown_zero hf⟩
      have hq0 : q < 0 := by grind
      have hs := signRat_of_neg hq0
      have C := round_ru_case hf (rm := .down) h0 (by rw [hs]; exact rmag_down_true) (by rw [hs]; rfl)
      obtain ⟨r, h1, h2⟩ := C.2 (by rw [abs_of_neg' hq0]; grind)
      rw [hs, signRat_true_mul] at h1
      exact ⟨-r, h1, isDown_of_neg hq0 h2⟩

/-- **Uniqueness**: `DownSpec` determines the function. -/
theorem DownSpec.eq_round (hf : f.WF) {g : Rat → Value f} (h : DownSpec f g) :
    g = fun q => (round f .down q).1 := by
  have R := round_down_spec hf
  funext q
  by_cases h0 : q = 0
  · subst h0; rw [h.zero, R.zero]
  rcases rat_lt_or_le q (-f.maxFiniteRat) with hq | hq
  · rw [h.overflow q hq, R.overflow q hq]
  · obtain ⟨r, h1, h2⟩ := h.finite q hq
    obtain ⟨r', h1', h2'⟩ := R.finite q hq
    exact eq_of_same_toRat hf (h.valid q) (R.valid q) h1 h1' (h2.unique h2')
      (by rw [h.sign q h0, R.sign q h0])

/-! ## Round toward positive -/

/-- Specification of roundTowardPositive: the smallest representable value `≥ q`, and `+∞`
above `maxFinite`. -/
structure UpSpec (f : Format) (g : Rat → Value f) : Prop where
  zero : g 0 = Value.zero false
  sign : ∀ q, q ≠ 0 → (g q).sign = decide (q < 0)
  valid : ∀ q, (g q).Valid
  overflow : ∀ q, f.maxFiniteRat < q → g q = .inf false
  finite : ∀ q, q ≤ f.maxFiniteRat → ∃ r, (g q).toRat? = some r ∧ IsUp f q r

/-- `round` toward positive meets `UpSpec`. -/
theorem round_up_spec (hf : f.WF) : UpSpec f (fun q => (round f .up q).1) := by
  refine ⟨by rw [round_zero], fun q hq => round_sign hf _ hq, round_valid hf _, ?_, ?_⟩
  · intro q hq
    have hpos : 0 < q := by have := maxFiniteRat_pos hf; grind
    have hs := signRat_of_pos hpos
    have C := round_ru_case hf (rm := .up) (Rat.ne_of_gt hpos) (by rw [hs]; exact rmag_up_false)
      (by rw [hs]; rfl)
    rw [hs] at C
    exact C.1 (by rw [abs_of_pos hpos]; exact hq)
  · intro q hq
    rcases rat_lt_or_le 0 q with hpos | hnpos
    · have hs := signRat_of_pos hpos
      have C := round_ru_case hf (rm := .up) (Rat.ne_of_gt hpos) (by rw [hs]; exact rmag_up_false)
        (by rw [hs]; rfl)
      obtain ⟨r, h1, h2⟩ := C.2 (by rw [abs_of_pos hpos]; exact hq)
      rw [hs, signRat_false_mul] at h1
      rw [abs_of_pos hpos] at h2
      exact ⟨r, h1, h2⟩
    · by_cases h0 : q = 0
      · subst h0; exact ⟨0, round_zero_toRat? _, isUp_zero hf⟩
      have hq0 : q < 0 := by grind
      have hs := signRat_of_neg hq0
      obtain ⟨r, h1, h2⟩ := round_lo_case hf (rm := .up) h0 (by rw [hs]; exact rmag_up_true)
        (by rw [hs]; rfl)
      rw [hs, signRat_true_mul] at h1
      exact ⟨-r, h1, isUp_of_neg hq0 h2⟩

/-- **Uniqueness**: `UpSpec` determines the function. -/
theorem UpSpec.eq_round (hf : f.WF) {g : Rat → Value f} (h : UpSpec f g) :
    g = fun q => (round f .up q).1 := by
  have R := round_up_spec hf
  funext q
  by_cases h0 : q = 0
  · subst h0; rw [h.zero, R.zero]
  rcases rat_lt_or_le f.maxFiniteRat q with hq | hq
  · rw [h.overflow q hq, R.overflow q hq]
  · obtain ⟨r, h1, h2⟩ := h.finite q hq
    obtain ⟨r', h1', h2'⟩ := R.finite q hq
    exact eq_of_same_toRat hf (h.valid q) (R.valid q) h1 h1' (h2.unique h2')
      (by rw [h.sign q h0, R.sign q h0])

/-! ## Round toward zero -/

/-- Specification of roundTowardZero: round down for `q ≥ 0`, up for `q ≤ 0`; it never
produces an infinity (overflow gives `±maxFinite`). -/
structure TowardZeroSpec (f : Format) (g : Rat → Value f) : Prop where
  zero : g 0 = Value.zero false
  sign : ∀ q, q ≠ 0 → (g q).sign = decide (q < 0)
  valid : ∀ q, (g q).Valid
  finite : ∀ q, ∃ r, (g q).toRat? = some r ∧ (0 ≤ q → IsDown f q r) ∧ (q ≤ 0 → IsUp f q r)

/-- `round` toward zero meets `TowardZeroSpec`. -/
theorem round_towardZero_spec (hf : f.WF) : TowardZeroSpec f (fun q => (round f .towardZero q).1) := by
  refine ⟨by rw [round_zero], fun q hq => round_sign hf _ hq, round_valid hf _, ?_⟩
  intro q
  by_cases h0 : q = 0
  · subst h0; exact ⟨0, round_zero_toRat? _, fun _ => isDown_zero hf, fun _ => isUp_zero hf⟩
  obtain ⟨r, h1, h2⟩ := round_lo_case hf (rm := .towardZero) h0 (rmag_towardZero _) rfl
  rcases rat_lt_or_le 0 q with hpos | hnpos
  · rw [signRat_of_pos hpos, signRat_false_mul] at h1
    rw [abs_of_pos hpos] at h2
    exact ⟨r, h1, fun _ => h2, fun h => absurd h (by grind)⟩
  · have hq0 : q < 0 := by grind
    rw [signRat_of_neg hq0, signRat_true_mul] at h1
    exact ⟨-r, h1, fun h => absurd h (by grind), fun _ => isUp_of_neg hq0 h2⟩

/-- **Uniqueness**: `TowardZeroSpec` determines the function. -/
theorem TowardZeroSpec.eq_round (hf : f.WF) {g : Rat → Value f} (h : TowardZeroSpec f g) :
    g = fun q => (round f .towardZero q).1 := by
  have R := round_towardZero_spec hf
  funext q
  by_cases h0 : q = 0
  · subst h0; rw [h.zero, R.zero]
  obtain ⟨r, h1, h2, h3⟩ := h.finite q
  obtain ⟨r', h1', h2', h3'⟩ := R.finite q
  refine eq_of_same_toRat hf (h.valid q) (R.valid q) h1 h1' ?_ (by rw [h.sign q h0, R.sign q h0])
  rcases rat_lt_or_le 0 q with hpos | hnpos
  · exact (h2 (Rat.le_of_lt hpos)).unique (h2' (Rat.le_of_lt hpos))
  · exact (h3 hnpos).unique (h3' hnpos)


/-! ## Canonical significands of the cell ends -/

/-- The significand of a valid value whose magnitude has a canonical representation
`m · 2^Q`. -/
theorem sig_of_toRat?_canon (hf : f.WF) {v : Value f} (hv : v.Valid) {s : Bool} {m : Nat} {Q : Int}
    (h : v.toRat? = some (Value.signRat s * ((m : Rat) * 2 ^ Q))) (hm : m < 2 ^ f.p)
    (hQ : f.minQuantumExp ≤ Q) (hc : Q = f.minQuantumExp ∨ 2 ^ f.fracBits ≤ m) : v.sig = m := by
  cases v with
  | inf _ => simp [Value.toRat?] at h
  | nan _ _ => simp [Value.toRat?] at h
  | finite s' be mm =>
    rw [Value.toRat?_finite, Option.some.injEq, Rat.mul_assoc] at h
    have h' := congrArg Rat.abs h
    rw [abs_signRat_mul _ (natMul_pow_nonneg _ _), abs_signRat_mul _ (natMul_pow_nonneg _ _)] at h'
    have F := Value.finite_facts hf hv
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have : ((Value.finite s' be mm : Value f).sig : Rat) * 2 ^ (Value.finite s' be mm : Value f).qexp
          = 0 := by rw [h']; simp
      false_or_by_contra
      have := natMul_pow_pos (show 0 < (Value.finite s' be mm : Value f).sig by lia)
        (Value.finite s' be mm : Value f).qexp
      grind
    · exact (canon_unique hf h' F.1 hm F.2.1 hQ F.2.2.2.1 hc hpos).1

theorem cellQ_canon {x : Rat} (hx : 0 < x) :
    cellQ f x = f.minQuantumExp ∨ 2 ^ f.fracBits ≤ cellT f x := by
  by_cases h : f.emin ≤ floorLog2 x
  · exact Or.inr (cellT_ge hx h)
  · left; unfold cellQ; exact quantumExp_of_lt (by lia)

theorem sig_lo (hf : f.WF) {x : Rat} (hx : 0 < x) {v : Value f} (hv : v.Valid) {s : Bool}
    (h : v.toRat? = some (Value.signRat s * lo f x)) : v.sig = cellT f x :=
  sig_of_toRat?_canon hf hv h (cellT_lt hf hx) (minQuantumExp_le _) (cellQ_canon hx)

theorem sig_hi (hf : f.WF) {x : Rat} (hx : 0 < x) {v : Value f} (hv : v.Valid) {s : Bool}
    (h : v.toRat? = some (Value.signRat s * hi f x)) : v.sig % 2 = (cellT f x + 1) % 2 := by
  have hT := cellT_lt hf hx
  by_cases hc : cellT f x + 1 = 2 ^ f.p
  · have e : hi f x = ((2 ^ f.fracBits : Nat) : Rat) * 2 ^ (cellQ f x + 1) := by
      unfold hi; rw [hc, ← pow_add_nat, ← pow_add_nat]; congr 1; have := fracBits_add_one hf; lia
    rw [e] at h
    have := sig_of_toRat?_canon hf hv h
      (Nat.pow_lt_pow_right (by lia) (by rw [p_eq hf]; lia))
      (by have := minQuantumExp_le (f := f) (floorLog2 x); unfold cellQ; lia) (Or.inr (Nat.le_refl _))
    rw [this, hc, p_eq hf, Nat.pow_succ]
    have := one_le_fracBits hf
    rw [show f.fracBits = (f.fracBits - 1) + 1 by lia, Nat.pow_succ]
    simp [Nat.mul_mod_left]
  · have := sig_of_toRat?_canon hf hv h (by lia) (minQuantumExp_le _)
      (by rcases cellQ_canon (f := f) hx with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by lia))
    rw [this]

/-! ## Round to nearest: the positive case -/

/-- The overflow threshold of the nearest modes, `maxFinite + 2^(emax - p)`: the midpoint
between `maxFinite` and `2^(emax+1)`. -/
def Format.overflowThreshold (f : Format) : Rat := f.maxFiniteRat + 2 ^ (f.maxQuantumExp - 1)

/-- `overflowThreshold = 2^(emax+1) - 2^(emax - p) = 2^emax · (2 - 2^(-p))`. -/
theorem overflowThreshold_eq (hf : f.WF) :
    f.overflowThreshold = 2 ^ (f.emax + 1) - 2 ^ (f.emax - f.p) := by
  have h1 := pow_emax_succ_sub hf
  have e : f.emax - f.p = f.maxQuantumExp - 1 := by
    unfold Format.maxQuantumExp; have := fracBits_add_one hf; lia
  rw [e]
  have h2 : (2 : Rat) ^ f.maxQuantumExp = 2 ^ (f.maxQuantumExp - 1) + 2 ^ (f.maxQuantumExp - 1) := by
    rw [show f.maxQuantumExp = (f.maxQuantumExp - 1) + 1 by lia, two_zpow_add]
    simp only [Int.add_sub_cancel]; rw [show (2 : Rat) ^ (1 : Int) = 2 from rfl]; grind
  unfold Format.overflowThreshold; grind

/-- `r` is a nearest representable value to `q`. -/
def IsNearest (f : Format) (q r : Rat) : Prop :=
  Representable f r ∧ ∀ y, Representable f y → (r - q).abs ≤ (y - q).abs

theorem isNearest_neg {q r : Rat} : IsNearest f (-q) (-r) ↔ IsNearest f q r := by
  have e : ∀ a b : Rat, (-a - -b).abs = (a - b).abs := fun a b => by
    rw [show -a - -b = -(a - b) by grind, Rat.abs_neg]
  unfold IsNearest
  rw [representable_neg, e]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    have := h2 (-y) (representable_neg.mpr hy); rwa [e] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy => ?_⟩
    have := h2 (-y) (representable_neg.mpr hy)
    rwa [show y - -q = -(-y - q) by grind, Rat.abs_neg]

theorem isNearest_abs {q r : Rat} (hq : q ≠ 0) :
    IsNearest f q r ↔ IsNearest f q.abs (Value.signRat (decide (q < 0)) * r) := by
  rcases rat_lt_or_le 0 q with hpos | hnpos
  · rw [signRat_of_pos hpos, signRat_false_mul, abs_of_pos hpos]
  · have hq0 : q < 0 := by grind
    rw [signRat_of_neg hq0, signRat_true_mul, abs_of_neg' hq0, isNearest_neg]

/-- One of the two cell ends, at least as close as the other. -/
def NearestPick (f : Format) (x r : Rat) : Prop :=
  (r = lo f x ∧ x - lo f x ≤ hi f x - x) ∨ (r = hi f x ∧ hi f x - x ≤ x - lo f x)

theorem nearestPick_nonneg {x r : Rat} (h : NearestPick f x r) : 0 ≤ r := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact lo_nonneg
  · exact Rat.le_of_lt hi_pos

theorem Grid.abs_sub_of_le {a b : Rat} (h : a ≤ b) : (b - a).abs = b - a :=
  Rat.abs_of_nonneg (by grind)

theorem Grid.abs_sub_of_le' {a b : Rat} (h : a ≤ b) : (a - b).abs = b - a := by
  rw [Rat.abs_sub_comm]; exact abs_sub_of_le h

/-- The distance from `x` to a nearest pick is the smaller distance to the cell ends. -/
theorem nearestPick_dist {x r : Rat} (hx : 0 < x) (h : NearestPick f x r) :
    (r - x).abs ≤ x - lo f x ∧ (r - x).abs ≤ hi f x - x := by
  have h1 := lo_le (f := f) hx
  have h2 := lt_hi (f := f) hx
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [abs_sub_of_le' h1]; exact ⟨Rat.le_refl, h⟩
  · rw [abs_sub_of_le (Rat.le_of_lt h2)]; exact ⟨h, Rat.le_refl⟩

/-- A grid point is at least as far from `x` as the nearer cell end. -/
theorem dist_ge_of_onGrid (hf : f.WF) {x y : Rat} (hx : 0 < x) (hy : OnGrid f y) :
    (y ≤ lo f x ∧ x - lo f x ≤ (y - x).abs) ∨ (hi f x ≤ y ∧ hi f x - x ≤ (y - x).abs) := by
  have h1 := lo_le (f := f) hx
  have h2 := lt_hi (f := f) hx
  rcases rat_lt_or_le 0 y with hy0 | hy0
  · rcases le_lo_or_hi_le hf hx hy hy0 with h | h
    · left; refine ⟨h, ?_⟩; rw [abs_sub_of_le' (by grind)]; grind
    · right; refine ⟨h, ?_⟩; rw [abs_sub_of_le (by grind)]; grind
  · left
    have := lo_nonneg (f := f) (x := x)
    refine ⟨by grind, ?_⟩; rw [abs_sub_of_le' (by grind)]; grind

/-- A nearest pick that does not overflow is a nearest representable value. -/
theorem isNearest_of_pick (hf : f.WF) {x r : Rat} (hx : 0 < x) (h : NearestPick f x r)
    (hb : r ≤ f.maxFiniteRat) : IsNearest f x r := by
  have hr : Representable f r := by
    refine representable_of_onGrid_nonneg hf ?_ (nearestPick_nonneg h) hb
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact onGrid_lo hf
    · exact onGrid_hi hf hx
  refine ⟨hr, fun y hy => ?_⟩
  have hd := nearestPick_dist hx h
  rcases dist_ge_of_onGrid hf hx (hy.onGrid_pos hf) with ⟨-, h'⟩ | ⟨-, h'⟩ <;> grind

/-- Every nearest representable value is a nearest pick (given one nearest pick exists). -/
theorem pick_of_isNearest (hf : f.WF) {x r y : Rat} (hx : 0 < x) (hr : IsNearest f x r)
    (hN : NearestPick f x r) (hy : IsNearest f x y) : NearestPick f x y := by
  have h1 := lo_le (f := f) hx
  have h2 := lt_hi (f := f) hx
  have hd := nearestPick_dist hx hN
  have hyr := hy.2 r hr.1
  rcases dist_ge_of_onGrid hf hx (hy.1.onGrid_pos hf) with ⟨hl, h'⟩ | ⟨hl, h'⟩
  · left
    rw [abs_sub_of_le' (by grind)] at hyr h'
    have : y = lo f x := by grind
    exact ⟨this, by grind⟩
  · right
    rw [abs_sub_of_le (by grind)] at hyr h'
    have : y = hi f x := by grind
    exact ⟨this, by grind⟩

/-- The top cell: between `maxFinite` and `2^(emax+1)`. -/
theorem top_cell (hf : f.WF) {x : Rat} (h1 : f.maxFiniteRat < x) (h2 : x < 2 ^ (f.emax + 1)) :
    lo f x = f.maxFiniteRat ∧ hi f x = 2 ^ (f.emax + 1) ∧ cellT f x = 2 ^ f.p - 1 := by
  have hM := maxFiniteRat_pos hf
  have hx : 0 < x := by grind
  have hlo1 := le_lo hf hx (maxFiniteRat_onGrid hf) (Rat.le_of_lt h1)
  have hlo2 := le_maxFiniteRat_of_onGrid hf (onGrid_lo (x := x) hf) (by grind)
    (by have := lo_le (f := f) hx; grind)
  have hlo : lo f x = f.maxFiniteRat := Rat.le_antisymm hlo2 hlo1
  have hhi1 := hi_le hf hx (pow_onGrid hf (E := f.emax + 1) (by have := emin_le_emax hf; lia)) h2
  have hhi2 := pow_le_of_onGrid_gt hf (onGrid_hi hf hx) (by have := lt_hi (f := f) hx; grind)
  have hhi : hi f x = 2 ^ (f.emax + 1) := Rat.le_antisymm hhi1 hhi2
  refine ⟨hlo, hhi, ?_⟩
  have hQ : cellQ f x = f.maxQuantumExp := by
    have := hi_sub_lo (f := f) (x := x)
    rw [hlo, hhi, pow_emax_succ_sub hf] at this
    have a := RatPow.two_zpow_le_iff.mp (show (2 : Rat) ^ cellQ f x ≤ 2 ^ f.maxQuantumExp by rw [this]; exact Rat.le_refl)
    have b := RatPow.two_zpow_le_iff.mp (show (2 : Rat) ^ f.maxQuantumExp ≤ 2 ^ cellQ f x by rw [this]; exact Rat.le_refl)
    lia
  have := hlo
  unfold lo Format.maxFiniteRat at this
  rw [hQ, mul_pow_inj] at this
  exact_mod_cast this

/-- Overflow of a nearest pick happens exactly at and beyond the threshold, provided ties in the
top cell go up. -/
theorem nearest_overflow_iff (hf : f.WF) {x r : Rat} (hx : 0 < x) (h : NearestPick f x r)
    (htie : x - lo f x = hi f x - x → cellT f x % 2 = 1 → r = hi f x) :
    f.maxFiniteRat < r ↔ f.overflowThreshold ≤ x := by
  have hM := maxFiniteRat_pos hf
  have hT : f.maxFiniteRat < f.overflowThreshold := by
    unfold Format.overflowThreshold; have := RatPow.two_zpow_pos (f.maxQuantumExp - 1); grind
  have hT2 : f.overflowThreshold < 2 ^ (f.emax + 1) := by
    rw [overflowThreshold_eq hf]; have := RatPow.two_zpow_pos (f.emax - f.p); grind
  have h1 := lo_le (f := f) hx
  have h2 := lt_hi (f := f) hx
  rcases rat_lt_or_le f.maxFiniteRat x with hx1 | hx1
  · rcases rat_lt_or_le x (2 ^ (f.emax + 1)) with hx2 | hx2
    · obtain ⟨hlo, hhi, ht⟩ := top_cell hf hx1 hx2
      have hmid : f.overflowThreshold - f.maxFiniteRat = 2 ^ (f.emax + 1) - f.overflowThreshold := by
        rw [overflowThreshold_eq hf]
        have := pow_emax_succ_sub hf
        have e : (2 : Rat) ^ f.maxQuantumExp = 2 ^ (f.emax - f.p) + 2 ^ (f.emax - f.p) := by
          rw [show f.maxQuantumExp = (f.emax - f.p) + 1 by
            unfold Format.maxQuantumExp; have := fracBits_add_one hf; lia, two_zpow_add]
          rw [show (2 : Rat) ^ (1 : Int) = 2 from rfl]; grind
        grind
      have hodd : cellT f x % 2 = 1 := by
        rw [ht]; have := Nat.two_pow_pos f.p
        have : 2 ^ f.p % 2 = 0 := by
          rw [p_eq hf, Nat.pow_succ]; simp
        lia
      unfold NearestPick at h
      rw [hlo, hhi] at h htie
      rcases h with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
      · constructor
        · intro h'; grind
        · intro h'
          have : x - f.maxFiniteRat = 2 ^ (f.emax + 1) - x := by grind
          have := htie this hodd
          have := maxFiniteRat_lt hf; grind
      · constructor
        · intro _; grind
        · intro _; grind
    · constructor
      · intro _; grind
      · intro _
        have := le_lo hf hx (pow_onGrid hf (E := f.emax + 1) (by have := emin_le_emax hf; lia)) hx2
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> grind
  · constructor
    · intro h'
      false_or_by_contra
      rcases h with ⟨rfl, -⟩ | ⟨rfl, hd⟩
      · grind
      · -- `hi ≤ maxFinite` unless `x` is on the grid, in which case `lo` would be picked
        by_cases hg : OnGrid f x
        · have := (lo_eq_iff hf hx).mpr hg; grind
        · have hlt : x < f.maxFiniteRat := by
            rcases rat_lt_or_le x f.maxFiniteRat with h'' | h''
            · exact h''
            · have : x = f.maxFiniteRat := Rat.le_antisymm hx1 h''
              subst this; exact absurd (maxFiniteRat_onGrid hf) hg
          have := hi_le hf hx (maxFiniteRat_onGrid hf) hlt
          grind
    · intro h'; grind

/-- The two nearest modes pick a cell end. -/
theorem nearestPick_rmag_even {x : Rat} (neg : Bool) :
    NearestPick f x (rmag f .nearestEven neg x) := by
  rw [rmag_nearestEven]
  split
  · left; exact ⟨rfl, by grind⟩
  · split
    · right; exact ⟨rfl, by grind⟩
    · split
      · left; exact ⟨rfl, by grind⟩
      · right; exact ⟨rfl, by grind⟩

theorem nearestPick_rmag_away {x : Rat} (neg : Bool) :
    NearestPick f x (rmag f .nearestAway neg x) := by
  rw [rmag_nearestAway]
  split
  · left; exact ⟨rfl, by grind⟩
  · right; exact ⟨rfl, by grind⟩

theorem tie_rmag_even {x : Rat} (neg : Bool) :
    x - lo f x = hi f x - x → cellT f x % 2 = 1 → rmag f .nearestEven neg x = hi f x := by
  intro h1 h2
  rw [rmag_nearestEven]
  have a : ¬ x - lo f x < hi f x - x := by grind
  have b : ¬ hi f x - x < x - lo f x := by grind
  have c : ¬ cellT f x % 2 = 0 := by lia
  simp [a, b, c]

theorem tie_rmag_away {x : Rat} (neg : Bool) :
    x - lo f x = hi f x - x → rmag f .nearestAway neg x = hi f x := by
  intro h1
  rw [rmag_nearestAway]
  have a : ¬ x - lo f x < hi f x - x := by grind
  simp [a]


theorem picks_tie {x a b : Rat} (h1 : NearestPick f x a) (h2 : NearestPick f x b)
    (hne : a ≠ b) : x - lo f x = hi f x - x ∧ ((a = lo f x ∧ b = hi f x) ∨ (a = hi f x ∧ b = lo f x)) := by
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · exact absurd rfl hne
  · exact ⟨by grind, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨by grind, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hne

theorem signRat_mul_signRat_mul (s : Bool) (x : Rat) :
    Value.signRat s * (Value.signRat s * x) = x := by
  rw [← Rat.mul_assoc, Value.signRat_mul_self, Rat.one_mul]

/-- The common part of the two nearest modes. -/
theorem round_nearest_core (hf : f.WF) {rm : RoundingMode} {q : Rat} (hq : q ≠ 0)
    (hN : NearestPick f q.abs (rmag f rm (decide (q < 0)) q.abs))
    (htie : q.abs - lo f q.abs = hi f q.abs - q.abs → cellT f q.abs % 2 = 1 →
      rmag f rm (decide (q < 0)) q.abs = hi f q.abs)
    (hov : overflowValue f rm (decide (q < 0)) = .inf (decide (q < 0))) :
    (f.overflowThreshold ≤ q.abs → (round f rm q).1 = .inf (decide (q < 0))) ∧
    (q.abs < f.overflowThreshold →
      (round f rm q).1.toRat? =
          some (Value.signRat (decide (q < 0)) * rmag f rm (decide (q < 0)) q.abs) ∧
        IsNearest f q (Value.signRat (decide (q < 0)) * rmag f rm (decide (q < 0)) q.abs)) := by
  have ha := abs_pos_of_ne hq
  have hiff := nearest_overflow_iff hf ha hN htie
  have C := round_cases hf rm hq
  constructor
  · intro h; rw [C.1 (hiff.mpr h), hov]
  · intro h
    have hb : rmag f rm (decide (q < 0)) q.abs ≤ f.maxFiniteRat := by
      false_or_by_contra; have := hiff.mp (by grind); grind
    refine ⟨round_toRat?_eq hf rm hq hb, ?_⟩
    rw [isNearest_abs hq, signRat_mul_signRat_mul]
    exact isNearest_of_pick hf ha hN hb

/-! ## Round to nearest, ties to even -/

/-- Specification of roundTiesToEven: infinity at and beyond the overflow threshold; below it,
a nearest representable value, with the even significand when there are two. -/
structure NearestEvenSpec (f : Format) (g : Rat → Value f) : Prop where
  zero : g 0 = Value.zero false
  sign : ∀ q, q ≠ 0 → (g q).sign = decide (q < 0)
  valid : ∀ q, (g q).Valid
  overflow : ∀ q, f.overflowThreshold ≤ q.abs → g q = .inf (decide (q < 0))
  finite : ∀ q, q.abs < f.overflowThreshold → ∃ r, (g q).toRat? = some r ∧ IsNearest f q r ∧
    ∀ y, IsNearest f q y → y ≠ r → (g q).sig % 2 = 0

theorem isNearest_zero_eq (hf : f.WF) {r : Rat} (h : IsNearest f 0 r) : r = 0 := by
  have := h.2 0 (representable_zero hf)
  simp only [show ∀ z : Rat, z - 0 = z from fun z => by grind, Rat.abs_zero] at this
  have := Rat.abs_nonneg (x := r)
  exact (Rat.abs_eq_zero_iff).mp (Rat.le_antisymm (by grind) this)

theorem isNearest_zero (hf : f.WF) : IsNearest f 0 0 :=
  ⟨representable_zero hf, fun y _ => by
    simp only [show ∀ z : Rat, z - 0 = z from fun z => by grind, Rat.abs_zero]; exact Rat.abs_nonneg⟩

/-- `round` to nearest even meets `NearestEvenSpec`. -/
theorem round_nearestEven_spec (hf : f.WF) :
    NearestEvenSpec f (fun q => (round f .nearestEven q).1) := by
  refine ⟨by rw [round_zero], fun q hq => round_sign hf _ hq, round_valid hf _, ?_, ?_⟩
  · intro q hq
    have hq0 : q ≠ 0 := by
      intro h; subst h; simp [Rat.abs] at hq; have := maxFiniteRat_pos hf
      unfold Format.overflowThreshold at hq; have := RatPow.two_zpow_pos (f.maxQuantumExp - 1); grind
    exact (round_nearest_core hf hq0 (nearestPick_rmag_even _) (tie_rmag_even _) rfl).1 hq
  · intro q hq
    by_cases hq0 : q = 0
    · subst hq0
      exact ⟨0, round_zero_toRat? _, isNearest_zero hf,
        fun y hy hne => absurd (isNearest_zero_eq hf hy) hne⟩
    have ha := abs_pos_of_ne hq0
    obtain ⟨h1, h2⟩ := (round_nearest_core hf hq0 (nearestPick_rmag_even _) (tie_rmag_even _) rfl).2 hq
    refine ⟨_, h1, h2, fun y hy hne => ?_⟩
    have hy' := (isNearest_abs hq0).mp hy
    have h2' := (isNearest_abs hq0).mp h2
    rw [signRat_mul_signRat_mul] at h2'
    have hp := pick_of_isNearest hf ha h2' (nearestPick_rmag_even _) hy'
    have hne' : Value.signRat (decide (q < 0)) * y ≠ rmag f .nearestEven (decide (q < 0)) q.abs := by
      intro h; apply hne; rw [← h, signRat_mul_signRat_mul]
    obtain ⟨htie, -⟩ := picks_tie hp (nearestPick_rmag_even _) hne'
    have hv := round_valid hf .nearestEven q
    by_cases ht : cellT f q.abs % 2 = 0
    · have e : rmag f .nearestEven (decide (q < 0)) q.abs = lo f q.abs := by
        rw [rmag_nearestEven]; simp [show ¬ q.abs - lo f q.abs < hi f q.abs - q.abs by grind,
          show ¬ hi f q.abs - q.abs < q.abs - lo f q.abs by grind, ht]
      rw [e] at h1
      rw [sig_lo hf ha hv h1]; exact ht
    · rw [tie_rmag_even _ htie (by lia)] at h1
      rw [sig_hi hf ha hv h1]; lia

/-- **Uniqueness** for ties-to-even: `NearestEvenSpec` determines the function. -/
theorem NearestEvenSpec.eq_round (hf : f.WF) {g : Rat → Value f} (h : NearestEvenSpec f g) :
    g = fun q => (round f .nearestEven q).1 := by
  have R := round_nearestEven_spec hf
  funext q
  by_cases h0 : q = 0
  · subst h0; rw [h.zero, R.zero]
  by_cases hq' : f.overflowThreshold ≤ q.abs
  · rw [h.overflow q hq', R.overflow q hq']
  have hq : q.abs < f.overflowThreshold := Rat.not_le.mp hq'
  obtain ⟨r, h1, h2, h3⟩ := h.finite q hq
  obtain ⟨r', h1', h2', h3'⟩ := R.finite q hq
  refine eq_of_same_toRat hf (h.valid q) (R.valid q) h1 h1' ?_ (by rw [h.sign q h0, R.sign q h0])
  false_or_by_contra
  rename_i hne
  have ha := abs_pos_of_ne h0
  have e1 := h3 r' h2' (Ne.symm hne)
  have e2 := h3' r h2 hne
  -- both are cell ends, and different ones
  obtain ⟨hr1, hr2⟩ := (round_nearest_core hf h0 (nearestPick_rmag_even _) (tie_rmag_even _) rfl).2 hq
  have hb := (isNearest_abs h0).mp hr2
  rw [signRat_mul_signRat_mul] at hb
  have pr := pick_of_isNearest hf ha hb (nearestPick_rmag_even _) ((isNearest_abs h0).mp h2)
  have pr' := pick_of_isNearest hf ha hb (nearestPick_rmag_even _) ((isNearest_abs h0).mp h2')
  have hne' : Value.signRat (decide (q < 0)) * r ≠ Value.signRat (decide (q < 0)) * r' := by
    intro h; apply hne
    have := congrArg (Value.signRat (decide (q < 0)) * ·) h
    simpa only [signRat_mul_signRat_mul] using this
  have h1s : (g q).toRat? = some (Value.signRat (decide (q < 0)) * (Value.signRat (decide (q < 0)) * r)) := by
    rw [signRat_mul_signRat_mul]; exact h1
  have h1s' : (round f .nearestEven q).1.toRat? =
      some (Value.signRat (decide (q < 0)) * (Value.signRat (decide (q < 0)) * r')) := by
    rw [signRat_mul_signRat_mul]; exact h1'
  obtain ⟨-, hc⟩ := picks_tie pr pr' hne'
  rcases hc with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · rw [ea] at h1s; rw [eb] at h1s'
    have := sig_lo hf ha (h.valid q) h1s
    have := sig_hi hf ha (R.valid q) h1s'
    lia
  · rw [ea] at h1s; rw [eb] at h1s'
    have := sig_hi hf ha (h.valid q) h1s
    have := sig_lo hf ha (R.valid q) h1s'
    lia

/-! ## Round to nearest, ties away from zero -/

/-- Specification of roundTiesToAway: as `NearestEvenSpec`, but of two nearest values the one
of larger magnitude is chosen. -/
structure NearestAwaySpec (f : Format) (g : Rat → Value f) : Prop where
  zero : g 0 = Value.zero false
  sign : ∀ q, q ≠ 0 → (g q).sign = decide (q < 0)
  valid : ∀ q, (g q).Valid
  overflow : ∀ q, f.overflowThreshold ≤ q.abs → g q = .inf (decide (q < 0))
  finite : ∀ q, q.abs < f.overflowThreshold → ∃ r, (g q).toRat? = some r ∧ IsNearest f q r ∧
    ∀ y, IsNearest f q y → y.abs ≤ r.abs

theorem abs_of_signRat_pick {s : Bool} {x y : Rat} (h : NearestPick f x (Value.signRat s * y)) :
    y.abs = Value.signRat s * y := by
  have h0 := nearestPick_nonneg h
  calc y.abs = (Value.signRat s * (Value.signRat s * y)).abs := by rw [signRat_mul_signRat_mul]
    _ = Value.signRat s * y := abs_signRat_mul _ h0

/-- `round` to nearest, ties away, meets `NearestAwaySpec`. -/
theorem round_nearestAway_spec (hf : f.WF) :
    NearestAwaySpec f (fun q => (round f .nearestAway q).1) := by
  refine ⟨by rw [round_zero], fun q hq => round_sign hf _ hq, round_valid hf _, ?_, ?_⟩
  · intro q hq
    have hq0 : q ≠ 0 := by
      intro h; subst h; simp [Rat.abs] at hq; have := maxFiniteRat_pos hf
      unfold Format.overflowThreshold at hq; have := RatPow.two_zpow_pos (f.maxQuantumExp - 1); grind
    exact (round_nearest_core hf hq0 (nearestPick_rmag_away _) (fun h _ => tie_rmag_away _ h) rfl).1 hq
  · intro q hq
    by_cases hq0 : q = 0
    · subst hq0
      refine ⟨0, round_zero_toRat? _, isNearest_zero hf, fun y hy => ?_⟩
      rw [isNearest_zero_eq hf hy]; exact Rat.le_refl
    have ha := abs_pos_of_ne hq0
    obtain ⟨h1, h2⟩ :=
      (round_nearest_core hf hq0 (nearestPick_rmag_away _) (fun h _ => tie_rmag_away _ h) rfl).2 hq
    refine ⟨_, h1, h2, fun y hy => ?_⟩
    have hy' := (isNearest_abs hq0).mp hy
    have h2' := (isNearest_abs hq0).mp h2
    rw [signRat_mul_signRat_mul] at h2'
    have hp := pick_of_isNearest hf ha h2' (nearestPick_rmag_away _) hy'
    have hr0 : NearestPick f q.abs (Value.signRat (decide (q < 0)) *
        (Value.signRat (decide (q < 0)) * rmag f .nearestAway (decide (q < 0)) q.abs)) := by
      rw [signRat_mul_signRat_mul]; exact nearestPick_rmag_away _
    rw [abs_of_signRat_pick hp, abs_of_signRat_pick hr0, signRat_mul_signRat_mul]
    have hlh := hi_eq (f := f) (x := q.abs)
    have := RatPow.two_zpow_pos (cellQ f q.abs)
    have hlo := lo_nonneg (f := f) (x := q.abs)
    rw [rmag_nearestAway]
    split
    · rename_i hlt
      rcases hp with ⟨e, -⟩ | ⟨-, h'⟩
      · rw [e]; exact Rat.le_refl
      · grind
    · rcases hp with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> grind

/-- **Uniqueness** for ties-away: `NearestAwaySpec` determines the function. -/
theorem NearestAwaySpec.eq_round (hf : f.WF) {g : Rat → Value f} (h : NearestAwaySpec f g) :
    g = fun q => (round f .nearestAway q).1 := by
  have R := round_nearestAway_spec hf
  funext q
  by_cases h0 : q = 0
  · subst h0; rw [h.zero, R.zero]
  by_cases hq' : f.overflowThreshold ≤ q.abs
  · rw [h.overflow q hq', R.overflow q hq']
  have hq : q.abs < f.overflowThreshold := Rat.not_le.mp hq'
  obtain ⟨r, h1, h2, h3⟩ := h.finite q hq
  obtain ⟨r', h1', h2', h3'⟩ := R.finite q hq
  refine eq_of_same_toRat hf (h.valid q) (R.valid q) h1 h1' ?_ (by rw [h.sign q h0, R.sign q h0])
  have ha := abs_pos_of_ne h0
  have e : r.abs = r'.abs := Rat.le_antisymm (h3' r h2) (h3 r' h2')
  obtain ⟨hr1, hr2⟩ :=
    (round_nearest_core hf h0 (nearestPick_rmag_away _) (fun h _ => tie_rmag_away _ h) rfl).2 hq
  have hb := (isNearest_abs h0).mp hr2
  rw [signRat_mul_signRat_mul] at hb
  have pr := pick_of_isNearest hf ha hb (nearestPick_rmag_away _) ((isNearest_abs h0).mp h2)
  have pr' := pick_of_isNearest hf ha hb (nearestPick_rmag_away _) ((isNearest_abs h0).mp h2')
  rw [abs_of_signRat_pick pr, abs_of_signRat_pick pr'] at e
  have := congrArg (Value.signRat (decide (q < 0)) * ·) e
  simpa only [signRat_mul_signRat_mul] using this


/-! ## Round to odd -/

/-- `r` is one of the two representable neighbours of `q`. -/
def IsNeighbour (f : Format) (q r : Rat) : Prop := IsDown f q r ∨ IsUp f q r

theorem isNeighbour_abs {q r : Rat} (hq : q ≠ 0) :
    IsNeighbour f q r ↔ IsNeighbour f q.abs (Value.signRat (decide (q < 0)) * r) := by
  unfold IsNeighbour
  rcases rat_lt_or_le 0 q with hpos | hnpos
  · rw [signRat_of_pos hpos, signRat_false_mul, abs_of_pos hpos]
  · have hq0 : q < 0 := by grind
    rw [signRat_of_neg hq0, signRat_true_mul, abs_of_neg' hq0, isDown_neg, isUp_neg]
    exact Or.comm

theorem maxFinite_sig (hf : f.WF) (s : Bool) : (Value.maxFinite f s).sig = 2 ^ f.p - 1 := by
  have h := maxFinite_toRat? hf s
  unfold Format.maxFiniteRat at h
  refine sig_of_toRat?_canon hf (maxFinite_valid hf s) h (by have := Nat.two_pow_pos f.p; lia)
    (minQuantumExp_le_maxQuantumExp hf) (Or.inr ?_)
  rw [two_pow_p hf]; have := Nat.two_pow_pos f.fracBits; lia

theorem two_pow_sub_one_odd (hf : f.WF) : (2 ^ f.p - 1) % 2 = 1 := by
  have : 2 ^ f.p % 2 = 0 := by rw [p_eq hf, Nat.pow_succ]; simp
  have := Nat.two_pow_pos f.p
  lia

/-- Specification of round-to-odd: `q` itself when representable; otherwise the one of the two
representable neighbours of `q` that has an odd significand (beyond the range, `±maxFinite`). -/
structure OddSpec (f : Format) (g : Rat → Value f) : Prop where
  zero : g 0 = Value.zero false
  sign : ∀ q, q ≠ 0 → (g q).sign = decide (q < 0)
  valid : ∀ q, (g q).Valid
  finite : ∀ q, ∃ r, (g q).toRat? = some r ∧ (Representable f q → r = q) ∧
    (¬ Representable f q → IsNeighbour f q r ∧ (g q).sig % 2 = 1)

/-- `round` to odd meets `OddSpec`. -/
theorem round_odd_spec (hf : f.WF) : OddSpec f (fun q => (round f .odd q).1) := by
  refine ⟨by rw [round_zero], fun q hq => round_sign hf _ hq, round_valid hf _, fun q => ?_⟩
  by_cases hrep : Representable f q
  · exact ⟨q, round_toRat?_of_representable hf _ hrep, fun _ => rfl, fun h => absurd hrep h⟩
  have hq : q ≠ 0 := by intro h; subst h; exact hrep (representable_zero hf)
  have ha := abs_pos_of_ne hq
  have hrepx : ¬ Representable f q.abs := by rw [representable_abs hf]; exact hrep
  have C := round_cases hf .odd hq
  have h1 := lo_le (f := f) ha
  have h2 := lt_hi (f := f) ha
  rcases rat_lt_or_le f.maxFiniteRat (rmag f .odd (decide (q < 0)) q.abs) with hov | hb
  · have hval := C.1 hov
    have hmx : f.maxFiniteRat ≤ q.abs := by
      false_or_by_contra
      rename_i hlt
      have hlt : q.abs < f.maxFiniteRat := by grind
      rcases rmag_eq_lo_or_hi (f := f) (x := q.abs) .odd (decide (q < 0)) with e | e <;> rw [e] at hov
      · grind
      · have := hi_le hf ha (maxFiniteRat_onGrid hf) hlt; grind
    refine ⟨Value.signRat (decide (q < 0)) * f.maxFiniteRat, ?_, fun h => absurd h hrep, fun _ => ⟨?_, ?_⟩⟩
    · show (round f .odd q).1.toRat? = _
      rw [hval]; exact maxFinite_toRat? hf _
    · rw [isNeighbour_abs hq, signRat_mul_signRat_mul]; exact Or.inl (isDown_maxFiniteRat hf hmx)
    · show (round f .odd q).1.sig % 2 = 1
      rw [hval]; show (Value.maxFinite f _).sig % 2 = 1
      rw [maxFinite_sig hf]; exact two_pow_sub_one_odd hf
  · have hto := round_toRat?_eq hf .odd hq hb
    have hlo : lo f q.abs ≠ q.abs := by
      intro e
      exact hrepx (representable_of_onGrid_nonneg hf ((lo_eq_iff hf ha).mp e) (Rat.le_of_lt ha)
        (by rw [rmag_of_onGrid hf ha ((lo_eq_iff hf ha).mp e)] at hb; exact hb))
    refine ⟨_, hto, fun h => absurd h hrep, fun _ => ?_⟩
    rw [isNeighbour_abs hq, signRat_mul_signRat_mul]
    have hv := round_valid hf .odd q
    by_cases ht : cellT f q.abs % 2 = 1
    · have e : rmag f .odd (decide (q < 0)) q.abs = lo f q.abs := by
        rw [rmag_odd]; simp [ht]
      rw [e] at hto hb ⊢
      exact ⟨Or.inl (isDown_lo hf ha hb), by rw [sig_lo hf ha hv hto]; exact ht⟩
    · have e : rmag f .odd (decide (q < 0)) q.abs = hi f q.abs := by
        rw [rmag_odd]; simp [ht, hlo]
      have eru : ru f q.abs = hi f q.abs := by unfold ru; simp [hlo]
      rw [e] at hto hb ⊢
      refine ⟨Or.inr (eru ▸ isUp_ru hf ha (by rw [eru]; exact hb)), ?_⟩
      rw [sig_hi hf ha hv hto]; lia

/-- **Uniqueness** for round-to-odd: `OddSpec` determines the function. -/
theorem OddSpec.eq_round (hf : f.WF) {g : Rat → Value f} (h : OddSpec f g) :
    g = fun q => (round f .odd q).1 := by
  have R := round_odd_spec hf
  funext q
  by_cases h0 : q = 0
  · subst h0; rw [h.zero, R.zero]
  obtain ⟨r, h1, h2, h3⟩ := h.finite q
  obtain ⟨r', h1', h2', h3'⟩ := R.finite q
  refine eq_of_same_toRat hf (h.valid q) (R.valid q) h1 h1' ?_ (by rw [h.sign q h0, R.sign q h0])
  by_cases hrep : Representable f q
  · rw [h2 hrep, h2' hrep]
  obtain ⟨n1, o1⟩ := h3 hrep
  obtain ⟨n2, o2⟩ := h3' hrep
  have ha := abs_pos_of_ne h0
  have hrepx : ¬ Representable f q.abs := by rw [representable_abs hf]; exact hrep
  rw [isNeighbour_abs h0] at n1 n2
  generalize hs : decide (q < 0) = s at n1 n2
  have h1s : (g q).toRat? = some (Value.signRat s * (Value.signRat s * r)) := by
    rw [signRat_mul_signRat_mul]; exact h1
  have h1s' : (round f .odd q).1.toRat? = some (Value.signRat s * (Value.signRat s * r')) := by
    rw [signRat_mul_signRat_mul]; exact h1'
  suffices Value.signRat s * r = Value.signRat s * r' by
    have := congrArg (Value.signRat s * ·) this
    simpa only [signRat_mul_signRat_mul] using this
  -- if one is below and the other above, they are `lo` and `hi`, of different parity
  have key : ∀ {d u : Rat} {v w : Value f}, v.Valid → w.Valid → IsDown f q.abs d → IsUp f q.abs u →
      v.toRat? = some (Value.signRat s * d) → w.toRat? = some (Value.signRat s * u) →
      v.sig % 2 = 1 → w.sig % 2 = 1 → False := by
    intro d u v w hv hw hd hu e1 e2 p1 p2
    have hxm : q.abs ≤ f.maxFiniteRat := Rat.le_trans hu.2.1 (hu.1.le_maxFiniteRat hf)
    have hng : lo f q.abs ≠ q.abs := by
      intro e
      exact hrepx (representable_of_onGrid_nonneg hf ((lo_eq_iff hf ha).mp e) (Rat.le_of_lt ha) hxm)
    have hdl : d = lo f q.abs :=
      hd.unique (isDown_lo hf ha (Rat.le_trans (lo_le ha) hxm))
    have eru : ru f q.abs = hi f q.abs := by unfold ru; simp [hng]
    have hru : ru f q.abs ≤ f.maxFiniteRat := ru_le hf ha (maxFiniteRat_onGrid hf) hxm
    have hul : u = hi f q.abs := by rw [← eru]; exact hu.unique (isUp_ru hf ha hru)
    rw [hdl] at e1; rw [hul] at e2
    have := sig_lo hf ha hv e1
    have := sig_hi hf ha hw e2
    lia
  rcases n1 with n1 | n1 <;> rcases n2 with n2 | n2
  · exact n1.unique n2
  · exact (key (h.valid q) (R.valid q) n1 n2 h1s h1s' o1 o2).elim
  · exact (key (R.valid q) (h.valid q) n2 n1 h1s' h1s o2 o1).elim
  · exact n1.unique n2

/-! ## The flags

The specifications above characterise the value.  `FlagSpec` characterises the flags, again
without reference to `round`'s definition, following IEEE 754-2019 §7.4–7.6 with exceptions
masked and tininess detected after rounding:

* **precision** (inexact) iff the result's value differs from `q` (an infinity counts as
  different);
* **overflow** iff `q ≠ 0` and the magnitude of `q` rounded in direction `rm` on the grid of `f`
  with an unbounded exponent range above (`rmag`: the quantum of `q`'s binade, the subnormal
  quantum below `2^emin`) exceeds the largest finite value;
* **underflow** iff the result is inexact and `q ≠ 0` is *tiny*: rounded to `p` significant bits
  with an unbounded exponent range, its magnitude is below `2^emin` (`isTiny`);
* never invalid, divide-by-zero or denormal (those concern the operands of an operation, not the
  rounding of a rational).

`round_flagSpec` shows that `round` meets it, and `FlagSpec.eq_round` that a function meeting a
mode's value specification and `FlagSpec` is `round` itself, flags included
(`DownSpec.eq_round_flags`, ..., `OddSpec.eq_round_flags`).
-/

/-- Specification of the flags raised by rounding `q` in mode `rm`. -/
structure FlagSpec (f : Format) (rm : RoundingMode) (g : Rat → Value f × Flags) : Prop where
  precision : ∀ q, (g q).2.precision = decide ((g q).1.toRat? ≠ some q)
  overflow : ∀ q, (g q).2.overflow = decide (q ≠ 0 ∧ f.maxFiniteRat < rmag f rm (decide (q < 0)) q.abs)
  underflow : ∀ q, (g q).2.underflow = ((g q).2.precision && decide (q ≠ 0) && isTiny f rm q)
  invalid : ∀ q, (g q).2.invalid = false
  divByZero : ∀ q, (g q).2.divByZero = false
  denormal : ∀ q, (g q).2.denormal = false

/-- A value rounded up past `maxFinite` is not tiny. -/
theorem isTiny_false_of_overflow (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (h : f.maxFiniteRat < rmag f rm (decide (q < 0)) q.abs) : isTiny f rm q = false := by
  have ha := abs_pos_of_ne hq
  have hemin : (2 : Rat) ^ f.emin ≤ f.maxFiniteRat :=
    Rat.le_trans (RatPow.two_zpow_le_iff.mpr (emin_le_emax hf)) (pow_emax_le_maxFiniteRat hf)
  by_cases hE : f.emin ≤ floorLog2 q.abs
  · unfold isTiny
    simp only [abs_eq_ite]
    have hQ : floorLog2 q.abs - (f.fracBits : Int) = cellQ f q.abs := by
      unfold cellQ; rw [quantumExp_of_le hE]
    rw [hQ]
    change decide (rmag f rm (decide (q < 0)) q.abs < 2 ^ f.emin) = false
    simp only [decide_eq_false_iff_not]
    intro h'; grind
  · exfalso
    have hlt : q.abs < 2 ^ f.emin := lt_pow_of_floorLog2_lt ha (by lia)
    have hg : OnGrid f (2 ^ f.emin) := pow_onGrid hf (Int.le_refl _)
    have hle : rmag f rm (decide (q < 0)) q.abs ≤ 2 ^ f.emin := by
      rcases rmag_eq_lo_or_hi (f := f) (x := q.abs) rm (decide (q < 0)) with e | e <;> rw [e]
      · have := lo_le (f := f) ha; grind
      · exact hi_le hf ha hg hlt
    grind

/-- The overflow value is not `q` when `q` overflows. -/
theorem overflowValue_toRat?_ne (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (h : f.maxFiniteRat < rmag f rm (decide (q < 0)) q.abs) :
    (overflowValue f rm (decide (q < 0))).toRat? ≠ some q := by
  have ha := abs_pos_of_ne hq
  intro e
  have hm : ∀ s, (Value.maxFinite f s).toRat? = some q → q.abs = f.maxFiniteRat := by
    intro s e'
    rw [maxFinite_toRat? hf, Option.some.injEq] at e'
    rw [← e', abs_signRat_mul _ (Rat.le_of_lt (maxFiniteRat_pos hf))]
  have habs : q.abs = f.maxFiniteRat := by
    cases rm <;> cases hs : decide (q < 0) <;> rw [hs] at e <;>
      first | exact hm _ e | exact absurd e (by simp [overflowValue, Value.toRat?])
  rw [habs, rmag_of_onGrid hf (maxFiniteRat_pos hf) (maxFiniteRat_onGrid hf)] at h
  exact Rat.lt_irrefl h

/-- `signRat s * r = q` with `s` the sign of `q` iff `r = |q|`. -/
theorem signRat_mul_eq_iff (q r : Rat) :
    Value.signRat (decide (q < 0)) * r = q ↔ r = q.abs := by
  constructor
  · intro e
    have := congrArg (Value.signRat (decide (q < 0)) * ·) e
    simp only [signRat_mul_signRat_mul] at this
    rw [this]
    have := signRat_mul_abs q
    have := congrArg (Value.signRat (decide (q < 0)) * ·) this
    simp only [signRat_mul_signRat_mul] at this
    exact this.symm
  · intro e; rw [e]; exact signRat_mul_abs q

/-- `round` meets `FlagSpec`. -/
theorem round_flagSpec (hf : f.WF) (rm : RoundingMode) : FlagSpec f rm (round f rm) := by
  -- every field, by cases on `q = 0` and on overflow
  have key : ∀ q, q ≠ 0 →
      ((round f rm q).2.precision = decide ((round f rm q).1.toRat? ≠ some q) ∧
      (round f rm q).2.overflow = decide (q ≠ 0 ∧ f.maxFiniteRat < rmag f rm (decide (q < 0)) q.abs) ∧
      (round f rm q).2.underflow = ((round f rm q).2.precision && decide (q ≠ 0) && isTiny f rm q) ∧
      (round f rm q).2.invalid = false ∧ (round f rm q).2.divByZero = false ∧
      (round f rm q).2.denormal = false) := by
    intro q hq
    have C := round_cases hf rm hq
    rcases rat_lt_or_le f.maxFiniteRat (rmag f rm (decide (q < 0)) q.abs) with h | h
    · rw [C.1 h]
      simp only [overflowValue_toRat?_ne hf rm hq h, isTiny_false_of_overflow hf rm hq h, hq, h,
        not_false_eq_true, ne_eq, decide_true, and_self, Bool.and_false]
    · obtain ⟨be, m, -, -, h3, hp, ho, hu, hi, hd, hz⟩ := C.2 h
      refine ⟨?_, ?_, ?_, hi, hz, hd⟩
      · rw [hp, h3]
        simp only [ne_eq, Option.some.injEq, signRat_mul_eq_iff]
      · rw [ho]; simp only [ne_eq, hq, not_false_eq_true, true_and]
        exact (decide_eq_false (Rat.not_lt.mpr h)).symm
      · rw [hu, hp]; simp [hq]
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩ <;>
    (by_cases hq : q = 0
     · subst hq; have z := round_zero_toRat? (f := f) rm; (rw [round_zero] at z ⊢) <;> simp [z]
     · have := key q hq; grind)

private theorem flags_ext {a b : Flags} (h1 : a.invalid = b.invalid) (h2 : a.denormal = b.denormal)
    (h3 : a.divByZero = b.divByZero) (h4 : a.overflow = b.overflow) (h5 : a.underflow = b.underflow)
    (h6 : a.precision = b.precision) : a = b := by
  cases a; cases b; simp_all

/-- **Uniqueness with flags**: a function whose values are those of `round` and whose flags
meet `FlagSpec` is `round`. -/
theorem FlagSpec.eq_round (hf : f.WF) {rm : RoundingMode} {g : Rat → Value f × Flags}
    (hv : (fun q => (g q).1) = fun q => (round f rm q).1) (h : FlagSpec f rm g) : g = round f rm := by
  have R := round_flagSpec hf rm
  funext q
  have e1 : (g q).1 = (round f rm q).1 := congrFun hv q
  have ep : (g q).2.precision = (round f rm q).2.precision := by rw [h.precision, R.precision, e1]
  refine Prod.ext e1 (flags_ext ?_ ?_ ?_ ?_ ?_ ep)
  · rw [h.invalid, R.invalid]
  · rw [h.denormal, R.denormal]
  · rw [h.divByZero, R.divByZero]
  · rw [h.overflow, R.overflow]
  · rw [h.underflow, R.underflow, ep]

/-- **Uniqueness** of `round` toward negative, value and flags. -/
theorem DownSpec.eq_round_flags (hf : f.WF) {g : Rat → Value f × Flags}
    (h : DownSpec f (fun q => (g q).1)) (hfl : FlagSpec f .down g) : g = round f .down :=
  hfl.eq_round hf (h.eq_round hf)

/-- **Uniqueness** of `round` toward positive, value and flags. -/
theorem UpSpec.eq_round_flags (hf : f.WF) {g : Rat → Value f × Flags}
    (h : UpSpec f (fun q => (g q).1)) (hfl : FlagSpec f .up g) : g = round f .up :=
  hfl.eq_round hf (h.eq_round hf)

/-- **Uniqueness** of `round` toward zero, value and flags. -/
theorem TowardZeroSpec.eq_round_flags (hf : f.WF) {g : Rat → Value f × Flags}
    (h : TowardZeroSpec f (fun q => (g q).1)) (hfl : FlagSpec f .towardZero g) :
    g = round f .towardZero :=
  hfl.eq_round hf (h.eq_round hf)

/-- **Uniqueness** of `round` to nearest, ties to even, value and flags. -/
theorem NearestEvenSpec.eq_round_flags (hf : f.WF) {g : Rat → Value f × Flags}
    (h : NearestEvenSpec f (fun q => (g q).1)) (hfl : FlagSpec f .nearestEven g) :
    g = round f .nearestEven :=
  hfl.eq_round hf (h.eq_round hf)

/-- **Uniqueness** of `round` to nearest, ties away from zero, value and flags. -/
theorem NearestAwaySpec.eq_round_flags (hf : f.WF) {g : Rat → Value f × Flags}
    (h : NearestAwaySpec f (fun q => (g q).1)) (hfl : FlagSpec f .nearestAway g) :
    g = round f .nearestAway :=
  hfl.eq_round hf (h.eq_round hf)

/-- **Uniqueness** of round-to-odd, value and flags. -/
theorem OddSpec.eq_round_flags (hf : f.WF) {g : Rat → Value f × Flags}
    (h : OddSpec f (fun q => (g q).1)) (hfl : FlagSpec f .odd g) : g = round f .odd :=
  hfl.eq_round hf (h.eq_round hf)

end IEEEFloat
