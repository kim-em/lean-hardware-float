/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.Grid
public import X86Float.Spec.Bijection

@[expose] public section

/-!
# Exactness by representability

* `Representable f q`: `q` is the value of some valid finite value of `f`.
* `representable_iff`: `q` is representable iff `q = 0`, or `|q| ≤ maxFiniteRat` and `q` is
  an integer multiple of the spacing `2^quantumExp (log₂ |q|)` of its binade.
* `round_exact_iff`: rounding raises no precision flag exactly when `q` is representable, and
  then the result is `q` (`round_toRat_of_representable`).
* `roundBits_toRat`: rounding the value of a finite nonzero encoding gives that encoding back.
* Corollaries for integers and for conversion between formats.

The key structural lemma is `round_finite`/`round_overflow`: `round f rm q` for `q ≠ 0` is
`± rmag` (the rounded magnitude, see `X86Float.Theory.Grid`) unless that exceeds
`maxFiniteRat`, in which case it is the overflow value.
-/

namespace X86Float

open RatPow Grid

/-- `q` is representable in `f`: it is the value of a valid finite value of `f`. -/
def Representable (f : Format) (q : Rat) : Prop :=
  ∃ v : Value f, v.Valid ∧ v.toRat? = some q

namespace Value

variable {f : Format}

theorem signRat_mul_self (s : Bool) : signRat s * signRat s = 1 := by
  cases s <;> simp [signRat] <;> grind

theorem signRat_ne_zero (s : Bool) : signRat s ≠ 0 := by
  cases s <;> simp [signRat] <;> grind

theorem toRat?_finite (s : Bool) (be m : Nat) :
    (finite s be m : Value f).toRat? =
      some (signRat s * ((finite s be m : Value f).sig : Rat) * 2 ^ (finite s be m : Value f).qexp) :=
  rfl

theorem qexp_finite_zero (s : Bool) (m : Nat) : (finite s 0 m : Value f).qexp = f.minQuantumExp := by
  simp [qexp, Format.minQuantumExp, Format.emin]

theorem qexp_finite_pos (s : Bool) {be : Nat} (m : Nat) (h : be ≠ 0) :
    (finite s be m : Value f).qexp = (be : Int) - f.bias - f.fracBits := by
  simp only [qexp]; congr; omega

theorem sig_finite_zero (s : Bool) (m : Nat) : (finite s 0 m : Value f).sig = m := rfl

theorem sig_finite_pos (s : Bool) {be : Nat} (m : Nat) (h : be ≠ 0) :
    (finite s be m : Value f).sig = 2 ^ f.fracBits + m := by
  simp [sig, h]

/-- Range facts of a valid finite value: `sig < 2^p`, `minQuantumExp ≤ qexp ≤ maxQuantumExp`,
and either `qexp = minQuantumExp` or the significand is normal. -/
theorem finite_facts (hf : f.WF) {s : Bool} {be m : Nat} (hv : (finite s be m : Value f).Valid) :
    (finite s be m : Value f).sig < 2 ^ f.p ∧
    f.minQuantumExp ≤ (finite s be m : Value f).qexp ∧
    (finite s be m : Value f).qexp ≤ f.maxQuantumExp ∧
    ((finite s be m : Value f).qexp = f.minQuantumExp ∨ 2 ^ f.fracBits ≤ (finite s be m : Value f).sig) ∧
    (be = 0 ↔ (finite s be m : Value f).sig < 2 ^ f.fracBits) := by
  obtain ⟨hbe, hm⟩ := hv
  have hb := bias_eq hf
  have hp := two_pow_p hf
  unfold Format.maxBExp at hbe
  by_cases h0 : be = 0
  · subst h0
    rw [qexp_finite_zero, sig_finite_zero]
    have := minQuantumExp_le_maxQuantumExp hf
    refine ⟨by omega, by omega, this, Or.inl rfl, by simp [hm]⟩
  · rw [qexp_finite_pos s m h0, sig_finite_pos s m h0]
    unfold Format.minQuantumExp Format.maxQuantumExp Format.emin Format.emax
    refine ⟨by omega, by omega, by omega, Or.inr (by omega), by simp [h0]⟩

theorem toRat?_sig_eq (hf : f.WF) {s : Bool} {be m : Nat} (hv : (finite s be m : Value f).Valid)
    (h : (finite s be m : Value f).sig = 0) : be = 0 ∧ m = 0 := by
  have := (finite_facts hf hv).2.2.2.2
  have h0 : be = 0 := this.mpr (by rw [h]; exact Nat.two_pow_pos _)
  subst h0; exact ⟨rfl, h⟩

/-- **Valid finite values are determined by their sign and their rational value.** -/
theorem finite_eq_of_toRat? (hf : f.WF) {be m be' m' : Nat} {s s' : Bool}
    (hv : (finite s be m : Value f).Valid) (hw : (finite s' be' m' : Value f).Valid) (hs : s = s')
    (h : (finite s be m : Value f).toRat? = (finite s' be' m' : Value f).toRat?) :
    (finite s be m : Value f) = finite s' be' m' := by
  subst hs
  rw [toRat?_finite, toRat?_finite, Option.some.injEq] at h
  have h' : ((finite s be m : Value f).sig : Rat) * 2 ^ (finite s be m : Value f).qexp =
      ((finite s be' m' : Value f).sig : Rat) * 2 ^ (finite s be' m' : Value f).qexp := by
    have := congrArg (signRat s * ·) h
    simp only [← Rat.mul_assoc, signRat_mul_self, Rat.one_mul] at this
    exact this
  have F := finite_facts hf hv
  have F' := finite_facts hf hw
  generalize hS : (finite s be m : Value f).sig = S at h' F
  generalize hS' : (finite s be' m' : Value f).sig = S' at h' F'
  generalize hA : (finite s be m : Value f).qexp = A at h' F
  generalize hA' : (finite s be' m' : Value f).qexp = A' at h' F'
  rcases Nat.eq_zero_or_pos S' with h0 | hpos
  · subst h0
    have hS0 : S = 0 := by
      have h'' : (S : Rat) * 2 ^ A = 0 := by rw [h']; simp
      false_or_by_contra
      have := natMul_pow_pos (show 0 < S by omega) A
      grind
    subst hS0
    obtain ⟨rfl, rfl⟩ := toRat?_sig_eq hf hv hS
    obtain ⟨rfl, rfl⟩ := toRat?_sig_eq hf hw hS'
    rfl
  obtain ⟨rfl, rfl⟩ := canon_unique hf h' F.1 F'.1 F.2.1 F'.2.1 F.2.2.2.1 F'.2.2.2.1 hpos
  by_cases h0 : be = 0
  · have h0' : be' = 0 := F'.2.2.2.2.mpr (F.2.2.2.2.mp h0)
    subst h0 h0'
    rw [sig_finite_zero, sig_finite_zero] at *
    rw [hS, hS']
  · have h0' : be' ≠ 0 := fun h => h0 (F.2.2.2.2.mpr (F'.2.2.2.2.mp h))
    rw [sig_finite_pos s m h0] at hS
    rw [sig_finite_pos s m' h0'] at hS'
    rw [qexp_finite_pos s m h0] at hA
    rw [qexp_finite_pos s m' h0'] at hA'
    have : be = be' := by omega
    subst this
    have : m = m' := by omega
    subst this; rfl

end Value


/-! ## The structure of `round` -/

namespace Grid

variable {f : Format}

theorem abs_eq_ite (q : Rat) : (if decide (q < 0) = true then -q else q) = q.abs := by
  unfold Rat.abs
  by_cases h : q < 0
  · simp only [h, decide_true, ↓reduceIte]
    have : ¬ 0 ≤ q := by grind
    simp [this]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have : 0 ≤ q := by grind
    simp [this]

theorem abs_pos_of_ne {q : Rat} (hq : q ≠ 0) : 0 < q.abs := by
  unfold Rat.abs; split <;> grind

theorem signRat_mul_abs (q : Rat) : Value.signRat (decide (q < 0)) * q.abs = q := by
  unfold Rat.abs Value.signRat
  by_cases h : q < 0
  · have : ¬ 0 ≤ q := by grind
    simp only [h, this, decide_true, ↓reduceIte]; grind
  · have : 0 ≤ q := by grind
    simp [h, this]

/-- The packing step of `round`: what it does with a rounded significand `M ≤ 2^p` and
quantum exponent `Q`. -/
theorem pack_cases (hf : f.WF) (rm : RoundingMode) (neg : Bool) (M : Nat) (Q : Int)
    (hM : M ≤ 2 ^ f.p) (hQ : f.minQuantumExp ≤ Q) (hQn : Q ≠ f.minQuantumExp → 2 ^ f.fracBits ≤ M)
    (fl : Flags) :
    (f.maxFiniteRat < (M : Rat) * 2 ^ Q →
      (let (m, Q) := if M = 2 ^ f.p then (2 ^ f.fracBits, Q + 1) else (M, Q)
       if f.maxQuantumExp < Q then
         (overflowValue f rm neg, ({ overflow := true, precision := true } : Flags))
       else if m < 2 ^ f.fracBits then (Value.finite neg 0 m, fl)
       else (.finite neg (Q - (f.emin - f.fracBits) + 1).toNat (m - 2 ^ f.fracBits), fl)) =
        (overflowValue f rm neg, { overflow := true, precision := true })) ∧
    ((M : Rat) * 2 ^ Q ≤ f.maxFiniteRat →
      ∃ be m, (let (m, Q) := if M = 2 ^ f.p then (2 ^ f.fracBits, Q + 1) else (M, Q)
       if f.maxQuantumExp < Q then
         (overflowValue f rm neg, ({ overflow := true, precision := true } : Flags))
       else if m < 2 ^ f.fracBits then (Value.finite neg 0 m, fl)
       else (.finite neg (Q - (f.emin - f.fracBits) + 1).toNat (m - 2 ^ f.fracBits), fl)) =
        (Value.finite neg be m, fl) ∧ (Value.finite neg be m : Value f).Valid ∧
        (Value.finite neg be m : Value f).toRat? = some (Value.signRat neg * ((M : Rat) * 2 ^ Q))) := by
  have hb := bias_eq hf
  have hp := two_pow_p hf
  have h4 : 4 ≤ 2 ^ f.e := by
    have := Nat.pow_le_pow_right (n := 2) (by omega) hf.1; simpa using this
  have hfb := Nat.two_pow_pos f.fracBits
  have hQe : f.minQuantumExp = 1 - (f.bias : Int) - f.fracBits := rfl
  have hemin : f.emin = 1 - (f.bias : Int) := rfl
  have hmaxB : f.maxBExp = 2 ^ f.e - 1 := rfl
  have hQx : f.maxQuantumExp = (f.bias : Int) - f.fracBits := rfl
  have hemax : f.emax = f.maxQuantumExp + (f.fracBits : Nat) := by
    unfold Format.maxQuantumExp; omega
  have hmaxF : f.maxFiniteRat = ((2 ^ f.p - 1 : Nat) : Rat) * 2 ^ f.maxQuantumExp := rfl
  by_cases hc : M = 2 ^ f.p
  · subst hc
    simp only [↓reduceIte]
    have hlt : ¬ (2 ^ f.fracBits < 2 ^ f.fracBits) := Nat.lt_irrefl _
    have e : ((2 ^ f.p : Nat) : Rat) * 2 ^ Q = 2 ^ ((Q + 1) + (f.fracBits : Nat)) := by
      rw [← pow_add_nat]; congr 1; have := fracBits_add_one hf; omega
    constructor
    · intro h
      have : f.maxQuantumExp < Q + 1 := by
        false_or_by_contra
        have h1 := pow_le_pow_iff.mpr (show Q + 1 + (f.fracBits : Nat) ≤ f.emax by omega)
        have h2 := pow_emax_le_maxFiniteRat hf
        rw [e] at h; grind
      simp [this]
    · intro h
      have : ¬ f.maxQuantumExp < Q + 1 := by
        intro h'
        have h1 : f.maxFiniteRat < ((2 ^ f.p : Nat) : Rat) * 2 ^ f.maxQuantumExp := by
          rw [hmaxF, mul_pow_lt_iff, Rat.natCast_lt_natCast]; omega
        have h2 := (mul_pow_le_iff (x := ((2 ^ f.p : Nat) : Rat)) (y := ((2 ^ f.p : Nat) : Rat))
          f.maxQuantumExp).mpr Rat.le_refl
        have h3 : ((2 ^ f.p : Nat) : Rat) * 2 ^ f.maxQuantumExp ≤ ((2 ^ f.p : Nat) : Rat) * 2 ^ Q := by
          have := pow_le_pow_iff.mpr (show f.maxQuantumExp ≤ Q by omega)
          exact Rat.mul_le_mul_of_nonneg_left this (Rat.natCast_nonneg)
        grind
      simp only [this, ↓reduceIte, hlt]
      refine ⟨_, _, rfl, ⟨?_, by omega⟩, ?_⟩
      · omega
      · have hne : (Q + 1 - (f.emin - (f.fracBits : Int)) + 1).toNat ≠ 0 := by
          omega
        rw [Value.toRat?_finite, Value.sig_finite_pos _ _ hne, Value.qexp_finite_pos _ _ hne]
        congr 1
        rw [e, Rat.mul_assoc]; congr 1
        rw [Nat.sub_self, Nat.add_zero, ← pow_add_nat]
        congr 1; omega
  · have hM' : M < 2 ^ f.p := by omega
    simp only [hc, ↓reduceIte]
    constructor
    · intro h
      have : f.maxQuantumExp < Q := by
        false_or_by_contra
        have h1 : (M : Rat) * 2 ^ Q ≤ ((2 ^ f.p - 1 : Nat) : Rat) * 2 ^ Q := by
          rw [mul_pow_le_iff, Rat.natCast_le_natCast]; omega
        have h2 := Rat.mul_le_mul_of_nonneg_left (pow_le_pow_iff.mpr (show Q ≤ f.maxQuantumExp by omega))
          (Rat.natCast_nonneg (a := 2 ^ f.p - 1))
        rw [← hmaxF] at h2; grind
      simp [this]
    · intro h
      have : ¬ f.maxQuantumExp < Q := by
        intro h'
        have hM2 := hQn (by have := minQuantumExp_le_maxQuantumExp hf; omega)
        have h1 := (pow_le_natMul (m := M) Q).mpr hM2
        have h2 := pow_le_pow_iff.mpr (show f.emax + 1 ≤ Q + (f.fracBits : Nat) by omega)
        have h3 := maxFiniteRat_lt hf
        grind
      simp only [this, ↓reduceIte]
      by_cases hs : M < 2 ^ f.fracBits
      · simp only [hs, ↓reduceIte]
        refine ⟨_, _, rfl, ⟨?_, hs⟩, ?_⟩
        · omega
        · rw [Value.toRat?_finite, Value.sig_finite_zero, Value.qexp_finite_zero, Rat.mul_assoc]
          have : Q = f.minQuantumExp := by
            false_or_by_contra; have := hQn (by assumption); omega
          rw [this]
      · simp only [hs, ↓reduceIte]
        have hne : (Q - (f.emin - (f.fracBits : Int)) + 1).toNat ≠ 0 := by
          omega
        refine ⟨_, _, rfl, ⟨?_, ?_⟩, ?_⟩
        · omega
        · omega
        · rw [Value.toRat?_finite, Value.sig_finite_pos _ _ hne, Value.qexp_finite_pos _ _ hne,
            Rat.mul_assoc]
          have e1 : 2 ^ f.fracBits + (M - 2 ^ f.fracBits) = M := by omega
          have e2 : (((Q - (f.emin - (f.fracBits : Int)) + 1).toNat : Nat) : Int) - f.bias - f.fracBits
              = Q := by omega
          rw [e1, e2]


/-- **The structure of `round`.**  For `q ≠ 0` let `r = rmag f rm (q < 0) |q|` be the rounded
magnitude.  If `r > maxFiniteRat` the result is the overflow value with the overflow and precision
flags; otherwise it is the valid finite value `± r` with the sign of `q`, and the precision flag
says whether `r ≠ |q|`. -/
theorem round_cases (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) :
    (f.maxFiniteRat < rmag f rm (decide (q < 0)) q.abs →
      round f rm q = (overflowValue f rm (decide (q < 0)), { overflow := true, precision := true })) ∧
    (rmag f rm (decide (q < 0)) q.abs ≤ f.maxFiniteRat →
      ∃ be m, (round f rm q).1 = .finite (decide (q < 0)) be m ∧
        (Value.finite (decide (q < 0)) be m : Value f).Valid ∧
        (round f rm q).1.toRat? =
          some (Value.signRat (decide (q < 0)) * rmag f rm (decide (q < 0)) q.abs) ∧
        (round f rm q).2.precision = decide (rmag f rm (decide (q < 0)) q.abs ≠ q.abs) ∧
        (round f rm q).2.overflow = false ∧
        (round f rm q).2.underflow =
          (decide (rmag f rm (decide (q < 0)) q.abs ≠ q.abs) && isTiny f rm q) ∧
        (round f rm q).2.invalid = false ∧ (round f rm q).2.denormal = false ∧
        (round f rm q).2.divByZero = false) := by
  have ha := abs_pos_of_ne hq
  have hT := cellT_lt hf ha
  have hcases := roundToInt_cases rm (decide (q < 0)) (q.abs / 2 ^ cellQ f q.abs)
  rw [cellT_def] at hcases
  have hQmin := minQuantumExp_le (f := f) (Rat'.log2 q.abs)
  have hQn : f.quantumExp (Rat'.log2 q.abs) ≠ f.minQuantumExp →
      2 ^ f.fracBits ≤ roundToInt rm (decide (q < 0)) (q.abs / 2 ^ cellQ f q.abs) := by
    intro h
    have : f.emin ≤ Rat'.log2 q.abs := by
      false_or_by_contra; exact h (quantumExp_of_lt (by omega))
    have := cellT_ge (f := f) ha this
    omega
  have hM : roundToInt rm (decide (q < 0)) (q.abs / 2 ^ cellQ f q.abs) ≤ 2 ^ f.p := by omega
  have P := pack_cases hf rm (decide (q < 0)) _ _ hM hQmin hQn
    { precision := decide ((roundToInt rm (decide (q < 0)) (q.abs / 2 ^ cellQ f q.abs) : Rat) *
          2 ^ cellQ f q.abs ≠ q.abs),
      underflow := decide ((roundToInt rm (decide (q < 0)) (q.abs / 2 ^ cellQ f q.abs) : Rat) *
          2 ^ cellQ f q.abs ≠ q.abs) && isTiny f rm q }
  unfold round
  simp only [hq, ↓reduceIte, abs_eq_ite]
  unfold rmag
  unfold cellQ at P
  simp only at P
  refine ⟨fun h => P.1 h, fun h => ?_⟩
  obtain ⟨be, m, h1, h2, h3⟩ := P.2 h
  refine ⟨be, m, ?_, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h1] <;> first | exact h3 | rfl

end Grid

end X86Float

namespace X86Float

open RatPow Grid

variable {f : Format}

/-! ## Representable values -/

theorem Grid.abs_signRat_mul (s : Bool) {x : Rat} (hx : 0 ≤ x) : (Value.signRat s * x).abs = x := by
  cases s
  · simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]; exact Rat.abs_of_nonneg hx
  · simp only [Value.signRat, ↓reduceIte]
    rw [show (-1 : Rat) * x = -x by grind, Rat.abs_neg]; exact Rat.abs_of_nonneg hx

theorem Grid.onGrid_abs {x : Rat} : OnGrid f x.abs ↔ OnGrid f x := by
  unfold Rat.abs; split
  · exact Iff.rfl
  · exact onGrid_neg

theorem Grid.abs_abs (x : Rat) : x.abs.abs = x.abs := Rat.abs_of_nonneg Rat.abs_nonneg

theorem round_zero (rm : RoundingMode) : round f rm 0 = (Value.zero false, {}) := by
  simp [round]

theorem representable_zero (hf : f.WF) : Representable f 0 := by
  refine ⟨Value.zero false, ⟨?_, Nat.two_pow_pos _⟩, ?_⟩
  · have := bias_eq hf; unfold Format.maxBExp; omega
  · simp [Value.zero, Value.toRat?, Value.sig]

theorem representable_neg {q : Rat} : Representable f (-q) ↔ Representable f q := by
  have key : ∀ q : Rat, Representable f q → Representable f (-q) := by
    rintro q ⟨v, hv, hq⟩
    cases v with
    | finite s be m =>
      refine ⟨.finite (!s) be m, hv, ?_⟩
      simp only [Value.toRat?, Option.some.injEq] at hq ⊢
      rw [← hq]; cases s <;> simp [Value.signRat, Value.sig, Value.qexp] <;> grind
    | inf _ => simp [Value.toRat?] at hq
    | nan _ _ => simp [Value.toRat?] at hq
  exact ⟨fun h => by have := key _ h; rwa [Rat.neg_neg] at this, key q⟩

/-- The value, sign and range facts of a representable rational. -/
theorem Representable.exists_finite {q : Rat} (h : Representable f q) :
    ∃ s be m, (Value.finite s be m : Value f).Valid ∧
      (Value.finite s be m : Value f).toRat? = some q := by
  obtain ⟨v, hv, hq⟩ := h
  cases v with
  | finite s be m => exact ⟨s, be, m, hv, hq⟩
  | inf _ => simp [Value.toRat?] at hq
  | nan _ _ => simp [Value.toRat?] at hq

/-- A representable rational is on the grid and at most `maxFiniteRat` in magnitude. -/
theorem Representable.onGrid (hf : f.WF) {q : Rat} (h : Representable f q) :
    OnGrid f q ∧ q.abs ≤ f.maxFiniteRat := by
  obtain ⟨s, be, m, hv, hq⟩ := h.exists_finite
  have F := Value.finite_facts hf hv
  rw [Value.toRat?_finite, Option.some.injEq, Rat.mul_assoc] at hq
  subst hq
  rw [← onGrid_abs, abs_signRat_mul _ (natMul_pow_nonneg _ _)]
  refine ⟨onGrid_natMul_lt hf F.1 F.2.1, ?_⟩
  unfold Format.maxFiniteRat
  have h1 : ((Value.finite s be m : Value f).sig : Rat) * 2 ^ (Value.finite s be m : Value f).qexp ≤
      ((2 ^ f.p - 1 : Nat) : Rat) * 2 ^ (Value.finite s be m : Value f).qexp := by
    rw [mul_pow_le_iff, Rat.natCast_le_natCast]; omega
  have h2 := Rat.mul_le_mul_of_nonneg_left (pow_le_pow_iff.mpr F.2.2.1)
    (Rat.natCast_nonneg (a := 2 ^ f.p - 1))
  grind

/-- A grid point of magnitude at most `maxFiniteRat` is representable (it is what `round`
returns for it). -/
theorem representable_of_onGrid (hf : f.WF) {q : Rat} (h : OnGrid f q)
    (hb : q.abs ≤ f.maxFiniteRat) : Representable f q := by
  by_cases hq : q = 0
  · subst hq; exact representable_zero hf
  have ha := abs_pos_of_ne hq
  have hr := rmag_of_onGrid hf ha (onGrid_abs.mpr h) .towardZero (decide (q < 0))
  obtain ⟨be, m, h1, h2, h3, -⟩ := (round_cases hf .towardZero hq).2 (by rw [hr]; exact hb)
  refine ⟨_, h2, ?_⟩
  rw [← h1, h3, hr, signRat_mul_abs]

/-- **Representability by spacing**: `q` is representable iff it is on the grid (an integer
multiple of the spacing of its binade) and at most `maxFiniteRat` in magnitude. -/
theorem representable_iff (hf : f.WF) {q : Rat} :
    Representable f q ↔ OnGrid f q ∧ q.abs ≤ f.maxFiniteRat :=
  ⟨fun h => h.onGrid hf, fun h => representable_of_onGrid hf h.1 h.2⟩

/-- The same, spelled out: `q = 0`, or `|q| ≤ maxFinite` and `q = k · 2^quantumExp (log₂ |q|)`
for an integer `k`. -/
theorem representable_iff_spacing (hf : f.WF) {q : Rat} :
    Representable f q ↔ q = 0 ∨
      (q.abs ≤ f.maxFiniteRat ∧ ∃ k : Int, q = (k : Rat) * 2 ^ f.quantumExp (Rat'.log2 q.abs)) := by
  rw [representable_iff hf]
  constructor
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩
  · rintro (h | ⟨h1, h2⟩)
    · subst h; exact ⟨onGrid_zero, by simp [Rat.abs]; exact Rat.le_of_lt (maxFiniteRat_pos hf)⟩
    · exact ⟨h2, h1⟩

/-- Equivalently, with the bound `|q| < 2^(emax+1)`. -/
theorem representable_iff_lt (hf : f.WF) {q : Rat} :
    Representable f q ↔ OnGrid f q ∧ q.abs < 2 ^ (f.emax + 1) := by
  rw [representable_iff hf]
  constructor
  · rintro ⟨h1, h2⟩; have := maxFiniteRat_lt hf; exact ⟨h1, by grind⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases hq : q = 0
    · subst hq; simp [Rat.abs]; exact Rat.le_of_lt (maxFiniteRat_pos hf)
    · exact le_maxFiniteRat_of_onGrid hf (onGrid_abs.mpr h1) (abs_pos_of_ne hq) h2

theorem representable_abs (hf : f.WF) {q : Rat} : Representable f q.abs ↔ Representable f q := by
  rw [representable_iff hf, representable_iff hf, onGrid_abs, abs_abs]

/-! ## Exactness by representability -/

/-- For nonzero `q`, the rounded magnitude is `|q|` itself iff `q` is representable (given
that it does not overflow). -/
theorem rmag_eq_abs_iff (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) :
    rmag f rm (decide (q < 0)) q.abs = q.abs ∧ q.abs ≤ f.maxFiniteRat ↔ Representable f q := by
  rw [representable_iff hf, ← onGrid_abs, ← rmag_eq_self_iff hf (abs_pos_of_ne hq) rm (decide (q < 0))]

/-- **Exactness by representability**: rounding raises no precision flag exactly when `q` is
representable. -/
theorem round_exact_iff (hf : f.WF) (rm : RoundingMode) (q : Rat) :
    (round f rm q).2.precision = false ↔ Representable f q := by
  by_cases hq : q = 0
  · subst hq; simp only [round_zero, representable_zero hf]
  have C := round_cases hf rm hq
  rw [← rmag_eq_abs_iff hf rm hq]
  rcases rat_lt_or_le f.maxFiniteRat (rmag f rm (decide (q < 0)) q.abs) with h | h
  · rw [C.1 h]
    simp only [Bool.true_eq_false, false_iff]
    intro ⟨h1, h2⟩; rw [h1] at h; grind
  · obtain ⟨be, m, -, -, -, hp, -⟩ := C.2 h
    rw [hp]
    simp only [decide_eq_false_iff_not, Classical.not_not]
    constructor
    · intro h'; exact ⟨h', by rw [← h']; exact h⟩
    · intro h'; exact h'.1

/-- Rounding a representable rational gives exactly that rational (in every mode). -/
theorem round_toRat?_of_representable (hf : f.WF) (rm : RoundingMode) {q : Rat}
    (h : Representable f q) : (round f rm q).1.toRat? = some q := by
  by_cases hq : q = 0
  · subst hq; simp [round_zero, Value.zero, Value.toRat?, Value.sig]
  obtain ⟨hr, hb⟩ := (rmag_eq_abs_iff hf rm hq).mpr h
  obtain ⟨be, m, -, -, h3, -⟩ := (round_cases hf rm hq).2 (by rw [hr]; exact hb)
  rw [h3, hr, signRat_mul_abs]

/-- The rounded value of a representable rational is a valid finite value with the sign of `q`
(for `q ≠ 0`). -/
theorem round_of_representable (hf : f.WF) (rm : RoundingMode) {q : Rat} (h : Representable f q)
    (hq : q ≠ 0) :
    ∃ be m, (round f rm q).1 = .finite (decide (q < 0)) be m ∧
      (Value.finite (decide (q < 0)) be m : Value f).Valid ∧
      (round f rm q).1.toRat? = some q ∧ (round f rm q).2 = {} := by
  obtain ⟨hr, hb⟩ := (rmag_eq_abs_iff hf rm hq).mpr h
  obtain ⟨be, m, h1, h2, h3, hp, ho, hu, hi, hd, hz⟩ := (round_cases hf rm hq).2 (by rw [hr]; exact hb)
  refine ⟨be, m, h1, h2, by rw [h3, hr, signRat_mul_abs], ?_⟩
  rw [hr] at hp hu
  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and] at hp hu
  revert hp ho hu hi hd hz
  generalize (round f rm q).2 = fl
  cases fl; simp_all

/-! ## Rounding the value of an encoding -/

theorem Value.sign_eq_of_toRat? {s : Bool} {be m : Nat} {q : Rat}
    (h : (Value.finite s be m : Value f).toRat? = some q) (hq : q ≠ 0) : decide (q < 0) = s := by
  rw [Value.toRat?_finite, Option.some.injEq, Rat.mul_assoc] at h
  subst h
  have : 0 ≤ ((Value.finite s be m : Value f).sig : Rat) * 2 ^ (Value.finite s be m : Value f).qexp :=
    natMul_pow_nonneg _ _
  cases s <;> simp only [Value.signRat] at hq ⊢ <;> simp <;> grind

/-- **Rounding the value of a finite nonzero encoding gives the encoding back**, in every
mode, with no flags.  (Zeros round to `+0`: see `roundBits_zero`.) -/
theorem roundBits_rat (hf : f.WF) (rm : RoundingMode) (b : Bits f) (hfin : (decode b).isFinite)
    (hnz : (decode b).rat ≠ 0) : roundBits f rm (decode b).rat = (b, {}) := by
  have hv := decode_valid b
  generalize hd : decode b = v at hfin hnz hv
  cases v with
  | inf _ => simp [Value.isFinite] at hfin
  | nan _ _ => simp [Value.isFinite] at hfin
  | finite s be m =>
    have hq : (Value.finite s be m : Value f).toRat? = some (Value.finite s be m : Value f).rat := rfl
    have hrep : Representable f (Value.finite s be m : Value f).rat := ⟨_, hv, hq⟩
    obtain ⟨be', m', h1, h2, h3, hfl⟩ := round_of_representable hf rm hrep hnz
    have hs := Value.sign_eq_of_toRat? hq hnz
    rw [hs] at h1 h2
    have he : (Value.finite s be' m' : Value f) = .finite s be m :=
      Value.finite_eq_of_toRat? hf h2 hv rfl (by rw [← h1, h3, hq])
    unfold roundBits
    generalize hR : round f rm (Value.finite s be m : Value f).rat = R at h1 hfl
    obtain ⟨R1, R2⟩ := R
    simp only at h1 hfl ⊢
    rw [h1, he, ← hd, encode_decode, hfl]

theorem roundBits_zero (rm : RoundingMode) : roundBits f rm 0 = (encode (Value.zero false), {}) := by
  simp [roundBits, round_zero]

end X86Float

namespace X86Float

open RatPow Grid

variable {f : Format}

/-! ## Integers -/

theorem Grid.abs_intCast (n : Int) : (n : Rat).abs = ((n.natAbs : Nat) : Rat) := by
  rcases Int.natAbs_eq n with h | h
  · rw [h, Int.natAbs_natCast, Rat.intCast_natCast]
    exact Rat.abs_of_nonneg (Rat.natCast_nonneg)
  · rw [h, Int.natAbs_neg, Int.natAbs_natCast, Rat.intCast_neg, Rat.abs_neg, Rat.intCast_natCast]
    exact Rat.abs_of_nonneg (Rat.natCast_nonneg)

/-- **Representable integers**: an integer `n` is representable iff `|n| ≤ maxFinite` and `n`
is a multiple of its local spacing `2^Q`, `Q = quantumExp (log₂ |n|)` (automatic when `Q ≤ 0`). -/
theorem representable_int_iff (hf : f.WF) (n : Int) :
    Representable f n ↔ (n : Rat).abs ≤ f.maxFiniteRat ∧
      (f.quantumExp (Rat'.log2 (n : Rat).abs) ≤ 0 ∨
        2 ^ (f.quantumExp (Rat'.log2 (n : Rat).abs)).toNat ∣ n.natAbs) := by
  rw [representable_iff hf]
  generalize hQ : f.quantumExp (Rat'.log2 (n : Rat).abs) = Q
  have hG : OnGrid f (n : Rat) ↔ ∃ k : Int, (n : Rat) = (k : Rat) * 2 ^ Q := by
    unfold OnGrid; rw [hQ]
  rw [hG, and_comm]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k, hk⟩
    rcases Int.lt_or_le 0 Q with hQ0 | hQ0
    · right
      rw [← two_zpow_toNat (Int.le_of_lt hQ0), ← Rat.intCast_natCast, ← Rat.intCast_mul,
        Rat.intCast_inj] at hk
      rw [hk, Int.natAbs_mul]
      exact Nat.dvd_mul_left _ _
    · left; exact hQ0
  · rintro (hQ0 | hd)
    · refine ⟨n * ((2 ^ (-Q).toNat : Nat) : Int), ?_⟩
      rw [Rat.intCast_mul, Rat.intCast_natCast, two_zpow_toNat (by omega), Rat.mul_assoc,
        ← two_zpow_add, show -Q + Q = (0 : Int) by omega, show (2 : Rat) ^ (0 : Int) = 1 from rfl,
        Rat.mul_one]
    · rcases Int.lt_or_le 0 Q with hQ0 | hQ0
      · have : ((2 ^ Q.toNat : Nat) : Int) ∣ n := Int.ofNat_dvd_left.mpr hd
        obtain ⟨c, hc⟩ := this
        refine ⟨c, ?_⟩
        rw [← two_zpow_toNat (Int.le_of_lt hQ0), ← Rat.intCast_natCast, ← Rat.intCast_mul,
          Rat.intCast_inj, hc, Int.mul_comm]
      · refine ⟨n * ((2 ^ (-Q).toNat : Nat) : Int), ?_⟩
        rw [Rat.intCast_mul, Rat.intCast_natCast, two_zpow_toNat (by omega), Rat.mul_assoc,
          ← two_zpow_add, show -Q + Q = (0 : Int) by omega, show (2 : Rat) ^ (0 : Int) = 1 from rfl,
          Rat.mul_one]

/-- Sufficient (not necessary) condition: `|n| ≤ 2^p` and `|n| ≤ maxFinite`. -/
theorem representable_int_of_natAbs_le (hf : f.WF) {n : Int} (h : n.natAbs ≤ 2 ^ f.p)
    (hb : (n.natAbs : Rat) ≤ f.maxFiniteRat) : Representable f n := by
  have hQ : f.minQuantumExp ≤ 0 := by
    have := one_le_fracBits hf
    unfold Format.minQuantumExp Format.emin; omega
  have hg := onGrid_natMul hf h hQ
  rw [show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one, ← abs_intCast] at hg
  exact representable_of_onGrid hf (onGrid_abs.mp hg) (by rw [abs_intCast]; exact hb)

/-- `|n| ≤ 2^p` suffices when the format's range reaches `2^p` (`p ≤ emax`, true for binary16,
binary32, binary64, bfloat16). -/
theorem representable_int_of_natAbs_le_two_pow (hf : f.WF) (hpe : (f.p : Int) ≤ f.emax) {n : Int}
    (h : n.natAbs ≤ 2 ^ f.p) : Representable f n := by
  apply representable_int_of_natAbs_le hf h
  have h1 : (n.natAbs : Rat) ≤ ((2 ^ f.p : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
  rw [natCast_two_pow] at h1
  have h2 := pow_le_pow_iff.mpr hpe
  have h3 := pow_emax_le_maxFiniteRat hf
  grind

/-! ## Wider formats -/

theorem Grid.bias_mono {g : Format} (he : f.e ≤ g.e) : f.bias ≤ g.bias := by
  unfold Format.bias
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show f.e - 1 ≤ g.e - 1 by omega)
  omega

/-- **Widening**: every value representable in `f` is representable in a format `g` with at
least as much precision and exponent width. -/
theorem Representable.widen {g : Format} (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p) (he : f.e ≤ g.e)
    {q : Rat} (h : Representable f q) : Representable g q := by
  have hb := bias_mono he
  rw [representable_iff_lt hf] at h
  rw [representable_iff_lt hg]
  obtain ⟨h1, h2⟩ := h
  have h3 : (2 : Rat) ^ (f.emax + 1) ≤ 2 ^ (g.emax + 1) :=
    pow_le_pow_iff.mpr (by unfold Format.emax; omega)
  refine ⟨?_, by grind⟩
  by_cases hq : q = 0
  · subst hq; exact onGrid_zero
  rw [← onGrid_abs] at h1 ⊢
  obtain ⟨m, Q, hm, hm1, hm2⟩ := (onGrid_iff_natMul hf (abs_pos_of_ne hq)).mp h1
  refine (onGrid_iff_natMul hg (abs_pos_of_ne hq)).mpr ⟨m, Q, hm, ?_, ?_⟩
  · exact Nat.lt_of_lt_of_le hm1 (Nat.pow_le_pow_right (by omega) hp)
  · unfold Format.minQuantumExp Format.emin Format.fracBits at *; omega

/-! ## Conversion between formats -/

theorem Flags.empty_or (d : Bool) : (({} : Flags) ||| { denormal := d }) = { denormal := d } := by
  simp [HOr.hOr, OrOp.or]

/-- **Widening conversion is exact** on finite values: `Spec.convert f g` returns a valid finite
value of `g` with the same sign and the same rational value, raising at most the
denormal-operand flag. -/
theorem convert_finite {g : Format} (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p) (he : f.e ≤ g.e)
    (rm : RoundingMode) (a : Bits f) (hfin : (decode a).isFinite) :
    ∃ v : Value g, Spec.convert f g rm a = (encode v, { denormal := (decode a).isSubnormal }) ∧
      v.Valid ∧ v.isFinite ∧ v.sign = (decode a).sign ∧ v.toRat? = (decode a).toRat? := by
  have hv := decode_valid a
  generalize hd : decode a = x at hfin hv
  cases x with
  | inf _ => simp [Value.isFinite] at hfin
  | nan _ _ => simp [Value.isFinite] at hfin
  | finite s be m =>
    have hq : (Value.finite s be m : Value f).toRat? = some (Value.finite s be m : Value f).rat := rfl
    unfold Spec.convert
    rw [hd]
    simp only [Spec.finite]
    by_cases h0 : (Value.finite s be m : Value f).rat = 0
    · refine ⟨Value.zero s, ?_, ⟨?_, Nat.two_pow_pos _⟩, rfl, rfl, ?_⟩
      · simp only [h0, ↓reduceIte, Value.sign, Flags.empty_or]
      · have := bias_eq hg; unfold Format.maxBExp; omega
      · rw [hq, h0]; simp [Value.zero, Value.toRat?, Value.sig]
    · have hrep : Representable g (Value.finite s be m : Value f).rat :=
        Representable.widen hf hg hp he ⟨_, hv, hq⟩
      obtain ⟨be', m', h1, h2, h3, hfl⟩ := round_of_representable hg rm hrep h0
      have hs := Value.sign_eq_of_toRat? hq h0
      refine ⟨_, ?_, h2, rfl, hs, by rw [hq, ← h1, h3]⟩
      simp only [h0, ↓reduceIte, roundBits]
      generalize hR : round g rm (Value.finite s be m : Value f).rat = R at h1 hfl
      obtain ⟨R1, R2⟩ := R
      simp only at h1 hfl ⊢
      rw [h1, hfl, Flags.empty_or]

/-- Narrowing back a widened finite value or infinity is the identity on bits (in any modes). -/
theorem convert_convert {g : Format} (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p) (he : f.e ≤ g.e)
    (rm rm' : RoundingMode) (a : Bits f) (ha : (decode a).isFinite ∨ (decode a).isInf) :
    (Spec.convert g f rm' (Spec.convert f g rm a).1).1 = a := by
  rcases ha with hfin | hinf
  · obtain ⟨v, h1, h2, h3, h4, h5⟩ := convert_finite hf hg hp he rm a hfin
    rw [h1]
    simp only
    unfold Spec.convert
    rw [decode_encode h2]
    have hva := decode_valid a
    generalize hd : decode a = x at hfin h4 h5 hva
    cases x with
    | inf _ => simp [Value.isFinite] at hfin
    | nan _ _ => simp [Value.isFinite] at hfin
    | finite s be m =>
    cases v with
    | inf _ => simp [Value.isFinite] at h3
    | nan _ _ => simp [Value.isFinite] at h3
    | finite s' be' m' =>
    simp only [Value.sign] at h4
    subst h4
    have hrat : (Value.finite s' be' m' : Value g).rat = (Value.finite s' be m : Value f).rat := by
      unfold Value.rat; rw [h5]
    simp only [Spec.finite, Value.sign, hrat]
    by_cases h0 : (Value.finite s' be m : Value f).rat = 0
    · simp only [h0, ↓reduceIte]
      have hsig : (Value.finite s' be m : Value f).sig = 0 := by
        false_or_by_contra
        have := natMul_pow_pos (show 0 < (Value.finite s' be m : Value f).sig by omega)
          (Value.finite s' be m : Value f).qexp
        unfold Value.rat at h0
        rw [Value.toRat?_finite, Option.getD_some, Rat.mul_assoc] at h0
        have := Value.signRat_ne_zero s'
        rcases Rat.mul_eq_zero.mp h0 with h' | h' <;> grind
      obtain ⟨rfl, rfl⟩ := Value.toRat?_sig_eq hf hva hsig
      rw [← encode_decode a, hd]; rfl
    · simp only [h0, ↓reduceIte]
      have := roundBits_rat hf rm' a (by rw [hd]; rfl) (by rw [hd]; exact h0)
      rw [hd] at this; rw [this]
  · generalize hd : decode a = x at hinf
    cases x with
    | finite _ _ _ => simp [Value.isInf] at hinf
    | nan _ _ => simp [Value.isInf] at hinf
    | inf s =>
      unfold Spec.convert
      rw [hd]; simp only
      rw [decode_encode (v := (Value.inf s : Value g)) trivial]
      simp only
      rw [← encode_decode a, hd]

end X86Float

namespace X86Float

open Grid

variable {f : Format}

theorem Grid.or_shift_div (x k d : Nat) : (x * 2 ^ d ||| 2 ^ (k + d)) / 2 ^ d = x ||| 2 ^ k := by
  rw [← Nat.shiftLeft_eq, Nat.pow_add, ← Nat.shiftLeft_eq (2 ^ k), ← Nat.shiftLeft_or_distrib,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftLeft_shiftRight]

/-- **NaNs through a widening and back are quieted**: the result is the NaN with the same sign
and fraction, with the quiet bit set (an already quiet NaN comes back unchanged). -/
theorem convert_convert_nan {g : Format} (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p)
    (rm rm' : RoundingMode) (a : Bits f) (ha : (decode a).isNaN) :
    (Spec.convert g f rm' (Spec.convert f g rm a).1).1 =
      encode (Value.nan a.sign (a.frac ||| Value.quietBit f)) := by
  have hfb : f.fracBits ≤ g.fracBits := by unfold Format.fracBits; omega
  have h1f := one_le_fracBits hf
  have hfr := a.frac_lt
  have hq : Value.quietBit g = 2 ^ (f.fracBits - 1 + (g.fracBits - f.fracBits)) := by
    unfold Value.quietBit; congr 1; omega
  have hqlt : Value.quietBit g < 2 ^ g.fracBits := by
    unfold Value.quietBit; exact Nat.pow_lt_pow_right (by omega) (by have := one_le_fracBits hg; omega)
  have hMlt : a.frac * 2 ^ (g.fracBits - f.fracBits) ||| Value.quietBit g < 2 ^ g.fracBits := by
    apply Nat.or_lt_two_pow _ hqlt
    have : a.frac * 2 ^ (g.fracBits - f.fracBits) < 2 ^ f.fracBits * 2 ^ (g.fracBits - f.fracBits) :=
      Nat.mul_lt_mul_of_pos_right hfr (Nat.two_pow_pos _)
    rwa [← Nat.pow_add, show f.fracBits + (g.fracBits - f.fracBits) = g.fracBits by omega] at this
  have hMpos : 0 < a.frac * 2 ^ (g.fracBits - f.fracBits) ||| Value.quietBit g := by
    have : 0 < Value.quietBit g := Nat.two_pow_pos _
    have := Nat.right_le_or (n := a.frac * 2 ^ (g.fracBits - f.fracBits)) (m := Value.quietBit g)
    omega
  have hdec : decode a = .nan a.sign a.frac := by
    unfold decode at ha ⊢
    by_cases h1 : a.bexp = f.maxBExp <;> by_cases h2 : a.frac = 0 <;> simp_all [Value.isNaN]
  have hmB : g.maxBExp < 2 ^ g.e := Bijection.maxBExp_lt g
  unfold Spec.convert
  rw [hdec]
  simp only [NaN.convert, hfb, ↓reduceIte]
  rw [decode_encode (v := (Value.nan a.sign _ : Value g)) ⟨hMpos, hMlt⟩]
  simp only
  unfold encode
  rw [Bits.frac_ofFields hmB hMlt, Bits.sign_ofFields hmB hMlt]
  by_cases hd : g.fracBits ≤ f.fracBits
  · have e : g.fracBits = f.fracBits := by omega
    have e' : g.fracBits - f.fracBits = 0 := by omega
    have e'' : f.fracBits - g.fracBits = 0 := by omega
    simp only [hd, ↓reduceIte, e', e'', Nat.pow_zero, Nat.mul_one]
    have : Value.quietBit g = Value.quietBit f := by unfold Value.quietBit; rw [e]
    rw [this, Nat.or_assoc, Nat.or_self]
  · simp only [hd, ↓reduceIte]
    rw [hq, or_shift_div]
    unfold Value.quietBit
    rw [Nat.or_assoc, Nat.or_self]

end X86Float
