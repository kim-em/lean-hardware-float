/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.ClassTables
public import X86Float.C

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

/-!
# The payload-agnostic NaN relation is a congruence

`C.NaNRel a b` holds when `a` and `b` are bit-equal or both NaNs (any sign,
any payload, quiet or signalling).  It is an equivalence
(`NaNRel.refl/symm/trans` in `X86Float.C`), and:

* every arithmetic operation (`add sub mul div sqrt fma`), every conversion
  between formats, `C.fmin`/`C.fmax`, the x86 `min`/`max`, `neg` and `abs`
  respect it on their result bits;
* comparisons (`cmp`, the result of `ucomi`, all of `comi`, `lt`, `le`, the
  results of `eq`/`unordered`), `toInt?` and `cvtt` give *equal* results on
  related inputs — they do not observe NaN payloads or signs.

Exceptions, all because they observe something `NaNRel` forgets:
* the *flags* of arithmetic and of `ucomi`/`eq`/`unordered` distinguish
  quiet from signalling NaNs (`nanRel_add_flags_counterexample`,
  `nanRel_ucomi_flags_counterexample`);
* `signbit` and `copysign x y` with a NaN `y` read the NaN's sign
  (`nanRel_copysign_counterexample`, `nanRel_signbit_counterexample`).

So the soundness of computing up to `NaNRel` is conditional: a C interpreter
that does so is sound for the operations proved here to respect it (every
arithmetic and comparison result, the conversions, `fmin`/`fmax`, `neg`,
`fabs`, float-to-integer conversions in both views), and only for those.  The
observations that do not respect it are exactly what the relation forgets:
* `signbit`, and `copysign x y` with a NaN `y` (the sign of a NaN);
* the invalid flag, wherever it is raised for a signalling but not a quiet
  NaN: arithmetic, conversions, `ucomi`/`eq`/`unordered`, and the `fmin`/`fmax`
  exception contract `C.MinMaxFlagsOK` (the kind of a NaN).
An interpreter that discards NaN signs or kinds must treat these as
nondeterministic (any sign; invalid or not), not evaluate them.
-/

namespace X86Float

open Ref

namespace C

variable {f : Format}

/-! ## Basic facts -/

theorem NaNRel.isNaN_eq {a b : Bits f} (h : NaNRel a b) : a.isNaN = b.isNaN := by
  rcases h with rfl | ⟨ha, hb⟩
  · rfl
  · rw [ha, hb]

theorem NaNRel.eq_of_not_isNaN {a b : Bits f} (h : NaNRel a b) (ha : a.isNaN = false) : a = b := by
  rcases h with h | ⟨ha', _⟩
  · exact h
  · rw [ha] at ha'; cases ha'

theorem NaNRel.of_isNaN {a b : Bits f} (ha : a.isNaN = true) (hb : b.isNaN = true) : NaNRel a b :=
  .inr ⟨ha, hb⟩

/-- A function of one argument respects `NaNRel` if it maps NaNs to NaNs. -/
theorem NaNRel.map₁ {g : Format} (op : Bits f → Bits g)
    (hop : ∀ a, a.isNaN = true → (op a).isNaN = true) {a a' : Bits f} (h : NaNRel a a') :
    NaNRel (op a) (op a') := by
  cases ha : a.isNaN
  · rw [h.eq_of_not_isNaN ha]; exact .refl _
  · exact .of_isNaN (hop a ha) (hop a' (h.isNaN_eq ▸ ha))

/-- A binary operation respects `NaNRel` if a NaN in either argument gives a
NaN. -/
theorem NaNRel.map₂ (op : Bits f → Bits f → Bits f)
    (hl : ∀ a b, a.isNaN = true → (op a b).isNaN = true)
    (hr : ∀ a b, b.isNaN = true → (op a b).isNaN = true)
    {a a' b b' : Bits f} (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (op a b) (op a' b') := by
  cases h1 : a.isNaN
  · cases h2 : b.isNaN
    · rw [ha.eq_of_not_isNaN h1, hb.eq_of_not_isNaN h2]; exact .refl _
    · exact .of_isNaN (hr _ _ h2) (hr _ _ (hb.isNaN_eq ▸ h2))
  · exact .of_isNaN (hl _ _ h1) (hl _ _ (ha.isNaN_eq ▸ h1))

theorem NaNRel.map₃ (op : Bits f → Bits f → Bits f → Bits f)
    (h1 : ∀ a b c, a.isNaN = true → (op a b c).isNaN = true)
    (h2 : ∀ a b c, b.isNaN = true → (op a b c).isNaN = true)
    (h3 : ∀ a b c, c.isNaN = true → (op a b c).isNaN = true)
    {a a' b b' c c' : Bits f} (ha : NaNRel a a') (hb : NaNRel b b') (hc : NaNRel c c') :
    NaNRel (op a b c) (op a' b' c') := by
  cases e1 : a.isNaN
  · cases e2 : b.isNaN
    · cases e3 : c.isNaN
      · rw [ha.eq_of_not_isNaN e1, hb.eq_of_not_isNaN e2, hc.eq_of_not_isNaN e3]; exact .refl _
      · exact .of_isNaN (h3 _ _ _ e3) (h3 _ _ _ (hc.isNaN_eq ▸ e3))
    · exact .of_isNaN (h2 _ _ _ e2) (h2 _ _ _ (hb.isNaN_eq ▸ e2))
  · exact .of_isNaN (h1 _ _ _ e1) (h1 _ _ _ (ha.isNaN_eq ▸ e1))

/-- A function of two arguments that does not observe NaN payloads. -/
theorem NaNRel.eq₂ {α : Type} (op : Bits f → Bits f → α)
    (hl : ∀ a a' b, a.isNaN = true → a'.isNaN = true → op a b = op a' b)
    (hr : ∀ a b b', b.isNaN = true → b'.isNaN = true → op a b = op a b')
    {a a' b b' : Bits f} (ha : NaNRel a a') (hb : NaNRel b b') : op a b = op a' b' := by
  have e1 : op a b = op a' b := by
    rcases ha with rfl | ⟨h, h'⟩
    · rfl
    · exact hl _ _ _ h h'
  rw [e1]
  rcases hb with rfl | ⟨h, h'⟩
  · rfl
  · exact hr _ _ _ h h'

/-! ## Arithmetic results are NaNs when an operand is -/

section NaNResults

variable (hf : f.WF) (rm : RoundingMode)
include hf

theorem add_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (Spec.add f rm a b).1.isNaN = true := by
  rw [Spec.add_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem add_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (Spec.add f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [Spec.add_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact add_isNaN_left hf rm a b ha

theorem sub_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (Spec.sub f rm a b).1.isNaN = true := by
  rw [Spec.sub_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem sub_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (Spec.sub f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [Spec.sub_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact sub_isNaN_left hf rm a b ha

theorem mul_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (Spec.mul f rm a b).1.isNaN = true := by
  rw [Spec.mul_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem mul_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (Spec.mul f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [Spec.mul_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact mul_isNaN_left hf rm a b ha

theorem div_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (Spec.div f rm a b).1.isNaN = true := by
  rw [Spec.div_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem div_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (Spec.div f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [Spec.div_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact div_isNaN_left hf rm a b ha

theorem sqrt_isNaN (a : Bits f) (ha : a.isNaN = true) : (Spec.sqrt f rm a).1.isNaN = true := by
  rw [Spec.sqrt_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem fma_isNaN (x y z : Bits f) (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    (Spec.fma f rm x y z).1.isNaN = true := by
  rw [Spec.fma_table]; simp only [h, ite_true]
  apply Bits.isNaN_quiet hf
  split
  · assumption
  · split
    · assumption
    · simp_all

end NaNResults

/-! ## Congruence: arithmetic and conversions -/

section Congruence

variable (hf : f.WF) (rm : RoundingMode) {a a' b b' c c' : Bits f}
include hf

theorem NaNRel.add (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.add f rm a b).1 (Spec.add f rm a' b').1 :=
  NaNRel.map₂ (fun a b => (Spec.add f rm a b).1) (add_isNaN_left hf rm) (add_isNaN_right hf rm)
    ha hb

theorem NaNRel.sub (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.sub f rm a b).1 (Spec.sub f rm a' b').1 :=
  NaNRel.map₂ (fun a b => (Spec.sub f rm a b).1) (sub_isNaN_left hf rm) (sub_isNaN_right hf rm)
    ha hb

theorem NaNRel.mul (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.mul f rm a b).1 (Spec.mul f rm a' b').1 :=
  NaNRel.map₂ (fun a b => (Spec.mul f rm a b).1) (mul_isNaN_left hf rm) (mul_isNaN_right hf rm)
    ha hb

theorem NaNRel.div (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.div f rm a b).1 (Spec.div f rm a' b').1 :=
  NaNRel.map₂ (fun a b => (Spec.div f rm a b).1) (div_isNaN_left hf rm) (div_isNaN_right hf rm)
    ha hb

theorem NaNRel.sqrt (ha : NaNRel a a') : NaNRel (Spec.sqrt f rm a).1 (Spec.sqrt f rm a').1 :=
  NaNRel.map₁ (fun a => (Spec.sqrt f rm a).1) (sqrt_isNaN hf rm) ha

theorem NaNRel.fma (ha : NaNRel a a') (hb : NaNRel b b') (hc : NaNRel c c') :
    NaNRel (Spec.fma f rm a b c).1 (Spec.fma f rm a' b' c').1 :=
  NaNRel.map₃ (fun a b c => (Spec.fma f rm a b c).1)
    (fun a b c h => fma_isNaN hf rm a b c (by simp [h]))
    (fun a b c h => fma_isNaN hf rm a b c (by simp [h]))
    (fun a b c h => fma_isNaN hf rm a b c (by simp [h])) ha hb hc

end Congruence

/-- `neg` (a sign-bit flip) keeps NaN-ness, so it respects `NaNRel`. -/
theorem NaNRel.neg {a a' : Bits f} (ha : NaNRel a a') : NaNRel (Spec.neg f a) (Spec.neg f a') :=
  NaNRel.map₁ (Spec.neg f) (fun a h => by rw [Spec.isNaN_neg]; exact h) ha

/-- `abs` (a sign-bit clear) keeps NaN-ness, so it respects `NaNRel`. -/
theorem NaNRel.abs {a a' : Bits f} (ha : NaNRel a a') : NaNRel (Spec.abs f a) (Spec.abs f a') :=
  NaNRel.map₁ (Spec.abs f) (fun a h => by rw [Spec.isNaN_abs]; exact h) ha

theorem NaNRel.convert (src dst : Format) (hdst : dst.WF) (rm : RoundingMode) {a a' : Bits src}
    (ha : NaNRel a a') : NaNRel (Spec.convert src dst rm a).1 (Spec.convert src dst rm a').1 :=
  NaNRel.map₁ (fun a => (Spec.convert src dst rm a).1)
    (fun a h => by rw [Spec.convert_table]; simp [h]; exact NaN.convert_isNaN src dst hdst a) ha

/-! ## Comparisons, min/max, conversions to integer -/

section Compare

variable {a a' b b' : Bits f}

private theorem cmp_nan_l (a a' b : Bits f) (ha : a.isNaN = true) (ha' : a'.isNaN = true) :
    Spec.cmp f a b = Spec.cmp f a' b := by
  unfold Spec.cmp
  have e1 : (decode a).isNaN = true := ha
  have e2 : (decode a').isNaN = true := ha'
  simp [e1, e2]

private theorem cmp_nan_r (a b b' : Bits f) (hb : b.isNaN = true) (hb' : b'.isNaN = true) :
    Spec.cmp f a b = Spec.cmp f a b' := by
  unfold Spec.cmp
  have e1 : (decode b).isNaN = true := hb
  have e2 : (decode b').isNaN = true := hb'
  simp [e1, e2]

private theorem cmpDenormal_nan_l (a a' b : Bits f) (ha : a.isNaN = true) (ha' : a'.isNaN = true) :
    Spec.cmpDenormal f a b = Spec.cmpDenormal f a' b := by
  unfold Spec.cmpDenormal; simp [ha, ha']

private theorem cmpDenormal_nan_r (a b b' : Bits f) (hb : b.isNaN = true) (hb' : b'.isNaN = true) :
    Spec.cmpDenormal f a b = Spec.cmpDenormal f a b' := by
  unfold Spec.cmpDenormal; simp [hb, hb']

/-- Comparison does not observe NaN payloads or signs. -/
theorem NaNRel.cmp (ha : NaNRel a a') (hb : NaNRel b b') : Spec.cmp f a b = Spec.cmp f a' b' :=
  NaNRel.eq₂ (Spec.cmp f) cmp_nan_l cmp_nan_r ha hb

theorem NaNRel.cmpDenormal (ha : NaNRel a a') (hb : NaNRel b b') :
    Spec.cmpDenormal f a b = Spec.cmpDenormal f a' b' :=
  NaNRel.eq₂ (Spec.cmpDenormal f) cmpDenormal_nan_l cmpDenormal_nan_r ha hb

/-- `comis*`: the comparison and all flags are payload independent. -/
theorem NaNRel.comi (ha : NaNRel a a') (hb : NaNRel b b') : Spec.comi f a b = Spec.comi f a' b' := by
  unfold Spec.comi
  rw [ha.cmp hb, ha.cmpDenormal hb, ha.isNaN_eq, hb.isNaN_eq]

/-- `ucomis*`: the comparison result is payload independent (its invalid
flag is not; see `nanRel_ucomi_flags_counterexample`). -/
theorem NaNRel.ucomi (ha : NaNRel a a') (hb : NaNRel b b') :
    (Spec.ucomi f a b).1 = (Spec.ucomi f a' b').1 := ha.cmp hb

theorem NaNRel.lt (ha : NaNRel a a') (hb : NaNRel b b') : Spec.lt f a b = Spec.lt f a' b' := by
  unfold Spec.lt; rw [ha.cmp hb, ha.cmpDenormal hb, ha.isNaN_eq, hb.isNaN_eq]

theorem NaNRel.le (ha : NaNRel a a') (hb : NaNRel b b') : Spec.le f a b = Spec.le f a' b' := by
  unfold Spec.le; rw [ha.cmp hb, ha.cmpDenormal hb, ha.isNaN_eq, hb.isNaN_eq]

theorem NaNRel.eq (ha : NaNRel a a') (hb : NaNRel b b') :
    (Spec.eq f a b).1 = (Spec.eq f a' b').1 := by
  unfold Spec.eq; rw [ha.cmp hb]

theorem NaNRel.unordered (ha : NaNRel a a') (hb : NaNRel b b') :
    (Spec.unordered f a b).1 = (Spec.unordered f a' b').1 := by
  unfold Spec.unordered; rw [ha.cmp hb]

/-- x86 `minss`/`minsd` respects `NaNRel` (and its flags are payload
independent too: invalid is raised for any NaN). -/
theorem NaNRel.min (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.min f a b).1 (Spec.min f a' b').1 ∧ (Spec.min f a b).2 = (Spec.min f a' b').2 := by
  unfold Spec.min
  refine ⟨?_, by simp only; rw [ha.cmpDenormal hb, ha.isNaN_eq, hb.isNaN_eq]⟩
  simp only
  rw [← ha.cmp hb]
  cases h1 : a.isNaN
  · rw [← ha.eq_of_not_isNaN h1]
    split
    · exact .refl _
    · exact hb
  · have : Spec.cmp f a b = .unordered := by
      unfold Spec.cmp; have : (decode a).isNaN = true := h1; simp [this]
    rw [this]; exact hb

theorem NaNRel.max (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.max f a b).1 (Spec.max f a' b').1 ∧ (Spec.max f a b).2 = (Spec.max f a' b').2 := by
  unfold Spec.max
  refine ⟨?_, by simp only; rw [ha.cmpDenormal hb, ha.isNaN_eq, hb.isNaN_eq]⟩
  simp only
  rw [← ha.cmp hb]
  cases h1 : a.isNaN
  · rw [← ha.eq_of_not_isNaN h1]
    split
    · exact .refl _
    · exact hb
  · have : Spec.cmp f a b = .unordered := by
      unfold Spec.cmp; have : (decode a).isNaN = true := h1; simp [this]
    rw [this]; exact hb

/-- C `fmin` respects `NaNRel`. -/
theorem NaNRel.fmin (hf : f.WF) (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (C.fmin a b) (C.fmin a' b') := by
  unfold C.fmin
  rw [← ha.isNaN_eq, ← hb.isNaN_eq]
  cases h1 : a.isNaN
  · rw [← ha.eq_of_not_isNaN h1]
    cases h2 : b.isNaN
    · rw [← hb.eq_of_not_isNaN h2]; exact .refl _
    · simp [NaNRel.refl]
  · cases h2 : b.isNaN
    · rw [← hb.eq_of_not_isNaN h2]; simp; exact .refl _
    · simp
      exact .of_isNaN (Bits.isNaN_quiet hf h1) (Bits.isNaN_quiet hf (ha.isNaN_eq ▸ h1))

/-- C `fmax` respects `NaNRel`. -/
theorem NaNRel.fmax (hf : f.WF) (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (C.fmax a b) (C.fmax a' b') := by
  unfold C.fmax
  rw [← ha.isNaN_eq, ← hb.isNaN_eq]
  cases h1 : a.isNaN
  · rw [← ha.eq_of_not_isNaN h1]
    cases h2 : b.isNaN
    · rw [← hb.eq_of_not_isNaN h2]; exact .refl _
    · simp [NaNRel.refl]
  · cases h2 : b.isNaN
    · rw [← hb.eq_of_not_isNaN h2]; simp; exact .refl _
    · simp
      exact .of_isNaN (Bits.isNaN_quiet hf h1) (Bits.isNaN_quiet hf (ha.isNaN_eq ▸ h1))

private theorem toInt?_nan (lo hi : Int) (a : Bits f) (ha : a.isNaN = true) :
    Spec.toInt? f lo hi a = none := by
  unfold Spec.toInt?
  have : (decode a).isNaN = true := ha
  cases h : decode a <;> simp_all [Value.isNaN]

/-- Float-to-integer conversion (specification form) is payload independent. -/
theorem NaNRel.toInt? (lo hi : Int) (ha : NaNRel a a') :
    Spec.toInt? f lo hi a = Spec.toInt? f lo hi a' := by
  rcases ha with rfl | ⟨h, h'⟩
  · rfl
  · rw [toInt?_nan lo hi a h, toInt?_nan lo hi a' h']

/-- `cvtt` (x86 form, bits and flags) is payload independent. -/
theorem NaNRel.cvtt (w : Nat) (ha : NaNRel a a') : Spec.cvtt f w a = Spec.cvtt f w a' := by
  rcases ha with rfl | ⟨h, h'⟩
  · rfl
  · simp only [Spec.cvtt_eq_legacy]; unfold Legacy.cvtt; rw [toInt?_nan _ _ a h, toInt?_nan _ _ a' h']

/-- The Annex F unsigned conversion (`C.toUIntAnnexF`, bits and flags) is payload independent. -/
theorem NaNRel.toUIntAnnexF (w : Nat) (ha : NaNRel a a') :
    C.toUIntAnnexF w a = C.toUIntAnnexF w a' := by
  rcases ha with rfl | ⟨h, h'⟩
  · rfl
  · unfold C.toUIntAnnexF; rw [toInt?_nan _ _ a h, toInt?_nan _ _ a' h']

end Compare

/-! ## Counterexamples: what `NaNRel` does not respect -/

/-- The quiet NaN `0x7FF8000000000000` and its negation are related. -/
theorem nanRel_qnan_negqnan :
    NaNRel (f := Format.binary64) 0x7FF8000000000000#64 0xFFF8000000000000#64 :=
  .inr ⟨by decide +kernel, by decide +kernel⟩

/-- A quiet and a signalling NaN are related. -/
theorem nanRel_qnan_snan :
    NaNRel (f := Format.binary64) 0x7FF8000000000000#64 0x7FF0000000000001#64 :=
  .inr ⟨by decide +kernel, by decide +kernel⟩

/-- `copysign x y` with a NaN sign source `y` does not respect `NaNRel`: the
related NaNs `0x7FF8000000000000` and `0xFFF8000000000000` give `copysign 1.0`
results `+1.0` and `-1.0`, which are not related.  A C interpreter must not
rely on the sign of a NaN. -/
theorem nanRel_copysign_counterexample :
    ¬ NaNRel (f := Format.binary64)
      (copysign (f := Format.binary64) 0x3FF0000000000000#64 0x7FF8000000000000#64)
      (copysign (f := Format.binary64) 0x3FF0000000000000#64 0xFFF8000000000000#64) := by
  rintro (h | ⟨h1, _⟩)
  · revert h; decide +kernel
  · revert h1; decide +kernel

/-- `signbit` of related NaNs may differ. -/
theorem nanRel_signbit_counterexample :
    signbit (f := Format.binary64) 0x7FF8000000000000#64 ≠
      signbit (f := Format.binary64) 0xFFF8000000000000#64 := by
  decide +kernel

/-- The invalid flag of arithmetic distinguishes the related quiet and
signalling NaNs (`nanRel_qnan_snan`). -/
theorem nanRel_add_flags_counterexample :
    (Spec.add Format.binary64 .nearestEven 0x7FF8000000000000#64 0#64).2 ≠
      (Spec.add Format.binary64 .nearestEven 0x7FF0000000000001#64 0#64).2 := by
  decide +kernel

/-- The invalid flag of `ucomis*` distinguishes the related quiet and
signalling NaNs (`nanRel_qnan_snan`). -/
theorem nanRel_ucomi_flags_counterexample :
    (Spec.ucomi Format.binary64 0x7FF8000000000000#64 0#64).2 ≠
      (Spec.ucomi Format.binary64 0x7FF0000000000001#64 0#64).2 := by
  decide +kernel

end C

end X86Float
