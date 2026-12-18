/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.ClassTables
public import X86Float.C.Basic
public import X86Float.C.Fast

open IEEEFloat

@[expose] public section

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
open IEEEFloat.C

variable {f : Format}

/-! ## Arithmetic results are NaNs when an operand is -/

section NaNResults

variable (hf : f.WF) (rm : RoundingMode)
include hf

theorem add_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (Spec.add x86Policy f rm a b).1.isNaN = true := by
  rw [SSE.add_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem add_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (Spec.add x86Policy f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [SSE.add_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact add_isNaN_left hf rm a b ha

theorem sub_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (Spec.sub x86Policy f rm a b).1.isNaN = true := by
  rw [SSE.sub_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem sub_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (Spec.sub x86Policy f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [SSE.sub_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact sub_isNaN_left hf rm a b ha

theorem mul_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (Spec.mul x86Policy f rm a b).1.isNaN = true := by
  rw [SSE.mul_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem mul_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (Spec.mul x86Policy f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [SSE.mul_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact mul_isNaN_left hf rm a b ha

theorem div_isNaN_left (a b : Bits f) (ha : a.isNaN = true) :
    (Spec.div x86Policy f rm a b).1.isNaN = true := by
  rw [SSE.div_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem div_isNaN_right (a b : Bits f) (hb : b.isNaN = true) :
    (Spec.div x86Policy f rm a b).1.isNaN = true := by
  cases ha : a.isNaN
  · rw [SSE.div_table]; simp [ha, hb]; exact Bits.isNaN_quiet hf hb
  · exact div_isNaN_left hf rm a b ha

theorem sqrt_isNaN (a : Bits f) (ha : a.isNaN = true) : (Spec.sqrt x86Policy f rm a).1.isNaN = true := by
  rw [SSE.sqrt_table]; simp [ha]; exact Bits.isNaN_quiet hf ha

theorem fma_isNaN (x y z : Bits f) (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    (Spec.fma x86Policy f rm x y z).1.isNaN = true := by
  rw [SSE.fma_table]; simp only [h, ite_true]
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
    NaNRel (Spec.add x86Policy f rm a b).1 (Spec.add x86Policy f rm a' b').1 :=
  NaNRel.map₂ (fun a b => (Spec.add x86Policy f rm a b).1) (add_isNaN_left hf rm) (add_isNaN_right hf rm)
    ha hb

theorem NaNRel.sub (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.sub x86Policy f rm a b).1 (Spec.sub x86Policy f rm a' b').1 :=
  NaNRel.map₂ (fun a b => (Spec.sub x86Policy f rm a b).1) (sub_isNaN_left hf rm) (sub_isNaN_right hf rm)
    ha hb

theorem NaNRel.mul (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.mul x86Policy f rm a b).1 (Spec.mul x86Policy f rm a' b').1 :=
  NaNRel.map₂ (fun a b => (Spec.mul x86Policy f rm a b).1) (mul_isNaN_left hf rm) (mul_isNaN_right hf rm)
    ha hb

theorem NaNRel.div (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.div x86Policy f rm a b).1 (Spec.div x86Policy f rm a' b').1 :=
  NaNRel.map₂ (fun a b => (Spec.div x86Policy f rm a b).1) (div_isNaN_left hf rm) (div_isNaN_right hf rm)
    ha hb

theorem NaNRel.sqrt (ha : NaNRel a a') : NaNRel (Spec.sqrt x86Policy f rm a).1 (Spec.sqrt x86Policy f rm a').1 :=
  NaNRel.map₁ (fun a => (Spec.sqrt x86Policy f rm a).1) (sqrt_isNaN hf rm) ha

theorem NaNRel.fma (ha : NaNRel a a') (hb : NaNRel b b') (hc : NaNRel c c') :
    NaNRel (Spec.fma x86Policy f rm a b c).1 (Spec.fma x86Policy f rm a' b' c').1 :=
  NaNRel.map₃ (fun a b c => (Spec.fma x86Policy f rm a b c).1)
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
    (ha : NaNRel a a') : NaNRel (Spec.convert x86Policy rm src dst a).1 (Spec.convert x86Policy rm src dst a').1 :=
  NaNRel.map₁ (fun a => (Spec.convert x86Policy rm src dst a).1)
    (fun a h => by rw [SSE.convert_table]; simp [h]; exact NaN.convert_isNaN src dst hdst a) ha

/-! ## Comparisons, min/max, conversions to integer -/

section Compare

variable {a a' b b' : Bits f}

private theorem cmpDenormal_nan_l (a a' b : Bits f) (ha : a.isNaN = true) (ha' : a'.isNaN = true) :
    SSE.cmpDenormal f a b = SSE.cmpDenormal f a' b := by
  unfold SSE.cmpDenormal; simp [ha, ha']

private theorem cmpDenormal_nan_r (a b b' : Bits f) (hb : b.isNaN = true) (hb' : b'.isNaN = true) :
    SSE.cmpDenormal f a b = SSE.cmpDenormal f a b' := by
  unfold SSE.cmpDenormal; simp [hb, hb']

theorem NaNRel.cmpDenormal (ha : NaNRel a a') (hb : NaNRel b b') :
    SSE.cmpDenormal f a b = SSE.cmpDenormal f a' b' :=
  NaNRel.eq₂ (SSE.cmpDenormal f) cmpDenormal_nan_l cmpDenormal_nan_r ha hb

/-- `comis*`: the comparison and all flags are payload independent. -/
theorem NaNRel.comi (ha : NaNRel a a') (hb : NaNRel b b') : Spec.compare x86Policy f true a b = Spec.compare x86Policy f true a' b' := by
  rw [SSE.compare_signaling, SSE.compare_signaling, ha.cmp hb, (NaNRel.cmpDenormal ha hb), ha.isNaN_eq, hb.isNaN_eq]

/-- `ucomis*`: the comparison result is payload independent (its invalid
flag is not; see `nanRel_ucomi_flags_counterexample`). -/
theorem NaNRel.ucomi (ha : NaNRel a a') (hb : NaNRel b b') :
    (Spec.compare x86Policy f false a b).1 = (Spec.compare x86Policy f false a' b').1 := ha.cmp hb

theorem NaNRel.lt (ha : NaNRel a a') (hb : NaNRel b b') : Spec.lt x86Policy f a b = Spec.lt x86Policy f a' b' := by
  rw [SSE.lt_cmp, SSE.lt_cmp, ha.cmp hb, (NaNRel.cmpDenormal ha hb), ha.isNaN_eq, hb.isNaN_eq]

theorem NaNRel.le (ha : NaNRel a a') (hb : NaNRel b b') : Spec.le x86Policy f a b = Spec.le x86Policy f a' b' := by
  rw [SSE.le_cmp, SSE.le_cmp, ha.cmp hb, (NaNRel.cmpDenormal ha hb), ha.isNaN_eq, hb.isNaN_eq]

theorem NaNRel.eq (ha : NaNRel a a') (hb : NaNRel b b') :
    (Spec.eq x86Policy f a b).1 = (Spec.eq x86Policy f a' b').1 := by
  rw [SSE.eq_cmp, SSE.eq_cmp, ha.cmp hb]

theorem NaNRel.unordered (ha : NaNRel a a') (hb : NaNRel b b') :
    (Spec.unordered x86Policy f a b).1 = (Spec.unordered x86Policy f a' b').1 := by
  rw [SSE.unordered_cmp, SSE.unordered_cmp, ha.cmp hb]

/-- x86 `minss`/`minsd` respects `NaNRel` (and its flags are payload
independent too: invalid is raised for any NaN). -/
theorem NaNRel.min (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (SSE.min f a b).1 (SSE.min f a' b').1 ∧ (SSE.min f a b).2 = (SSE.min f a' b').2 := by
  unfold SSE.min
  refine ⟨?_, by simp only; rw [(NaNRel.cmpDenormal ha hb), ha.isNaN_eq, hb.isNaN_eq]⟩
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
    NaNRel (SSE.max f a b).1 (SSE.max f a' b').1 ∧ (SSE.max f a b).2 = (SSE.max f a' b').2 := by
  unfold SSE.max
  refine ⟨?_, by simp only; rw [(NaNRel.cmpDenormal ha hb), ha.isNaN_eq, hb.isNaN_eq]⟩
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

/-- `cvtt` (x86 form, bits and flags) is payload independent. -/
theorem NaNRel.cvtt (w : Nat) (ha : NaNRel a a') : Spec.toInt x86Policy f .towardZero true w a = Spec.toInt x86Policy f .towardZero true w a' := by
  rcases ha with rfl | ⟨h, h'⟩
  · rfl
  · simp only [SSE.toInt_eq_toInt?]; rw [toInt?_nan _ _ a h, toInt?_nan _ _ a' h']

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
    (Spec.add x86Policy Format.binary64 .nearestEven 0x7FF8000000000000#64 0#64).2 ≠
      (Spec.add x86Policy Format.binary64 .nearestEven 0x7FF0000000000001#64 0#64).2 := by
  decide +kernel

/-- The invalid flag of `ucomis*` distinguishes the related quiet and
signalling NaNs (`nanRel_qnan_snan`). -/
theorem nanRel_ucomi_flags_counterexample :
    (Spec.compare x86Policy Format.binary64 false 0x7FF8000000000000#64 0#64).2 ≠
      (Spec.compare x86Policy Format.binary64 false 0x7FF0000000000001#64 0#64).2 := by
  decide +kernel

end C

end X86Float

