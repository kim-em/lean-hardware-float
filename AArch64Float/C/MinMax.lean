/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Theory.QuietNaN
public import IEEEFloat.C.Conformance
public import IEEEFloat.Theory.Representable
public import IEEEFloat.Ref.BasicCorrect

@[expose] public section

/-!
# `fminnm`/`fmaxnm` are C `fmin`/`fmax`

Without flushing (`FZ`, `FZ16` clear), A64 `fminnm`/`fmaxnm` (DDI 0487
`FPMinNum`/`FPMaxNum`) give exactly the target-neutral C `fmin`/`fmax`
(`IEEEFloat.C.fmin`/`fmax`, C11 F.10.9.2–3 with this library's choices) on
every pair of operands that are not signalling NaNs, in every rounding mode
(a selected operand is rounded, but it is representable, so it is
unchanged) and whatever `UFE`, if `DN` is clear (`fminnm_fst`,
`fmaxnm_fst`).  With `DN` set, two quiet NaNs give the default NaN instead
of the first one quieted; every other result is the same
(`fminnm_fst_of_not_nan`, and `fminnm_agree`/`fmaxnm_agree`: the result
agrees with C `fmin`/`fmax` in the sense of `IEEEFloat.C.Agree`).  With `UFE`
clear as well, the flags are invalid exactly for a signalling-NaN operand
and nothing else, whatever `DN` (`fminnm_snd`, `fmaxnm_snd`).

The hypotheses are stated on the policy (`flushInput`/`flushOutput` are
`none`); `AArch64Float.flushInput_none`/`flushOutput_none` discharge them
from `FZ = 0` and `FZ16 = 0`.  The comparison facts used (`cmp_zero_zero`,
`cmp_zero_left`, …, `eq_of_cmp_eq`) are proved here from the definition of
`Spec.cmp`.
-/

namespace AArch64Float
namespace C
open IEEEFloat.C

open IEEEFloat

variable {f : Format}

/-! ## Finite values -/

theorem decode_of_not_isNaN {a : Bits f} (h : a.isNaN = false) :
    (∃ s, decode a = .inf s) ∨ (∃ s be m, decode a = .finite s be m) := by
  unfold Bits.isNaN at h
  cases hd : decode a with
  | inf s => exact .inl ⟨s, rfl⟩
  | finite s be m => exact .inr ⟨s, be, m, rfl⟩
  | nan => rw [hd] at h; cases h

theorem isZero_finite {s : Bool} {be m : Nat} :
    (Value.finite s be m : Value f).isZero = true ↔ (be = 0 ∧ m = 0) := by
  simp only [Value.isZero, Value.cls]
  by_cases hb : be = 0 <;> by_cases hm : m = 0 <;> simp [hb, hm]

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by grind

theorem rat_finite_zero (s : Bool) : (Value.finite s 0 0 : Value f).rat = 0 := by
  rw [Ref.rat_eq]; simp [Value.sig]

/-- The sign of a nonzero finite value is the sign of its rational value. -/
theorem rat_sign {s : Bool} {be m : Nat} (hf : f.WF) (hv : (Value.finite s be m : Value f).Valid)
    (hz : ¬(be = 0 ∧ m = 0)) :
    (s = false → 0 < (Value.finite s be m : Value f).rat) ∧
    (s = true → (Value.finite s be m : Value f).rat < 0) := by
  have hsig : 0 < (Value.finite s be m : Value f).sig := by
    rcases Nat.eq_zero_or_pos (Value.finite s be m : Value f).sig with h | h
    · exact absurd (Value.toRat?_sig_eq hf hv h) hz
    · exact h
  have hp := Grid.natMul_pow_pos hsig (Value.finite s be m : Value f).qexp
  rw [Ref.rat_eq, Rat.mul_assoc]
  simp only [Value.sign]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h; simp only [Value.signRat]; simpa using hp
  · subst h; simp only [Value.signRat]
    have := Rat.neg_lt_neg hp
    simpa [Rat.neg_mul] using this

theorem rat_ne_zero {s : Bool} {be m : Nat} (hf : f.WF) (hv : (Value.finite s be m : Value f).Valid)
    (hz : ¬(be = 0 ∧ m = 0)) : (Value.finite s be m : Value f).rat ≠ 0 := by
  have := rat_sign hf hv hz
  cases s
  · exact Rat.ne_of_gt (this.1 rfl)
  · exact Rat.ne_of_lt (this.2 rfl)

theorem bits_eq_of_decode {a b : Bits f} (h : decode a = decode b) : a = b := by
  rw [← encode_decode a, ← encode_decode b, h]

/-- A zero encoding is `Spec.zero` of its sign. -/
theorem eq_zero_of_decode {a : Bits f} {s : Bool} (h : decode a = .finite s 0 0) :
    a = IEEEFloat.Spec.zero f s := by
  rw [← encode_decode a, h]; rfl

theorem zero_or_zero (s t : Bool) :
    IEEEFloat.Spec.zero f s ||| IEEEFloat.Spec.zero f t = IEEEFloat.Spec.zero f (s || t) := by
  cases s <;> cases t <;> simp [IEEEFloat.Spec.zero, IEEEFloat.encode_eq_encodeFields, IEEEFloat.encodeFields, Value.zero, Bits.ofFields]

theorem zero_and_zero (s t : Bool) :
    IEEEFloat.Spec.zero f s &&& IEEEFloat.Spec.zero f t = IEEEFloat.Spec.zero f (s && t) := by
  cases s <;> cases t <;> simp [IEEEFloat.Spec.zero, IEEEFloat.encode_eq_encodeFields, IEEEFloat.encodeFields, Value.zero, Bits.ofFields]

/-! ## The comparison -/

/-- `cmp` on non-NaN operands, by their decoded values (definitional). -/
theorem cmp_def (a b : Bits f) (ha : a.isNaN = false) (hb : b.isNaN = false) :
    IEEEFloat.Spec.cmp f a b =
      (let key (v : Value f) : Int × Rat := match v with | .inf s => (if s then -1 else 1, 0) | v => (0, v.rat)
       if (key (decode a)).1 < (key (decode b)).1 then .lt
       else if (key (decode b)).1 < (key (decode a)).1 then .gt
       else if (key (decode a)).2 < (key (decode b)).2 then .lt
       else if (key (decode b)).2 < (key (decode a)).2 then .gt else .eq) := by
  unfold IEEEFloat.Spec.cmp
  unfold Bits.isNaN at ha hb
  simp only [ha, hb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem cmp_ne_unordered {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    IEEEFloat.Spec.cmp f a b ≠ .unordered := by
  rw [cmp_def a b ha hb]; dsimp only; (repeat' split) <;> simp

section
variable (hf : f.WF)
include hf

omit hf in
/-- Two zeros compare equal. -/
theorem cmp_zero_zero {a b : Bits f} {s t : Bool} (ha : decode a = .finite s 0 0)
    (hb : decode b = .finite t 0 0) : IEEEFloat.Spec.cmp f a b = .eq := by
  have ha' : a.isNaN = false := by unfold Bits.isNaN; rw [ha]; rfl
  have hb' : b.isNaN = false := by unfold Bits.isNaN; rw [hb]; rfl
  rw [cmp_def a b ha' hb', ha, hb]
  simp [rat_finite_zero]

/-- Comparisons with a zero: what the other operand's sign must be. -/
theorem cmp_zero_left {a b : Bits f} {s : Bool} (ha : decode a = .finite s 0 0)
    (hb : b.isNaN = false) :
    (IEEEFloat.Spec.cmp f a b = .lt → b.sign = false) ∧
    (IEEEFloat.Spec.cmp f a b = .gt → b.sign = true) := by
  have ha' : a.isNaN = false := by unfold Bits.isNaN; rw [ha]; rfl
  rw [cmp_def a b ha' hb, ha]
  rw [← Ref.decode_sign b]
  rcases decode_of_not_isNaN hb with ⟨t, ht⟩ | ⟨t, be, m, ht⟩
  · rw [ht]; cases t <;> simp [Value.sign]
  · rw [ht]
    have hv : (Value.finite t be m : Value f).Valid := ht ▸ decode_valid b
    simp only [rat_finite_zero, Value.sign]
    by_cases hz : be = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hz; simp [rat_finite_zero]
    · have hs := rat_sign hf hv hz
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases t
        · rfl
        · have := hs.2 rfl
          revert h; simp only [Int.lt_irrefl, ↓reduceIte]
          intro h; split at h <;> (try split at h) <;> first | (exfalso; grind) | cases h
      · cases t
        · have := hs.1 rfl
          revert h; simp [this]
        · rfl

theorem cmp_zero_right {a b : Bits f} {t : Bool} (ha : a.isNaN = false)
    (hb : decode b = .finite t 0 0) :
    (IEEEFloat.Spec.cmp f a b = .lt → a.sign = true) ∧
    (IEEEFloat.Spec.cmp f a b = .gt → a.sign = false) := by
  have hb' : b.isNaN = false := by unfold Bits.isNaN; rw [hb]; rfl
  rw [cmp_def a b ha hb', hb]
  rw [← Ref.decode_sign a]
  rcases decode_of_not_isNaN ha with ⟨s, hs⟩ | ⟨s, be, m, hs⟩
  · rw [hs]; cases s <;> simp [Value.sign]
  · rw [hs]
    have hv : (Value.finite s be m : Value f).Valid := hs ▸ decode_valid a
    simp only [rat_finite_zero, Value.sign]
    by_cases hz : be = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hz; simp [rat_finite_zero]
    · have hr := rat_sign hf hv hz
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases s
        · have := hr.1 rfl
          revert h; simp only [Int.lt_irrefl, ↓reduceIte]
          intro h; split at h <;> (try split at h) <;> first | (exfalso; grind) | cases h
        · rfl
      · cases s
        · rfl
        · have := hr.2 rfl
          revert h; simp only [Int.lt_irrefl, ↓reduceIte, this]; simp

/-- Equal non-NaN operands that are not both zeros are the same encoding. -/
theorem eq_of_cmp_eq {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : IEEEFloat.Spec.cmp f a b = .eq) (hz : ¬((decode a).isZero = true ∧ (decode b).isZero = true)) :
    a = b := by
  rw [cmp_def a b ha hb] at h
  apply bits_eq_of_decode
  rcases decode_of_not_isNaN ha with ⟨s, hs⟩ | ⟨s, be, m, hs⟩ <;>
    rcases decode_of_not_isNaN hb with ⟨t, ht⟩ | ⟨t, be', m', ht⟩ <;> rw [hs, ht] at h ⊢ <;>
    simp only at h
  · cases s <;> cases t <;> simp_all
  · cases s <;> simp_all
  · cases t <;> simp_all
  · -- both finite with equal rational values
    have hv : (Value.finite s be m : Value f).Valid := hs ▸ decode_valid a
    have hw : (Value.finite t be' m' : Value f).Valid := ht ▸ decode_valid b
    simp only [Int.lt_irrefl, ↓reduceIte] at h
    have hr : (Value.finite s be m : Value f).rat = (Value.finite t be' m' : Value f).rat := by
      revert h; (repeat' split) <;> simp_all
      exact Rat.le_antisymm (Rat.not_lt.1 ‹_›) (Rat.not_lt.1 ‹_›)
    rw [hs, ht, isZero_finite, isZero_finite] at hz
    have hz1 : ¬(be = 0 ∧ m = 0) := fun h0 => by
      obtain ⟨rfl, rfl⟩ := h0
      rw [rat_finite_zero] at hr
      by_cases h1 : be' = 0 ∧ m' = 0
      · simp_all
      · exact rat_ne_zero hf hw h1 hr.symm
    have hz2 : ¬(be' = 0 ∧ m' = 0) := fun h0 => by
      obtain ⟨rfl, rfl⟩ := h0
      rw [rat_finite_zero] at hr; exact rat_ne_zero hf hv hz1 hr
    have hst : s = t := by
      have h1 := rat_sign hf hv hz1
      have h2 := rat_sign hf hw hz2
      cases s <;> cases t
      · rfl
      · have := h1.1 rfl; have := h2.2 rfl; exfalso; grind
      · have := h1.2 rfl; have := h2.1 rfl; exfalso; grind
      · rfl
    apply Value.finite_eq_of_toRat? hf hv hw hst
    simp only [Value.rat, Value.toRat?] at hr ⊢
    exact congrArg some hr

end

/-! ## A selected operand passes through unchanged -/

theorem isZero_decode_iff {a : Bits f} {s : Bool} {be m : Nat} (h : decode a = .finite s be m) :
    (decode a).isZero = true ↔ (be = 0 ∧ m = 0) := by rw [h]; exact isZero_finite

/-- `Policy.finite` of the value of a nonzero finite encoding, without output
flushing: the encoding, and no flags unless an exact tiny result raises
underflow. -/
theorem finite_pass (hf : f.WF) (P : Policy) (hno : P.flushOutput f = none) (rm : RoundingMode)
    {r : Bits f} {s : Bool} {be m : Nat} (hd : decode r = .finite s be m) (hz : ¬(be = 0 ∧ m = 0)) :
    (P.finite f rm (decode r).rat (decode r).sign).1 = r ∧
    (P.exactTinyUnderflow = false → (P.finite f rm (decode r).rat (decode r).sign).2 = {}) := by
  have hv : (Value.finite s be m : Value f).Valid := hd ▸ decode_valid r
  have hq : (decode r).rat ≠ 0 := by rw [hd]; exact rat_ne_zero hf hv hz
  have hfin : (decode r).isFinite = true := by rw [hd]; rfl
  have hR := roundBits_rat hf rm r hfin hq
  rw [roundBits_def] at hR
  have h1 : encode (round f rm (decode r).rat).1 = r := congrArg Prod.fst hR
  have h2 : (round f rm (decode r).rat).2 = {} := congrArg Prod.snd hR
  unfold Policy.finite Policy.roundBits Policy.round
  rw [ite_eq_right hq, hno]
  simp only [IEEEFloat.roundWith_eq, h2]
  refine ⟨?_, fun hu => ?_⟩
  · cases P.exactTinyUnderflow && P.isTiny f rm (decode r).rat <;> simpa using h1
  · simp [hu]

/-- The tail of `minMaxCore` on a selected non-NaN operand `r`, if a zero
result would have `r`'s sign: `r`, with no flags (when `UFE` is clear). -/
theorem select_pass (hf : f.WF) (P : Policy) (hno : P.flushOutput f = none) (rm : RoundingMode)
    {r : Bits f} (z : Bool) (hr : r.isNaN = false) (hzs : (decode r).isZero = true → z = r.sign) :
    (if (decode r).isInf = true then (r, ({} : Flags))
      else if (decode r).isZero = true then (IEEEFloat.Spec.zero f z, ({} : Flags))
      else P.finite f rm (decode r).rat (decode r).sign).1 = r ∧
    (P.exactTinyUnderflow = false →
      (if (decode r).isInf = true then (r, ({} : Flags))
      else if (decode r).isZero = true then (IEEEFloat.Spec.zero f z, ({} : Flags))
      else P.finite f rm (decode r).rat (decode r).sign).2 = {}) := by
  rcases decode_of_not_isNaN hr with ⟨t, ht⟩ | ⟨t, be, m, ht⟩
  · rw [ht]; exact ⟨rfl, fun _ => rfl⟩
  · have hinf : (decode r).isInf = false := by rw [ht]; rfl
    rw [hinf]
    by_cases hz : be = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hz
      have hz' : (decode r).isZero = true := (isZero_decode_iff ht).2 ⟨rfl, rfl⟩
      rw [hz']
      have := hzs hz'
      rw [← Ref.decode_sign r, ht] at this
      simp only [Value.sign] at this
      subst this
      exact ⟨(eq_zero_of_decode ht).symm, fun _ => rfl⟩
    · have hz' : (decode r).isZero = false := by
        cases h : (decode r).isZero
        · rfl
        · exact absurd ((isZero_decode_iff ht).1 h) hz
      rw [hz']
      exact finite_pass hf P hno rm ht hz

theorem zero_of_isZero {a : Bits f} (h : (decode a).isZero = true) :
    ∃ s, decode a = .finite s 0 0 := by
  have hn : a.isNaN = false := by
    unfold Bits.isNaN; unfold Value.isZero at h
    cases hd : decode a <;> simp_all [Value.isNaN, Value.cls]
    split at h <;> simp_all
  rcases decode_of_not_isNaN hn with ⟨t, ht⟩ | ⟨t, be, m, ht⟩
  · rw [ht] at h; simp [Value.isZero, Value.cls] at h
  · obtain ⟨rfl, rfl⟩ := (isZero_decode_iff ht).1 h; exact ⟨t, ht⟩

theorem sign_of_decode {a : Bits f} {s : Bool} {be m : Nat} (h : decode a = .finite s be m) :
    a.sign = s := by rw [← Ref.decode_sign a, h]; rfl

theorem isNaN_of_decode_finite {a : Bits f} {s : Bool} {be m : Nat} (h : decode a = .finite s be m) :
    a.isNaN = false := by unfold Bits.isNaN; rw [h]; rfl

/-! ## `FPMin`/`FPMax` on numbers -/

section
variable (hf : f.WF) (env : Env) (hno : (aarch64Policy env).flushOutput f = none)
include hf hno

/-- On two non-NaN operands, without output flushing, `FPMin` is C `fmin`
and raises nothing (when `UFE` is clear). -/
theorem minMaxCore_min {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (Spec.minMaxCore f env false a b).1 = IEEEFloat.C.fmin a b ∧
    (env.ufe = false → (Spec.minMaxCore f env false a b).2 = {}) := by
  have hcu := cmp_ne_unordered ha hb
  unfold Spec.minMaxCore IEEEFloat.C.fmin
  simp (config := { decide := true }) only [↓reduceIte, ha, hb, Bool.false_and, Bool.cond_false]
  by_cases hz : (decode a).isZero = true ∧ (decode b).isZero = true
  · obtain ⟨s, hsa⟩ := zero_of_isZero hz.1
    obtain ⟨t, htb⟩ := zero_of_isZero hz.2
    have hc := cmp_zero_zero hsa htb
    have hbi : (decode b).isInf = false := by rw [htb]; rfl
    simp (config := { decide := true }) only [↓reduceIte, hc, Bits.isZero, hz.1, hz.2, hbi, Bool.and_self]
    refine ⟨?_, fun _ => trivial⟩
    show IEEEFloat.Spec.zero f (a.sign || b.sign) = a ||| b
    rw [sign_of_decode hsa, sign_of_decode htb, eq_zero_of_decode hsa, eq_zero_of_decode htb,
      zero_or_zero]
  · have hz' : ((decode a).isZero && (decode b).isZero) = false := by
      cases h1 : (decode a).isZero <;> cases h2 : (decode b).isZero <;> simp_all
    simp (config := { decide := true }) only [↓reduceIte, Bits.isZero, hz', Bool.false_eq_true]
    have hP : (aarch64Policy env).exactTinyUnderflow = env.ufe := rfl
    cases hc : IEEEFloat.Spec.cmp f a b with
    | unordered => exact absurd hc hcu
    | lt =>
      simp (config := { decide := true }) only [↓reduceIte]
      refine (fun h => ⟨h.1, fun hu => h.2 (hP ▸ hu)⟩) (select_pass hf _ hno env.mode _ ha ?_)
      intro hza
      obtain ⟨s, hsa⟩ := zero_of_isZero hza
      rw [(cmp_zero_left hf hsa hb).1 hc, Bool.or_false]
    | gt =>
      simp (config := { decide := true }) only [↓reduceIte]
      refine (fun h => ⟨h.1, fun hu => h.2 (hP ▸ hu)⟩) (select_pass hf _ hno env.mode _ hb ?_)
      intro hzb
      obtain ⟨t, htb⟩ := zero_of_isZero hzb
      rw [(cmp_zero_right hf ha htb).2 hc, Bool.false_or]
    | eq =>
      have hab := eq_of_cmp_eq hf ha hb hc hz
      subst hab
      simp (config := { decide := true }) only [↓reduceIte]
      refine (fun h => ⟨h.1, fun hu => h.2 (hP ▸ hu)⟩) (select_pass hf _ hno env.mode _ ha ?_)
      intro _; rw [Bool.or_self]

/-- On two non-NaN operands, without output flushing, `FPMax` is C `fmax`
and raises nothing (when `UFE` is clear). -/
theorem minMaxCore_max {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (Spec.minMaxCore f env true a b).1 = IEEEFloat.C.fmax a b ∧
    (env.ufe = false → (Spec.minMaxCore f env true a b).2 = {}) := by
  have hcu := cmp_ne_unordered ha hb
  unfold Spec.minMaxCore IEEEFloat.C.fmax
  simp (config := { decide := true }) only [↓reduceIte, ha, hb, Bool.false_and, Bool.cond_true]
  by_cases hz : (decode a).isZero = true ∧ (decode b).isZero = true
  · obtain ⟨s, hsa⟩ := zero_of_isZero hz.1
    obtain ⟨t, htb⟩ := zero_of_isZero hz.2
    have hc := cmp_zero_zero hsa htb
    have hbi : (decode b).isInf = false := by rw [htb]; rfl
    simp (config := { decide := true }) only [↓reduceIte, hc, Bits.isZero, hz.1, hz.2, hbi, Bool.and_self]
    refine ⟨?_, fun _ => trivial⟩
    show IEEEFloat.Spec.zero f (a.sign && b.sign) = a &&& b
    rw [sign_of_decode hsa, sign_of_decode htb, eq_zero_of_decode hsa, eq_zero_of_decode htb,
      zero_and_zero]
  · have hz' : ((decode a).isZero && (decode b).isZero) = false := by
      cases h1 : (decode a).isZero <;> cases h2 : (decode b).isZero <;> simp_all
    simp (config := { decide := true }) only [↓reduceIte, Bits.isZero, hz', Bool.false_eq_true]
    have hP : (aarch64Policy env).exactTinyUnderflow = env.ufe := rfl
    cases hc : IEEEFloat.Spec.cmp f a b with
    | unordered => exact absurd hc hcu
    | gt =>
      simp (config := { decide := true }) only [↓reduceIte]
      refine (fun h => ⟨h.1, fun hu => h.2 (hP ▸ hu)⟩) (select_pass hf _ hno env.mode _ ha ?_)
      intro hza
      obtain ⟨s, hsa⟩ := zero_of_isZero hza
      rw [(cmp_zero_left hf hsa hb).2 hc, Bool.and_true]
    | lt =>
      simp (config := { decide := true }) only [↓reduceIte]
      refine (fun h => ⟨h.1, fun hu => h.2 (hP ▸ hu)⟩) (select_pass hf _ hno env.mode _ hb ?_)
      intro hzb
      obtain ⟨t, htb⟩ := zero_of_isZero hzb
      rw [(cmp_zero_right hf ha htb).1 hc, Bool.true_and]
    | eq =>
      have hab := eq_of_cmp_eq hf ha hb hc hz
      subst hab
      simp (config := { decide := true }) only [↓reduceIte]
      refine (fun h => ⟨h.1, fun hu => h.2 (hP ▸ hu)⟩) (select_pass hf _ hno env.mode _ ha ?_)
      intro _; rw [Bool.and_self]

end

/-! ## Infinite operands -/

theorem decode_inf (s : Bool) : decode (IEEEFloat.Spec.inf f s) = .inf s := decode_encode trivial

theorem isQNaN_of_not_isNaN {a : Bits f} (h : a.isNaN = false) : a.isQNaN = false := by
  cases hq : a.isQNaN
  · rfl
  · rw [isNaN_of_isQNaN hq] at h; cases h

theorem cmp_posInf_left {b : Bits f} (hb : b.isNaN = false) :
    IEEEFloat.Spec.cmp f (IEEEFloat.Spec.inf f false) b ≠ .lt := by
  rw [cmp_def _ b (inf_isNaN false) hb, decode_inf]
  rcases decode_of_not_isNaN hb with ⟨t, ht⟩ | ⟨t, be, m, ht⟩ <;> rw [ht] <;>
    (try cases t) <;> dsimp only <;> (repeat' split) <;> first | (exfalso; grind) | (intro h; cases h)

theorem cmp_posInf_right {a : Bits f} (ha : a.isNaN = false) :
    IEEEFloat.Spec.cmp f a (IEEEFloat.Spec.inf f false) ≠ .gt := by
  rw [cmp_def a _ ha (inf_isNaN false), decode_inf]
  rcases decode_of_not_isNaN ha with ⟨t, ht⟩ | ⟨t, be, m, ht⟩ <;> rw [ht] <;>
    (try cases t) <;> dsimp only <;> (repeat' split) <;> first | (exfalso; grind) | (intro h; cases h)

theorem cmp_negInf_left {b : Bits f} (hb : b.isNaN = false) :
    IEEEFloat.Spec.cmp f (IEEEFloat.Spec.inf f true) b ≠ .gt := by
  rw [cmp_def _ b (inf_isNaN true) hb, decode_inf]
  rcases decode_of_not_isNaN hb with ⟨t, ht⟩ | ⟨t, be, m, ht⟩ <;> rw [ht] <;>
    (try cases t) <;> dsimp only <;> (repeat' split) <;> first | (exfalso; grind) | (intro h; cases h)

theorem cmp_negInf_right {a : Bits f} (ha : a.isNaN = false) :
    IEEEFloat.Spec.cmp f a (IEEEFloat.Spec.inf f true) ≠ .lt := by
  rw [cmp_def a _ ha (inf_isNaN true), decode_inf]
  rcases decode_of_not_isNaN ha with ⟨t, ht⟩ | ⟨t, be, m, ht⟩ <;> rw [ht] <;>
    (try cases t) <;> dsimp only <;> (repeat' split) <;> first | (exfalso; grind) | (intro h; cases h)

theorem inf_isZero (s : Bool) : (decode (IEEEFloat.Spec.inf f s)).isZero = false := by
  rw [decode_inf]; rfl

section
variable (hf : f.WF)
include hf

/-- `+∞` is the identity of C `fmin` on non-NaN operands. -/
theorem fmin_posInf_left {b : Bits f} (hb : b.isNaN = false) :
    IEEEFloat.C.fmin (IEEEFloat.Spec.inf f false) b = b := by
  have hcu := cmp_ne_unordered (inf_isNaN false) hb
  have hz : ¬((decode (IEEEFloat.Spec.inf f false)).isZero = true ∧ (decode b).isZero = true) := by
    rw [inf_isZero]; simp
  unfold IEEEFloat.C.fmin
  simp only [inf_isNaN, hb, Bits.isZero, inf_isZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hc : IEEEFloat.Spec.cmp f (IEEEFloat.Spec.inf f false) b with
  | lt => exact absurd hc (cmp_posInf_left hb)
  | unordered => exact absurd hc hcu
  | gt => rfl
  | eq => exact eq_of_cmp_eq hf (inf_isNaN false) hb hc hz

omit hf in
theorem fmin_posInf_right {a : Bits f} (ha : a.isNaN = false) :
    IEEEFloat.C.fmin a (IEEEFloat.Spec.inf f false) = a := by
  have hcu := cmp_ne_unordered ha (inf_isNaN false)
  unfold IEEEFloat.C.fmin
  simp only [inf_isNaN, ha, Bits.isZero, inf_isZero, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  cases hc : IEEEFloat.Spec.cmp f a (IEEEFloat.Spec.inf f false) with
  | gt => exact absurd hc (cmp_posInf_right ha)
  | unordered => exact absurd hc hcu
  | _ => rfl

/-- `−∞` is the identity of C `fmax` on non-NaN operands. -/
theorem fmax_negInf_left {b : Bits f} (hb : b.isNaN = false) :
    IEEEFloat.C.fmax (IEEEFloat.Spec.inf f true) b = b := by
  have hcu := cmp_ne_unordered (inf_isNaN true) hb
  have hz : ¬((decode (IEEEFloat.Spec.inf f true)).isZero = true ∧ (decode b).isZero = true) := by
    rw [inf_isZero]; simp
  unfold IEEEFloat.C.fmax
  simp only [inf_isNaN, hb, Bits.isZero, inf_isZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hc : IEEEFloat.Spec.cmp f (IEEEFloat.Spec.inf f true) b with
  | gt => exact absurd hc (cmp_negInf_left hb)
  | unordered => exact absurd hc hcu
  | lt => rfl
  | eq => exact eq_of_cmp_eq hf (inf_isNaN true) hb hc hz

omit hf in
theorem fmax_negInf_right {a : Bits f} (ha : a.isNaN = false) :
    IEEEFloat.C.fmax a (IEEEFloat.Spec.inf f true) = a := by
  have hcu := cmp_ne_unordered ha (inf_isNaN true)
  unfold IEEEFloat.C.fmax
  simp only [inf_isNaN, ha, Bits.isZero, inf_isZero, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  cases hc : IEEEFloat.Spec.cmp f a (IEEEFloat.Spec.inf f true) with
  | lt => exact absurd hc (cmp_negInf_right ha)
  | unordered => exact absurd hc hcu
  | _ => rfl

end

/-! ## `fminnm`/`fmaxnm` -/

theorem isQNaN_of_not_isNaN_of {a : Bits f} (h : a.isNaN = true) (hs : a.isSNaN = false) :
    a.isQNaN = true := isQNaN_of_not_isSNaN h hs

theorem selectNaN2_none {dn : Bool} {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    selectNaN dn [a, b] = none := by
  unfold selectNaN
  simp [List.find?, ha, hb, isSNaN_false_of_isNaN_false ha, isSNaN_false_of_isNaN_false hb]

theorem selectNaN2_quiet {dn : Bool} {a b : Bits f} (ha : a.isNaN = true) (has : a.isSNaN = false)
    (hbs : b.isSNaN = false) : selectNaN dn [a, b] = some (processNaN dn a, {}) := by
  unfold selectNaN
  simp [List.find?, ha, has, hbs]

theorem selectNaN2_flags {dn : Bool} {a b : Bits f} {r : Bits f × Flags}
    (h : selectNaN dn [a, b] = some r) : r.2 = { invalid := a.isSNaN || b.isSNaN } := by
  unfold selectNaN at h
  cases has : a.isSNaN <;> cases hbs : b.isSNaN <;>
    cases hna : a.isNaN <;> cases hnb : b.isNaN <;> simp_all [List.find?] <;> (try subst h) <;> rfl

/-- `fminnm` unfolded, without input flushing. -/
theorem fminnm_def (env : Env) (hfi : (aarch64Policy env).flushInput f = none) (a b : Bits f) :
    Spec.fminnm f env a b =
      (let a' := if a.isQNaN && !b.isQNaN then IEEEFloat.Spec.inf f false else a
       let b' := if !a.isQNaN && b.isQNaN then IEEEFloat.Spec.inf f false else b
       match selectNaN env.dn [a', b'] with
       | some r => r
       | none => Spec.minMaxCore f env false a' b') := by
  unfold Spec.fminnm Spec.minMaxNum Spec.minMax
  simp only [Policy.unpack2, hfi]; rfl

/-- `fmaxnm` unfolded, without input flushing. -/
theorem fmaxnm_def (env : Env) (hfi : (aarch64Policy env).flushInput f = none) (a b : Bits f) :
    Spec.fmaxnm f env a b =
      (let a' := if a.isQNaN && !b.isQNaN then IEEEFloat.Spec.inf f true else a
       let b' := if !a.isQNaN && b.isQNaN then IEEEFloat.Spec.inf f true else b
       match selectNaN env.dn [a', b'] with
       | some r => r
       | none => Spec.minMaxCore f env true a' b') := by
  unfold Spec.fmaxnm Spec.minMaxNum Spec.minMax
  simp only [Policy.unpack2, hfi]; rfl

section
variable (hf : f.WF) (env : Env) (hfi : (aarch64Policy env).flushInput f = none)
  (hno : (aarch64Policy env).flushOutput f = none)
include hf hfi hno

/-- Without flushing, `fminnm` on operands that are not both NaNs (and not
signalling NaNs) is C `fmin`, whatever `DN`. -/
theorem fminnm_fst_of_not_nan {a b : Bits f} (ha : a.isSNaN = false) (hb : b.isSNaN = false)
    (hn : (a.isNaN && b.isNaN) = false) :
    (Spec.fminnm f env a b).1 = IEEEFloat.C.fmin a b := by
  rw [fminnm_def env hfi]
  cases hna : a.isNaN <;> cases hnb : b.isNaN
  · simp only [isQNaN_of_not_isNaN hna, isQNaN_of_not_isNaN hnb, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, selectNaN2_none hna hnb]
    exact (minMaxCore_min hf env hno hna hnb).1
  · simp only [isQNaN_of_not_isNaN hna, isQNaN_of_not_isNaN_of hnb hb,
      Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      selectNaN2_none hna (inf_isNaN false)]
    rw [(minMaxCore_min hf env hno hna (inf_isNaN false)).1, fmin_posInf_right hna]
    unfold IEEEFloat.C.fmin; simp [hna, hnb]
  · simp only [isQNaN_of_not_isNaN_of hna ha, isQNaN_of_not_isNaN hnb, Bool.not_false,
      Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      selectNaN2_none (inf_isNaN false) hnb]
    rw [(minMaxCore_min hf env hno (inf_isNaN false) hnb).1, fmin_posInf_left hf hnb]
    unfold IEEEFloat.C.fmin; simp [hna, hnb]
  · simp [hna, hnb] at hn

/-- Without flushing and with `DN` clear, `fminnm` on non-signalling operands
is C `fmin` (a quiet-NaN operand is ignored; two quiet NaNs give the first). -/
theorem fminnm_fst (hdn : env.dn = false) {a b : Bits f} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false) : (Spec.fminnm f env a b).1 = IEEEFloat.C.fmin a b := by
  cases hn : a.isNaN && b.isNaN
  · exact fminnm_fst_of_not_nan hf env hfi hno ha hb hn
  · simp only [Bool.and_eq_true] at hn
    rw [fminnm_def env hfi]
    simp only [isQNaN_of_not_isNaN_of hn.1 ha, isQNaN_of_not_isNaN_of hn.2 hb, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      selectNaN2_quiet hn.1 ha hb, hdn]
    unfold IEEEFloat.C.fmin; simp [hn.1, hn.2, processNaN]

/-- Without flushing, whatever `DN`: `fminnm` on non-signalling operands
agrees with C `fmin` (equal unless both are NaNs, a NaN then). -/
theorem fminnm_agree {a b : Bits f} (ha : a.isSNaN = false) (hb : b.isSNaN = false) :
    IEEEFloat.C.Agree (Spec.fminnm f env a b).1 (IEEEFloat.C.fmin a b) := by
  cases hn : a.isNaN && b.isNaN
  · rw [fminnm_fst_of_not_nan hf env hfi hno ha hb hn]; exact IEEEFloat.C.Agree.refl _
  · simp only [Bool.and_eq_true] at hn
    have hc : (IEEEFloat.C.fmin a b).isNaN = true := by
      unfold IEEEFloat.C.fmin; simp only [hn.1, hn.2, Bool.and_self, ↓reduceIte]
      exact isNaN_of_isQNaN (quiet_isQNaN hf hn.1)
    have he : (Spec.fminnm f env a b).1.isNaN = true := by
      rw [fminnm_def env hfi]
      simp only [isQNaN_of_not_isNaN_of hn.1 ha, isQNaN_of_not_isNaN_of hn.2 hb, Bool.not_true,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        selectNaN2_quiet hn.1 ha hb]
      exact isNaN_of_isQNaN (processNaN_isQNaN hf _ hn.1)
    exact ⟨by rw [he, hc], fun h => by rw [hc] at h; cases h⟩

/-- Without flushing, `fmaxnm` on operands that are not both NaNs (and not
signalling NaNs) is C `fmax`, whatever `DN`. -/
theorem fmaxnm_fst_of_not_nan {a b : Bits f} (ha : a.isSNaN = false) (hb : b.isSNaN = false)
    (hn : (a.isNaN && b.isNaN) = false) :
    (Spec.fmaxnm f env a b).1 = IEEEFloat.C.fmax a b := by
  rw [fmaxnm_def env hfi]
  cases hna : a.isNaN <;> cases hnb : b.isNaN
  · simp only [isQNaN_of_not_isNaN hna, isQNaN_of_not_isNaN hnb, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, selectNaN2_none hna hnb]
    exact (minMaxCore_max hf env hno hna hnb).1
  · simp only [isQNaN_of_not_isNaN hna, isQNaN_of_not_isNaN_of hnb hb,
      Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      selectNaN2_none hna (inf_isNaN true)]
    rw [(minMaxCore_max hf env hno hna (inf_isNaN true)).1, fmax_negInf_right hna]
    unfold IEEEFloat.C.fmax; simp [hna, hnb]
  · simp only [isQNaN_of_not_isNaN_of hna ha, isQNaN_of_not_isNaN hnb, Bool.not_false,
      Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      selectNaN2_none (inf_isNaN true) hnb]
    rw [(minMaxCore_max hf env hno (inf_isNaN true) hnb).1, fmax_negInf_left hf hnb]
    unfold IEEEFloat.C.fmax; simp [hna, hnb]
  · simp [hna, hnb] at hn

/-- Without flushing and with `DN` clear, `fmaxnm` on non-signalling operands
is C `fmax` (a quiet-NaN operand is ignored; two quiet NaNs give the first). -/
theorem fmaxnm_fst (hdn : env.dn = false) {a b : Bits f} (ha : a.isSNaN = false)
    (hb : b.isSNaN = false) : (Spec.fmaxnm f env a b).1 = IEEEFloat.C.fmax a b := by
  cases hn : a.isNaN && b.isNaN
  · exact fmaxnm_fst_of_not_nan hf env hfi hno ha hb hn
  · simp only [Bool.and_eq_true] at hn
    rw [fmaxnm_def env hfi]
    simp only [isQNaN_of_not_isNaN_of hn.1 ha, isQNaN_of_not_isNaN_of hn.2 hb, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      selectNaN2_quiet hn.1 ha hb, hdn]
    unfold IEEEFloat.C.fmax; simp [hn.1, hn.2, processNaN]

/-- Without flushing, whatever `DN`: `fmaxnm` on non-signalling operands
agrees with C `fmax` (equal unless both are NaNs, a NaN then). -/
theorem fmaxnm_agree {a b : Bits f} (ha : a.isSNaN = false) (hb : b.isSNaN = false) :
    IEEEFloat.C.Agree (Spec.fmaxnm f env a b).1 (IEEEFloat.C.fmax a b) := by
  cases hn : a.isNaN && b.isNaN
  · rw [fmaxnm_fst_of_not_nan hf env hfi hno ha hb hn]; exact IEEEFloat.C.Agree.refl _
  · simp only [Bool.and_eq_true] at hn
    have hc : (IEEEFloat.C.fmax a b).isNaN = true := by
      unfold IEEEFloat.C.fmax; simp only [hn.1, hn.2, Bool.and_self, ↓reduceIte]
      exact isNaN_of_isQNaN (quiet_isQNaN hf hn.1)
    have he : (Spec.fmaxnm f env a b).1.isNaN = true := by
      rw [fmaxnm_def env hfi]
      simp only [isQNaN_of_not_isNaN_of hn.1 ha, isQNaN_of_not_isNaN_of hn.2 hb, Bool.not_true,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        selectNaN2_quiet hn.1 ha hb]
      exact isNaN_of_isQNaN (processNaN_isQNaN hf _ hn.1)
    exact ⟨by rw [he, hc], fun h => by rw [hc] at h; cases h⟩

end

theorem selectNaN2_none_iff {dn : Bool} {a b : Bits f} (h : selectNaN dn [a, b] = none) :
    a.isNaN = false ∧ b.isNaN = false := by
  unfold selectNaN at h
  cases has : a.isSNaN <;> cases hbs : b.isSNaN <;>
    cases hna : a.isNaN <;> cases hnb : b.isNaN <;> simp_all [List.find?]

/-- The flags of `fminnm`/`fmaxnm` without input flushing and with `UFE`
clear: exactly invalid for a signalling-NaN operand. -/
theorem minMaxNum_snd (hf : f.WF) (env : Env) (hfi : (aarch64Policy env).flushInput f = none)
    (hno : (aarch64Policy env).flushOutput f = none) (hu : env.ufe = false) (max : Bool)
    (a b : Bits f) :
    (Spec.minMaxNum f env max a b).2 = { invalid := a.isSNaN || b.isSNaN } := by
  unfold Spec.minMaxNum Spec.minMax
  simp only [Policy.unpack2, hfi]
  have ha' : (if a.isQNaN && !b.isQNaN then IEEEFloat.Spec.inf f max else a).isSNaN = a.isSNaN := by
    split
    · rename_i h; simp only [Bool.and_eq_true] at h
      rw [inf_isSNaN, isSNaN_of_isQNaN h.1]
    · rfl
  have hb' : (if !a.isQNaN && b.isQNaN then IEEEFloat.Spec.inf f max else b).isSNaN = b.isSNaN := by
    split
    · rename_i h; simp only [Bool.and_eq_true] at h
      rw [inf_isSNaN, isSNaN_of_isQNaN h.2]
    · rfl
  generalize (if a.isQNaN && !b.isQNaN then IEEEFloat.Spec.inf f max else a) = a' at ha' ⊢
  generalize (if !a.isQNaN && b.isQNaN then IEEEFloat.Spec.inf f max else b) = b' at hb' ⊢
  rw [← ha', ← hb']
  show (match selectNaN env.dn [a', b'] with
    | some r => r | none => Spec.minMaxCore f env max a' b').2 = _
  cases hs : selectNaN env.dn [a', b'] with
  | some r => exact selectNaN2_flags hs
  | none =>
    obtain ⟨h1, h2⟩ := selectNaN2_none_iff hs
    rw [isSNaN_false_of_isNaN_false h1, isSNaN_false_of_isNaN_false h2]
    cases max
    · exact (minMaxCore_min hf env hno h1 h2).2 hu
    · exact (minMaxCore_max hf env hno h1 h2).2 hu


theorem fminnm_snd (hf : f.WF) (env : Env) (hfi : (aarch64Policy env).flushInput f = none)
    (hno : (aarch64Policy env).flushOutput f = none) (hu : env.ufe = false) (a b : Bits f) :
    (Spec.fminnm f env a b).2 = { invalid := a.isSNaN || b.isSNaN } :=
  minMaxNum_snd hf env hfi hno hu false a b

theorem fmaxnm_snd (hf : f.WF) (env : Env) (hfi : (aarch64Policy env).flushInput f = none)
    (hno : (aarch64Policy env).flushOutput f = none) (hu : env.ufe = false) (a b : Bits f) :
    (Spec.fmaxnm f env a b).2 = { invalid := a.isSNaN || b.isSNaN } :=
  minMaxNum_snd hf env hfi hno hu true a b

end C
end AArch64Float
