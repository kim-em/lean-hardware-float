/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.ClassTables
public import X86Float.Theory.Characterisation
public import X86Float.C

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Bits.bexp.eq_1
  have := @IEEEFloat.Bits.frac.eq_1
  have := @IEEEFloat.Bits.sign.eq_1
  trivial
namespace X86Float.Bits
export IEEEFloat.Bits (bexp.eq_1 frac.eq_1 sign.eq_1)
end X86Float.Bits
-- END GENERATED ALIASES

/-!
# Arithmetic never produces a signalling NaN

IEEE 754-2019 §6.2 (and C11 Annex F, F.2.1): every operation that delivers a
NaN result from an arithmetic operation, a conversion between formats, or
`minNum`/`maxNum` delivers a *quiet* NaN.  On x86 a NaN result is a NaN
operand quieted (`NaN.propagate`, `NaN.convert`) or the default NaN
(`NaN.invalid`); a rounded result is never a NaN.  So:

* `Spec.add_isSNaN` … `Spec.fma_isSNaN`, `Spec.convert_isSNaN`: the result of
  `add sub mul div sqrt fma convert` is never a signalling NaN, in every
  rounding mode;
* `Spec.convert_self`: a same-format conversion of a non-signalling operand
  is the identity;
* `C.fmin_isSNaN`, `C.fmax_isSNaN`: likewise for the C `fmin`/`fmax`
  (two NaNs give the first quieted; one NaN gives the other operand);
* `Bits.isQNaN_eq`: a quiet NaN is a NaN that is not signalling, so each of
  these results, when it is a NaN, is a quiet NaN (`Bits.isQNaN_of_isSNaN`).

`neg` and `abs` are sign-bit operations and do keep a signalling NaN
(`Spec.isSNaN_neg`), which is why they are not in this list.

Also here: two zeros are bit-equal when their signs agree, and `C.fmin`/`C.fmax`
of two zeros is one of them (`C.fmin_zeros`, `C.fmax_zeros`).
-/

namespace X86Float

open Ref

variable {f : Format}

namespace Bits

/-- A quiet NaN is a NaN that is not signalling. -/
theorem isQNaN_eq (a : Bits f) : a.isQNaN = (a.isNaN && !a.isSNaN) := by
  unfold isQNaN isNaN isSNaN
  generalize decode a = v
  cases v with
  | nan s m => simp only [Value.isQNaN, Value.isSNaN, Value.isNaN, Value.cls]; split <;> rfl
  | inf s => rfl
  | finite s be m =>
    simp only [Value.isQNaN, Value.isSNaN, Value.isNaN, Value.cls]; split <;> (try split) <;> rfl

/-- A NaN that is not signalling is quiet. -/
theorem isQNaN_of_isSNaN {a : Bits f} (hn : a.isNaN = true) (hs : a.isSNaN = false) :
    a.isQNaN = true := by
  rw [isQNaN_eq, hn, hs]; rfl

theorem isSNaN_of_isQNaN {a : Bits f} (h : a.isQNaN = true) : a.isSNaN = false := by
  rw [isQNaN_eq] at h; cases hs : a.isSNaN <;> simp_all

theorem isSNaN_defaultNaN (hf : f.WF) : (defaultNaN f).isSNaN = false :=
  isSNaN_of_isQNaN (defaultNaN_spec hf).1

/-- Encoding a valid value that is not a NaN gives no signalling NaN. -/
theorem isSNaN_encode {v : Value f} (hv : v.Valid) (hn : v.isNaN = false) :
    (encode v).isSNaN = false := by
  unfold isSNaN; rw [decode_encode hv]
  cases v with
  | nan _ _ => cases hn
  | inf _ => rfl
  | finite _ _ _ => simp only [Value.isSNaN, Value.cls]; split <;> (try split) <;> rfl

/-- Two zeros of the same sign are the same encoding. -/
theorem eq_of_isZero (hf : f.WF) {a b : Bits f} (ha : a.isZero = true) (hb : b.isZero = true)
    (hs : a.sign = b.sign) : a = b := by
  have he : 0 < f.e := by have := hf.1; omega
  have ha' := (isZero_iff a he).1 ha
  have hb' := (isZero_iff b he).1 hb
  exact ext_fields hs (by rw [ha'.1, hb'.1]) (by rw [ha'.2, hb'.2])

/-- `+0` is the all-zero encoding. -/
theorem eq_zero_of_isZero (hf : f.WF) {a : Bits f} (ha : a.isZero = true) (hs : a.sign = false) :
    a = 0#f.width := by
  have h0 : Bits.isZero (f := f) 0#f.width = true := by
    have he : 0 < f.e := by have := hf.1; omega
    exact (isZero_iff (f := f) _ he).2 ⟨by simp [bexp], by simp [frac]⟩
  exact eq_of_isZero hf ha h0 (by rw [hs]; simp [sign])

end Bits

namespace Spec

variable {rm : RoundingMode}

theorem inf_isSNaN (s : Bool) : (inf f s).isSNaN = false := by
  unfold Bits.isSNaN; rw [decode_inf]; rfl

theorem zero_isSNaN (hf : f.WF) (s : Bool) : (zero f s).isSNaN = false := by
  unfold Bits.isSNaN; rw [decode_zero hf]; rfl

theorem roundBits_isSNaN (hf : f.WF) (rm : RoundingMode) (q : Rat) :
    (roundBits f rm q).1.isSNaN = false :=
  Bits.isSNaN_encode (round_valid hf rm q) (round_not_nan hf rm q)

/-- A rounded finite result is never a signalling NaN. -/
theorem finite_isSNaN (hf : f.WF) (rm : RoundingMode) (q : Rat) (zs : Bool) :
    (finite f rm q zs).1.isSNaN = false := by
  unfold finite
  split
  · exact zero_isSNaN hf zs
  · exact roundBits_isSNaN hf rm q

theorem sqrtPos_isSNaN (hf : f.WF) (rm : RoundingMode) (q : Rat) :
    (sqrtPos f rm q).1.isSNaN = false :=
  roundBits_isSNaN hf rm _

theorem invalid_isSNaN (hf : f.WF) : (NaN.invalid f).1.isSNaN = false :=
  Bits.isSNaN_defaultNaN hf

theorem _root_.X86Float.NaN.quiet_isSNaN (hf : f.WF) {a : Bits f} (ha : a.isNaN = true) :
    (NaN.quiet a).isSNaN = false :=
  Bits.isSNaN_quiet hf ha

/-- Close a goal `(… one row of a class table …).1.isSNaN = false`. -/
local macro "isSNaN_row" : tactic => `(tactic| ((try dsimp only); first
  | with_reducible exact NaN.quiet_isSNaN ‹Format.WF _› ‹_›
  | with_reducible exact invalid_isSNaN ‹Format.WF _›
  | with_reducible exact inf_isSNaN _
  | with_reducible exact zero_isSNaN ‹Format.WF _› _
  | with_reducible exact finite_isSNaN ‹Format.WF _› _ _ _
  | with_reducible exact sqrtPos_isSNaN ‹Format.WF _› _ _))

theorem add_isSNaN (hf : f.WF) (a b : Bits f) : (add f rm a b).1.isSNaN = false := by
  rw [add_table]
  simp only
  repeat' split
  all_goals isSNaN_row

theorem sub_isSNaN (hf : f.WF) (a b : Bits f) : (sub f rm a b).1.isSNaN = false := by
  rw [sub_table]
  simp only
  repeat' split
  all_goals isSNaN_row

theorem mul_isSNaN (hf : f.WF) (a b : Bits f) : (mul f rm a b).1.isSNaN = false := by
  rw [mul_table]
  simp only
  repeat' split
  all_goals isSNaN_row

theorem div_isSNaN (hf : f.WF) (a b : Bits f) : (div f rm a b).1.isSNaN = false := by
  rw [div_table]
  simp only
  repeat' split
  all_goals isSNaN_row

theorem sqrt_isSNaN (hf : f.WF) (a : Bits f) : (sqrt f rm a).1.isSNaN = false := by
  rw [sqrt_table]
  simp only
  repeat' split
  all_goals first
    | isSNaN_row
    | (dsimp only
       exact Bits.isSNaN_of_not_isNaN (Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero ‹_›)))

theorem fma_isSNaN (hf : f.WF) (x y z : Bits f) : (fma f rm x y z).1.isSNaN = false := by
  rw [fma_table]
  simp only
  split
  · rename_i h
    apply Bits.isSNaN_quiet hf
    split
    · assumption
    · split
      · assumption
      · simp_all
  · repeat' split
    all_goals isSNaN_row

theorem convert_isSNaN (src dst : Format) (hdst : dst.WF) (rm : RoundingMode) (a : Bits src) :
    (convert src dst rm a).1.isSNaN = false := by
  rw [convert_table]
  split
  · exact Bits.isSNaN_of_isQNaN (NaN.convert_isQNaN src dst hdst a).1
  · split
    · exact inf_isSNaN _
    · dsimp only; exact finite_isSNaN hdst _ _ _

/-- A same-format conversion of anything but a signalling NaN is the identity
(in every rounding mode). -/
theorem convert_self (hf : f.WF) (rm : RoundingMode) {a : Bits f} (ha : a.isSNaN = false) :
    (convert f f rm a).1 = a := by
  have key : ∀ x : Bits f, decode x = decode a → x = a := fun x h => by
    rw [← encode_decode x, h, encode_decode]
  cases hn : a.isNaN
  · cases hi : a.isInf
    · have hfin : (decode a).isFinite = true := Bits.isFinite_of_not hn hi
      obtain ⟨v, h1, h2, h3, h4, h5⟩ :=
        X86Float.convert_finite hf hf (Nat.le_refl _) (Nat.le_refl _) rm a hfin
      rw [h1]
      have hq : (decode a).toRat? = some (decode a).rat := by
        unfold Value.rat
        generalize decode a = x at hfin
        cases x <;> simp_all [Value.isFinite, Value.toRat?]
      have : v = decode a :=
        Value.eq_of_toRat?_eq hf h2 (decode_valid a) (h5.trans hq) hq h4
      rw [this, encode_decode]
    · rw [convert_table]
      simp only [hn, hi, Bool.false_eq_true, ite_false, ite_true]
      apply key
      rw [decode_inf]
      unfold Bits.isInf at hi
      rw [← decode_sign a]
      generalize decode a = x at hi
      cases x <;> simp_all [Value.isInf, Value.sign]
  · rw [convert_nan _ _ _ hn]
    apply key
    rw [NaN.decode_convert f f hf]
    have hq : a.isQNaN = true := Bits.isQNaN_of_isSNaN hn ha
    have hfr : a.frac ||| Value.quietBit f = a.frac := by
      rw [← Bits.frac_quiet hf, Bits.quiet_of_isQNaN hf hq]
    simp only [Nat.le_refl, ite_true, Nat.sub_self, Nat.pow_zero, Nat.mul_one, hfr]
    have hb := Bits.bexp_of_isNaN hn
    have hm : a.frac ≠ 0 := ((Bits.isNaN_iff a).1 hn).2
    unfold decode
    simp [hb, hm]

end Spec

namespace C

/-- `fmin` of two zeros is one of them. -/
theorem fmin_zeros (hf : f.WF) {a b : Bits f} (ha : a.isZero = true) (hb : b.isZero = true) :
    C.fmin a b = a ∨ C.fmin a b = b := by
  have hna := Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero ha)
  have hnb := Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero hb)
  unfold C.fmin
  simp only [hna, hnb, ha, hb, Bool.and_self, Bool.false_eq_true, ite_false, ite_true]
  cases hsa : a.sign
  · right; rw [Bits.eq_zero_of_isZero hf ha hsa]; exact BitVec.zero_or
  · cases hsb : b.sign
    · left; rw [Bits.eq_zero_of_isZero hf hb hsb]; exact BitVec.or_zero
    · left; rw [Bits.eq_of_isZero hf ha hb (hsa.trans hsb.symm)]; exact BitVec.or_self

/-- `fmax` of two zeros is one of them. -/
theorem fmax_zeros (hf : f.WF) {a b : Bits f} (ha : a.isZero = true) (hb : b.isZero = true) :
    C.fmax a b = a ∨ C.fmax a b = b := by
  have hna := Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero ha)
  have hnb := Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero hb)
  unfold C.fmax
  simp only [hna, hnb, ha, hb, Bool.and_self, Bool.false_eq_true, ite_false, ite_true]
  cases hsa : a.sign
  · left; rw [Bits.eq_zero_of_isZero hf ha hsa]; exact BitVec.zero_and
  · cases hsb : b.sign
    · right; rw [Bits.eq_zero_of_isZero hf hb hsb]; exact BitVec.and_zero
    · left; rw [Bits.eq_of_isZero hf ha hb (hsa.trans hsb.symm)]; exact BitVec.and_self

private theorem isSNaN_of_zero {a : Bits f} (ha : a.isZero = true) : a.isSNaN = false :=
  Bits.isSNaN_of_not_isNaN (Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero ha))

/-- `fmin` never returns a signalling NaN. -/
theorem fmin_isSNaN (hf : f.WF) (a b : Bits f) : (C.fmin a b).isSNaN = false := by
  by_cases hz : a.isZero = true ∧ b.isZero = true
  · rcases fmin_zeros hf hz.1 hz.2 with h | h <;> rw [h]
    · exact isSNaN_of_zero hz.1
    · exact isSNaN_of_zero hz.2
  have hz' : (a.isZero && b.isZero) = false := by
    cases h1 : a.isZero <;> cases h2 : b.isZero <;> simp_all
  unfold C.fmin
  cases hna : a.isNaN <;> cases hnb : b.isNaN <;>
    simp only [hz', Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
  · split
    · exact Bits.isSNaN_of_not_isNaN hnb
    · exact Bits.isSNaN_of_not_isNaN hna
  · exact Bits.isSNaN_of_not_isNaN hna
  · exact Bits.isSNaN_of_not_isNaN hnb
  · exact Bits.isSNaN_quiet hf hna

/-- `fmax` never returns a signalling NaN. -/
theorem fmax_isSNaN (hf : f.WF) (a b : Bits f) : (C.fmax a b).isSNaN = false := by
  by_cases hz : a.isZero = true ∧ b.isZero = true
  · rcases fmax_zeros hf hz.1 hz.2 with h | h <;> rw [h]
    · exact isSNaN_of_zero hz.1
    · exact isSNaN_of_zero hz.2
  have hz' : (a.isZero && b.isZero) = false := by
    cases h1 : a.isZero <;> cases h2 : b.isZero <;> simp_all
  unfold C.fmax
  cases hna : a.isNaN <;> cases hnb : b.isNaN <;>
    simp only [hz', Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
  · split
    · exact Bits.isSNaN_of_not_isNaN hnb
    · exact Bits.isSNaN_of_not_isNaN hna
  · exact Bits.isSNaN_of_not_isNaN hna
  · exact Bits.isSNaN_of_not_isNaN hnb
  · exact Bits.isSNaN_quiet hf hna

end C

end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Bits
export X86Float.Bits (eq_of_isZero eq_zero_of_isZero isQNaN_eq isQNaN_of_isSNaN isSNaN_defaultNaN isSNaN_encode isSNaN_of_isQNaN)
end IEEEFloat.Bits
-- END GENERATED METHOD ALIASES
