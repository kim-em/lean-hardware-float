/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.MinMax
public import IEEEFloat.C.NaNRel
public import AArch64Float.Consumer

@[expose] public section

/-!
# The A64 operations and the payload-agnostic NaN relation

`IEEEFloat.C.NaNRel` (bit-equal, or both NaNs) is the relation up to which
a C interpreter may compute (docs/SPEC.md §15, §19).  This module proves which
A64 operations of the C view respect it:

* the arithmetic (`fadd fsub fmul fdiv fsqrt fmadd`) and `fneg`/`fabs`, in
  every environment (`NaNRel.fadd`, …): a NaN operand gives a NaN result,
  whatever `FZ`, `FZ16`, `DN` and the rounding mode;
* `fcvt` with `AHP = 0` (`NaNRel.fcvt`; with `AHP = 1` the half encodings
  are not IEEE);
* `fminnm`/`fmaxnm` without flushing in the format (`NoFlush`), **on non-signalling operands only**
  (`NaNRel.fminnm`, `NaNRel.fmaxnm`): `fminnm(sNaN, 1) = qNaN` while
  `fminnm(qNaN, 1) = 1`, and the signalling and quiet NaN are related
  (`nanRel_fminnm_counterexample`);
* the comparisons give equal results (`NaNRel.fcmp`, `NaNRel.eq`, …;
  `lt`/`le` and `fcmpe` with equal flags too, since they raise invalid for
  any NaN), and so do the Annex F conversions to integers (`NaNRel.fcvtzs`,
  `NaNRel.fcvtzu`, bits and flags: a NaN saturates to 0 whatever its payload
  or kind), without input flushing.

As for x86, `NaNRel` forgets the kind and sign of a NaN, so the invalid
flag of the arithmetic, `copysign` with a NaN sign source and `signbit` do
not respect it.
-/

namespace AArch64Float
namespace C
open IEEEFloat.C

open IEEEFloat
open IEEEFloat.C (NaNRel Agree)

variable {f : Format}

theorem isNaN_neg (a : Bits f) : (IEEEFloat.Spec.neg f a).isNaN = a.isNaN := by
  have hs : ∀ i, (Bits.signMask f).getLsbD i = decide (i = f.e + f.fracBits) := by
    intro i
    unfold Bits.signMask
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    have : f.e + f.fracBits < f.width := by unfold Format.width; lia
    by_cases h : i = f.e + f.fracBits
    · subst h; simp [this]
    · simp [h]; lia
  have hfr : (IEEEFloat.Spec.neg f a).frac = a.frac := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_frac, testBit_frac, IEEEFloat.Spec.neg, BitVec.getLsbD_xor, hs]
    by_cases h : i < f.fracBits
    · have : ¬ (i = f.e + f.fracBits) := by lia
      simp [this]
    · simp [h]
  have hbe : (IEEEFloat.Spec.neg f a).bexp = a.bexp := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_bexp, testBit_bexp, IEEEFloat.Spec.neg, BitVec.getLsbD_xor, hs]
    by_cases h : i < f.e
    · have : ¬ (i = f.e) := by lia
      simp [this]
    · simp [h]
  cases h1 : a.isNaN
  · cases h2 : (IEEEFloat.Spec.neg f a).isNaN
    · rfl
    · have := (Bits.isNaN_iff _).1 h2
      rw [hfr, hbe] at this
      rw [(Bits.isNaN_iff a).2 this] at h1; cases h1
  · have := (Bits.isNaN_iff a).1 h1
    rw [← hfr, ← hbe] at this
    exact (Bits.isNaN_iff _).2 this

theorem isNaN_abs (a : Bits f) : (IEEEFloat.Spec.abs f a).isNaN = a.isNaN := by
  have hs : ∀ i, (Bits.signMask f).getLsbD i = decide (i = f.e + f.fracBits) := by
    intro i
    unfold Bits.signMask
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    have : f.e + f.fracBits < f.width := by unfold Format.width; lia
    by_cases h : i = f.e + f.fracBits
    · subst h; simp [this]
    · simp [h]; lia
  have hfr : (IEEEFloat.Spec.abs f a).frac = a.frac := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_frac, testBit_frac, IEEEFloat.Spec.abs, BitVec.getLsbD_and, BitVec.getLsbD_not, hs]
    by_cases h : i < f.fracBits
    · have : ¬ (i = f.e + f.fracBits) := by lia
      have : i < f.width := by unfold Format.width; lia
      simp [*]
    · simp [h]
  have hbe : (IEEEFloat.Spec.abs f a).bexp = a.bexp := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_bexp, testBit_bexp, IEEEFloat.Spec.abs, BitVec.getLsbD_and, BitVec.getLsbD_not, hs]
    by_cases h : i < f.e
    · have : ¬ (i = f.e) := by lia
      have : i + f.fracBits < f.width := by unfold Format.width; lia
      simp [*]
    · simp [h]
  cases h1 : a.isNaN
  · cases h2 : (IEEEFloat.Spec.abs f a).isNaN
    · rfl
    · have := (Bits.isNaN_iff _).1 h2
      rw [hfr, hbe] at this
      rw [(Bits.isNaN_iff a).2 this] at h1; cases h1
  · have := (Bits.isNaN_iff a).1 h1
    rw [← hfr, ← hbe] at this
    exact (Bits.isNaN_iff _).2 this

/-- Agreement with related references gives related results. -/
theorem nanRel_of_agree {e e' x x' : Bits f} (h : Agree e x) (h' : Agree e' x') (hx : NaNRel x x') :
    NaNRel e e' := by
  cases hn : x.isNaN
  · rw [h.2 hn, h'.2 (hx.isNaN_eq ▸ hn), hx.eq_of_not_isNaN hn]; exact .refl _
  · exact .of_isNaN (h.1.trans hn) (h'.1.trans (hx.isNaN_eq ▸ hn))

/-- C `fmin` respects `NaNRel`. -/
theorem fmin_nanRel (hf : f.WF) {a a' b b' : Bits f} (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (IEEEFloat.C.fmin a b) (IEEEFloat.C.fmin a' b') := by
  unfold IEEEFloat.C.fmin
  rw [← ha.isNaN_eq, ← hb.isNaN_eq]
  cases h1 : a.isNaN
  · rw [← ha.eq_of_not_isNaN h1]
    cases h2 : b.isNaN
    · rw [← hb.eq_of_not_isNaN h2]; exact .refl _
    · simp [NaNRel.refl]
  · cases h2 : b.isNaN
    · rw [← hb.eq_of_not_isNaN h2]; simp; exact .refl _
    · simp
      exact .of_isNaN (isNaN_of_isQNaN (quiet_isQNaN hf h1))
        (isNaN_of_isQNaN (quiet_isQNaN hf (ha.isNaN_eq ▸ h1)))

/-- C `fmax` respects `NaNRel`. -/
theorem fmax_nanRel (hf : f.WF) {a a' b b' : Bits f} (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (IEEEFloat.C.fmax a b) (IEEEFloat.C.fmax a' b') := by
  unfold IEEEFloat.C.fmax
  rw [← ha.isNaN_eq, ← hb.isNaN_eq]
  cases h1 : a.isNaN
  · rw [← ha.eq_of_not_isNaN h1]
    cases h2 : b.isNaN
    · rw [← hb.eq_of_not_isNaN h2]; exact .refl _
    · simp [NaNRel.refl]
  · cases h2 : b.isNaN
    · rw [← hb.eq_of_not_isNaN h2]; simp; exact .refl _
    · simp
      exact .of_isNaN (isNaN_of_isQNaN (quiet_isQNaN hf h1))
        (isNaN_of_isQNaN (quiet_isQNaN hf (ha.isNaN_eq ▸ h1)))

namespace NaNRel

private theorem or_left {x y : Bool} (h : x = true) : (x || y) = true := by rw [h]; rfl
private theorem or_right {x y : Bool} (h : y = true) : (x || y) = true := by rw [h, Bool.or_true]

section
variable (hf : f.WF) (env : Env) {a a' b b' c c' : Bits f}
include hf

theorem fadd (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.fadd f env a b).1 (Spec.fadd f env a' b').1 :=
  IEEEFloat.C.NaNRel.map₂ (fun a b => (Spec.fadd f env a b).1)
    (fun a b h => add_isNaN hf env _ a b (or_left h)) (fun a b h => add_isNaN hf env _ a b (or_right h))
    ha hb
theorem fsub (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.fsub f env a b).1 (Spec.fsub f env a' b').1 :=
  IEEEFloat.C.NaNRel.map₂ (fun a b => (Spec.fsub f env a b).1)
    (fun a b h => sub_isNaN hf env _ a b (or_left h)) (fun a b h => sub_isNaN hf env _ a b (or_right h))
    ha hb
theorem fmul (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.fmul f env a b).1 (Spec.fmul f env a' b').1 :=
  IEEEFloat.C.NaNRel.map₂ (fun a b => (Spec.fmul f env a b).1)
    (fun a b h => mul_isNaN hf env _ a b (or_left h)) (fun a b h => mul_isNaN hf env _ a b (or_right h))
    ha hb
theorem fdiv (ha : NaNRel a a') (hb : NaNRel b b') :
    NaNRel (Spec.fdiv f env a b).1 (Spec.fdiv f env a' b').1 :=
  IEEEFloat.C.NaNRel.map₂ (fun a b => (Spec.fdiv f env a b).1)
    (fun a b h => div_isNaN hf env _ a b (or_left h)) (fun a b h => div_isNaN hf env _ a b (or_right h))
    ha hb
theorem fsqrt (ha : NaNRel a a') : NaNRel (Spec.fsqrt f env a).1 (Spec.fsqrt f env a').1 :=
  IEEEFloat.C.NaNRel.map₁ (fun a => (Spec.fsqrt f env a).1) (fun a h => sqrt_isNaN hf env _ a h) ha
theorem fmadd (ha : NaNRel a a') (hb : NaNRel b b') (hc : NaNRel c c') :
    NaNRel (Spec.fmadd f env a b c).1 (Spec.fmadd f env a' b' c').1 :=
  IEEEFloat.C.NaNRel.map₃ (fun a b c => (Spec.fmadd f env a b c).1)
    (fun a b c h => fma_isNaN hf env _ a b c (by rw [h]; rfl))
    (fun a b c h => fma_isNaN hf env _ a b c (by rw [h, Bool.or_true]; rfl))
    (fun a b c h => fma_isNaN hf env _ a b c (by rw [h, Bool.or_true]))
    ha hb hc

end

theorem fneg {a a' : Bits f} (ha : NaNRel a a') : NaNRel (Spec.fneg f a) (Spec.fneg f a') :=
  IEEEFloat.C.NaNRel.map₁ (Spec.fneg f) (fun a h => by
    show (IEEEFloat.Spec.neg f a).isNaN = true; rw [isNaN_neg]; exact h) ha
theorem fabs {a a' : Bits f} (ha : NaNRel a a') : NaNRel (Spec.fabs f a) (Spec.fabs f a') :=
  IEEEFloat.C.NaNRel.map₁ (Spec.fabs f) (fun a h => by
    show (IEEEFloat.Spec.abs f a).isNaN = true; rw [isNaN_abs]; exact h) ha

/-- `fcvt` with `AHP = 0` respects `NaNRel`. -/
theorem fcvt {src dst : Format} (hdst : dst.WF) (env : Env) (hahp : env.ahp = false)
    {a a' : Bits src} (ha : NaNRel a a') :
    NaNRel (Spec.fcvt env src dst a).1 (Spec.fcvt env src dst a').1 :=
  IEEEFloat.C.NaNRel.map₁ (fun a => (Spec.fcvt env src dst a).1)
    (fun a h => convert_isNaN hdst { env with fz16 := false } hahp _ a h) ha

section
variable (hf : f.WF) (env : Env) (h : NoFlush env f) {a a' b b' : Bits f}
include hf h

/-- `fminnm` respects `NaNRel` on non-signalling operands, without flushing. -/
theorem fminnm (ha : NaNRel a a') (hb : NaNRel b b') (has : a.isSNaN = false)
    (has' : a'.isSNaN = false) (hbs : b.isSNaN = false) (hbs' : b'.isSNaN = false) :
    NaNRel (Spec.fminnm f env a b).1 (Spec.fminnm f env a' b').1 :=
  nanRel_of_agree (fminnm_agree hf env h.flushInput h.flushOutput has hbs)
    (fminnm_agree hf env h.flushInput h.flushOutput has' hbs')
    (fmin_nanRel hf ha hb)

/-- `fmaxnm` respects `NaNRel` on non-signalling operands, without flushing. -/
theorem fmaxnm (ha : NaNRel a a') (hb : NaNRel b b') (has : a.isSNaN = false)
    (has' : a'.isSNaN = false) (hbs : b.isSNaN = false) (hbs' : b'.isSNaN = false) :
    NaNRel (Spec.fmaxnm f env a b).1 (Spec.fmaxnm f env a' b').1 :=
  nanRel_of_agree (fmaxnm_agree hf env h.flushInput h.flushOutput has hbs)
    (fmaxnm_agree hf env h.flushInput h.flushOutput has' hbs')
    (fmax_nanRel hf ha hb)

end

section
variable (env : Env) (hfi : (aarch64Policy env).flushInput f = none) {a a' b b' : Bits f}
include hfi

theorem compare (signaling : Bool) (ha : NaNRel a a') (hb : NaNRel b b') :
    (IEEEFloat.Spec.compare (aarch64Policy env) f signaling a b).1 =
      (IEEEFloat.Spec.compare (aarch64Policy env) f signaling a' b').1 := by
  unfold IEEEFloat.Spec.compare Policy.unpack2
  rw [hfi]; exact ha.cmp hb

/-- `fcmp` (the NZCV result) does not observe NaN payloads or signs. -/
theorem fcmp (ha : NaNRel a a') (hb : NaNRel b b') : (Spec.fcmp f env a b).1 = (Spec.fcmp f env a' b').1 := by
  unfold Spec.fcmp Spec.fpCompare; dsimp only; rw [compare env hfi false ha hb]

/-- `fcmpe`, NZCV and flags (invalid for any NaN). -/
theorem fcmpe (ha : NaNRel a a') (hb : NaNRel b b') : Spec.fcmpe f env a b = Spec.fcmpe f env a' b' := by
  unfold Spec.fcmpe Spec.fpCompare IEEEFloat.Spec.compare Policy.unpack2
  rw [hfi]; dsimp only
  rw [ha.cmp hb]; unfold IEEEFloat.Spec.cmpFlags
  rw [ha.isNaN_eq, hb.isNaN_eq]; rfl

theorem eq (ha : NaNRel a a') (hb : NaNRel b b') :
    (IEEEFloat.Spec.eq (aarch64Policy env) f a b).1 =
      (IEEEFloat.Spec.eq (aarch64Policy env) f a' b').1 := by
  unfold IEEEFloat.Spec.eq; dsimp only; rw [compare env hfi false ha hb]
theorem unordered (ha : NaNRel a a') (hb : NaNRel b b') :
    (IEEEFloat.Spec.unordered (aarch64Policy env) f a b).1 =
      (IEEEFloat.Spec.unordered (aarch64Policy env) f a' b').1 := by
  unfold IEEEFloat.Spec.unordered; dsimp only; rw [compare env hfi false ha hb]
/-- `<` (result and flags: invalid for any NaN). -/
theorem lt (ha : NaNRel a a') (hb : NaNRel b b') :
    IEEEFloat.Spec.lt (aarch64Policy env) f a b =
      IEEEFloat.Spec.lt (aarch64Policy env) f a' b' := by
  unfold IEEEFloat.Spec.lt IEEEFloat.Spec.compare Policy.unpack2
  rw [hfi]; dsimp only
  rw [ha.cmp hb]; unfold IEEEFloat.Spec.cmpFlags
  rw [ha.isNaN_eq, hb.isNaN_eq]; rfl
/-- `<=` (result and flags). -/
theorem le (ha : NaNRel a a') (hb : NaNRel b b') :
    IEEEFloat.Spec.le (aarch64Policy env) f a b =
      IEEEFloat.Spec.le (aarch64Policy env) f a' b' := by
  unfold IEEEFloat.Spec.le IEEEFloat.Spec.compare Policy.unpack2
  rw [hfi]; dsimp only
  rw [ha.cmp hb]; unfold IEEEFloat.Spec.cmpFlags
  rw [ha.isNaN_eq, hb.isNaN_eq]; rfl

theorem toFixed_towardZero (signed : Bool) (w : Nat) (ha : NaNRel a a') :
    Spec.toFixed f env .towardZero signed w a = Spec.toFixed f env .towardZero signed w a' := by
  rcases ha with rfl | ⟨h, h'⟩
  · rfl
  rw [Consumer.toFixed_of_toInt?_none env hfi signed w (ha_none h),
    Consumer.toFixed_of_toInt?_none env hfi signed w (ha_none h')]
  unfold saturate; simp [h, h']
where
  ha_none {x : Bits f} (hx : x.isNaN = true) {lo hi : Int} : IEEEFloat.Spec.toInt? f lo hi x = none := by
    unfold IEEEFloat.Spec.toInt?
    have : (decode x).isNaN = true := hx
    cases hd : decode x <;> simp_all [Value.isNaN]

/-- `fcvtzs` (bits and flags) does not observe NaN payloads or kinds. -/
theorem fcvtzs (w : Nat) (ha : NaNRel a a') : Spec.fcvtzs f env w a = Spec.fcvtzs f env w a' :=
  toFixed_towardZero env hfi true w ha
/-- `fcvtzu` (bits and flags) does not observe NaN payloads or kinds. -/
theorem fcvtzu (w : Nat) (ha : NaNRel a a') : Spec.fcvtzu f env w a = Spec.fcvtzu f env w a' :=
  toFixed_towardZero env hfi false w ha

end

end NaNRel

/-- Why `NaNRel.fminnm` needs non-signalling operands: a signalling and a
quiet NaN are related, but `fminnm(sNaN, 1)` is a NaN and
`fminnm(qNaN, 1) = 1`. -/
theorem nanRel_fminnm_counterexample :
    NaNRel (0x7FF0000000000001 : Bits Format.binary64) 0x7FF8000000000000 ∧
      ¬ NaNRel (Spec.fminnm Format.binary64 Env.default 0x7FF0000000000001 0x3FF0000000000000).1
        (Spec.fminnm Format.binary64 Env.default 0x7FF8000000000000 0x3FF0000000000000).1 := by
  decide +kernel

end C
end AArch64Float
