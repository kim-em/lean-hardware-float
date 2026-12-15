/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Explicit
public import IEEEFloat.Theory.Characterisation
public import IEEEFloat.Theory.BitFields

@[expose] public section

/-!
# Theory of encodings with an explicit integer bit

Generic in the format (`IEEEFloat.Explicit`); the x87 layer is the instance
at `Format.x87`.

* **Bits.** `dropJ` reads bit `i` of the encoding below `J` and bit `i + 1`
  above it (`getLsbD_dropJ`); `J` is bit `p - 1` (`jbit_eq_getLsbD`).
* **Classification.** Each class is characterised by `J`, the biased
  exponent and the fraction (`cls_canonical_iff`, `cls_pseudoDenormal_iff`,
  `cls_unnormal_iff`, `cls_pseudoInfinity_iff`, `cls_pseudoNaN_iff`).  Since
  `cls` is a function, every encoding has exactly one class; the
  characterisations say which.
* **Operands.** `operand` is `none` exactly on the unsupported classes, and
  flags exactly the pseudo-denormals.
* **Canonical encodings** are in bijection with `Bits f` (`canonEquiv`).
* **Values.** A pseudo-denormal has the value of the normal with biased
  exponent 1 and the same sign and fraction (`toRat?_pseudoDenormal`).
  `toRat?` is injective up to the sign of zero on the canonical encodings
  (`toRat?_canonical_eq_iff`), and on all encodings two values agree exactly
  for equal encodings, two zeros, or a pseudo-denormal and its normal
  (`toRat?_eq_iff`).
* **Sign-bit operations.** `neg` and `abs` change only the sign
  (`jbit_neg`, `sign_neg`, `bexp_neg`, `frac_neg`, and the same for `abs`),
  so they keep the class (`cls_neg`, `cls_abs`) and canonicity.
-/

namespace IEEEFloat

namespace XBits

variable {f : Format}

/-! ## Bits of the `J`-dropped encoding -/

theorem two_mul_two_pow (n : Nat) : 2 * 2 ^ n = 2 ^ (n + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-- `J` is bit `p - 1` of the encoding. -/
theorem jbit_eq_getLsbD (x : XBits f) : x.jbit = x.getLsbD f.fracBits := by
  unfold jbit
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  generalize x.toNat / 2 ^ f.fracBits % 2 = k
  by_cases h : k = 1 <;> simp [h]

/-- Bit `i` of `dropJ x` is bit `i` of `x` below `J` and bit `i + 1` above it. -/
theorem getLsbD_dropJ (x : XBits f) (i : Nat) :
    x.dropJ.getLsbD i =
      (decide (i < f.width) && if i < f.fracBits then x.getLsbD i else x.getLsbD (i + 1)) := by
  unfold dropJ
  rw [BitVec.getLsbD_ofNat, Nat.mul_comm, Nat.testBit_two_pow_mul_add _
    (Nat.mod_lt _ (Nat.two_pow_pos _)), two_mul_two_pow]
  congr 1
  split
  · rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]; simp [*]
  · rw [Nat.testBit_div_two_pow, BitVec.testBit_toNat]
    congr 1; lia

end XBits


namespace XBits

variable {f : Format}

/-! ## The sign-bit operations -/

theorem width_eq (f : Format) : f.width = f.e + f.fracBits + 1 := by
  unfold Format.width; lia

theorem getLsbD_signMask (i : Nat) :
    (signMask f).getLsbD i = decide (i = f.width) := by
  unfold signMask
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h : i = f.width
  · subst h; simp
  · simp [h, Ne.symm h]

theorem getLsbD_neg (x : XBits f) (i : Nat) :
    (neg x).getLsbD i = (x.getLsbD i ^^ decide (i = f.width)) := by
  unfold neg
  rw [BitVec.getLsbD_xor, getLsbD_signMask]

theorem getLsbD_abs (x : XBits f) (i : Nat) :
    (abs x).getLsbD i = (x.getLsbD i && !decide (i = f.width)) := by
  unfold abs
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_signMask]
  by_cases h : i < f.width + 1
  · simp [h]
  · have : x.getLsbD i = false := BitVec.getLsbD_of_ge x i (by lia)
    simp [this]

private theorem sign_getLsbD (x : XBits f) : x.sign = x.getLsbD f.width := by
  unfold sign
  rw [Bits.sign_eq_getLsbD, getLsbD_dropJ]
  have := width_eq f
  simp [show f.e + f.fracBits < f.width by lia, show ¬ f.e + f.fracBits < f.fracBits by lia]
  congr 1; lia

/-- `neg` changes the sign bit of the `J`-dropped encoding and keeps `J`. -/
theorem dropJ_neg (x : XBits f) : (neg x).dropJ = Spec.neg f x.dropJ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := width_eq f
  rw [getLsbD_dropJ, Spec.neg, BitVec.getLsbD_xor, Bits.getLsbD_signMask,
    getLsbD_dropJ]
  split
  · rw [getLsbD_neg]; simp [show i ≠ f.width by lia, show i ≠ f.e + f.fracBits by lia]
  · rw [getLsbD_neg]
    by_cases h : i = f.e + f.fracBits
    · simp [h, show f.e + f.fracBits + 1 = f.width by lia, show f.e + f.fracBits < f.width by lia]
    · simp [h, show i + 1 ≠ f.width by lia]

/-- `abs` clears the sign bit of the `J`-dropped encoding and keeps `J`. -/
theorem dropJ_abs (x : XBits f) : (abs x).dropJ = Spec.abs f x.dropJ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := width_eq f
  rw [getLsbD_dropJ, Spec.abs, BitVec.getLsbD_and, BitVec.getLsbD_not,
    Bits.getLsbD_signMask, getLsbD_dropJ]
  split
  · rw [getLsbD_abs]; simp [show i ≠ f.width by lia, show i ≠ f.e + f.fracBits by lia, hi]
  · rw [getLsbD_abs]
    by_cases h : i = f.e + f.fracBits
    · simp [h, show f.e + f.fracBits + 1 = f.width by lia]
    · simp [h, show i + 1 ≠ f.width by lia, hi]

theorem jbit_neg (x : XBits f) : (neg x).jbit = x.jbit := by
  rw [jbit_eq_getLsbD, jbit_eq_getLsbD, getLsbD_neg]
  have := width_eq f
  simp [show f.fracBits ≠ f.width by lia]

theorem jbit_abs (x : XBits f) : (abs x).jbit = x.jbit := by
  rw [jbit_eq_getLsbD, jbit_eq_getLsbD, getLsbD_abs]
  have := width_eq f
  simp [show f.fracBits ≠ f.width by lia]

theorem sign_neg (x : XBits f) : (neg x).sign = !x.sign := by
  unfold sign; rw [dropJ_neg, Spec.sign_neg]

theorem bexp_neg (x : XBits f) : (neg x).bexp = x.bexp := by
  unfold bexp; rw [dropJ_neg, Spec.bexp_neg]

theorem frac_neg (x : XBits f) : (neg x).frac = x.frac := by
  unfold frac; rw [dropJ_neg, Spec.frac_neg]

theorem sign_abs (x : XBits f) : (abs x).sign = false := by
  unfold sign; rw [dropJ_abs, Spec.sign_abs]

theorem bexp_abs (x : XBits f) : (abs x).bexp = x.bexp := by
  unfold bexp; rw [dropJ_abs, Spec.bexp_abs]

theorem frac_abs (x : XBits f) : (abs x).frac = x.frac := by
  unfold frac; rw [dropJ_abs, Spec.frac_abs]

/-! ## Classification -/

/-- The class of an encoding, by its integer bit, biased exponent and
fraction. -/
theorem cls_eq (x : XBits f) :
    x.cls =
      if x.jbit = (x.bexp != 0) then .canonical x.dropJ.cls
      else if x.bexp = 0 then .pseudoDenormal
      else if x.bexp = f.maxBExp then (if x.frac = 0 then .pseudoInfinity else .pseudoNaN)
      else .unnormal := by
  unfold cls xdecode impliedJ bexp frac
  split <;> rfl

/-- An encoding is canonical iff `J` is 1 exactly when the biased exponent is
nonzero. -/
theorem isCanonical_iff_jbit (x : XBits f) : x.isCanonical = true ↔ x.jbit = (x.bexp != 0) := by
  unfold isCanonical impliedJ bexp; simp

theorem cls_canonical_iff (x : XBits f) (c : FpClass) :
    x.cls = .canonical c ↔ x.isCanonical = true ∧ x.dropJ.cls = c := by
  rw [cls_eq, isCanonical_iff_jbit]
  by_cases h : x.jbit = (x.bexp != 0)
  · simp [h]
  · simp only [h, ite_false, false_and, iff_false]
    repeat' split
    all_goals exact XClass.noConfusion

theorem isCanonical_iff_cls (x : XBits f) :
    x.isCanonical = true ↔ ∃ c, x.cls = .canonical c := by
  constructor
  · intro h; exact ⟨_, (cls_canonical_iff x _).2 ⟨h, rfl⟩⟩
  · rintro ⟨c, h⟩; exact ((cls_canonical_iff x c).1 h).1

theorem cls_pseudoDenormal_iff (x : XBits f) :
    x.cls = .pseudoDenormal ↔ x.bexp = 0 ∧ x.jbit = true := by
  rw [cls_eq]
  by_cases h0 : x.bexp = 0 <;> cases hj : x.jbit <;> simp [h0] <;> (repeat' split) <;> simp

theorem cls_unnormal_iff (x : XBits f) :
    x.cls = .unnormal ↔ x.bexp ≠ 0 ∧ x.bexp ≠ f.maxBExp ∧ x.jbit = false := by
  rw [cls_eq]
  by_cases h0 : x.bexp = 0 <;> by_cases hm : x.bexp = f.maxBExp <;> cases hj : x.jbit <;>
    simp [h0, hm] <;> (repeat' split) <;> simp

theorem cls_pseudoInfinity_iff (he : 0 < f.e) (x : XBits f) :
    x.cls = .pseudoInfinity ↔ x.bexp = f.maxBExp ∧ x.frac = 0 ∧ x.jbit = false := by
  have hz : f.maxBExp ≠ 0 := fun h => Bits.zero_ne_maxBExp he h.symm
  rw [cls_eq]
  by_cases h0 : x.bexp = 0
  · have : x.bexp ≠ f.maxBExp := by rw [h0]; exact fun h => hz h.symm
    cases hj : x.jbit <;> simp [h0] <;> intro h <;> exact absurd h.symm hz
  · by_cases hm : x.bexp = f.maxBExp <;> by_cases hf : x.frac = 0 <;> cases hj : x.jbit <;>
      simp [h0, hm, hf, hz]

theorem cls_pseudoNaN_iff (he : 0 < f.e) (x : XBits f) :
    x.cls = .pseudoNaN ↔ x.bexp = f.maxBExp ∧ x.frac ≠ 0 ∧ x.jbit = false := by
  have hz : f.maxBExp ≠ 0 := fun h => Bits.zero_ne_maxBExp he h.symm
  rw [cls_eq]
  by_cases h0 : x.bexp = 0
  · have : x.bexp ≠ f.maxBExp := by rw [h0]; exact fun h => hz h.symm
    cases hj : x.jbit <;> simp [h0] <;> intro h <;> exact absurd h.symm hz
  · by_cases hm : x.bexp = f.maxBExp <;> by_cases hf : x.frac = 0 <;> cases hj : x.jbit <;>
      simp [h0, hm, hf, hz]

/-- The unsupported encodings are those with a nonzero biased exponent and
`J = 0`. -/
theorem isUnsupported_cls_iff (x : XBits f) :
    x.cls.isUnsupported = true ↔ x.bexp ≠ 0 ∧ x.jbit = false := by
  rw [cls_eq]
  by_cases h0 : x.bexp = 0
  · cases hj : x.jbit <;> simp [h0, XClass.isUnsupported]
  · by_cases hm : x.bexp = f.maxBExp
    · have hm0 : f.maxBExp ≠ 0 := hm ▸ h0
      by_cases hf : x.frac = 0 <;> cases hj : x.jbit <;> simp [hm, hm0, hf, XClass.isUnsupported]
    · cases hj : x.jbit <;> simp [h0, hm, XClass.isUnsupported]

/-! ## Operands -/

theorem operand_eq (x : XBits f) :
    x.operand =
      if x.isCanonical then some (x.dropJ, false)
      else if x.bexp = 0 then some (Bits.ofFields x.sign 1 x.frac, true)
      else none := by
  unfold operand xdecode isCanonical bexp sign frac
  by_cases h : x.jbit = impliedJ x.dropJ <;> simp [h, XValue.operand]

/-- `operand` is `none` exactly on the unsupported encodings. -/
theorem operand_eq_none_iff (x : XBits f) : x.operand = none ↔ x.cls.isUnsupported = true := by
  rw [operand_eq, isUnsupported_cls_iff]; simp only [isCanonical_iff_jbit]
  by_cases h0 : x.bexp = 0 <;> cases hj : x.jbit <;> simp [h0]

theorem operand_ofCanon (b : Bits f) : (ofCanon b).operand = some (b, false) := by
  unfold operand; rw [xdecode_ofCanon]; rfl

/-- The operand of a canonical encoding is its `J`-dropped encoding, not
flagged. -/
theorem operand_eq_some_false_iff (x : XBits f) (b : Bits f) :
    x.operand = some (b, false) ↔ x = ofCanon b := by
  constructor
  · intro h
    rw [operand_eq] at h
    by_cases hc : x.isCanonical = true
    · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨b', rfl⟩ := (isCanonical_iff x).1 hc
      rw [← h, ofCanon_dropJ]
    · simp only [hc, Bool.false_eq_true, ite_false] at h
      split at h <;> simp at h
  · rintro rfl; exact operand_ofCanon b

/-- The operand is flagged exactly for a pseudo-denormal, and is then the
normal with biased exponent 1 and the same sign and fraction. -/
theorem operand_eq_some_true_iff (x : XBits f) (b : Bits f) :
    x.operand = some (b, true) ↔
      x.cls = .pseudoDenormal ∧ b = Bits.ofFields x.sign 1 x.frac := by
  rw [operand_eq, cls_pseudoDenormal_iff]; simp only [isCanonical_iff_jbit]
  by_cases h0 : x.bexp = 0 <;> cases hj : x.jbit <;> simp [h0] <;> exact eq_comm

theorem exists_operand_true_iff (x : XBits f) :
    (∃ b, x.operand = some (b, true)) ↔ x.cls = .pseudoDenormal := by
  simp only [operand_eq_some_true_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-! ## Canonical encodings and `Bits f` -/

theorem ofCanon_dropJ_of_isCanonical {x : XBits f} (h : x.isCanonical = true) :
    ofCanon x.dropJ = x := by
  obtain ⟨b, rfl⟩ := (isCanonical_iff x).1 h
  rw [ofCanon_dropJ]

/-- The canonical encodings are in bijection with the encodings of `f`:
`dropJ` one way, `ofCanon` the other. -/
def canonEquiv (f : Format) : Bijection.Equiv { x : XBits f // x.isCanonical = true } (Bits f) where
  toFun x := x.1.dropJ
  invFun b := ⟨ofCanon b, isCanonical_ofCanon b⟩
  left_inv x := Subtype.ext (ofCanon_dropJ_of_isCanonical x.2)
  right_inv b := ofCanon_dropJ b

theorem cls_ofCanon (b : Bits f) : (ofCanon b).cls = .canonical b.cls := by
  unfold cls; rw [xdecode_ofCanon]; rfl

theorem sign_ofCanon (b : Bits f) : (ofCanon b).sign = b.sign := by
  unfold sign; rw [ofCanon_dropJ]

theorem bexp_ofCanon (b : Bits f) : (ofCanon b).bexp = b.bexp := by
  unfold bexp; rw [ofCanon_dropJ]

theorem frac_ofCanon (b : Bits f) : (ofCanon b).frac = b.frac := by
  unfold frac; rw [ofCanon_dropJ]

/-- Two encodings with the same sign, biased exponent, fraction and `J` are
equal. -/
theorem ext_fields {x y : XBits f} (hs : x.sign = y.sign) (he : x.bexp = y.bexp)
    (hm : x.frac = y.frac) (hj : x.jbit = y.jbit) : x = y :=
  ext_jbit_dropJ hj (Bits.ext_fields hs he hm)

end XBits

/-! ## Values -/

namespace Bits

variable {f : Format}

theorem exists_finite_of_toRat? {a : Bits f} {q : Rat} (h : a.toRat? = some q) :
    ∃ s be m, decode a = .finite s be m := by
  unfold toRat? at h
  cases hd : decode a with
  | finite s be m => exact ⟨s, be, m, rfl⟩
  | inf _ => rw [hd] at h; simp [Value.toRat?] at h
  | nan _ _ => rw [hd] at h; simp [Value.toRat?] at h

theorem toRat?_of_isZero {a : Bits f} (h : a.isZero = true) : a.toRat? = some 0 := by
  have h0 := Spec.rat_eq_zero_of_isZero h
  have hfin := isFinite_of_isZero h
  unfold toRat?
  unfold isFinite at hfin
  unfold Value.rat at h0
  cases hd : decode a with
  | finite s be m => rw [hd] at h0; simp only [Value.toRat?, Option.getD_some] at h0 ⊢; rw [h0]
  | inf _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
  | nan _ _ => rw [hd] at hfin; simp [Value.isFinite] at hfin

/-- **Encodings with the same value**: two encodings of a well-formed format
have the same rational value iff they are equal or both zeros. -/
theorem toRat?_eq_iff (hf : f.WF) {a b : Bits f} {q : Rat} (ha : a.toRat? = some q) :
    b.toRat? = some q ↔ a = b ∨ (a.isZero = true ∧ b.isZero = true) := by
  constructor
  · intro hb
    obtain ⟨s, be, m, hda⟩ := exists_finite_of_toRat? ha
    obtain ⟨s', be', m', hdb⟩ := exists_finite_of_toRat? hb
    by_cases hq : q = 0
    · subst hq
      right
      have hza : (decode a).rat = 0 := by unfold Value.rat; unfold toRat? at ha; rw [ha]; rfl
      have hzb : (decode b).rat = 0 := by unfold Value.rat; unfold toRat? at hb; rw [hb]; rfl
      exact ⟨Spec.isZero_of_rat_eq_zero (by unfold isFinite; rw [hda]; rfl) hza,
        Spec.isZero_of_rat_eq_zero (by unfold isFinite; rw [hdb]; rfl) hzb⟩
    · left
      have ha' := ha; have hb' := hb
      unfold toRat? at ha' hb'
      rw [hda] at ha'; rw [hdb] at hb'
      have hs := (Value.sign_eq_of_toRat? ha' hq).symm.trans (Value.sign_eq_of_toRat? hb' hq)
      apply decode_injective
      apply Value.eq_of_toRat?_eq hf (decode_valid a) (decode_valid b) ha hb
      rw [hda, hdb]; exact hs
  · rintro (rfl | ⟨hza, hzb⟩)
    · exact ha
    · rw [toRat?_of_isZero hza] at ha; rw [toRat?_of_isZero hzb, ha]

theorem isZero_eq_cls (a : Bits f) : a.isZero = (a.cls == .zero) := rfl

/-- A normal encoding with biased exponent 1. -/
theorem cls_ofFields_one (hf : f.WF) (s : Bool) {m : Nat} (hm : m < 2 ^ f.fracBits) :
    (ofFields s 1 m : Bits f).cls = .normal := by
  have h1 : 1 < 2 ^ f.e := Nat.one_lt_two_pow (by have := hf.1; lia)
  have h2 : 4 ≤ 2 ^ f.e := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hf.1; simpa using this
  rw [isNormal_iff, bexp_ofFields h1 hm]
  unfold Format.maxBExp; lia

end Bits

namespace XBits

variable {f : Format}

theorem toRat?_ofCanon (b : Bits f) : (ofCanon b).toRat? = b.toRat? := by
  unfold toRat?; rw [operand_ofCanon]

/-- The normal encoding that a pseudo-denormal stands for: the same sign and
fraction, biased exponent 1. -/
def pseudoNormal (x : XBits f) : XBits f := ofCanon (Bits.ofFields x.sign 1 x.frac)

theorem pseudoNormal_cls (hf : f.WF) (x : XBits f) : x.pseudoNormal.cls = .canonical .normal := by
  have hm : x.frac < 2 ^ f.fracBits := Bits.frac_lt x.dropJ
  unfold pseudoNormal; rw [cls_ofCanon, Bits.cls_ofFields_one hf _ hm]

theorem pseudoNormal_fields (hf : f.WF) (x : XBits f) :
    x.pseudoNormal.sign = x.sign ∧ x.pseudoNormal.bexp = 1 ∧ x.pseudoNormal.frac = x.frac := by
  have h1 : 1 < 2 ^ f.e := Nat.one_lt_two_pow (by have := hf.1; lia)
  have hm : x.frac < 2 ^ f.fracBits := Bits.frac_lt x.dropJ
  unfold pseudoNormal
  rw [sign_ofCanon, bexp_ofCanon, frac_ofCanon, Bits.sign_ofFields h1 hm, Bits.bexp_ofFields h1 hm,
    Bits.frac_ofFields h1 hm]
  exact ⟨rfl, rfl, rfl⟩

/-- **A pseudo-denormal has the value of its normal** (`pseudoNormal`: the
same sign and fraction, biased exponent 1). -/
theorem toRat?_pseudoDenormal {x : XBits f} (h : x.cls = .pseudoDenormal) :
    x.toRat? = x.pseudoNormal.toRat? := by
  have := (operand_eq_some_true_iff x _).2 ⟨h, rfl⟩
  unfold pseudoNormal
  rw [toRat?_ofCanon]
  unfold toRat?; rw [this]

theorem isZero_dropJ_iff {x : XBits f} (hx : x.isCanonical = true) :
    x.dropJ.isZero = true ↔ x.cls = .canonical .zero := by
  rw [cls_canonical_iff, Bits.isZero_eq_cls]; simp [hx]

/-- **On canonical encodings `toRat?` is injective up to the sign of zero.** -/
theorem toRat?_canonical_eq_iff (hf : f.WF) {x y : XBits f} (hx : x.isCanonical = true)
    (hy : y.isCanonical = true) {q : Rat} (hq : x.toRat? = some q) :
    y.toRat? = some q ↔ x = y ∨ (x.cls = .canonical .zero ∧ y.cls = .canonical .zero) := by
  obtain ⟨a, rfl⟩ := (isCanonical_iff x).1 hx
  obtain ⟨b, rfl⟩ := (isCanonical_iff y).1 hy
  rw [toRat?_ofCanon] at hq
  rw [toRat?_ofCanon, Bits.toRat?_eq_iff hf hq, cls_ofCanon, cls_ofCanon, Bits.isZero_eq_cls,
    Bits.isZero_eq_cls]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact .inl rfl
    · exact .inr ⟨by simpa using h1, by simpa using h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl (ofCanon_injective h)
    · simp only [XClass.canonical.injEq] at h1 h2; simp [h1, h2]

theorem toRat?_of_operand {x : XBits f} {b : Bits f} {d : Bool} (h : x.operand = some (b, d)) :
    x.toRat? = b.toRat? := by
  unfold toRat?; rw [h]

theorem toRat?_of_operand_none {x : XBits f} (h : x.operand = none) : x.toRat? = none := by
  unfold toRat?; rw [h]

theorem toRat?_eq_some {x : XBits f} {q : Rat} (h : x.toRat? = some q) :
    ∃ b d, x.operand = some (b, d) ∧ b.toRat? = some q := by
  unfold toRat? at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · exact absurd h (by simp)

/-- **Equal values on all encodings.**  Two explicit-bit encodings have the
same value iff they are equal, or both canonical zeros, or one is a
pseudo-denormal and the other its normal (`pseudoNormal`).  (Two
pseudo-denormals with the same value are equal.) -/
theorem toRat?_eq_iff (hf : f.WF) {x y : XBits f} {q : Rat} (hq : x.toRat? = some q) :
    y.toRat? = some q ↔
      x = y ∨ (x.cls = .canonical .zero ∧ y.cls = .canonical .zero) ∨
      (x.cls = .pseudoDenormal ∧ y = x.pseudoNormal) ∨
      (y.cls = .pseudoDenormal ∧ x = y.pseudoNormal) := by
  have nz : ∀ z : XBits f, (Bits.ofFields z.sign 1 z.frac : Bits f).isZero = false := by
    intro z
    have hm : z.frac < 2 ^ f.fracBits := Bits.frac_lt z.dropJ
    rw [Bits.isZero_eq_cls, Bits.cls_ofFields_one hf _ hm]; rfl
  have h1 : 1 < 2 ^ f.e := Nat.one_lt_two_pow (by have := hf.1; lia)
  constructor
  · intro hy
    obtain ⟨a, d, hxa, ha⟩ := toRat?_eq_some hq
    obtain ⟨b, d', hyb, hb⟩ := toRat?_eq_some hy
    have hab := (Bits.toRat?_eq_iff hf ha).1 hb
    cases d <;> cases d'
    · rw [operand_eq_some_false_iff] at hxa hyb
      subst hxa hyb
      rcases hab with rfl | ⟨za, zb⟩
      · exact .inl rfl
      · rw [Bits.isZero_eq_cls, beq_iff_eq] at za zb
        exact .inr (.inl ⟨by rw [cls_ofCanon, za], by rw [cls_ofCanon, zb]⟩)
    · rw [operand_eq_some_false_iff] at hxa
      obtain ⟨hpy, rfl⟩ := (operand_eq_some_true_iff _ _).1 hyb
      subst hxa
      rcases hab with rfl | ⟨-, zb⟩
      · exact .inr (.inr (.inr ⟨hpy, rfl⟩))
      · rw [nz] at zb; cases zb
    · rw [operand_eq_some_false_iff] at hyb
      obtain ⟨hpx, rfl⟩ := (operand_eq_some_true_iff _ _).1 hxa
      subst hyb
      rcases hab with rfl | ⟨za, -⟩
      · exact .inr (.inr (.inl ⟨hpx, rfl⟩))
      · rw [nz] at za; cases za
    · obtain ⟨hpx, rfl⟩ := (operand_eq_some_true_iff _ _).1 hxa
      obtain ⟨hpy, hb⟩ := (operand_eq_some_true_iff _ _).1 hyb
      rcases hab with hab | ⟨za, -⟩
      · left
        have hs := congrArg Bits.sign (hab.trans hb)
        have hm := congrArg Bits.frac (hab.trans hb)
        have hmx : x.frac < 2 ^ f.fracBits := Bits.frac_lt x.dropJ
        have hmy : y.frac < 2 ^ f.fracBits := Bits.frac_lt y.dropJ
        rw [Bits.sign_ofFields h1 hmx, Bits.sign_ofFields h1 hmy] at hs
        rw [Bits.frac_ofFields h1 hmx, Bits.frac_ofFields h1 hmy] at hm
        rw [cls_pseudoDenormal_iff] at hpx hpy
        exact ext_fields hs (hpx.1.trans hpy.1.symm) hm (hpx.2.trans hpy.2.symm)
      · rw [nz] at za; cases za
  · rintro (rfl | ⟨zx, zy⟩ | ⟨hpx, rfl⟩ | ⟨hpy, rfl⟩)
    · exact hq
    · have hx : x.isCanonical = true := (isCanonical_iff_cls x).2 ⟨_, zx⟩
      have hy : y.isCanonical = true := (isCanonical_iff_cls y).2 ⟨_, zy⟩
      exact (toRat?_canonical_eq_iff hf hx hy hq).2 (.inr ⟨zx, zy⟩)
    · rw [← toRat?_pseudoDenormal hpx]; exact hq
    · rw [← hq, toRat?_pseudoDenormal hpy]

end XBits

/-! ## Classes under the sign-bit operations -/

namespace XBits

variable {f : Format}

/-- `neg` keeps the class (`FpClass` carries no sign). -/
theorem cls_neg (x : XBits f) : (neg x).cls = x.cls := by
  rw [cls_eq, cls_eq, jbit_neg, bexp_neg, frac_neg, dropJ_neg, Spec.cls_neg]

/-- `abs` keeps the class. -/
theorem cls_abs (x : XBits f) : (abs x).cls = x.cls := by
  rw [cls_eq, cls_eq, jbit_abs, bexp_abs, frac_abs, dropJ_abs, Bits.cls_eq, Bits.cls_eq x.dropJ,
    Spec.bexp_abs, Spec.frac_abs]

theorem isCanonical_neg (x : XBits f) : (neg x).isCanonical = x.isCanonical := by
  unfold isCanonical impliedJ; rw [jbit_neg, dropJ_neg, Spec.bexp_neg]

theorem isCanonical_abs (x : XBits f) : (abs x).isCanonical = x.isCanonical := by
  unfold isCanonical impliedJ; rw [jbit_abs, dropJ_abs, Spec.bexp_abs]

end XBits

end IEEEFloat
