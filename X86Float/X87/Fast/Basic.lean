/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Ref.Basic
public import X86Float.X87.Ext
public import IEEEFloat.Fast.Basic

open IEEEFloat

@[expose] public section

/-!
# Fast x87: the value's two machine words

The fast x87 operations read a value (`Ext`) as its two words, `se` (the
sign and the biased exponent) and `sig` (the significand, integer bit `J`
included), and build their results from words.  This module relates those
words to the fields of the specification
(`XBits.jbit`, `XBits.dropJ` and its sign, biased exponent and fraction) and
to the operand an instruction sees (`XBits.operand`): an unsupported
encoding has a nonzero biased exponent and `J = 0`; every other finite
encoding, canonical or pseudo-denormal, has the value
`(-1)^s · lo · 2^(max be 1 - 16446)` (`opBits`, `decode_opBits_finite`).

It also gives the fast classification (`cls`, `fxamClass`, `fxam`) and the
sign-bit operations (`fchs`, `fabs`), each proved equal to its reference on
the encoding (`Ext.toBits`).
-/

namespace X86Float
namespace X87
namespace Fast

/-! ## The fields -/

theorem fracBits_eq : fmt.fracBits = 63 := rfl
theorem e_eq : fmt.e = 15 := rfl
theorem maxBExp_eq : fmt.maxBExp = 32767 := rfl
theorem bias_eq : fmt.bias = 16383 := rfl

theorem jbit_eq (x : Ext) : x.toBits.jbit = decide (2 ^ 63 ≤ x.sig.toNat) := by
  unfold XBits.jbit
  rw [fracBits_eq, Ext.toNat_toBits x]
  have hl := x.sig.toNat_lt
  have e1 : (x.se.toNat * 2 ^ 64 + x.sig.toNat) / 2 ^ 63
      = x.se.toNat * 2 + x.sig.toNat / 2 ^ 63 := by
    rw [show x.se.toNat * 2 ^ 64 = (x.se.toNat * 2) * 2 ^ 63 by
      rw [Nat.mul_assoc], Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]
  rw [e1]
  have : x.sig.toNat / 2 ^ 63 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
  by_cases h : 2 ^ 63 ≤ x.sig.toNat
  · have h1 : x.sig.toNat / 2 ^ 63 = 1 := by
      have := (Nat.le_div_iff_mul_le (show 0 < 2 ^ 63 by decide)).2 (by lia : 1 * 2 ^ 63 ≤ x.sig.toNat)
      lia
    simp [h, h1, Nat.add_mod]
  · have h1 : x.sig.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by lia)
    simp [h, h1]

theorem dropJ_toNat (x : Ext) :
    x.toBits.dropJ.toNat = x.se.toNat * 2 ^ 63 + x.sig.toNat % 2 ^ 63 := by
  rw [Explicit.toNat_dropJ, fracBits_eq, Ext.se_toNat, Ext.sig_toNat]
  congr 1
  rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem bexp_dropJ (x : Ext) : x.toBits.dropJ.bexp = x.se.toNat % 2 ^ 15 := by
  unfold Bits.bexp
  rw [dropJ_toNat, fracBits_eq, e_eq]
  have : x.sig.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt this, Nat.zero_add]

theorem frac_dropJ (x : Ext) : x.toBits.dropJ.frac = x.sig.toNat % 2 ^ 63 := by
  unfold Bits.frac
  rw [dropJ_toNat, fracBits_eq, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

theorem sign_dropJ (x : Ext) : x.toBits.dropJ.sign = decide (2 ^ 15 ≤ x.se.toNat) := by
  unfold Bits.sign
  rw [dropJ_toNat, fracBits_eq, e_eq]
  have hh := x.se.toNat_lt
  have : x.sig.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have e1 : (x.se.toNat * 2 ^ 63 + x.sig.toNat % 2 ^ 63) / 2 ^ (15 + 63)
      = x.se.toNat / 2 ^ 15 := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ 15), ← Nat.div_div_eq_div_mul, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt this, Nat.zero_add]
  rw [e1]
  have : x.se.toNat / 2 ^ 15 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
  by_cases h : 2 ^ 15 ≤ x.se.toNat
  · have h1 : x.se.toNat / 2 ^ 15 = 1 := by
      have := (Nat.le_div_iff_mul_le (show 0 < 2 ^ 15 by decide)).2 (by lia : 1 * 2 ^ 15 ≤ x.se.toNat)
      lia
    simp [h, h1]
  · have h1 : x.se.toNat / 2 ^ 15 = 0 := Nat.div_eq_of_lt (by lia)
    simp [h, h1]

/-- The significand word is `J` and the fraction. -/
theorem sig_eq (x : Ext) :
    x.sig.toNat = (if x.toBits.jbit then 2 ^ 63 else 0) + x.toBits.dropJ.frac := by
  rw [jbit_eq, frac_dropJ]
  have hl := x.sig.toNat_lt
  by_cases h : 2 ^ 63 ≤ x.sig.toNat
  · simp only [h, decide_true, ite_true]
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by lia)]; lia
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by lia)]

/-! ### The fields as machine-word operations -/

/-- The biased exponent. -/
@[inline] def beU (hi : UInt16) : UInt16 := hi &&& 0x7FFF
/-- The sign. -/
@[inline] def sgnU (hi : UInt16) : Bool := 0x8000 ≤ hi
/-- The integer bit. -/
@[inline] def jU (lo : UInt64) : Bool := 0x8000000000000000 ≤ lo
/-- The fraction. -/
@[inline] def frU (lo : UInt64) : UInt64 := lo &&& 0x7FFFFFFFFFFFFFFF

theorem beU_toNat (x : Ext) : (beU x.se).toNat = x.toBits.dropJ.bexp := by
  rw [bexp_dropJ]; unfold beU
  rw [UInt16.toNat_and, show (0x7FFF : UInt16).toNat = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem sgnU_eq (x : Ext) : sgnU x.se = x.toBits.dropJ.sign := by
  rw [sign_dropJ]; unfold sgnU
  rw [decide_eq_decide, UInt16.le_iff_toNat_le]; rfl

theorem jU_eq (x : Ext) : jU x.sig = x.toBits.jbit := by
  rw [jbit_eq]; unfold jU
  rw [decide_eq_decide, UInt64.le_iff_toNat_le]; rfl

private theorem frU_toNat (x : Ext) : (frU x.sig).toNat = x.toBits.dropJ.frac := by
  rw [frac_dropJ]; unfold frU
  rw [UInt64.toNat_and, show (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem beU_beq (x : Ext) (k : UInt16) : (beU x.se == k) = (x.toBits.dropJ.bexp == k.toNat) := by
  rw [← beU_toNat]
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq, UInt16.toNat_inj]

private theorem frU_beq_zero (x : Ext) : (frU x.sig == 0) = (x.toBits.dropJ.frac == 0) := by
  rw [← frU_toNat, IEEEFloat.Fast.beq_zero]

/-! ## The operand an instruction sees -/

/-- Is the encoding unsupported (unnormal, pseudo-infinity, pseudo-NaN): a
nonzero biased exponent with `J = 0`. -/
def unsupported (x : F80) : Prop := x.dropJ.bexp ≠ 0 ∧ x.jbit = false

/-- The `J`-dropped bits of the operand of a supported encoding: the
pseudo-denormals as the normal of biased exponent 1. -/
def opBits (x : F80) : Bits fmt :=
  if x.dropJ.bexp = 0 ∧ x.jbit = true then Bits.ofFields x.dropJ.sign 1 x.dropJ.frac else x.dropJ

/- The kernel cannot unfold `XBits.operand` at the concrete format `fmt`
(it evaluates the field arithmetic on a symbolic `x`), so the two facts
are proved for every format and then specialized. -/
theorem operand_none_gen {f : Format} (x : XBits f) (h0 : x.dropJ.bexp ≠ 0)
    (hj : x.jbit = false) : x.operand = none := by
  unfold XBits.operand xdecode XValue.operand XBits.impliedJ
  have hj' : x.jbit ≠ (x.dropJ.bexp != 0) := by rw [hj]; simp [h0]
  rw [ite_eq_right hj']
  simp [h0]

theorem operand_some_gen {f : Format} (x : XBits f) (h : ¬ (x.dropJ.bexp ≠ 0 ∧ x.jbit = false)) :
    x.operand = some (if x.dropJ.bexp = 0 ∧ x.jbit = true then
        Bits.ofFields x.dropJ.sign 1 x.dropJ.frac else x.dropJ,
      decide (x.dropJ.bexp = 0 ∧ x.jbit = true)) := by
  unfold XBits.operand xdecode XValue.operand XBits.impliedJ
  by_cases h0 : x.dropJ.bexp = 0
  · cases hj : x.jbit
    · simp [h0]
    · simp [h0]
  · have hj : x.jbit = true := by
      cases hj : x.jbit
      · exact absurd ⟨h0, hj⟩ h
      · rfl
    simp [h0, hj]

theorem operand_none (x : F80) (h : unsupported x) : x.operand = none :=
  operand_none_gen x h.1 h.2

theorem operand_some (x : F80) (h : ¬ unsupported x) :
    x.operand = some (opBits x, decide (x.dropJ.bexp = 0 ∧ x.jbit = true)) :=
  operand_some_gen x h

theorem frac_lt63 (x : F80) : x.dropJ.frac < 2 ^ 63 := by
  unfold Bits.frac; exact Nat.mod_lt _ (by decide)

theorem decode_dropJ (x : F80) :
    decode x.dropJ = if x.dropJ.bexp = 32767 then
      (if x.dropJ.frac = 0 then .inf x.dropJ.sign else .nan x.dropJ.sign x.dropJ.frac)
    else .finite x.dropJ.sign x.dropJ.bexp x.dropJ.frac := by
  rw [decode_eq_decodeFields]; rfl

theorem decode_ofFields1 (s : Bool) (m : Nat) (hm : m < 2 ^ 63) :
    decode (Bits.ofFields s 1 m : Bits fmt) = .finite s 1 m := by
  rw [decode_eq_decodeFields]
  unfold decodeFields
  rw [Bits.bexp_ofFields (by decide) hm, Bits.frac_ofFields (by decide) hm,
    Bits.sign_ofFields (by decide) hm]
  rfl

/-- The biased exponent of the operand's value: the pseudo-denormals have 1. -/
def opBExp (x : F80) : Nat := if x.jbit then max x.dropJ.bexp 1 else 0

/-- **A supported finite encoding** is the finite operand
`(-1)^s · lo · 2^(max be 1 - 16446)`. -/
theorem decode_opBits_finite (x : F80) (h : ¬ unsupported x) (hf : x.dropJ.bexp ≠ 32767) :
    decode (opBits x) = .finite x.dropJ.sign (opBExp x) x.dropJ.frac := by
  unfold unsupported at h
  unfold opBits opBExp
  by_cases h0 : x.dropJ.bexp = 0
  · cases hj : x.jbit
    · simp only [h0, Bool.false_eq_true, and_false, ite_false, decode_dropJ]
      simp
    · simp only [h0, and_self, ite_true]
      rw [decode_ofFields1 _ _ (frac_lt63 x)]
      rfl
  · have hj : x.jbit = true := by
      cases hj : x.jbit
      · exact absurd ⟨h0, hj⟩ h
      · rfl
    simp only [h0, hj, false_and, ite_false, ite_true, decode_dropJ, hf]
    congr 1; lia

theorem sig_opBits (x : Ext) (h : ¬ unsupported x.toBits) (hf : x.toBits.dropJ.bexp ≠ 32767) :
    (decode (opBits x.toBits)).sig = x.sig.toNat := by
  rw [decode_opBits_finite x.toBits h hf, sig_eq]
  unfold opBExp Value.sig
  rw [fracBits_eq]
  cases x.toBits.jbit <;> simp

theorem qexp_opBits (x : F80) (h : ¬ unsupported x) (hf : x.dropJ.bexp ≠ 32767) :
    (decode (opBits x)).qexp = ((max x.dropJ.bexp 1 : Nat) : Int) - 16446 := by
  rw [decode_opBits_finite x h hf]
  unfold unsupported at h
  simp only [opBExp, Value.qexp, fracBits_eq, bias_eq]
  cases hj : x.jbit
  · have : x.dropJ.bexp = 0 := by
      false_or_by_contra; exact h ⟨by assumption, hj⟩
    simp [this]
  · simp; lia

theorem sign_opBits (x : F80) (h : ¬ unsupported x) (hf : x.dropJ.bexp ≠ 32767) :
    (decode (opBits x)).sign = x.dropJ.sign := by
  rw [decode_opBits_finite x h hf, Value.sign]

/-- A supported encoding with the all-ones biased exponent is canonical. -/
theorem opBits_max (x : F80) (hf : x.dropJ.bexp = 32767) : opBits x = x.dropJ := by
  unfold opBits; simp [hf]

/-- The supported/unsupported test on the words. -/
theorem unsupported_iff (x : Ext) :
    (beU x.se != 0 && !jU x.sig) = true ↔ unsupported x.toBits := by
  unfold unsupported
  rw [bne, beU_beq, jU_eq]
  simp

/-! ## Two facts about rationals -/

open RatPow in
theorem mul_zpow_lt_iff (x y : Rat) (z : Int) : x * 2 ^ z < y * 2 ^ z ↔ x < y := by
  have h := two_zpow_pos z
  constructor
  · intro hl; false_or_by_contra; rename_i hn
    have : y * 2 ^ z ≤ x * 2 ^ z := Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt h)
    grind
  · intro hl; exact Rat.mul_lt_mul_of_pos_right hl h

open RatPow in
theorem abs_signRat (s : Bool) (x : Rat) (hx : 0 ≤ x) :
    (if Value.signRat s * x < 0 then -(Value.signRat s * x) else Value.signRat s * x) = x := by
  cases s <;> simp only [Value.signRat, Bool.false_eq_true, ite_true, ite_false] <;> grind

/-! ## Classification -/

/-- The class of an encoding, on the two words. -/
@[inline] def clsW (hi : UInt16) (lo : UInt64) : XClass :=
  let be := beU hi
  let fr := frU lo
  if be == 0 then
    if jU lo then .pseudoDenormal else if fr == 0 then .canonical .zero else .canonical .subnormal
  else if !jU lo then
    if be == 0x7FFF then (if fr == 0 then .pseudoInfinity else .pseudoNaN) else .unnormal
  else if be == 0x7FFF then
    if fr == 0 then .canonical .infinite
    else if 0x4000000000000000 ≤ fr then .canonical .qnan else .canonical .snan
  else .canonical .normal

/-- The class of an encoding. -/
@[inline] def cls (x : Ext) : XClass := clsW x.se x.sig

/-- The class of an explicit-bit encoding of any format, by its fields. -/
theorem xcls_eq {f : Format} (hm : f.maxBExp ≠ 0) (x : XBits f) : x.cls =
    if x.dropJ.bexp = 0 then
      (if x.jbit then .pseudoDenormal
       else if x.dropJ.frac = 0 then .canonical .zero else .canonical .subnormal)
    else if x.jbit = false then
      (if x.dropJ.bexp = f.maxBExp then (if x.dropJ.frac = 0 then .pseudoInfinity else .pseudoNaN)
       else .unnormal)
    else if x.dropJ.bexp = f.maxBExp then
      (if x.dropJ.frac = 0 then .canonical .infinite
       else if x.dropJ.frac / Value.quietBit f % 2 = 1 then .canonical .qnan else .canonical .snan)
    else .canonical .normal := by
  unfold XBits.cls xdecode XBits.impliedJ
  by_cases h0 : x.dropJ.bexp = 0
  · have h0m : x.dropJ.bexp ≠ f.maxBExp := by rw [h0]; exact Ne.symm hm
    cases hj : x.jbit <;> simp [h0, Ne.symm hm, XValue.cls, Bits.cls, decode_eq_decodeFields, decodeFields, Value.cls, apply_ite XClass.canonical]
  · cases hj : x.jbit <;> by_cases hmx : x.dropJ.bexp = f.maxBExp <;>
      by_cases hz : x.dropJ.frac = 0 <;>
      simp [h0, hmx, hz, hm, XValue.cls, Bits.cls, decode_eq_decodeFields, decodeFields, Value.cls, apply_ite XClass.canonical]

private theorem quiet_iff (x : Ext) :
    (0x4000000000000000 ≤ frU x.sig) ↔ x.toBits.dropJ.frac / Value.quietBit fmt % 2 = 1 := by
  rw [UInt64.le_iff_toNat_le, frU_toNat, show Value.quietBit fmt = 2 ^ 62 from rfl]
  have := frac_lt63 x.toBits
  show 2 ^ 62 ≤ _ ↔ _
  constructor
  · intro h
    have : x.toBits.dropJ.frac / 2 ^ 62 = 1 := by
      have := (Nat.le_div_iff_mul_le (show 0 < 2 ^ 62 by decide)).2 (by lia : 1 * 2 ^ 62 ≤ x.toBits.dropJ.frac)
      have : x.toBits.dropJ.frac / 2 ^ 62 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
      lia
    rw [this]
  · intro h
    false_or_by_contra
    have : x.toBits.dropJ.frac / 2 ^ 62 = 0 := Nat.div_eq_of_lt (by lia)
    rw [this] at h; simp at h

theorem cls_eq_ref (x : Ext) : cls x = Ref.cls x.toBits := by
  unfold cls clsW Ref.cls
  rw [xcls_eq (by decide) x.toBits]
  simp only [beU_beq, jU_eq, frU_beq_zero, maxBExp_eq]
  have hq := quiet_iff x
  cases hj : x.toBits.jbit <;> by_cases h0 : x.toBits.dropJ.bexp = 0 <;>
    by_cases hm : x.toBits.dropJ.bexp = 32767 <;> by_cases hz : x.toBits.dropJ.frac = 0 <;>
    by_cases hqq : x.toBits.dropJ.frac / Value.quietBit fmt % 2 = 1 <;>
    simp_all

/-- The `fxam` class, on the words. -/
@[inline] def fxamClass (x : Ext) : FxamClass := Ref.fxamOf (cls x)

theorem fxamClass_eq_ref (x : Ext) : fxamClass x = Ref.fxamClass x.toBits := by
  unfold fxamClass
  rw [cls_eq_ref]
  unfold Ref.fxamClass Ref.cls
  rfl

/-- `fxam`, on the words. -/
@[inline] def fxam (x : Ext) : FxamClass × Bool := (fxamClass x, sgnU x.se)

theorem fxam_eq_ref (x : Ext) : fxam x = Ref.fxam x.toBits := by
  unfold fxam Ref.fxam
  rw [fxamClass_eq_ref, sgnU_eq]; rfl

/-! ## The sign-bit operations -/

/-- `fchs`: the sign bit flipped by one exclusive or with a constant;
`C1` cleared. -/
@[inline] def fchs (x : Ext) : Ext × Status := (⟨x.sig, x.se ^^^ 0x8000⟩, {})

/-- `fabs`: the sign bit cleared by one conjunction with a constant; `C1`
cleared. -/
@[inline] def fabs (x : Ext) : Ext × Status := (⟨x.sig, x.se &&& 0x7FFF⟩, {})

theorem toBits_neg (x : Ext) : (⟨x.sig, x.se ^^^ 0x8000⟩ : Ext).toBits = XBits.neg x.toBits := by
  have h := Ext.toBits_xor x 0 0x8000
  rw [UInt64.xor_zero] at h
  rw [h]
  unfold XBits.neg
  congr 1

theorem toBits_abs (x : Ext) : (⟨x.sig, x.se &&& 0x7FFF⟩ : Ext).toBits = XBits.abs x.toBits := by
  have h := Ext.toBits_and x 0xFFFFFFFFFFFFFFFF 0x7FFF
  rw [show x.sig &&& 0xFFFFFFFFFFFFFFFF = x.sig from UInt64.and_neg_one] at h
  rw [h]
  unfold XBits.abs
  congr 1

theorem fchs_eq_ref (x : Ext) : fchs x = Ext.lift (Ref.fchs x.toBits) := by
  unfold fchs Ref.fchs
  rw [Ext.lift_mk, ← toBits_neg, Ext.ofBits_toBits]

theorem fabs_eq_ref (x : Ext) : fabs x = Ext.lift (Ref.fabs x.toBits) := by
  unfold fabs Ref.fabs
  rw [Ext.lift_mk, ← toBits_abs, Ext.ofBits_toBits]

end Fast
end X87
end X86Float
