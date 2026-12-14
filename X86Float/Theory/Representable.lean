/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Representable
public import X86Float.Theory.Grid
public import X86Float.Spec.Bijection

@[expose] public section

/-! The pre-split module `X86Float.Theory.Representable`: its architecture-neutral content is in `IEEEFloat.Theory.Representable`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Representable.eq_1
  trivial
namespace X86Float.Grid
export IEEEFloat.Grid (abs_abs abs_eq_ite abs_intCast abs_pos_of_ne abs_signRat_mul bias_mono onGrid_abs pack_cases)
export IEEEFloat.Grid (round_cases signRat_mul_abs)
end X86Float.Grid
namespace X86Float
export IEEEFloat (Representable representable_abs representable_iff representable_iff_lt representable_iff_spacing representable_int_iff representable_int_of_natAbs_le representable_int_of_natAbs_le_two_pow)
export IEEEFloat (representable_neg representable_of_onGrid representable_zero rmag_eq_abs_iff roundBits_rat roundBits_zero round_exact_iff round_of_representable)
export IEEEFloat (round_toRat?_of_representable round_zero Representable.eq_1)
end X86Float
namespace X86Float.Representable
export IEEEFloat.Representable (exists_finite onGrid widen)
end X86Float.Representable
namespace X86Float.Value
export IEEEFloat.Value (finite_eq_of_toRat? finite_facts qexp_finite_pos qexp_finite_zero sig_finite_pos sig_finite_zero signRat_mul_self signRat_ne_zero)
export IEEEFloat.Value (sign_eq_of_toRat? toRat?_finite toRat?_sig_eq)
end X86Float.Value
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Representable.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (q : Rat), @Eq.{1} Prop (IEEEFloat.Representable f q) (IEEEFloat.Representable f q) := (by intros; rfl); (conv at h => ext f q; rhs; delta IEEEFloat.Representable); exact @h) := by intros; rfl
-- END GENERATED ALIASES

namespace X86Float

open RatPow Grid

variable {f : Format}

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
    simp only [Spec.convert_eq_legacy]; unfold Legacy.convert
    rw [hd]
    simp only [Spec.finite]
    by_cases h0 : (Value.finite s be m : Value f).rat = 0
    · refine ⟨Value.zero s, ?_, ⟨?_, Nat.two_pow_pos _⟩, rfl, rfl, ?_⟩
      · simp only [h0, ↓reduceIte, Value.sign, Flags.empty_or]
      · have := bias_eq hg; unfold Format.maxBExp; lia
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
    simp only [Spec.convert_eq_legacy]; unfold Legacy.convert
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
        have := natMul_pow_pos (show 0 < (Value.finite s' be m : Value f).sig by lia)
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
      simp only [Spec.convert_eq_legacy]; unfold Legacy.convert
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
  have hfb : f.fracBits ≤ g.fracBits := by unfold Format.fracBits; lia
  have h1f := one_le_fracBits hf
  have hfr := a.frac_lt
  have hq : Value.quietBit g = 2 ^ (f.fracBits - 1 + (g.fracBits - f.fracBits)) := by
    unfold Value.quietBit; congr 1; lia
  have hqlt : Value.quietBit g < 2 ^ g.fracBits := by
    unfold Value.quietBit; exact Nat.pow_lt_pow_right (by lia) (by have := one_le_fracBits hg; lia)
  have hMlt : a.frac * 2 ^ (g.fracBits - f.fracBits) ||| Value.quietBit g < 2 ^ g.fracBits := by
    apply Nat.or_lt_two_pow _ hqlt
    have : a.frac * 2 ^ (g.fracBits - f.fracBits) < 2 ^ f.fracBits * 2 ^ (g.fracBits - f.fracBits) :=
      Nat.mul_lt_mul_of_pos_right hfr (Nat.two_pow_pos _)
    rwa [← Nat.pow_add, show f.fracBits + (g.fracBits - f.fracBits) = g.fracBits by lia] at this
  have hMpos : 0 < a.frac * 2 ^ (g.fracBits - f.fracBits) ||| Value.quietBit g := by
    have : 0 < Value.quietBit g := Nat.two_pow_pos _
    have := Nat.right_le_or (n := a.frac * 2 ^ (g.fracBits - f.fracBits)) (m := Value.quietBit g)
    lia
  have hdec : decode a = .nan a.sign a.frac := by
    simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields] at ha ⊢
    by_cases h1 : a.bexp = f.maxBExp <;> by_cases h2 : a.frac = 0 <;> simp_all [Value.isNaN]
  have hmB : g.maxBExp < 2 ^ g.e := Bijection.maxBExp_lt g
  simp only [Spec.convert_eq_legacy]; unfold Legacy.convert
  rw [hdec]
  simp only [NaN.convert, hfb, ↓reduceIte]
  rw [decode_encode (v := (Value.nan a.sign _ : Value g)) ⟨hMpos, hMlt⟩]
  simp only [IEEEFloat.encode_eq_encodeFields, IEEEFloat.encodeFields]
  rw [Bits.frac_ofFields hmB hMlt, Bits.sign_ofFields hmB hMlt]
  by_cases hd : g.fracBits ≤ f.fracBits
  · have e : g.fracBits = f.fracBits := by lia
    have e' : g.fracBits - f.fracBits = 0 := by lia
    have e'' : f.fracBits - g.fracBits = 0 := by lia
    simp only [hd, ↓reduceIte, e', e'', Nat.pow_zero, Nat.mul_one]
    have : Value.quietBit g = Value.quietBit f := by unfold Value.quietBit; rw [e]
    rw [this, Nat.or_assoc, Nat.or_self]
  · simp only [hd, ↓reduceIte]
    rw [hq, or_shift_div]
    unfold Value.quietBit
    rw [Nat.or_assoc, Nat.or_self]

end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Flags
export X86Float.Flags (empty_or)
end IEEEFloat.Flags
-- END GENERATED METHOD ALIASES
