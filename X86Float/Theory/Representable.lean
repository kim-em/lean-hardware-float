/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Representable
public import IEEEFloat.Theory.Grid
public import X86Float.Ref.Correct
public import IEEEFloat.Spec.Bijection
public import IEEEFloat.Spec.Value
public import X86Float.Theory.ClassTables

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Theory.Representable`; this module has the x86-specific rest. -/

namespace X86Float

open RatPow Grid

variable {f : Format}

/-! ## Conversion between formats -/

/-- **Widening conversion is exact** on finite values: `Spec.convert x86Policy rm f g` returns a valid finite
value of `g` with the same sign and the same rational value, raising at most the
denormal-operand flag. -/
theorem convert_finite {g : Format} (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p) (he : f.e ≤ g.e)
    (rm : RoundingMode) (a : Bits f) (hfin : (decode a).isFinite) :
    ∃ v : Value g, Spec.convert x86Policy rm f g a = (encode v, { denormal := (decode a).isSubnormal }) ∧
      v.Valid ∧ v.isFinite ∧ v.sign = (decode a).sign ∧ v.toRat? = (decode a).toRat? := by
  have hv := decode_valid a
  generalize hd : decode a = x at hfin hv
  cases x with
  | inf _ => simp [Value.isFinite] at hfin
  | nan _ _ => simp [Value.isFinite] at hfin
  | finite s be m =>
    have hq : (Value.finite s be m : Value f).toRat? = some (Value.finite s be m : Value f).rat := rfl
    simp only [SSE.convert_eq_cases]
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
      simp only [h0, ↓reduceIte, roundBits_def]
      generalize hR : round g rm (Value.finite s be m : Value f).rat = R at h1 hfl
      obtain ⟨R1, R2⟩ := R
      simp only at h1 hfl ⊢
      rw [h1, hfl, Flags.empty_or]

/-- Narrowing back a widened finite value or infinity is the identity on bits (in any modes). -/
theorem convert_convert {g : Format} (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p) (he : f.e ≤ g.e)
    (rm rm' : RoundingMode) (a : Bits f) (ha : (decode a).isFinite ∨ (decode a).isInf) :
    (Spec.convert x86Policy rm' g f (Spec.convert x86Policy rm f g a).1).1 = a := by
  rcases ha with hfin | hinf
  · obtain ⟨v, h1, h2, h3, h4, h5⟩ := convert_finite hf hg hp he rm a hfin
    rw [h1]
    simp only
    simp only [SSE.convert_eq_cases]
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
      simp only [SSE.convert_eq_cases]
      rw [hd]; simp only
      rw [decode_encode (v := (Value.inf s : Value g)) trivial]
      simp only
      rw [← encode_decode a, hd]

end X86Float

namespace X86Float

open Grid

variable {f : Format}

theorem _root_.IEEEFloat.Grid.or_shift_div (x k d : Nat) : (x * 2 ^ d ||| 2 ^ (k + d)) / 2 ^ d = x ||| 2 ^ k := by
  rw [← Nat.shiftLeft_eq, Nat.pow_add, ← Nat.shiftLeft_eq (2 ^ k), ← Nat.shiftLeft_or_distrib,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftLeft_shiftRight]

/-- **NaNs through a widening and back are quieted**: the result is the NaN with the same sign
and fraction, with the quiet bit set (an already quiet NaN comes back unchanged). -/
theorem convert_convert_nan {g : Format} (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p)
    (rm rm' : RoundingMode) (a : Bits f) (ha : (decode a).isNaN) :
    (Spec.convert x86Policy rm' g f (Spec.convert x86Policy rm f g a).1).1 =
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
  simp only [SSE.convert_eq_cases]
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
    rw [hq, Grid.or_shift_div]
    unfold Value.quietBit
    rw [Nat.or_assoc, Nat.or_self]

/-! ## Converting an exactly converted integer -/

namespace SSE
open IEEEFloat.Spec

/-- **Double rounding of an exact integer is harmless**: if `n` is
representable in `g`, converting `n` to `g` (in any mode `rm'`) and then to
`f` rounds `n` once, to `f`, in mode `rm`. -/
theorem convert_ofInt_of_representable {g : Format} (hg : g.WF) (rm rm' : RoundingMode) {n : Int}
    (hn : Representable g n) :
    (Spec.convert x86Policy rm g f (Spec.ofInt x86Policy g rm' n).1).1 = (Spec.ofInt x86Policy f rm n).1 := by
  rw [ofInt_eq_finite, ofInt_eq_finite]
  by_cases h0 : n = 0
  · subst h0
    have hv : (Value.zero false : Value g).Valid := by
      have := hg.1
      exact ⟨by unfold Format.maxBExp; have := Nat.one_lt_two_pow (n := g.e) (by lia); lia,
        Nat.two_pow_pos _⟩
    have hz : (finite g rm' ((0 : Int) : Rat) false).1 = encode (Value.zero false) := by
      unfold finite; rw [ite_eq_left (by rfl)]
    rw [hz, convert_fst_of_isFinite]
    · rw [decode_encode hv]
      have : (Value.zero false : Value g).rat = ((0 : Int) : Rat) := by
        simp [Value.rat, Value.toRat?, Value.zero, Value.sig]
      rw [this]; rfl
    · unfold Bits.isFinite; rw [decode_encode hv]; rfl
  · have hq : ((n : Rat)) ≠ 0 := by exact_mod_cast h0
    obtain ⟨be, m, h1, h2, h3, -⟩ := round_of_representable hg rm' hn hq
    have hfin : (finite g rm' n false).1 = encode (Value.finite (decide ((n : Rat) < 0)) be m) := by
      unfold finite; rw [roundBits_def]; rw [ite_eq_right hq]; dsimp only; rw [h1]
    rw [hfin, convert_fst_of_isFinite]
    · rw [decode_encode h2]
      have : (Value.finite (decide ((n : Rat) < 0)) be m : Value g).rat = n := by
        unfold Value.rat; rw [← h1, h3]; rfl
      rw [this]; unfold finite; rw [ite_eq_right hq, ite_eq_right hq]
    · unfold Bits.isFinite; rw [decode_encode h2]; rfl

/-- **Converting an integer that `g` holds exactly**: for `|n| ≤ 2^p` in a
format `g` whose range reaches `2^p` (`p ≤ emax`: binary16, bfloat16,
binary32, binary64), `(Spec.convert x86Policy rm g f (Spec.ofInt x86Policy g rm' n).1).1 = (Spec.ofInt x86Policy f rm n).1`.
When the first rounding is exact, double rounding is harmless. -/
theorem convert_ofInt {g : Format} (hg : g.WF) (hpe : (g.p : Int) ≤ g.emax) (rm rm' : RoundingMode)
    {n : Int} (hn : n.natAbs ≤ 2 ^ g.p) :
    (Spec.convert x86Policy rm g f (Spec.ofInt x86Policy g rm' n).1).1 = (Spec.ofInt x86Policy f rm n).1 :=
  convert_ofInt_of_representable hg rm rm' (representable_int_of_natAbs_le_two_pow hg hpe hn)

/-- **Converting an integer that `g` holds exactly**, strict form: for
`|n| < 2^p` in a format `g` whose range reaches `2^(p-1)` (`p − 1 ≤ emax`, for
example `⟨3, 4⟩`, where every `|n| ≤ 15` is exact),
`(Spec.convert x86Policy rm g f (Spec.ofInt x86Policy g rm' n).1).1 = (Spec.ofInt x86Policy f rm n).1`. -/
theorem convert_ofInt_lt {g : Format} (hg : g.WF) (hfe : (g.fracBits : Int) ≤ g.emax)
    (rm rm' : RoundingMode) {n : Int} (hn : n.natAbs < 2 ^ g.p) :
    (Spec.convert x86Policy rm g f (Spec.ofInt x86Policy g rm' n).1).1 = (Spec.ofInt x86Policy f rm n).1 := by
  apply convert_ofInt_of_representable hg rm rm'
  apply representable_int_of_natAbs_le hg (Nat.le_of_lt hn)
  unfold Format.maxFiniteRat
  have h1 : (n.natAbs : Rat) ≤ ((2 ^ g.p - 1 : Nat) : Rat) := by
    exact_mod_cast (show n.natAbs ≤ 2 ^ g.p - 1 by lia)
  have h2 : (1 : Rat) ≤ 2 ^ g.maxQuantumExp := by
    exact IEEEFloat.RatPow.one_le_two_zpow (by unfold Format.maxQuantumExp; lia)
  have h3 : (0 : Rat) ≤ ((2 ^ g.p - 1 : Nat) : Rat) := Rat.natCast_nonneg
  have := Rat.mul_le_mul_of_nonneg_left h2 h3
  rw [Rat.mul_one] at this
  exact Rat.le_trans h1 this

end SSE

end X86Float
