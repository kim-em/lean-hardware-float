/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.Ops
public import IEEEFloat.Theory.BitFields

@[expose] public section

/-!
# Core's comparison is the specification's

Core compares unpacked floats by sign, then lexicographically by exponent and
mantissa; on the canonical significands of decoded values this is the order
of their rational values (`lex_eq`).  So core's `compare` is `Spec.cmp`, with
`unordered` as `none` (`compare_eq`), and core's `lt`, `le` and `beq` are
`Spec.cmp … = .lt`, `∈ {.lt, .eq}` and `= .eq`.
-/

namespace IEEEFloat

/-- The specification's four-way result as core's optional ordering. -/
def Spec.Cmp.toOrdering : Spec.Cmp → Option Ordering
  | .lt => some .lt
  | .eq => some .eq
  | .gt => some .gt
  | .unordered => none

namespace Core

open Float.Model UnpackedFloat RatPow

variable {f : Format} [hf : f.IsWF]

/-- On canonical significands, the order of `(e, m)` lexicographically is the order of `m · 2^e`. -/
theorem lex_eq {m₁ m₂ : Nat} {e₁ e₂ : Int}
    (c₁ : m₁ < 2 ^ f.p ∧ f.minQuantumExp ≤ e₁ ∧ (e₁ = f.minQuantumExp ∨ 2 ^ f.fracBits ≤ m₁))
    (c₂ : m₂ < 2 ^ f.p ∧ f.minQuantumExp ≤ e₂ ∧ (e₂ = f.minQuantumExp ∨ 2 ^ f.fracBits ≤ m₂)) :
    (compare e₁ e₂).then (compare m₁ m₂) =
      if (m₁ : Rat) * 2 ^ e₁ < (m₂ : Rat) * 2 ^ e₂ then .lt
      else if (m₂ : Rat) * 2 ^ e₂ < (m₁ : Rat) * 2 ^ e₁ then .gt else .eq := by
  have hp := Grid.p_eq hf.wf
  -- a smaller exponent gives a smaller value
  have key : ∀ {a b : Nat} {i j : Int}, a < 2 ^ f.p → (j = f.minQuantumExp ∨ 2 ^ f.fracBits ≤ b) →
      f.minQuantumExp ≤ i → i < j → (a : Rat) * 2 ^ i < (b : Rat) * 2 ^ j := by
    intro a b i j ha hb hi hij
    have hb' : 2 ^ f.fracBits ≤ b := by
      rcases hb with hb | hb
      · lia
      · exact hb
    have h1 : (a : Rat) * 2 ^ i < 2 ^ (i + (f.p : Nat)) := (Grid.natMul_lt_pow i).2 ha
    have h2 : (2 : Rat) ^ (i + (f.p : Nat)) ≤ 2 ^ (j + (f.fracBits : Nat)) := two_zpow_le (by lia)
    have h3 : (2 : Rat) ^ (j + (f.fracBits : Nat)) ≤ (b : Rat) * 2 ^ j := (Grid.pow_le_natMul j).2 hb'
    exact Std.lt_of_lt_of_le h1 (Rat.le_trans h2 h3)
  rcases Int.lt_trichotomy e₁ e₂ with h | h | h
  · rw [Int.compare_eq_lt.2 h, ite_eq_left (key c₁.1 c₂.2.2 c₁.2.1 h)]; rfl
  · subst h
    rw [Int.compare_eq_eq.2 rfl]
    simp only [Ordering.then, Grid.mul_pow_lt_iff, Rat.natCast_lt_natCast]
    rcases Nat.lt_trichotomy m₁ m₂ with h' | h' | h'
    · rw [Nat.compare_eq_lt.2 h', ite_eq_left h']
    · subst h'; rw [Nat.compare_eq_eq.2 rfl]; simp
    · rw [Nat.compare_eq_gt.2 h', ite_eq_right (by lia), ite_eq_left h']
  · have := key c₂.1 c₁.2.2 c₂.2.1 h
    rw [Int.compare_eq_gt.2 h, ite_eq_right (by grind), ite_eq_left this]; rfl

theorem compare_eq (a b : Bits f) :
    (Spec.cmp f a b).toOrdering =
      UnpackedFloat.compare (UnpackedFloat.unpack f.toCore a) (UnpackedFloat.unpack f.toCore b) := by
  rw [unpack_eq, unpack_eq]
  unfold Spec.cmp
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · have hva := decode_valid a
      have hvb := decode_valid b
      rcases classify ha with ⟨s, hda⟩ | ⟨s, hda⟩ | ⟨s, be, m, hda, hsa⟩ <;>
      rcases classify hb with ⟨t, hdb⟩ | ⟨t, hdb⟩ | ⟨t, be', m', hdb, hsb⟩ <;>
      rw [hda, hdb] <;> rw [hda] at hva <;> rw [hdb] at hvb <;>
      (try simp only [ofValue_finite hsa]) <;> (try simp only [ofValue_finite hsb]) <;>
      simp only [ofValue_inf, ofValue_zero, Value.isNaN, Bool.or_false, Bool.false_eq_true, ite_false] <;>
      (try rw [rat_zero s]) <;> (try rw [rat_zero t]) <;>
      (try have ca := canonical hva) <;> (try have cb := canonical hvb) <;>
      (try have hX := Grid.natMul_pow_pos (Nat.pos_of_ne_zero hsa) (Value.finite s be m : Value f).qexp) <;>
      (try have hY := Grid.natMul_pow_pos (Nat.pos_of_ne_zero hsb) (Value.finite t be' m' : Value f).qexp) <;>
      (try rw [rat_finite s be m]) <;> (try rw [rat_finite t be' m']) <;>
      (try generalize (Value.finite s be m : Value f).sig = m₁ at *) <;>
      (try generalize (Value.finite t be' m' : Value f).sig = m₂ at *) <;>
      (try generalize (Value.finite s be m : Value f).qexp = e₁ at *) <;>
      (try generalize (Value.finite t be' m' : Value f).qexp = e₂ at *) <;>
      cases s <;> cases t <;>
      simp only [sgn, Bool.false_eq_true, ite_true, ite_false, UnpackedFloat.compare, Value.signRat] <;>
      (try rw [lex_eq ca cb]) <;>
      (repeat' split) <;> (first | rfl | (exfalso; lia) | (exfalso; grind) | grind)
    · rw [ofValue_decode_of_isNaN hb]
      simp only [show (decode b).isNaN = true from hb, Bool.or_true, ite_true]
      cases ofValue (decode a) <;> rfl
  · rw [ofValue_decode_of_isNaN ha]
    simp only [show (decode a).isNaN = true from ha, Bool.true_or, ite_true]
    rfl

theorem lt_eq (a b : Bits f) :
    UnpackedFloat.lt (UnpackedFloat.unpack f.toCore a) (UnpackedFloat.unpack f.toCore b) =
      (Spec.cmp f a b == .lt) := by
  unfold UnpackedFloat.lt; rw [← compare_eq]; cases Spec.cmp f a b <;> rfl

theorem le_eq (a b : Bits f) :
    UnpackedFloat.le (UnpackedFloat.unpack f.toCore a) (UnpackedFloat.unpack f.toCore b) =
      (Spec.cmp f a b == .lt || Spec.cmp f a b == .eq) := by
  unfold UnpackedFloat.le; rw [← compare_eq]; cases Spec.cmp f a b <;> rfl

theorem beq_eq (a b : Bits f) :
    UnpackedFloat.beq (UnpackedFloat.unpack f.toCore a) (UnpackedFloat.unpack f.toCore b) =
      (Spec.cmp f a b == .eq) := by
  unfold UnpackedFloat.beq; rw [← compare_eq]; cases Spec.cmp f a b <;> rfl

/-! ## Classification -/

theorem isNaN_eq (a : Bits f) : (UnpackedFloat.unpack f.toCore a).isNaN = a.isNaN := by
  rw [unpack_eq]
  cases ha : a.isNaN
  · rcases classify ha with ⟨s, hd⟩ | ⟨s, hd⟩ | ⟨s, be, m, hd, hs⟩ <;> rw [hd]
    · rfl
    · rw [ofValue_zero]; rfl
    · rw [ofValue_finite hs]; rfl
  · rw [ofValue_decode_of_isNaN ha]; rfl

theorem isInf_eq (a : Bits f) : (UnpackedFloat.unpack f.toCore a).isInf = a.isInf := by
  rw [unpack_eq]
  unfold Bits.isInf
  cases ha : a.isNaN
  · rcases classify ha with ⟨s, hd⟩ | ⟨s, hd⟩ | ⟨s, be, m, hd, hs⟩ <;> rw [hd]
    · rfl
    · rw [ofValue_zero]; rfl
    · rw [ofValue_finite hs]; rfl
  · rw [ofValue_decode_of_isNaN ha]
    have : (decode a).isNaN = true := ha
    cases h : decode a <;> rw [h] at this <;> simp_all [Value.isNaN, Value.isInf] <;> rfl

theorem isFinite_eq (a : Bits f) : (UnpackedFloat.unpack f.toCore a).isFinite = a.isFinite := by
  rw [unpack_eq]
  unfold Bits.isFinite
  cases ha : a.isNaN
  · rcases classify ha with ⟨s, hd⟩ | ⟨s, hd⟩ | ⟨s, be, m, hd, hs⟩ <;> rw [hd]
    · rfl
    · rw [ofValue_zero]; rfl
    · rw [ofValue_finite hs]; rfl
  · rw [ofValue_decode_of_isNaN ha]
    have : (decode a).isNaN = true := ha
    cases h : decode a <;> rw [h] at this <;> simp_all [Value.isNaN, Value.isFinite] <;> rfl

/-! ## Bits -/

/-- Core's round trip through its model canonicalises NaNs and keeps every other encoding. -/
theorem pack_unpack (a : Bits f) :
    (pack f.toCore (UnpackedFloat.unpack f.toCore a) : Bits f) = canon a := by
  rw [unpack_eq]
  cases ha : a.isNaN
  · rw [canon_of_not_isNaN ha]; exact pack_ofValue_decode ha
  · rw [canon_of_isNaN ha, ofValue_decode_of_isNaN ha]

/-! ## Sign operations -/

theorem decode_abs (a : Bits f) :
    decode (Spec.abs f a) =
      match decode a with
      | .finite _ be m => .finite false be m
      | .inf _ => .inf false
      | .nan _ m => .nan false m := by
  unfold decode
  rw [Spec.bexp_abs, Spec.frac_abs, Spec.sign_abs]
  split
  · split <;> rfl
  · rfl

theorem neg_eq (a : Bits f) :
    canon (Spec.neg f a) = pack f.toCore (UnpackedFloat.neg (UnpackedFloat.unpack f.toCore a)) := by
  rw [unpack_eq]
  cases ha : a.isNaN
  · have hn : (Spec.neg f a).isNaN = false := by rw [Spec.isNaN_neg]; exact ha
    rw [canon_of_not_isNaN hn]
    have e : ofValue (decode (Spec.neg f a)) = UnpackedFloat.neg (ofValue (decode a)) := by
      rw [Spec.decode_neg]
      rcases classify ha with ⟨s, hd⟩ | ⟨s, hd⟩ | ⟨s, be, m, hd, hs⟩ <;> rw [hd] <;> simp only
      · rw [ofValue_inf, ofValue_inf]; cases s <;> rfl
      · rw [ofValue_zero, ofValue_zero]; cases s <;> rfl
      · rw [ofValue_finite hs, ofValue_finite (by rwa [sig_flip])]; cases s <;> rfl
    erw [← e, pack_ofValue_decode hn]
  · rw [canon_of_isNaN (by rw [Spec.isNaN_neg]; exact ha), ofValue_decode_of_isNaN ha]; rfl

theorem abs_eq (a : Bits f) :
    canon (Spec.abs f a) = pack f.toCore (UnpackedFloat.abs (UnpackedFloat.unpack f.toCore a)) := by
  rw [unpack_eq]
  cases ha : a.isNaN
  · have hn : (Spec.abs f a).isNaN = false := by rw [Spec.isNaN_abs]; exact ha
    rw [canon_of_not_isNaN hn]
    have e : ofValue (decode (Spec.abs f a)) = UnpackedFloat.abs (ofValue (decode a)) := by
      rw [decode_abs]
      rcases classify ha with ⟨s, hd⟩ | ⟨s, hd⟩ | ⟨s, be, m, hd, hs⟩ <;> rw [hd] <;> simp only
      · rw [ofValue_inf, ofValue_inf]; rfl
      · rw [ofValue_zero, ofValue_zero]; rfl
      · rw [ofValue_finite hs, ofValue_finite (s := false) (by exact hs)]; rfl
    erw [← e, pack_ofValue_decode hn]
  · rw [canon_of_isNaN (by rw [Spec.isNaN_abs]; exact ha), ofValue_decode_of_isNaN ha]; rfl

end Core
end IEEEFloat
