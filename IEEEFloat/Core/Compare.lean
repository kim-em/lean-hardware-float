/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.Ops
public import IEEEFloat.Theory.BitFields
public import IEEEFloat.Ref.BasicCorrect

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

variable {P : Policy} in
omit hf in
/-- Without input flushing, IEEE `compareSignalingLess` under a policy is `Spec.cmp … = .lt`. -/
theorem spec_lt (h : P.flushInput f = none) (a b : Bits f) :
    (Spec.lt P f a b).1 = (Spec.cmp f a b == .lt) := by
  unfold Spec.lt Spec.compare Policy.unpack2; rw [h]

variable {P : Policy} in
omit hf in
/-- Without input flushing, IEEE `compareSignalingLessEqual` under a policy. -/
theorem spec_le (h : P.flushInput f = none) (a b : Bits f) :
    (Spec.le P f a b).1 = (Spec.cmp f a b == .lt || Spec.cmp f a b == .eq) := by
  unfold Spec.le Spec.compare Policy.unpack2; rw [h]

variable {P : Policy} in
omit hf in
/-- Without input flushing, IEEE `compareQuietEqual` under a policy. -/
theorem spec_eq (h : P.flushInput f = none) (a b : Bits f) :
    (Spec.eq P f a b).1 = (Spec.cmp f a b == .eq) := by
  unfold Spec.eq Spec.compare Policy.unpack2; rw [h]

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

/-- A canonical encoding is not a signalling NaN. -/
theorem isSNaN_canon (x : Bits f) : (canon x).isSNaN = false := by
  unfold canon
  cases h : x.isNaN
  · simp only [Bool.false_eq_true, ite_false]
    unfold Bits.isNaN at h; unfold Bits.isSNaN
    generalize decode x = v at h
    cases v <;> simp_all [Value.isNaN, Value.isSNaN, Value.cls] <;> split <;> (try split) <;> simp
  · simp only [ite_true]
    unfold Bits.isSNaN
    rw [decode_encode (v := Value.nan false (Value.quietBit f))
      ⟨Nat.two_pow_pos _, Bits.quietBit_lt hf.wf⟩]
    have hq : 0 < Value.quietBit f := Nat.two_pow_pos _
    simp [Value.isSNaN, Value.cls, Nat.div_self hq]

/-! ## Sign operations -/

omit hf in
theorem decode_abs (a : Bits f) :
    decode (Spec.abs f a) =
      match decode a with
      | .finite _ be m => .finite false be m
      | .inf _ => .inf false
      | .nan _ m => .nan false m := by
  simp only [decode_eq_decodeFields, decodeFields]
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

/-! ## minimum and maximum -/

omit hf in
theorem isZero_zero' (s : Bool) : (Value.finite s 0 0 : Value f).isZero = true := rfl
omit hf in
theorem isZero_inf' (s : Bool) : (Value.inf s : Value f).isZero = false := rfl

/-- On numbers, the specification's selection is core's `minimum` or `maximum`. -/
theorem minMaxSel_eq (max : Bool) {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    UnpackedFloat.unpack f.toCore (Spec.minMaxSel f max a b) =
      (bif max then UnpackedFloat.maximum else UnpackedFloat.minimum)
        (UnpackedFloat.unpack f.toCore a) (UnpackedFloat.unpack f.toCore b) := by
  have hc := (compare_eq a b).symm
  have sa := Ref.decode_sign a
  have sb := Ref.decode_sign b
  unfold Spec.minMaxSel Bits.isZero
  rw [unpack_eq a, unpack_eq b] at hc ⊢
  generalize Spec.cmp f a b = c at hc ⊢
  rcases classify ha with ⟨s, hda⟩ | ⟨s, hda⟩ | ⟨s, be, m, hda, hs⟩ <;>
  rcases classify hb with ⟨t, hdb⟩ | ⟨t, hdb⟩ | ⟨t, be', m', hdb, ht⟩ <;>
  rw [hda] at hc sa ⊢ <;> rw [hdb] at hc sb ⊢ <;>
  cases max <;> cases c <;> cases s <;> cases t <;>
  simp_all [Spec.Cmp.toOrdering, UnpackedFloat.compare, UnpackedFloat.minimum, UnpackedFloat.maximum,
    UnpackedFloat.le, sgn, isZero_zero', isZero_inf', unpack_eq, ofValue_finite, ofValue_zero, ofValue_inf,
    isZero_finite, Value.sign] <;> rfl

/-- Two numbers that are not both zeros compare less, greater, or are the same encoding. -/
theorem cmp_num {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hz : ¬(a.isZero = true ∧ b.isZero = true)) :
    Spec.cmp f a b = .lt ∨ Spec.cmp f a b = .gt ∨ a = b := by
  have hc := compare_eq a b
  rw [unpack_eq, unpack_eq] at hc
  unfold Bits.isZero at hz
  generalize hcd : Spec.cmp f a b = c at hc
  cases c with
  | lt => exact .inl rfl
  | gt => exact .inr (.inl rfl)
  | eq =>
    replace hc := hc.symm
    refine .inr (.inr ?_)
    rw [← canon_of_not_isNaN ha, ← canon_of_not_isNaN hb, ← pack_unpack, ← pack_unpack,
      unpack_eq a, unpack_eq b]
    congr 1
    rcases classify ha with ⟨s, hda⟩ | ⟨s, hda⟩ | ⟨s, be, m, hda, hs⟩ <;>
    rcases classify hb with ⟨t, hdb⟩ | ⟨t, hdb⟩ | ⟨t, be', m', hdb, ht⟩ <;>
    rw [hda, hdb] at hc hz ⊢ <;>
    cases s <;> cases t <;>
    simp_all [Spec.Cmp.toOrdering, UnpackedFloat.compare, sgn, isZero_zero', isZero_inf',
      ofValue_finite, ofValue_zero, ofValue_inf, isZero_finite, Ordering.then_eq_eq, Ordering.swap_eq_eq] <;>
    first | rfl | (exfalso; revert hc; decide) | skip
  | unordered =>
    exfalso
    rcases classify ha with ⟨s, hda⟩ | ⟨s, hda⟩ | ⟨s, be, m, hda, hs⟩ <;>
    rcases classify hb with ⟨t, hdb⟩ | ⟨t, hdb⟩ | ⟨t, be', m', hdb, ht⟩ <;>
    rw [hda, hdb] at hc <;> cases s <;> cases t <;>
    simp_all [Spec.Cmp.toOrdering, UnpackedFloat.compare, sgn, ofValue_finite, ofValue_zero, ofValue_inf]

variable {P : Policy}

/-- Core's `minimum`/`maximum` is IEEE `minimum`/`maximum` under a compatible policy, up to NaN
canonicalisation. -/
theorem minMax754_eq (hP : P.CoreCompatible f) (max : Bool) (a b : Bits f) :
    canon (Spec.minMax754 P f max a b).1 =
      pack f.toCore ((bif max then UnpackedFloat.maximum else UnpackedFloat.minimum)
        (UnpackedFloat.unpack f.toCore a) (UnpackedFloat.unpack f.toCore b)) := by
  unfold Spec.minMax754 Policy.unpack2
  rw [hP.flushInput]
  simp only
  by_cases hn : (a.isNaN || b.isNaN) = true
  · obtain ⟨r, hr, hrn⟩ := nan2_result hP hn
    rw [hr]; simp only
    rw [canon_of_isNaN hrn, unpack_eq, unpack_eq]
    congr 1
    cases ha : a.isNaN
    · rw [ofValue_decode_of_isNaN (a := b) (by simpa [ha] using hn)]
      generalize ofValue (decode a) = u; cases max <;> cases u <;> rfl
    · rw [ofValue_decode_of_isNaN ha]; cases max <;> rfl
  · obtain ⟨ha, hb⟩ := not_nan2 hn
    rw [hP.lawful.nan2_none a b ha hb]
    simp only
    rw [← minMaxSel_eq max ha hb, pack_unpack]

/-- Core's `minimumNumber`/`maximumNumber` is IEEE `minimumNumber`/`maximumNumber` under a
compatible policy, up to NaN canonicalisation. -/
theorem minMaxNumber754_eq (hP : P.CoreCompatible f) (max : Bool) (a b : Bits f) :
    canon (Spec.minMaxNumber754 P f max a b).1 =
      pack f.toCore ((bif max then UnpackedFloat.maximumNumber else UnpackedFloat.minimumNumber)
        (UnpackedFloat.unpack f.toCore a) (UnpackedFloat.unpack f.toCore b)) := by
  unfold Spec.minMaxNumber754 Policy.unpack2
  rw [hP.flushInput]
  simp only
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp only [Bool.and_self, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
  · rw [← pack_unpack (Spec.minMaxSel f max a b), minMaxSel_eq max ha hb]
    congr 1
    rw [unpack_eq a, unpack_eq b]
    rcases classify ha with ⟨s, hda⟩ | ⟨s, hda⟩ | ⟨s, be, m, hda, hs⟩ <;>
    rcases classify hb with ⟨t, hdb⟩ | ⟨t, hdb⟩ | ⟨t, be', m', hdb, ht⟩ <;>
    rw [hda, hdb] <;>
    (try simp only [ofValue_inf, ofValue_zero]) <;> (try rw [ofValue_finite hs]) <;>
    (try rw [ofValue_finite ht]) <;> cases max <;> cases s <;> cases t <;> rfl
  · rw [← pack_unpack a]
    congr 1
    rw [unpack_eq b, ofValue_decode_of_isNaN hb]
    generalize UnpackedFloat.unpack f.toCore a = u; cases u <;> cases max <;> rfl
  · rw [← pack_unpack b]
    congr 1
    rw [unpack_eq a, ofValue_decode_of_isNaN ha]
    cases max <;> rfl
  · obtain ⟨r, hr, hrn⟩ := nan2_result hP (a := a) (b := b) (by simp [ha])
    rw [hr]; simp only
    rw [canon_of_isNaN hrn, unpack_eq, unpack_eq, ofValue_decode_of_isNaN ha,
      ofValue_decode_of_isNaN hb]
    cases max <;> rfl

omit hf in
/-- Of two numbers, the selection is one of them, so not a NaN. -/
theorem minMaxSel_isNaN (max : Bool) {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (Spec.minMaxSel f max a b).isNaN = false := by
  unfold Spec.minMaxSel
  split
  · cases a.sign != max <;> assumption
  · split <;> cases max <;> assumption

omit hf in
/-- On numbers, IEEE `minimum`/`maximum` under a compatible policy is the selection. -/
theorem minMax754_num (hP : P.CoreCompatible f) (max : Bool) {a b : Bits f} (ha : a.isNaN = false)
    (hb : b.isNaN = false) : (Spec.minMax754 P f max a b).1 = Spec.minMaxSel f max a b := by
  unfold Spec.minMax754 Policy.unpack2
  rw [hP.flushInput]
  simp only
  rw [hP.lawful.nan2_none a b ha hb]

/-- Of two numbers that are not both zeros, `minimum` is `a < b ? a : b` (the x86 `minsd`
selection). -/
theorem minMaxSel_false_of_num {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hz : ¬(a.isZero = true ∧ b.isZero = true)) :
    Spec.minMaxSel f false a b = if Spec.cmp f a b == .lt then a else b := by
  unfold Spec.minMaxSel
  rw [ite_eq_right (by simpa using hz)]
  rcases cmp_num ha hb hz with h | h | h <;> try rw [h]
  · rfl
  · rfl
  · subst h; split <;> split <;> rfl

omit hf in
/-- Of two operands that are not both zeros, `maximum` is `a > b ? a : b` (the x86 `maxsd`
selection). -/
theorem minMaxSel_true_of_num {a b : Bits f}
    (hz : ¬(a.isZero = true ∧ b.isZero = true)) :
    Spec.minMaxSel f true a b = if Spec.cmp f a b == .gt then a else b := by
  unfold Spec.minMaxSel
  rw [ite_eq_right (by simpa using hz)]
  rfl

theorem minimum_eq (hP : P.CoreCompatible f) (a b : Bits f) :
    canon (Spec.minimum P f a b).1 =
      pack f.toCore (UnpackedFloat.minimum (UnpackedFloat.unpack f.toCore a)
        (UnpackedFloat.unpack f.toCore b)) := minMax754_eq hP false a b

theorem maximum_eq (hP : P.CoreCompatible f) (a b : Bits f) :
    canon (Spec.maximum P f a b).1 =
      pack f.toCore (UnpackedFloat.maximum (UnpackedFloat.unpack f.toCore a)
        (UnpackedFloat.unpack f.toCore b)) := minMax754_eq hP true a b

theorem minimumNumber_eq (hP : P.CoreCompatible f) (a b : Bits f) :
    canon (Spec.minimumNumber P f a b).1 =
      pack f.toCore (UnpackedFloat.minimumNumber (UnpackedFloat.unpack f.toCore a)
        (UnpackedFloat.unpack f.toCore b)) := minMaxNumber754_eq hP false a b

theorem maximumNumber_eq (hP : P.CoreCompatible f) (a b : Bits f) :
    canon (Spec.maximumNumber P f a b).1 =
      pack f.toCore (UnpackedFloat.maximumNumber (UnpackedFloat.unpack f.toCore a)
        (UnpackedFloat.unpack f.toCore b)) := minMaxNumber754_eq hP true a b

end Core
end IEEEFloat
