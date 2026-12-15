/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Ref.BasicCorrect

@[expose] public section

/-!
# The four-way comparison

Architecture-independent facts about `Spec.cmp` (the comparison every
policy's `compare`, and so every architecture's comparison instructions,
is built on):

* `cmp a b = .unordered` exactly when an operand is a NaN
  (`cmp_unordered_iff`);
* on finite operands `cmp` is the comparison of the rational values
  (`cmp_of_finite`, `cmp_lt_iff_of_finite`, ...), both zeros comparing
  equal (`cmp_of_isZero`); the infinities are the least and greatest
  elements (`cmp_inf_left`, `cmp_inf_right`); together these give the
  semantic characterisations `cmp_lt_iff`, `cmp_eq_iff`, `cmp_gt_iff`;
* antisymmetry `cmp b a = (cmp a b).swap` (`cmp_swap`), and exactly one of
  the four outcomes (`cmp_cases`);
* a non-NaN value is equal to itself (`cmp_self`);
* the encodings are ordered by their signed magnitudes: the value of a
  finite encoding is the integer `±(sig · 2^(max be 1 − 1))` scaled by
  `2^(emin − (p − 1))` (`rat_decode_of_isFinite`), so on finite operands
  `cmp` is the integer comparison of these signed magnitudes
  (`cmp_of_finite_int`).
-/

namespace IEEEFloat
namespace Spec

open RatPow

variable {f : Format}

/-! ## Decoded values -/

private theorem decode_isFinite_iff (a : Bits f) :
    a.isFinite = true ↔ ∃ s be m, decode a = .finite s be m := by
  show (decode a).isFinite = true ↔ _
  cases decode a <;> simp [Value.isFinite]

private theorem decode_of_isZero {a : Bits f} (h : a.isZero = true) : ∃ s, decode a = .finite s 0 0 := by
  revert h
  show (decode a).isZero = true → _
  cases decode a with
  | finite s be m =>
    simp only [Value.isZero, Value.cls]
    intro h
    split at h
    · split at h
      · subst_vars; exact ⟨s, rfl⟩
      · cases h
    · cases h
  | inf => simp [Value.isZero, Value.cls]
  | nan => simp only [Value.isZero, Value.cls]; split <;> simp

private theorem rat_lt_asymm {x y : Rat} (h : x < y) : ¬ y < x :=
  fun h' => absurd (Rat.le_of_lt h') (Rat.not_le.2 h)

private theorem rat_finite_zero (s : Bool) : (Value.finite s 0 0 : Value f).rat = 0 := by
  rw [Ref.rat_eq]; simp [Value.sig]

/-! ## The comparison as a function of the decoded values -/

/-- The comparison only depends on the decoded values (definitional). -/
private def cmpV (x y : Value f) : Cmp :=
  if x.isNaN || y.isNaN then .unordered else
  let key (v : Value f) : Int × Rat :=
    match v with
    | .inf s => (if s then -1 else 1, 0)
    | v => (0, v.rat)
  let (kx, rx) := key x
  let (ky, ry) := key y
  if kx < ky then .lt else if ky < kx then .gt
  else if rx < ry then .lt else if ry < rx then .gt else .eq

private theorem cmp_eq_cmpV (a b : Bits f) : cmp f a b = cmpV (decode a) (decode b) := rfl

/-- `cmp` is `.unordered` exactly when an operand is a NaN. -/
theorem cmp_unordered_iff (a b : Bits f) :
    cmp f a b = .unordered ↔ a.isNaN = true ∨ b.isNaN = true := by
  rw [cmp_eq_cmpV]
  show _ ↔ (decode a).isNaN = true ∨ (decode b).isNaN = true
  generalize decode a = x
  generalize decode b = y
  unfold cmpV
  cases x <;> cases y <;> simp [Value.isNaN] <;> (repeat' split) <;> simp

/-- On two finite operands, `cmp` compares the rational values; in
particular `-0` and `+0` compare equal. -/
theorem cmp_of_finite {a b : Bits f} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    cmp f a b =
      if (decode a).rat < (decode b).rat then .lt
      else if (decode b).rat < (decode a).rat then .gt else .eq := by
  obtain ⟨s, be, m, hx⟩ := (decode_isFinite_iff a).1 ha
  obtain ⟨s', be', m', hy⟩ := (decode_isFinite_iff b).1 hb
  rw [cmp_eq_cmpV, hx, hy]
  simp [cmpV, Value.isNaN]

/-- An infinite first operand: `+∞` is greater than everything but itself,
`-∞` less than everything but itself. -/
theorem cmp_inf_left {a b : Bits f} {s : Bool} (ha : decode a = .inf s) (hb : b.isNaN = false) :
    cmp f a b = if decode b = .inf s then .eq else if s then .lt else .gt := by
  rw [cmp_eq_cmpV, ha]
  revert hb
  show (decode b).isNaN = false → _
  cases decode b with
  | finite => cases s <;> simp [cmpV, Value.isNaN]
  | inf t => cases s <;> cases t <;> simp [cmpV, Value.isNaN]
  | nan => simp [Value.isNaN]

/-- An infinite second operand. -/
theorem cmp_inf_right {a b : Bits f} {s : Bool} (ha : a.isNaN = false) (hb : decode b = .inf s) :
    cmp f a b = if decode a = .inf s then .eq else if s then .gt else .lt := by
  rw [cmp_eq_cmpV, hb]
  revert ha
  show (decode a).isNaN = false → _
  cases decode a with
  | finite => cases s <;> simp [cmpV, Value.isNaN]
  | inf t => cases s <;> cases t <;> simp [cmpV, Value.isNaN]
  | nan => simp [Value.isNaN]

/-- Antisymmetry: exchanging the operands swaps `lt` and `gt`. -/
theorem cmp_swap (a b : Bits f) : cmp f b a = (cmp f a b).swap := by
  rw [cmp_eq_cmpV, cmp_eq_cmpV]
  generalize decode a = x
  generalize decode b = y
  unfold cmpV
  cases x <;> cases y <;> simp [Value.isNaN] <;> (repeat' split) <;> simp_all [Cmp.swap] <;>
    exact rat_lt_asymm ‹_› ‹_›

theorem cmp_lt_iff_gt (a b : Bits f) : cmp f a b = .lt ↔ cmp f b a = .gt := by
  rw [cmp_swap a b]; cases cmp f a b <;> simp [Cmp.swap]

theorem cmp_eq_comm (a b : Bits f) : cmp f a b = .eq ↔ cmp f b a = .eq := by
  rw [cmp_swap a b]; cases cmp f a b <;> simp [Cmp.swap]

/-- Exactly one of the four outcomes holds (the comparison is a function
with four values). -/
theorem cmp_cases (a b : Bits f) :
    cmp f a b = .lt ∨ cmp f a b = .eq ∨ cmp f a b = .gt ∨ cmp f a b = .unordered := by
  cases cmp f a b <;> simp

theorem cmp_lt_iff_of_finite {a b : Bits f} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    cmp f a b = .lt ↔ (decode a).rat < (decode b).rat := by
  rw [cmp_of_finite ha hb]; (repeat' split) <;> simp_all
  all_goals exact rat_lt_asymm ‹_›

theorem cmp_gt_iff_of_finite {a b : Bits f} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    cmp f a b = .gt ↔ (decode b).rat < (decode a).rat := by
  rw [cmp_of_finite ha hb]; (repeat' split) <;> simp_all
  all_goals exact rat_lt_asymm ‹_›

theorem cmp_eq_iff_of_finite {a b : Bits f} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    cmp f a b = .eq ↔ (decode a).rat = (decode b).rat := by
  rw [cmp_of_finite ha hb]; (repeat' split) <;> simp_all
  · exact Rat.ne_of_lt ‹_›
  · exact (Rat.ne_of_lt ‹_›).symm
  · exact Rat.le_antisymm (Rat.not_lt.1 ‹_›) (Rat.not_lt.1 ‹_›)

/-- Two zeros (of any signs) compare equal. -/
theorem cmp_of_isZero {a b : Bits f} (ha : a.isZero = true) (hb : b.isZero = true) :
    cmp f a b = .eq := by
  obtain ⟨s, hx⟩ := decode_of_isZero ha
  obtain ⟨t, hy⟩ := decode_of_isZero hb
  rw [cmp_eq_cmpV, hx, hy]
  simp [cmpV, Value.isNaN, rat_finite_zero]

private theorem isFinite_of_not (a : Bits f) (hn : a.isNaN = false) (hi : ∀ s, decode a ≠ .inf s) :
    a.isFinite = true := by
  revert hn hi
  show (decode a).isNaN = false → _ → (decode a).isFinite = true
  cases decode a <;> simp [Value.isNaN, Value.isFinite]

/-- Semantic form of `lt`: `a < b` in the extended reals, where `-∞` is
least, `+∞` greatest, and finite values compare by their rational values
(NaNs are never less). -/
theorem cmp_lt_iff (a b : Bits f) :
    cmp f a b = .lt ↔ a.isNaN = false ∧ b.isNaN = false ∧
      ((decode a = .inf true ∧ decode b ≠ .inf true) ∨
       (decode b = .inf false ∧ decode a ≠ .inf false) ∨
       (a.isFinite = true ∧ b.isFinite = true ∧ (decode a).rat < (decode b).rat)) := by
  by_cases hna : a.isNaN = true
  · have := (cmp_unordered_iff a b).2 (.inl hna); simp_all
  by_cases hnb : b.isNaN = true
  · have := (cmp_unordered_iff a b).2 (.inr hnb); simp_all
  simp only [Bool.not_eq_true] at hna hnb
  simp only [hna, hnb, true_and]
  by_cases hia : ∃ s, decode a = .inf s
  · obtain ⟨s, hs⟩ := hia
    rw [cmp_inf_left hs hnb, hs]
    have hfa : a.isFinite = false := by
      show (decode a).isFinite = false; rw [hs]; rfl
    cases s <;> (repeat' split) <;> simp_all
  by_cases hib : ∃ s, decode b = .inf s
  · obtain ⟨s, hs⟩ := hib
    rw [cmp_inf_right hna hs, hs]
    have hfb : b.isFinite = false := by
      show (decode b).isFinite = false; rw [hs]; rfl
    cases s <;> (repeat' split) <;> simp_all
  have hfa := isFinite_of_not a hna (fun s h => hia ⟨s, h⟩)
  have hfb := isFinite_of_not b hnb (fun s h => hib ⟨s, h⟩)
  rw [cmp_lt_iff_of_finite hfa hfb]
  simp only [not_exists] at hia hib
  simp [hia, hib, hfa, hfb]

/-- Semantic form of `eq`: both infinities of the same sign, or both finite
with the same rational value (so `-0 = +0`); never for a NaN. -/
theorem cmp_eq_iff (a b : Bits f) :
    cmp f a b = .eq ↔ a.isNaN = false ∧ b.isNaN = false ∧
      ((∃ s, decode a = .inf s ∧ decode b = .inf s) ∨
       (a.isFinite = true ∧ b.isFinite = true ∧ (decode a).rat = (decode b).rat)) := by
  by_cases hna : a.isNaN = true
  · have := (cmp_unordered_iff a b).2 (.inl hna); simp_all
  by_cases hnb : b.isNaN = true
  · have := (cmp_unordered_iff a b).2 (.inr hnb); simp_all
  simp only [Bool.not_eq_true] at hna hnb
  simp only [hna, hnb, true_and]
  by_cases hia : ∃ s, decode a = .inf s
  · obtain ⟨s, hs⟩ := hia
    rw [cmp_inf_left hs hnb, hs]
    have hfa : a.isFinite = false := by
      show (decode a).isFinite = false; rw [hs]; rfl
    cases s <;> (repeat' split) <;> simp_all
  by_cases hib : ∃ s, decode b = .inf s
  · obtain ⟨s, hs⟩ := hib
    rw [cmp_inf_right hna hs, hs]
    have hfb : b.isFinite = false := by
      show (decode b).isFinite = false; rw [hs]; rfl
    cases s <;> (repeat' split) <;> simp_all
  have hfa := isFinite_of_not a hna (fun s h => hia ⟨s, h⟩)
  have hfb := isFinite_of_not b hnb (fun s h => hib ⟨s, h⟩)
  rw [cmp_eq_iff_of_finite hfa hfb]
  simp only [not_exists] at hia hib
  simp [hia, hfa, hfb]

/-- Semantic form of `gt`. -/
theorem cmp_gt_iff (a b : Bits f) :
    cmp f a b = .gt ↔ a.isNaN = false ∧ b.isNaN = false ∧
      ((decode b = .inf true ∧ decode a ≠ .inf true) ∨
       (decode a = .inf false ∧ decode b ≠ .inf false) ∨
       (a.isFinite = true ∧ b.isFinite = true ∧ (decode b).rat < (decode a).rat)) := by
  rw [← cmp_lt_iff_gt, cmp_lt_iff]
  constructor
  · rintro ⟨h1, h2, h⟩; exact ⟨h2, h1, by rcases h with h | h | ⟨x, y, z⟩ <;> simp_all⟩
  · rintro ⟨h1, h2, h⟩; exact ⟨h2, h1, by rcases h with h | h | ⟨x, y, z⟩ <;> simp_all⟩

/-- A non-NaN value compares equal to itself. -/
theorem cmp_self (a : Bits f) (h : a.isNaN = false) : cmp f a a = .eq := by
  have hs := cmp_swap a a
  have hu : cmp f a a ≠ .unordered := fun h' => by
    rcases (cmp_unordered_iff a a).1 h' with h'' | h'' <;> simp_all
  revert hs hu; cases cmp f a a <;> simp [Cmp.swap]

/-! ## The integer order of finite encodings -/

/-- A finite encoding decodes to its fields. -/
theorem decode_eq_of_isFinite {a : Bits f} (ha : a.isFinite = true) :
    decode a = .finite a.sign a.bexp a.frac := by
  unfold Bits.isFinite at ha
  rw [decode_eq_decodeFields, decodeFields] at ha ⊢
  split at ha
  · split at ha <;> simp [Value.isFinite] at ha
  · rw [ite_eq_right ‹_›]

/-- **The value of a finite encoding is an integer multiple of the least
quantum**: the signed magnitude `±(sig · 2^(max be 1 − 1))`, an integer,
scaled by `2^(emin − (p − 1))` (the quantum of the subnormals). -/
theorem rat_decode_of_isFinite {a : Bits f} (ha : a.isFinite = true) :
    (decode a).rat =
      ((if a.sign then -(((decode a).sig * 2 ^ (max a.bexp 1 - 1) : Nat) : Int)
        else (((decode a).sig * 2 ^ (max a.bexp 1 - 1) : Nat) : Int) : Int) : Rat) *
        2 ^ (f.emin - f.fracBits) := by
  rw [Ref.rat_eq]
  have hq : (decode a).qexp = ((max a.bexp 1 - 1 : Nat) : Int) + (f.emin - f.fracBits) := by
    rw [decode_eq_of_isFinite ha]; simp only [Value.qexp, Format.emin]; lia
  rw [hq, two_zpow_add, ← natCast_two_pow, Ref.decode_sign]
  cases a.sign <;> simp [Value.signRat] <;> grind

/-- **Finite encodings are ordered by their signed magnitudes** (IEEE 754
encodings are sign-magnitude ordered): on two finite operands, `cmp` is the
integer comparison of `±(sig · 2^(max be 1 − 1))`, the values in units of
`2^(emin − (p − 1))` (`rat_decode_of_isFinite`).  Both zeros have signed
magnitude `0`. -/
theorem cmp_of_finite_int {a b : Bits f} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    cmp f a b =
      let ka : Int := if a.sign then -(((decode a).sig * 2 ^ (max a.bexp 1 - 1) : Nat) : Int)
        else (((decode a).sig * 2 ^ (max a.bexp 1 - 1) : Nat) : Int)
      let kb : Int := if b.sign then -(((decode b).sig * 2 ^ (max b.bexp 1 - 1) : Nat) : Int)
        else (((decode b).sig * 2 ^ (max b.bexp 1 - 1) : Nat) : Int)
      if ka < kb then .lt else if kb < ka then .gt else .eq := by
  rw [cmp_of_finite ha hb, rat_decode_of_isFinite ha, rat_decode_of_isFinite hb]
  generalize (if a.sign then -(((decode a).sig * 2 ^ (max a.bexp 1 - 1) : Nat) : Int)
    else (((decode a).sig * 2 ^ (max a.bexp 1 - 1) : Nat) : Int)) = x
  generalize (if b.sign then -(((decode b).sig * 2 ^ (max b.bexp 1 - 1) : Nat) : Int)
    else (((decode b).sig * 2 ^ (max b.bexp 1 - 1) : Nat) : Int)) = y
  have hc := two_zpow_pos (f.emin - f.fracBits)
  have e : ∀ u v : Int,
      (u : Rat) * 2 ^ (f.emin - f.fracBits) < (v : Rat) * 2 ^ (f.emin - f.fracBits) ↔ u < v :=
    fun u v => by rw [Rat.mul_lt_mul_right hc]; exact_mod_cast Iff.rfl
  simp only [e]

end Spec
end IEEEFloat
