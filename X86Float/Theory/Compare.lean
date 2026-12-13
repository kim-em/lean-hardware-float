/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Ref.Correct
public import X86Float.Spec.Bijection

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Bits.isSNaN.eq_1
  have := @IEEEFloat.Spec.Cmp.swap.eq_1
  have := @IEEEFloat.Spec.Cmp.swap.eq_2
  have := @IEEEFloat.Spec.Cmp.swap.eq_3
  have := @IEEEFloat.Spec.Cmp.swap.eq_4
  trivial
namespace X86Float.Spec.Cmp
export IEEEFloat.Spec.Cmp (swap swap_swap swap.eq_1 swap.eq_2 swap.eq_3 swap.eq_4)
end X86Float.Spec.Cmp
namespace X86Float.Bits
export IEEEFloat.Bits (isSNaN.eq_1)
end X86Float.Bits
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
set_option linter.unusedVariables false in theorem X86Float.Spec.Cmp.swap.eq_def : ∀ (b_0 : IEEEFloat.Spec.Cmp),   @Eq.{1} IEEEFloat.Spec.Cmp (IEEEFloat.Spec.Cmp.swap b_0)     (IEEEFloat.Spec.Cmp.swap.match_1.{1} (fun (b_1 : IEEEFloat.Spec.Cmp) => IEEEFloat.Spec.Cmp) b_0       (fun (b_1 : Unit) => IEEEFloat.Spec.Cmp.gt) (fun (b_1 : Unit) => IEEEFloat.Spec.Cmp.lt)       (fun (b_1 : Unit) => IEEEFloat.Spec.Cmp.eq) fun (b_1 : Unit) => IEEEFloat.Spec.Cmp.unordered) := by intros; rfl
-- END GENERATED ALIASES

/-!
# Comparisons

The four-way comparison `Spec.cmp` and the predicates, instructions and
`min`/`max` built on it:

* `cmp a b = .unordered` exactly when an operand is a NaN
  (`cmp_unordered_iff`);
* on finite operands `cmp` is the comparison of the rational values
  (`cmp_of_finite`, `cmp_lt_iff_of_finite`, ...), both zeros comparing
  equal (`cmp_of_isZero`); the infinities are the least and greatest
  elements (`cmp_inf_left`, `cmp_inf_right`); together these give the
  semantic characterisations `cmp_lt_iff`, `cmp_eq_iff`;
* antisymmetry `cmp b a = (cmp a b).swap` (`cmp_swap`);
* the IEEE predicates in terms of `cmp`, their flags, and their
  relationships;
* the RFLAGS triple of `ucomis*`/`comis*` (ZF, PF, CF) and the invalid
  flag of each instruction;
* the x86 `minss`/`maxss` table: the second operand for a NaN operand or
  two zeros, otherwise the numerically smaller (larger).
-/

namespace X86Float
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

/-! ## The IEEE predicates -/

/-- `compareQuietEqual` is `cmp = .eq`. -/
theorem eq_iff (a b : Bits f) : (eq f a b).1 = true ↔ cmp f a b = .eq := by simp [eq]

/-- `compareSignalingLess` is `cmp = .lt`. -/
theorem lt_iff (a b : Bits f) : (lt f a b).1 = true ↔ cmp f a b = .lt := by simp [lt]

/-- `compareSignalingLessEqual` is `cmp = .lt ∨ cmp = .eq`. -/
theorem le_iff (a b : Bits f) :
    (le f a b).1 = true ↔ cmp f a b = .lt ∨ cmp f a b = .eq := by simp [le]

/-- `le` is `lt` or `eq`, as booleans. -/
theorem le_eq_lt_or_eq (a b : Bits f) : (le f a b).1 = ((lt f a b).1 || (eq f a b).1) := rfl

/-- `compareQuietUnordered` holds exactly when an operand is a NaN. -/
theorem unordered_iff (a b : Bits f) :
    (unordered f a b).1 = true ↔ a.isNaN = true ∨ b.isNaN = true := by
  simp only [unordered, beq_iff_eq]; exact cmp_unordered_iff a b

/-- "Greater than" is "less than" with the operands exchanged. -/
theorem lt_swap_iff (a b : Bits f) : (lt f b a).1 = true ↔ cmp f a b = .gt :=
  (lt_iff b a).trans (cmp_lt_iff_gt b a)

/-- `≥` is `≤` with the operands exchanged. -/
theorem le_swap_iff (a b : Bits f) :
    (le f b a).1 = true ↔ cmp f a b = .gt ∨ cmp f a b = .eq := by
  rw [le_iff, cmp_swap a b]; cases cmp f a b <;> simp [Cmp.swap]

theorem eq_comm' (a b : Bits f) : (eq f a b).1 = (eq f b a).1 := by
  simp only [eq]; rw [cmp_swap a b]; cases cmp f a b <;> rfl

/-- Equality is reflexive on non-NaN values. -/
theorem eq_refl_of_not_isNaN (a : Bits f) (h : a.isNaN = false) : (eq f a a).1 = true :=
  (eq_iff a a).2 (cmp_self a h)

/-- A NaN is not equal to itself. -/
theorem eq_self_of_isNaN (a : Bits f) (h : a.isNaN = true) : (eq f a a).1 = false := by
  have := (cmp_unordered_iff a a).2 (.inl h); simp [eq, this]

/-- `lt` is irreflexive. -/
theorem lt_irrefl (a : Bits f) : (lt f a a).1 = false := by
  cases h : a.isNaN
  · simp [lt, cmp_self a h]
  · have := (cmp_unordered_iff a a).2 (.inl h); simp [lt, this]

/-- Any two zeros compare equal. -/
theorem eq_of_isZero {a b : Bits f} (ha : a.isZero = true) (hb : b.isZero = true) :
    (eq f a b).1 = true := (eq_iff a b).2 (cmp_of_isZero ha hb)

private theorem decode_zero (he : 0 < f.e) (s : Bool) : decode (zero f s) = Value.zero s := by
  apply decode_encode
  refine ⟨?_, Nat.two_pow_pos _⟩
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) he
  simp only [Nat.pow_one] at this
  unfold Format.maxBExp; omega

private theorem zero_isZero (he : 0 < f.e) (s : Bool) : (zero f s).isZero = true := by
  show (decode _).isZero = true; rw [decode_zero he]; rfl

/-- `+0 == -0`, without flags. -/
theorem eq_zero_negZero (he : 0 < f.e) : eq f (zero f false) (zero f true) = (true, {}) := by
  have h := eq_of_isZero (zero_isZero (f := f) he false) (zero_isZero he true)
  have hz : ∀ s, (zero f s).isNaN = false ∧ (zero f s).isSNaN = false ∧
      (zero f s).isSubnormal = false := by
    intro s
    simp only [Bits.isNaN, Bits.isSNaN, Bits.isSubnormal, decode_zero he]
    cases s <;> simp [Value.zero, Value.isNaN, Value.isSNaN, Value.isSubnormal, Value.cls]
  simp only [eq, Prod.mk.injEq]
  refine ⟨h, ?_⟩
  simp [cmpDenormal, (hz true).1, (hz true).2.1, (hz false).1, (hz false).2.1, (hz true).2.2, (hz false).2.2]

theorem eq_invalid (a b : Bits f) : (eq f a b).2.invalid = (a.isSNaN || b.isSNaN) := rfl
theorem unordered_invalid (a b : Bits f) :
    (unordered f a b).2.invalid = (a.isSNaN || b.isSNaN) := rfl
theorem lt_invalid (a b : Bits f) : (lt f a b).2.invalid = (a.isNaN || b.isNaN) := rfl
theorem le_invalid (a b : Bits f) : (le f a b).2.invalid = (a.isNaN || b.isNaN) := rfl

/-! ## `ucomis*` and `comis*` -/

/-- ZF (bit 6) of the RFLAGS image: equal or unordered. -/
theorem Cmp.rflags_zf (c : Cmp) : c.rflags.testBit 6 = (c == .eq || c == .unordered) := by
  cases c <;> decide

/-- PF (bit 2): unordered. -/
theorem Cmp.rflags_pf (c : Cmp) : c.rflags.testBit 2 = (c == .unordered) := by
  cases c <;> decide

/-- CF (bit 0): less or unordered. -/
theorem Cmp.rflags_cf (c : Cmp) : c.rflags.testBit 0 = (c == .lt || c == .unordered) := by
  cases c <;> decide

/-- Only ZF, PF and CF can be set (OF, SF, AF are cleared). -/
theorem Cmp.rflags_eq (c : Cmp) :
    c.rflags = (if c.rflags.testBit 6 then 0x40 else 0) + (if c.rflags.testBit 2 then 0x04 else 0) +
      (if c.rflags.testBit 0 then 0x01 else 0) := by
  cases c <;> decide

/-- The RFLAGS triple determines the comparison result. -/
theorem Cmp.rflags_injective {c d : Cmp} (h : c.rflags = d.rflags) : c = d := by
  cases c <;> cases d <;> first | rfl | (simp [Cmp.rflags] at h)

theorem ucomi_fst (a b : Bits f) : (ucomi f a b).1 = cmp f a b := rfl
theorem comi_fst (a b : Bits f) : (comi f a b).1 = cmp f a b := rfl

/-- `ucomis*` raises invalid exactly for a signalling NaN operand. -/
theorem ucomi_invalid (a b : Bits f) : (ucomi f a b).2.invalid = (a.isSNaN || b.isSNaN) := rfl

/-- `comis*` raises invalid for any NaN operand. -/
theorem comi_invalid (a b : Bits f) : (comi f a b).2.invalid = (a.isNaN || b.isNaN) := rfl

/-- The flags of `ucomis*`: invalid for an SNaN, denormal for a subnormal
operand when neither is a NaN, nothing else. -/
theorem ucomi_snd (a b : Bits f) :
    (ucomi f a b).2 = { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b } := rfl

theorem comi_snd (a b : Bits f) :
    (comi f a b).2 = { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b } := rfl

/-- The `ucomis*`/`comis*` RFLAGS table: `ZF PF CF` is `1 1 1` for
unordered, `0 0 0` for greater, `0 0 1` for less, `1 0 0` for equal. -/
theorem ucomi_rflags (a b : Bits f) :
    (ucomi f a b).1.rflags =
      if a.isNaN = true ∨ b.isNaN = true then 0x45
      else if cmp f a b = .lt then 0x01
      else if cmp f a b = .eq then 0x40 else 0x00 := by
  rw [ucomi_fst]
  by_cases h : a.isNaN = true ∨ b.isNaN = true
  · rw [(cmp_unordered_iff a b).2 h, ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    have := mt (cmp_unordered_iff a b).1 h
    revert this; cases cmp f a b <;> simp [Cmp.rflags]

theorem comi_rflags (a b : Bits f) : (comi f a b).1.rflags = (ucomi f a b).1.rflags := rfl

/-- `ucomis*` ZF: equal or unordered. -/
theorem ucomi_zf (a b : Bits f) :
    (ucomi f a b).1.rflags.testBit 6 = true ↔
      cmp f a b = .eq ∨ a.isNaN = true ∨ b.isNaN = true := by
  rw [Cmp.rflags_zf, ucomi_fst, ← cmp_unordered_iff]; simp

/-- `ucomis*` PF: unordered. -/
theorem ucomi_pf (a b : Bits f) :
    (ucomi f a b).1.rflags.testBit 2 = true ↔ a.isNaN = true ∨ b.isNaN = true := by
  rw [Cmp.rflags_pf, ucomi_fst, ← cmp_unordered_iff]; simp

/-- `ucomis*` CF: less or unordered. -/
theorem ucomi_cf (a b : Bits f) :
    (ucomi f a b).1.rflags.testBit 0 = true ↔
      cmp f a b = .lt ∨ a.isNaN = true ∨ b.isNaN = true := by
  rw [Cmp.rflags_cf, ucomi_fst, ← cmp_unordered_iff]; simp

/-! ## x86 `min` and `max` -/

theorem min_fst (a b : Bits f) : (min f a b).1 = if cmp f a b = .lt then a else b := by
  simp [min]

theorem max_fst (a b : Bits f) : (max f a b).1 = if cmp f a b = .gt then a else b := by
  simp [max]

/-- `minss`/`maxss` raise invalid for any NaN operand. -/
theorem min_snd (a b : Bits f) :
    (min f a b).2 = { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b } := rfl
theorem max_snd (a b : Bits f) :
    (max f a b).2 = { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b } := rfl

/-- `minss`: a NaN operand gives the second operand, unchanged. -/
theorem min_of_isNaN {a b : Bits f} (h : a.isNaN = true ∨ b.isNaN = true) : (min f a b).1 = b := by
  rw [min_fst, (cmp_unordered_iff a b).2 h]; rfl

theorem max_of_isNaN {a b : Bits f} (h : a.isNaN = true ∨ b.isNaN = true) : (max f a b).1 = b := by
  rw [max_fst, (cmp_unordered_iff a b).2 h]; rfl

/-- `minss`: two zeros give the second operand. -/
theorem min_of_isZero {a b : Bits f} (ha : a.isZero = true) (hb : b.isZero = true) :
    (min f a b).1 = b := by
  rw [min_fst, cmp_of_isZero ha hb]; rfl

theorem max_of_isZero {a b : Bits f} (ha : a.isZero = true) (hb : b.isZero = true) :
    (max f a b).1 = b := by
  rw [max_fst, cmp_of_isZero ha hb]; rfl

/-- `minss` on finite operands: the first if strictly smaller, else the second. -/
theorem min_of_finite {a b : Bits f} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    (min f a b).1 = if (decode a).rat < (decode b).rat then a else b := by
  rw [min_fst]; by_cases h : (decode a).rat < (decode b).rat
  · rw [ite_eq_left ((cmp_lt_iff_of_finite ha hb).2 h), ite_eq_left h]
  · rw [ite_eq_right (mt (cmp_lt_iff_of_finite ha hb).1 h), ite_eq_right h]

/-- `maxss` on finite operands: the first if strictly larger, else the second. -/
theorem max_of_finite {a b : Bits f} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    (max f a b).1 = if (decode b).rat < (decode a).rat then a else b := by
  rw [max_fst]; by_cases h : (decode b).rat < (decode a).rat
  · rw [ite_eq_left ((cmp_gt_iff_of_finite ha hb).2 h), ite_eq_left h]
  · rw [ite_eq_right (mt (cmp_gt_iff_of_finite ha hb).1 h), ite_eq_right h]

/-- The `minss` decision table: a NaN operand or two zeros give the second
operand, otherwise the (strictly) smaller operand wins, ties going to the
second; invalid iff some operand is a NaN. -/
theorem min_table (a b : Bits f) :
    min f a b =
      ((if a.isNaN = true ∨ b.isNaN = true then b
        else if a.isZero = true ∧ b.isZero = true then b
        else if cmp f a b = .lt then a else b),
       { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b }) := by
  refine Prod.ext ?_ rfl
  by_cases h : a.isNaN = true ∨ b.isNaN = true
  · rw [ite_eq_left h]; exact min_of_isNaN h
  rw [ite_eq_right h]
  by_cases hz : a.isZero = true ∧ b.isZero = true
  · rw [ite_eq_left hz]; exact min_of_isZero hz.1 hz.2
  · rw [ite_eq_right hz]; exact min_fst a b

/-- The `maxss` decision table. -/
theorem max_table (a b : Bits f) :
    max f a b =
      ((if a.isNaN = true ∨ b.isNaN = true then b
        else if a.isZero = true ∧ b.isZero = true then b
        else if cmp f a b = .gt then a else b),
       { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b }) := by
  refine Prod.ext ?_ rfl
  by_cases h : a.isNaN = true ∨ b.isNaN = true
  · rw [ite_eq_left h]; exact max_of_isNaN h
  rw [ite_eq_right h]
  by_cases hz : a.isZero = true ∧ b.isZero = true
  · rw [ite_eq_left hz]; exact max_of_isZero hz.1 hz.2
  · rw [ite_eq_right hz]; exact max_fst a b

end Spec
end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Spec.Cmp
export X86Float.Spec.Cmp (rflags_cf rflags_eq rflags_injective rflags_pf rflags_zf)
end IEEEFloat.Spec.Cmp
-- END GENERATED METHOD ALIASES
