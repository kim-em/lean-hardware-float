/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Ref.Correct
public import X86Float.Spec.Bijection
public import IEEEFloat.Theory.Compare

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Spec.Cmp.swap.eq_1
  have := @IEEEFloat.Spec.Cmp.swap.eq_2
  have := @IEEEFloat.Spec.Cmp.swap.eq_3
  have := @IEEEFloat.Spec.Cmp.swap.eq_4
  trivial
namespace X86Float.Spec.Cmp
export IEEEFloat.Spec.Cmp (swap swap_swap swap.eq_1 swap.eq_2 swap.eq_3 swap.eq_4)
end X86Float.Spec.Cmp
namespace X86Float.Spec
export IEEEFloat.Spec (cmp_cases cmp_eq_comm cmp_eq_iff cmp_eq_iff_of_finite cmp_gt_iff cmp_gt_iff_of_finite cmp_inf_left cmp_inf_right)
export IEEEFloat.Spec (cmp_lt_iff cmp_lt_iff_gt cmp_lt_iff_of_finite cmp_of_finite cmp_of_isZero cmp_self cmp_swap cmp_unordered_iff)
end X86Float.Spec
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
set_option linter.unusedVariables false in theorem X86Float.Spec.Cmp.swap.eq_def : ∀ (b_0 : IEEEFloat.Spec.Cmp),   @Eq.{1} IEEEFloat.Spec.Cmp (IEEEFloat.Spec.Cmp.swap b_0)     (IEEEFloat.Spec.Cmp.swap.match_1.{1} (fun (b_1 : IEEEFloat.Spec.Cmp) => IEEEFloat.Spec.Cmp) b_0       (fun (b_1 : Unit) => IEEEFloat.Spec.Cmp.gt) (fun (b_1 : Unit) => IEEEFloat.Spec.Cmp.lt)       (fun (b_1 : Unit) => IEEEFloat.Spec.Cmp.eq) fun (b_1 : Unit) => IEEEFloat.Spec.Cmp.unordered) := by intros; rfl
-- END GENERATED ALIASES

/-!
# Comparisons

The four-way comparison `Spec.cmp` and the predicates, instructions and
`min`/`max` built on it:

* (proved in the core, `IEEEFloat.Theory.Compare`, and exported here)
  `cmp a b = .unordered` exactly when an operand is a NaN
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
