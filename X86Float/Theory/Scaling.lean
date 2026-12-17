/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Characterisation
public import X86Float.Theory.Representable
public import X86Float.Theory.ClassTables
public import IEEEFloat.Theory.RoundBasic
public import IEEEFloat.Spec.Round
public import X86Float.Ref.Correct

open IEEEFloat

@[expose] public section

/-!
# Exact scaling

`SSE.scaleB f rm a k` is IEEE 754-2019 `scaleB` (§5.3.3): the rounding of `a · 2^k`.
Special values: a NaN is quieted with invalid iff it is signalling (the arithmetic NaN rule,
as a one-operand operation); an infinity and a zero are returned unchanged (sign kept, no
flags).  A finite nonzero operand gives `round (a · 2^k)` with the sign of `a`, plus the
denormal-operand flag when `a` is subnormal.

* `mul_pow2`, `mul_pow2_left`: multiplying by an encoding `p` of `2^k` (in either operand
  order) is `scaleB a k` for every non-NaN `a`, with the denormal flag of `p` added; for a NaN
  `a` both give `a` quieted with invalid iff `a` is signalling.  When `2^k` is normal
  (`emin ≤ k`) this is plain equality for every `a` (`mul_pow2_of_normal`).
* `div_pow2`: dividing by an encoding of `2^j` is `scaleB a (-j)` in the same sense;
  dividing by one is `scaleB a 0` (`div_one`), which is `a` itself for non-NaN `a`
  (`scaleB_zero`).
* `add_self`: `a + a` is `scaleB a 1` (for every `a`, NaNs included).
* `scaleB_exact`: if `a · 2^k` is representable the result has exactly that value, and the
  only possible flag is the denormal-operand flag of `a`; `scaleB_exact_of_normal`: this
  holds whenever `a · 2^k` is in the normal range `[2^emin, maxFinite]` in magnitude.
* `round_mul_two_pow`: scaling commutes with rounding (values and all flags) when the
  rational and its scaled version are both in the normal range and neither overflows.
-/

namespace X86Float

open RatPow Grid

variable {f : Format}

namespace SSE
open IEEEFloat.Spec

theorem denormalFlag_pair (a b : Bits f) :
    denormalFlag f [a, b] = (denormalFlag f [a] ||| denormalFlag f [b]) := by
  apply Flags.ext' <;> simp [denormalFlag, List.any]

theorem denormalFlag_self (a : Bits f) : denormalFlag f [a, a] = denormalFlag f [a] := by
  rw [denormalFlag_pair, Flags.or_self]

theorem denormalFlag_one (a : Bits f) : denormalFlag f [a] = { denormal := a.isSubnormal } := by
  simp [denormalFlag, List.any]

end SSE

/-! ## The definition -/

namespace SSE
open IEEEFloat.Spec

variable (f : Format) (rm : RoundingMode)

/-- `scaleB a k` (IEEE 754-2019 §5.3.3): `a · 2^k`, rounded once.
* a NaN gives the NaN quieted, invalid iff it is signalling (the arithmetic rule);
* an infinity is returned unchanged, with no flags;
* a zero is returned unchanged (its sign kept), with no flags;
* a finite nonzero `a` gives `round (a · 2^k)` (the sign of `a`, since the product is
  nonzero), with the flags of rounding and the denormal-operand flag when `a` is
  subnormal. -/
def scaleB (a : Bits f) (k : Int) : Bits f × Flags :=
  match decode a with
  | .nan _ _ => (NaN.quiet a, { invalid := a.isSNaN })
  | .inf _ => (a, {})
  | x =>
    let (r, fl) := finite f rm (x.rat * 2 ^ k) x.sign
    (r, fl ||| denormalFlag f [a])

end SSE

namespace SSE
open IEEEFloat.Spec

variable {rm : RoundingMode}

theorem scaleB_nan {a : Bits f} (k : Int) (ha : a.isNaN = true) :
    scaleB f rm a k = (NaN.quiet a, { invalid := a.isSNaN }) := by
  unfold scaleB
  unfold Bits.isNaN at ha
  split <;> simp_all [Value.isNaN]

theorem scaleB_inf {a : Bits f} (k : Int) (ha : a.isInf = true) : scaleB f rm a k = (a, {}) := by
  unfold scaleB
  unfold Bits.isInf at ha
  split <;> simp_all [Value.isInf]

theorem scaleB_finite {a : Bits f} (k : Int) (ha : a.isFinite = true) :
    scaleB f rm a k =
      ((finite f rm ((decode a).rat * 2 ^ k) a.sign).1,
       (finite f rm ((decode a).rat * 2 ^ k) a.sign).2 ||| denormalFlag f [a]) := by
  unfold scaleB
  unfold Bits.isFinite at ha
  rw [← Ref.decode_sign a]
  split <;> simp_all [Value.isFinite]

/-- `scaleB` of a zero is that zero, with no flags. -/
theorem scaleB_zero_operand (hf : f.WF) {a : Bits f} (k : Int) (ha : a.isZero = true) :
    scaleB f rm a k = (a, {}) := by
  rw [scaleB_finite k (Bits.isFinite_of_isZero ha), rat_eq_zero_of_isZero ha, Rat.zero_mul]
  simp only [finite, ↓reduceIte]
  have hs : a.isSubnormal = false := by
    unfold Bits.isSubnormal; unfold Bits.isZero at ha
    simp only [Value.isSubnormal, Value.isZero] at ha ⊢
    rw [beq_iff_eq] at ha; rw [ha]; rfl
  rw [denormalFlag_one, hs, Flags.denormal_false, Flags.or_empty]
  rw [eq_zero_of_isZero hf ha]
  rw [zero_sign]; rfl

/-! ## Multiplication and division by a power of two -/

/-- The facts about an encoding `p` of `2^k`. -/
theorem pow2_facts {p : Bits f} {k : Int} (hp : (decode p).toRat? = some (2 ^ k)) :
    p.isNaN = false ∧ p.isInf = false ∧ p.isFinite = true ∧ p.isZero = false ∧
      p.sign = false ∧ (decode p).rat = 2 ^ k := by
  have hrat : (decode p).rat = 2 ^ k := by unfold Value.rat; rw [hp]; rfl
  have hfin : p.isFinite = true := by
    unfold Bits.isFinite; cases h : decode p <;> simp_all [Value.toRat?, Value.isFinite]
  have hz : p.isZero = false := by
    cases h : p.isZero
    · rfl
    · have := rat_eq_zero_of_isZero h; rw [hrat] at this
      exact absurd this (RatPow.two_zpow_ne_zero k)
  have hs : p.sign = false := by
    rw [← Ref.decode_sign p]
    cases h : decode p with
    | finite s be m =>
      rw [h] at hp
      have := Value.sign_eq_of_toRat? hp (RatPow.two_zpow_ne_zero k)
      rw [← this]; simp only [Value.sign, decide_eq_false_iff_not]
      exact Rat.not_lt.mpr (Rat.le_of_lt (RatPow.two_zpow_pos k))
    | inf _ => rw [h] at hp; simp [Value.toRat?] at hp
    | nan _ _ => rw [h] at hp; simp [Value.toRat?] at hp
  exact ⟨Bits.isNaN_eq_false_of_isFinite hfin, Bits.isInf_eq_false_of_isFinite hfin, hfin, hz,
    hs, hrat⟩

/-- **Multiplying by a power of two is `scaleB`**: for `p` an encoding of `2^k` and every
non-NaN `a`, `a · p` is `scaleB a k`, with the denormal-operand flag of `p` added. -/
theorem mul_pow2 (a : Bits f) {p : Bits f} {k : Int}
    (hp : (decode p).toRat? = some (2 ^ k)) (ha : a.isNaN = false) :
    Spec.mul x86Policy f rm a p = ((scaleB f rm a k).1, (scaleB f rm a k).2 ||| denormalFlag f [p]) := by
  obtain ⟨pn, pi, pfin, pz, ps, pr⟩ := pow2_facts hp
  rw [mul_table]
  simp only [ha, pn, pz, pi, ps, Bool.false_eq_true, ↓reduceIte, Bool.bne_false]
  cases hai : a.isInf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hfin := Bits.isFinite_of_not ha hai
    rw [scaleB_finite k hfin, pr, denormalFlag_pair, Flags.or_assoc]
  · simp only [↓reduceIte]
    rw [scaleB_inf k hai, ← eq_inf_of_isInf hai, Flags.empty_or]

/-- For a NaN `a`, `a · p` is `a` quieted (invalid iff signalling), which is `scaleB a k`. -/
theorem mul_pow2_nan {a : Bits f} {p : Bits f} {k : Int}
    (hp : (decode p).toRat? = some (2 ^ k)) (ha : a.isNaN = true) :
    Spec.mul x86Policy f rm a p = scaleB f rm a k := by
  obtain ⟨pn, -, -, -, -, -⟩ := pow2_facts hp
  rw [mul_nan_left p ha, scaleB_nan k ha, Bits.isSNaN_of_not_isNaN pn, Bool.or_false]

/-- The other operand order: `p · a`. -/
theorem mul_pow2_left (a : Bits f) {p : Bits f} {k : Int}
    (hp : (decode p).toRat? = some (2 ^ k)) (ha : a.isNaN = false) :
    Spec.mul x86Policy f rm p a = ((scaleB f rm a k).1, (scaleB f rm a k).2 ||| denormalFlag f [p]) := by
  obtain ⟨pn, pi, pfin, pz, ps, pr⟩ := pow2_facts hp
  rw [mul_table]
  simp only [ha, pn, pz, pi, ps, Bool.false_eq_true, ↓reduceIte, Bool.false_bne]
  cases hai : a.isInf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hfin := Bits.isFinite_of_not ha hai
    rw [scaleB_finite k hfin, pr, Rat.mul_comm, denormalFlag_pair, Flags.or_comm (denormalFlag f [p]),
      Flags.or_assoc]
  · simp only [↓reduceIte]
    rw [scaleB_inf k hai, ← eq_inf_of_isInf hai, Flags.empty_or]

theorem mul_pow2_left_nan {a : Bits f} {p : Bits f} {k : Int}
    (hp : (decode p).toRat? = some (2 ^ k)) (ha : a.isNaN = true) :
    Spec.mul x86Policy f rm p a = scaleB f rm a k := by
  obtain ⟨pn, -, -, -, -, -⟩ := pow2_facts hp
  rw [mul_nan_right pn ha, scaleB_nan k ha]

/-- A normal power of two has no denormal flag. -/
theorem denormalFlag_pow2_of_normal {p : Bits f} {k : Int}
    (hp : (decode p).toRat? = some (2 ^ k)) (hk : f.emin ≤ k) : denormalFlag f [p] = {} := by
  rw [denormalFlag_one]
  have hfin := (pow2_facts hp).2.2.1
  have hv := decode_valid p
  unfold Bits.isSubnormal
  cases h : decode p with
  | finite s be m =>
    rw [h] at hp hv
    simp only [Value.isSubnormal, Value.cls]
    by_cases hb : be = 0
    · subst hb
      exfalso
      have hs := Value.sign_eq_of_toRat? hp (RatPow.two_zpow_ne_zero k)
      have hpos : decide ((2 : Rat) ^ k < 0) = false := by
        simp only [decide_eq_false_iff_not]; exact Rat.not_lt.mpr (Rat.le_of_lt (RatPow.two_zpow_pos k))
      rw [hpos] at hs; subst hs
      rw [Value.toRat?_finite, Option.some.injEq, Value.qexp_finite_zero,
        Value.sig_finite_zero, signRat_false_mul] at hp
      -- `m · 2^minQuantumExp = 2^k ≥ 2^emin` forces `m ≥ 2^fracBits`, impossible
      have h1 : ((m : Nat) : Rat) * 2 ^ f.minQuantumExp < 2 ^ (f.minQuantumExp + (f.fracBits : Nat)) :=
        (natMul_lt_pow _).mpr hv.2
      rw [hp, show f.minQuantumExp + ((f.fracBits : Nat) : Int) = f.emin by
        unfold Format.minQuantumExp; lia] at h1
      have := RatPow.two_zpow_le_iff.mpr hk
      exact absurd h1 (Rat.not_lt.mpr this)
    · simp [hb]
  | inf _ => rw [h] at hp; simp [Value.toRat?] at hp
  | nan _ _ => rw [h] at hp; simp [Value.toRat?] at hp

/-- **Multiplying by a normal power of two is `scaleB`**, exactly, for every operand. -/
theorem mul_pow2_of_normal (a : Bits f) {p : Bits f} {k : Int}
    (hp : (decode p).toRat? = some (2 ^ k)) (hk : f.emin ≤ k) :
    Spec.mul x86Policy f rm a p = scaleB f rm a k ∧ Spec.mul x86Policy f rm p a = scaleB f rm a k := by
  cases ha : a.isNaN
  · rw [mul_pow2 a hp ha, mul_pow2_left a hp ha, denormalFlag_pow2_of_normal hp hk,
      Flags.or_empty]
    exact ⟨rfl, rfl⟩
  · exact ⟨mul_pow2_nan hp ha, mul_pow2_left_nan hp ha⟩

/-- **Dividing by a power of two is `scaleB`**: for `p` an encoding of `2^j` and non-NaN `a`,
`a / p` is `scaleB a (-j)` with the denormal-operand flag of `p` added. -/
theorem div_pow2 (a : Bits f) {p : Bits f} {j : Int}
    (hp : (decode p).toRat? = some (2 ^ j)) (ha : a.isNaN = false) :
    Spec.div x86Policy f rm a p = ((scaleB f rm a (-j)).1, (scaleB f rm a (-j)).2 ||| denormalFlag f [p]) := by
  obtain ⟨pn, pi, pfin, pz, ps, pr⟩ := pow2_facts hp
  rw [div_table]
  simp only [ha, pn, pz, pi, ps, Bool.false_eq_true, ↓reduceIte, Bool.bne_false, Bool.and_false]
  cases hai : a.isInf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hfin := Bits.isFinite_of_not ha hai
    rw [scaleB_finite (-j) hfin, pr, denormalFlag_pair, Flags.or_assoc, Rat.zpow_neg, Rat.div_def]
  · simp only [↓reduceIte]
    rw [scaleB_inf (-j) hai, ← eq_inf_of_isInf hai, Flags.empty_or]

theorem div_pow2_nan {a : Bits f} {p : Bits f} {j : Int}
    (hp : (decode p).toRat? = some (2 ^ j)) (ha : a.isNaN = true) :
    Spec.div x86Policy f rm a p = scaleB f rm a (-j) := by
  obtain ⟨pn, -, -, -, -, -⟩ := pow2_facts hp
  rw [div_nan_left p ha, scaleB_nan (-j) ha, Bits.isSNaN_of_not_isNaN pn, Bool.or_false]

/-- **Dividing by a normal power of two is `scaleB`**, exactly, for every operand. -/
theorem div_pow2_of_normal (a : Bits f) {p : Bits f} {j : Int}
    (hp : (decode p).toRat? = some (2 ^ j)) (hj : f.emin ≤ j) :
    Spec.div x86Policy f rm a p = scaleB f rm a (-j) := by
  cases ha : a.isNaN
  · rw [div_pow2 a hp ha, denormalFlag_pow2_of_normal hp hj, Flags.or_empty]
  · exact div_pow2_nan hp ha

/-- `scaleB a 0` of a non-NaN `a` is `a` itself, with the denormal flag of `a`. -/
theorem scaleB_zero (hf : f.WF) {a : Bits f} (ha : a.isNaN = false) :
    scaleB f rm a 0 = (a, denormalFlag f [a]) := by
  cases hai : a.isInf
  · have hfin := Bits.isFinite_of_not ha hai
    cases hz : a.isZero
    · rw [scaleB_finite 0 hfin, show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one]
      have hnz : (decode a).rat ≠ 0 := fun h => by rw [isZero_of_rat_eq_zero hfin h] at hz; cases hz
      simp only [finite, hnz, ↓reduceIte]
      rw [roundBits_rat hf rm a (by unfold Bits.isFinite at hfin; exact hfin) hnz, Flags.empty_or]
    · rw [scaleB_zero_operand hf 0 hz, denormalFlag_one]
      have hs : a.isSubnormal = false := by
        unfold Bits.isSubnormal; unfold Bits.isZero at hz
        simp only [Value.isSubnormal, Value.isZero] at hz ⊢
        rw [beq_iff_eq] at hz; rw [hz]; rfl
      rw [hs]
  · rw [scaleB_inf 0 hai, denormalFlag_one]
    have : a.isSubnormal = false := by
      unfold Bits.isSubnormal; unfold Bits.isInf at hai
      cases h : decode a <;> simp_all [Value.isInf, Value.isSubnormal, Value.cls]
    rw [this]

/-- **Dividing by one**: for `one` an encoding of `1`, `a / one = scaleB a 0`, which for a
non-NaN `a` is `a` itself with the denormal flag of `a`. -/
theorem div_one (hf : f.WF) (a : Bits f) {one : Bits f} (h1 : (decode one).toRat? = some 1) :
    Spec.div x86Policy f rm a one = scaleB f rm a 0 := by
  have hp : (decode one).toRat? = some ((2 : Rat) ^ (0 : Int)) := h1
  have := div_pow2_of_normal (rm := rm) a hp (by
    have := bias_eq hf; have := Nat.pow_le_pow_right (n := 2) (by lia) hf.1
    unfold Format.emin; lia)
  rwa [Int.neg_zero] at this

/-- **Adding a value to itself is `scaleB` by one**, for every operand (NaNs included). -/
theorem add_self (a : Bits f) : Spec.add x86Policy f rm a a = scaleB f rm a 1 := by
  rw [add_table]
  cases ha : a.isNaN
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_self]
    cases hai : a.isInf
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hfin := Bits.isFinite_of_not ha hai
      rw [scaleB_finite 1 hfin, denormalFlag_self,
        show (decode a).rat + (decode a).rat = (decode a).rat * 2 ^ (1 : Int) by
          rw [show (2 : Rat) ^ (1 : Int) = 2 from rfl]; grind]
      by_cases h0 : (decode a).rat * 2 ^ (1 : Int) = 0
      · simp only [finite, h0, ↓reduceIte]
        have hz : (decode a).isZero = true := by
          have := isZero_of_rat_eq_zero hfin (by
            rcases Rat.mul_eq_zero.mp h0 with h | h
            · exact h
            · exact absurd h (RatPow.two_zpow_ne_zero 1))
          exact this
        simp [sumZeroSign, hz, Ref.decode_sign]
      · simp only [finite, h0, ↓reduceIte]
    · simp only [↓reduceIte]
      rw [scaleB_inf 1 hai, ← eq_inf_of_isInf hai]
  · simp only [↓reduceIte, Bool.or_self]
    rw [scaleB_nan 1 ha]

end SSE

/-! ## Exactness -/

theorem _root_.IEEEFloat.Grid.decide_mul_pow_neg (q : Rat) (k : Int) : decide (q * 2 ^ k < 0) = decide (q < 0) := by
  have := mul_pow_lt_iff (x := q) (y := 0) k
  rw [Rat.zero_mul] at this
  simp only [this]

theorem _root_.IEEEFloat.Grid.abs_mul_pow (q : Rat) (k : Int) : (q * 2 ^ k).abs = q.abs * 2 ^ k := by
  rcases rat_lt_or_le q 0 with h | h
  · have h' : q * 2 ^ k < 0 := by
      have := (mul_pow_lt_iff (x := q) (y := 0) k).mpr h; rwa [Rat.zero_mul] at this
    rw [Rat.abs_of_nonpos (Rat.le_of_lt h'), Rat.abs_of_nonpos (Rat.le_of_lt h)]; grind
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg h (RatPow.two_zpow_nonneg k)), Rat.abs_of_nonneg h]

namespace SSE
open IEEEFloat.Spec

variable {rm : RoundingMode}

theorem decide_rat_neg {a : Bits f} (ha : a.isFinite = true) (h0 : (decode a).rat ≠ 0) :
    decide ((decode a).rat < 0) = a.sign := by
  rw [← Ref.decode_sign a]
  unfold Bits.isFinite at ha
  cases h : decode a with
  | finite s be m =>
    rw [h] at h0
    exact Value.sign_eq_of_toRat? (show (Value.finite s be m : Value f).toRat? = some _ from rfl) h0
  | inf _ => rw [h] at ha; simp [Value.isFinite] at ha
  | nan _ _ => rw [h] at ha; simp [Value.isFinite] at ha

/-- **Exact scaling**: when `a · 2^k` is representable, `scaleB a k` has exactly that value
and the sign of `a`, and raises no flag except the denormal-operand flag of `a`. -/
theorem scaleB_exact (hf : f.WF) {a : Bits f} (k : Int) (ha : a.isFinite = true)
    (hr : Representable f ((decode a).rat * 2 ^ k)) :
    (scaleB f rm a k).2 = denormalFlag f [a] ∧
      (decode (scaleB f rm a k).1).toRat? = some ((decode a).rat * 2 ^ k) ∧
      (scaleB f rm a k).1.sign = a.sign := by
  rw [scaleB_finite k ha]
  simp only [finite]
  by_cases h0 : (decode a).rat * 2 ^ k = 0
  · simp only [h0, ↓reduceIte, Flags.empty_or]
    refine ⟨?_, ?_, zero_sign _⟩
    · trivial
    rw [show encode (Value.zero a.sign : Value f) = zero f a.sign from rfl, decode_zero hf]
    simp [Value.toRat?, Value.sig]
  · simp only [h0, ↓reduceIte, roundBits_def]
    obtain ⟨be, m, h1, h2, h3, h4⟩ := round_of_representable hf rm hr h0
    rw [h4, Flags.empty_or, h1, decode_encode h2]
    refine ⟨rfl, by rw [← h3, h1], ?_⟩
    rw [← Ref.decode_sign, decode_encode h2]
    simp only [Value.sign]
    have hx0 : (decode a).rat ≠ 0 := fun h => h0 (by rw [h, Rat.zero_mul])
    rw [Grid.decide_mul_pow_neg, decide_rat_neg ha hx0]

/-- In the normal range the scaled value is representable: if `2^emin ≤ |a · 2^k| ≤ maxFinite`
then `a · 2^k` is representable. -/
theorem representable_scale_of_normal (hf : f.WF) {a : Bits f} (k : Int) (ha : a.isFinite = true)
    (h1 : (2 : Rat) ^ f.emin ≤ ((decode a).rat * 2 ^ k).abs)
    (h2 : ((decode a).rat * 2 ^ k).abs ≤ f.maxFiniteRat) :
    Representable f ((decode a).rat * 2 ^ k) := by
  rw [representable_iff hf]
  refine ⟨?_, h2⟩
  unfold Bits.isFinite at ha
  have hpos : 0 < ((decode a).rat * 2 ^ k).abs := Std.lt_of_lt_of_le (RatPow.two_zpow_pos _) h1
  rw [← onGrid_abs]
  rw [onGrid_iff_natMul hf hpos]
  cases h : decode a with
  | inf _ => rw [h] at ha; simp [Value.isFinite] at ha
  | nan _ _ => rw [h] at ha; simp [Value.isFinite] at ha
  | finite s be m =>
    have hv := decode_valid a
    rw [h] at hv h1
    have F := Value.finite_facts hf hv
    have e : ((Value.finite s be m : Value f).rat * 2 ^ k).abs =
        ((Value.finite s be m : Value f).sig : Rat) * 2 ^ ((Value.finite s be m : Value f).qexp + k) := by
      rw [Ref.rat_eq, Rat.mul_assoc, Rat.mul_assoc, abs_signRat_mul _ (by
        exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.mul_nonneg (RatPow.two_zpow_nonneg _) (RatPow.two_zpow_nonneg _))),
        RatPow.two_zpow_add]
    have h1 : (2 : Rat) ^ f.emin ≤ ((Value.finite s be m : Value f).sig : Rat) *
        2 ^ ((Value.finite s be m : Value f).qexp + k) := e ▸ h1
    refine ⟨(Value.finite s be m : Value f).sig, (Value.finite s be m : Value f).qexp + k, e, F.1, ?_⟩
    -- `2^emin ≤ sig · 2^Q < 2^(Q + p)` gives `Q ≥ emin - (p - 1)`
    have h3 : ((Value.finite s be m : Value f).sig : Rat) * 2 ^ ((Value.finite s be m : Value f).qexp + k)
        < 2 ^ ((Value.finite s be m : Value f).qexp + k + (f.p : Nat)) := (natMul_lt_pow _).mpr F.1
    have h4 := RatPow.two_zpow_lt_iff.mp (Std.lt_of_le_of_lt h1 h3)
    have := fracBits_add_one hf
    unfold Format.minQuantumExp; lia

/-- **Scaling into the normal range is exact**: if `2^emin ≤ |a · 2^k| ≤ maxFinite` then
`scaleB a k` has exactly the value `a · 2^k` and the sign of `a`, and raises no flag except
the denormal-operand flag of `a`. -/
theorem scaleB_exact_of_normal (hf : f.WF) {a : Bits f} (k : Int) (ha : a.isFinite = true)
    (h1 : (2 : Rat) ^ f.emin ≤ ((decode a).rat * 2 ^ k).abs)
    (h2 : ((decode a).rat * 2 ^ k).abs ≤ f.maxFiniteRat) :
    (scaleB f rm a k).2 = denormalFlag f [a] ∧
      (decode (scaleB f rm a k).1).toRat? = some ((decode a).rat * 2 ^ k) ∧
      (scaleB f rm a k).1.sign = a.sign :=
  scaleB_exact hf k ha (representable_scale_of_normal hf k ha h1 h2)

end SSE

/-! ## Scaling commutes with rounding in the normal range -/

theorem _root_.IEEEFloat.Grid.floorLog2_mul_pow {a : Rat} (ha : 0 < a) (k : Int) : floorLog2 (a * 2 ^ k) = floorLog2 a + k := by
  have hak : 0 < a * 2 ^ k := Rat.mul_pos ha (RatPow.two_zpow_pos k)
  obtain ⟨l1, l2⟩ := floorLog2_spec ha
  rw [floorLog2_eq_iff hak]
  constructor
  · rw [RatPow.two_zpow_add]; exact Rat.mul_le_mul_of_nonneg_right l1 (RatPow.two_zpow_nonneg k)
  · rw [show floorLog2 a + k + 1 = (floorLog2 a + 1) + k by lia, RatPow.two_zpow_add]
    exact (mul_pow_lt_iff k).mpr l2

theorem _root_.IEEEFloat.Grid.cellQ_mul_pow {a : Rat} (ha : 0 < a) (k : Int) (h1 : f.emin ≤ floorLog2 a)
    (h2 : f.emin ≤ floorLog2 a + k) : cellQ f (a * 2 ^ k) = cellQ f a + k := by
  unfold cellQ
  rw [floorLog2_mul_pow ha, quantumExp_of_le h1, quantumExp_of_le h2]; lia

/-- In the normal range the rounded magnitude scales with the input. -/
theorem _root_.IEEEFloat.Grid.rmag_mul_pow (rm : RoundingMode) (neg : Bool) {a : Rat} (ha : 0 < a) (k : Int)
    (h1 : f.emin ≤ floorLog2 a) (h2 : f.emin ≤ floorLog2 a + k) :
    rmag f rm neg (a * 2 ^ k) = rmag f rm neg a * 2 ^ k := by
  unfold rmag
  rw [cellQ_mul_pow ha k h1 h2, RatPow.two_zpow_add]
  have e : a * 2 ^ k / (2 ^ cellQ f a * 2 ^ k) = a / 2 ^ cellQ f a := by
    have := RatPow.two_zpow_ne_zero k
    have := RatPow.two_zpow_ne_zero (cellQ f a)
    rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    rw [show a * 2 ^ k * ((2 ^ k)⁻¹ * (2 ^ cellQ f a)⁻¹) = a * (2 ^ k * (2 ^ k)⁻¹) * (2 ^ cellQ f a)⁻¹ by
      grind]
    rw [Rat.mul_inv_cancel _ (RatPow.two_zpow_ne_zero k), Rat.mul_one]
  rw [e, Rat.mul_assoc]

/-- A normal value is never tiny. -/
theorem isTiny_of_normal (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (h : f.emin ≤ floorLog2 q.abs) : isTiny f rm q = false := by
  have ha := abs_pos_of_ne hq
  unfold isTiny
  simp only [abs_eq_ite, decide_eq_false_iff_not, Rat.not_lt]
  obtain ⟨l1, -⟩ := floorLog2_spec ha
  generalize hE : floorLog2 q.abs = E at l1 h
  -- `⌊|q| / 2^(E - fracBits)⌋ ≥ 2^fracBits`
  have hy : ((2 ^ f.fracBits : Nat) : Rat) ≤ q.abs / 2 ^ (E - f.fracBits) := by
    rw [← RatPow.two_zpow_natCast]
    have := two_zpow_le_div (Q := E - f.fracBits) l1
    rwa [show E - (E - (f.fracBits : Int)) = ((f.fracBits : Nat) : Int) by lia] at this
  have hfl : 2 ^ f.fracBits ≤ (q.abs / 2 ^ (E - f.fracBits)).floor.toNat := by
    have : ((2 ^ f.fracBits : Nat) : Int) ≤ (q.abs / 2 ^ (E - f.fracBits)).floor :=
      Rat.le_floor_iff.mpr (by rw [Rat.intCast_natCast]; exact hy)
    lia
  have hmu := floor_toNat_le_roundToInt rm (decide (q < 0)) (q.abs / 2 ^ (E - f.fracBits))
  have : ((2 ^ f.fracBits : Nat) : Rat) ≤
      (roundToInt rm (decide (q < 0)) (q.abs / 2 ^ (E - f.fracBits)) : Rat) := by
    exact_mod_cast (Nat.le_trans hfl hmu)
  have h3 := Rat.mul_le_mul_of_nonneg_right this (RatPow.two_zpow_nonneg (E - f.fracBits))
  rw [← RatPow.two_zpow_natCast, ← RatPow.two_zpow_add, show ((f.fracBits : Nat) : Int) + (E - f.fracBits) = E by
    lia] at h3
  exact Rat.le_trans (RatPow.two_zpow_le_iff.mpr h) h3

/-- **Scaling commutes with rounding** in the normal range: if `|q|` and `|q| · 2^k` are both
at least `2^emin`, and neither `q` nor `q · 2^k` overflows (the rounded magnitude of `|q|`,
and its scaled version, are at most `maxFinite`), then `round (q · 2^k)` raises the same flags
as `round q` and its value is `round q` scaled by `2^k`. -/
theorem round_mul_two_pow (hf : f.WF) (rm : RoundingMode) {q : Rat} (k : Int) (hq : q ≠ 0)
    (h1 : (2 : Rat) ^ f.emin ≤ q.abs) (h2 : (2 : Rat) ^ f.emin ≤ q.abs * 2 ^ k)
    (ho1 : rmag f rm (decide (q < 0)) q.abs ≤ f.maxFiniteRat)
    (ho2 : rmag f rm (decide (q < 0)) q.abs * 2 ^ k ≤ f.maxFiniteRat) :
    (round f rm (q * 2 ^ k)).2 = (round f rm q).2 ∧
      (round f rm (q * 2 ^ k)).1.toRat? = some ((round f rm q).1.rat * 2 ^ k) ∧
      (round f rm (q * 2 ^ k)).1.sign = (round f rm q).1.sign := by
  have ha := abs_pos_of_ne hq
  have hqk : q * 2 ^ k ≠ 0 := fun h => by
    rcases Rat.mul_eq_zero.mp h with h | h
    · exact hq h
    · exact RatPow.two_zpow_ne_zero k h
  have hE1 := le_floorLog2_of_pow_le ha h1
  have hE2 : f.emin ≤ floorLog2 q.abs + k := by
    have := le_floorLog2_of_pow_le (Rat.mul_pos ha (RatPow.two_zpow_pos k)) h2
    rwa [floorLog2_mul_pow ha] at this
  have hs := Grid.decide_mul_pow_neg q k
  have habs := Grid.abs_mul_pow q k
  have hr := rmag_mul_pow (f := f) rm (decide (q < 0)) ha k hE1 hE2
  obtain ⟨be, m, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := (round_cases hf rm hq).2 ho1
  obtain ⟨be', m', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := (round_cases hf rm hqk).2 (by
    rw [hs, habs, hr]; exact ho2)
  rw [hs, habs, hr] at b3 b4 b6
  rw [hs] at b1
  have hT1 := isTiny_of_normal (f := f) rm hq (h := hE1)
  have hT2 := isTiny_of_normal (f := f) rm hqk (h := by rw [habs, floorLog2_mul_pow ha]; exact hE2)
  rw [hT1, Bool.and_false] at a6
  rw [hT2, Bool.and_false] at b6
  refine ⟨Flags.ext' (by rw [a7, b7]) (by rw [a8, b8]) (by rw [a9, b9]) (by rw [a5, b5])
    (by rw [a6, b6]) ?_, ?_, by rw [a1, b1]; rfl⟩
  · rw [a4, b4]
    simp only [ne_eq, decide_eq_decide]
    exact not_congr (mul_pow_inj k)
  · rw [b3]
    unfold Value.rat
    rw [a3]
    simp only [Option.getD_some, Rat.mul_assoc]

end X86Float

