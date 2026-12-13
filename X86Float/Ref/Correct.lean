/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Ref.RoundCorrect
public import IEEEFloat.Ref.BasicCorrect
public import X86Float.Ref.Ops

@[expose] public section

/-! The pre-split module `X86Float.Ref.Correct`: its architecture-neutral content is in `IEEEFloat.Ref.RoundCorrect` and `IEEEFloat.Ref.BasicCorrect`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Ref.round.eq_1
  have := @IEEEFloat.Ref.roundBits.eq_1
  have := @IEEEFloat.Ref.roundDiv.eq_1
  have := @IEEEFloat.Ref.roundDiv.eq_2
  have := @IEEEFloat.Ref.roundDiv.eq_3
  have := @IEEEFloat.Ref.roundDiv.eq_4
  have := @IEEEFloat.Ref.roundDiv.eq_5
  have := @IEEEFloat.Ref.roundDiv.eq_6
  have := @IEEEFloat.Value.cls.eq_1
  have := @IEEEFloat.Value.cls.eq_2
  have := @IEEEFloat.Value.cls.eq_3
  have := @IEEEFloat.Value.isInf.eq_1
  have := @IEEEFloat.Value.isInf.eq_2
  have := @IEEEFloat.Value.isInf.eq_def
  have := @IEEEFloat.Value.isNaN.eq_1
  have := @IEEEFloat.Value.isNaN.eq_2
  have := @IEEEFloat.Value.isNaN.eq_def
  have := @IEEEFloat.Value.isZero.eq_1
  have := @IEEEFloat.Value.qexp.eq_1
  have := @IEEEFloat.Value.qexp.eq_2
  have := @IEEEFloat.Value.qexp.eq_def
  have := @IEEEFloat.Value.rat.eq_1
  have := @IEEEFloat.Value.sig.eq_1
  have := @IEEEFloat.Value.sig.eq_2
  have := @IEEEFloat.Value.sig.eq_def
  have := @IEEEFloat.Value.sign.eq_1
  have := @IEEEFloat.Value.sign.eq_2
  have := @IEEEFloat.Value.sign.eq_3
  have := @IEEEFloat.Value.signRat.eq_1
  have := @IEEEFloat.Value.toRat?.eq_1
  have := @IEEEFloat.Value.toRat?.eq_2
  have := @IEEEFloat.Value.toRat?.eq_def
  have := @IEEEFloat.round.eq_1
  have := @IEEEFloat.roundBits.eq_1
  have := @IEEEFloat.roundToInt.eq_1
  have := @IEEEFloat.roundToInt.eq_2
  have := @IEEEFloat.roundToInt.eq_3
  have := @IEEEFloat.roundToInt.eq_4
  have := @IEEEFloat.roundToInt.eq_5
  have := @IEEEFloat.roundToInt.eq_6
  trivial
namespace X86Float.Rat'
export IEEEFloat.Rat' (log2_eq_iff log2_spec num_div_den')
end X86Float.Rat'
namespace X86Float.RatPow
export IEEEFloat.RatPow (div_nonneg' floor_eq_of_bounds floor_natDiv mod_div_lt_one mod_div_nonneg natCast_two_pow natDiv_decomp natLog2_bounds)
export IEEEFloat.RatPow (one_le_two_zpow two_zpow_add two_zpow_le two_zpow_le_iff two_zpow_lt two_zpow_lt_iff two_zpow_natCast two_zpow_ne_zero)
export IEEEFloat.RatPow (two_zpow_pos two_zpow_sub two_zpow_toNat zpow_binade_unique)
end X86Float.RatPow
namespace X86Float.Ref
export IEEEFloat.Ref (cmp_eq cmp_eq_spec decode_sign div_core div_eq_zero_iff' finiteInt_eq floor_sig_pow floor_sig_pow_exact)
export IEEEFloat.Ref (fma_p_zero fma_sum_val half_lt_iff isTiny_eq le_natSqrt log2_eq lt_half_iff natDiv_ge_of_le)
export IEEEFloat.Ref (natDiv_pos pow_shift quot_eq_scale rat_div_rat rat_eq rat_eq_shift rat_eq_sint rat_finite_not)
export IEEEFloat.Ref (rat_lt_iff_shift rat_lt_iff_shift' rat_mul_rat roundBits_eq roundBits_or_zero_eq roundDiv_exact_iff roundDiv_fst roundDiv_fst_cases)
export IEEEFloat.Ref (roundDiv_fst_of_exact roundDiv_snd round_eq scale_den_pos scale_val sig_ne_zero_of_not_isZero signRat_mul_signRat signed_facts)
export IEEEFloat.Ref (sqrtChoose_eq sqrtChoose_fst_ge sqrtPos_eq sqrt_tiny_eq sumExact_val toInt?_eq toInt?_eq_spec truncate_eq)
export IEEEFloat.Ref (truncate_eq_spec truncate_exact_iff round.eq_1 roundBits.eq_1 roundDiv.eq_1 roundDiv.eq_2 roundDiv.eq_3 roundDiv.eq_4)
export IEEEFloat.Ref (roundDiv.eq_5 roundDiv.eq_6)
end X86Float.Ref
namespace X86Float.Value
export IEEEFloat.Value (cls.eq_1 cls.eq_2 cls.eq_3 isInf.eq_1 isInf.eq_2 isInf.eq_def isNaN.eq_1 isNaN.eq_2)
export IEEEFloat.Value (isNaN.eq_def isZero.eq_1 qexp.eq_1 qexp.eq_2 qexp.eq_def rat.eq_1 sig.eq_1 sig.eq_2)
export IEEEFloat.Value (sig.eq_def sign.eq_1 sign.eq_2 sign.eq_3 signRat.eq_1 toRat?.eq_1 toRat?.eq_2 toRat?.eq_def)
end X86Float.Value
namespace X86Float
export IEEEFloat (round.eq_1 roundBits.eq_1 roundToInt.eq_1 roundToInt.eq_2 roundToInt.eq_3 roundToInt.eq_4 roundToInt.eq_5 roundToInt.eq_6)
end X86Float
-- END GENERATED ALIASES

/-!
# Correctness of the reference implementation

The reference implementation (`X86Float.Ref`) computes in exact `Nat`/`Int`
arithmetic; here it is proved equal to the rational specification.
-/

namespace X86Float
namespace Ref
open RatPow

variable {f : Format}

theorem add_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.add f rm a b = Spec.add f rm a b := by
  simp only [Spec.add_eq_legacy]; unfold Ref.add Legacy.add
  cases NaN.propagate [a, b] with
  | some r => rfl
  | none =>
    simp only
    generalize decode a = x
    generalize decode b = y
    cases x <;> cases y <;> simp only [finiteInt_eq, sumExact_val]

theorem sub_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.sub f rm a b = Spec.sub f rm a b := by
  simp only [Spec.sub_eq_legacy]; unfold Ref.sub Legacy.sub
  cases NaN.propagate [a, b] with
  | some r => rfl
  | none =>
    simp only
    generalize decode a = x
    generalize decode b = y
    cases x <;> cases y <;> simp only [finiteInt_eq, sumExact_val, rat_finite_not, Rat.sub_eq_add_neg] <;>
      simp [Value.rat, Value.toRat?]

theorem mul_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.mul f rm a b = Spec.mul f rm a b := by
  simp only [Spec.mul_eq_legacy]; unfold Ref.mul Legacy.mul
  cases NaN.propagate [a, b] with
  | some r => rfl
  | none =>
    simp only
    rw [← decode_sign a, ← decode_sign b]
    generalize decode a = x
    generalize decode b = y
    cases x <;> cases y <;> simp only [roundBits_or_zero_eq, rat_mul_rat]

theorem propagate_none {ops : List (Bits f)} (h : NaN.propagate ops = none) :
    ∀ x ∈ ops, x.isNaN = false := by
  unfold NaN.propagate at h
  split at h
  · rename_i hf
    intro x hx
    have := List.find?_eq_none.mp hf x hx
    simpa using this
  · cases h

theorem div_eq (f : Format) (rm : RoundingMode) (a b : Bits f) :
    Ref.div f rm a b = Spec.div f rm a b := by
  simp only [Spec.div_eq_legacy]; unfold Ref.div Legacy.div
  cases hp : NaN.propagate [a, b] with
  | some r => rfl
  | none =>
    have hb : (decode b).isNaN = false := propagate_none hp b (by simp)
    simp only
    rw [← decode_sign a, ← decode_sign b]
    generalize decode a = x at *
    generalize decode b = y at *
    cases y with
    | nan => simp [Value.isNaN] at hb
    | inf => cases x <;> rfl
    | finite s be m =>
      cases x <;> simp only
      all_goals
        split
        · rfl
        · rename_i hz
          rw [div_core f rm _ _ (sig_ne_zero_of_not_isZero (by simpa using hz))]
end Ref
end X86Float

namespace X86Float
namespace Ref
open RatPow

variable {f : Format}

theorem convert_eq (src dst : Format) (rm : RoundingMode) (a : Bits src) :
    Ref.convert src dst rm a = Spec.convert src dst rm a := by
  simp only [Spec.convert_eq_legacy]; unfold Ref.convert Legacy.convert
  generalize decode a = x
  cases x with
  | nan => rfl
  | inf => rfl
  | finite s be m => simp only [roundBits_or_zero_eq, ← rat_eq]

theorem ofInt_eq (f : Format) (rm : RoundingMode) (n : Int) :
    Ref.ofInt f rm n = Spec.ofInt f rm n := by
  simp only [Spec.ofInt_eq_legacy]; unfold Ref.ofInt Legacy.ofInt
  rw [finiteInt_eq, Rat.zpow_zero, Rat.mul_one]

theorem fma_eq (f : Format) (rm : RoundingMode) (x y z : Bits f) :
    Ref.fma f rm x y z = Spec.fma f rm x y z := by
  simp only [Spec.fma_eq_legacy]; unfold Ref.fma Legacy.fma
  generalize decode x = vx
  generalize decode y = vy
  generalize decode z = vz
  cases NaN.propagate [x, y, z] with
  | some r => rfl
  | none =>
    simp only [finiteInt_eq, fma_sum_val, fma_p_zero]

theorem cvtt_eq (f : Format) (w : Nat) (a : Bits f) : Ref.cvtt f w a = Spec.cvtt f w a := by
  simp only [Spec.cvtt_eq_legacy]; unfold Ref.cvtt Legacy.cvtt
  rw [toInt?_eq]
  cases h : Spec.toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => rfl
  | some t =>
    simp only
    have ht : t = Spec.truncate f (decode a) := by
      unfold Spec.toInt? at h
      split at h
      · simp only at h; split at h
        · cases h; rfl
        · cases h
      · cases h
    subst ht
    congr
    have := truncate_exact_iff f (decode a)
    cases hb : (0 ≤ (decode a).qexp || (decode a).sig % 2 ^ (-(decode a).qexp).toNat = 0) <;>
      rw [hb] at this <;> simp_all

end Ref
end X86Float

namespace X86Float
namespace Ref
open RatPow

variable {f : Format}

theorem ucomi_eq (f : Format) (a b : Bits f) : Ref.ucomi f a b = Spec.ucomi f a b := by
  unfold Ref.ucomi Spec.ucomi; rw [cmp_eq]

theorem comi_eq (f : Format) (a b : Bits f) : Ref.comi f a b = Spec.comi f a b := by
  unfold Ref.comi Spec.comi; rw [cmp_eq]

theorem min_eq (f : Format) (a b : Bits f) : Ref.min f a b = Spec.min f a b := by
  unfold Ref.min Spec.min; rw [cmp_eq]

theorem max_eq (f : Format) (a b : Bits f) : Ref.max f a b = Spec.max f a b := by
  unfold Ref.max Spec.max; rw [cmp_eq]

end Ref
end X86Float

namespace X86Float
namespace Ref
open RatPow

variable {f : Format}

theorem sqrt_eq (f : Format) (rm : RoundingMode) (a : Bits f) :
    Ref.sqrt f rm a = Spec.sqrt f rm a := by
  simp only [Spec.sqrt_eq_legacy]; unfold Ref.sqrt Legacy.sqrt
  cases hp : NaN.propagate [a] with
  | some r => rfl
  | none =>
    have ha : (decode a).isNaN = false := propagate_none hp a (by simp)
    simp only
    generalize decode a = x at *
    rcases x with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩
    · simp only
      split
      · rfl
      · rename_i hz
        cases s
        · have hsig := sig_ne_zero_of_not_isZero (f := f) (s := false) (be := be) (m := m)
            (by simpa using hz)
          simp only [Value.sign, Bool.false_eq_true, ite_false]
          rw [sqrtPos_eq f rm _ _ (Nat.pos_of_ne_zero hsig), rat_eq]
          simp [Value.sign, Value.signRat]
        · rfl
    · rfl
    · rfl
    · simp [Value.isNaN] at ha

end Ref
end X86Float

/-! ## Function-level equalities (for `@[csimp]`) -/

namespace X86Float
namespace Ref

theorem add_eq_spec : @Ref.add = @Spec.add := by funext f rm a b; exact add_eq f rm a b
theorem sub_eq_spec : @Ref.sub = @Spec.sub := by funext f rm a b; exact sub_eq f rm a b
theorem mul_eq_spec : @Ref.mul = @Spec.mul := by funext f rm a b; exact mul_eq f rm a b
theorem div_eq_spec : @Ref.div = @Spec.div := by funext f rm a b; exact div_eq f rm a b
theorem sqrt_eq_spec : @Ref.sqrt = @Spec.sqrt := by funext f rm a; exact sqrt_eq f rm a
theorem fma_eq_spec : @Ref.fma = @Spec.fma := by funext f rm x y z; exact fma_eq f rm x y z
theorem convert_eq_spec : @Ref.convert = @Spec.convert := by
  funext src dst rm a; exact convert_eq src dst rm a
theorem ofInt_eq_spec : @Ref.ofInt = @Spec.ofInt := by funext f rm n; exact ofInt_eq f rm n
theorem cvtt_eq_spec : @Ref.cvtt = @Spec.cvtt := by funext f w a; exact cvtt_eq f w a
theorem ucomi_eq_spec : @Ref.ucomi = @Spec.ucomi := by funext f a b; exact ucomi_eq f a b
theorem comi_eq_spec : @Ref.comi = @Spec.comi := by funext f a b; exact comi_eq f a b
theorem min_eq_spec : @Ref.min = @Spec.min := by funext f a b; exact min_eq f a b
theorem max_eq_spec : @Ref.max = @Spec.max := by funext f a b; exact max_eq f a b

end Ref
end X86Float
