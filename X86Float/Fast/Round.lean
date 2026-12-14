/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Round
public import X86Float.Ref.Correct

@[expose] public section

/-! The pre-split module `X86Float.Fast.Round`: its architecture-neutral content is in `IEEEFloat.Fast.Round`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Fast.rto.eq_1
  have := @IEEEFloat.Fast.rtoAt.eq_1
  trivial
namespace X86Float.Fast
export IEEEFloat.Fast (half_iff log2_c log2_iff roundBits_of_rto roundDiv_compress roundDiv_congr roundDiv_mul_mul roundDiv_ratio)
export IEEEFloat.Fast (roundDiv_requant round_exact round_of_rto round_rto rto rtoAt rtoAt_pos rto_eq)
export IEEEFloat.Fast (rto_even rto_ratio rto_rto scale_eq scale_fst scale_pos_fst scale_ratio scale_snd)
export IEEEFloat.Fast (succ_div_of_even rto.eq_1 rtoAt.eq_1)
end X86Float.Fast
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.rto.eq_def : type_of% (by have h : ∀ (N D : Nat), @Eq.{1} Nat (IEEEFloat.Fast.rto N D) (IEEEFloat.Fast.rto N D) := (by intros; rfl); (conv at h => ext N D; rhs; delta IEEEFloat.Fast.rto); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.rtoAt.eq_def : type_of% (by have h : ∀ (n d : Nat) (s : Int), @Eq.{1} Nat (IEEEFloat.Fast.rtoAt n d s) (IEEEFloat.Fast.rtoAt n d s) := (by intros; rfl); (conv at h => ext n d s; rhs; delta IEEEFloat.Fast.rtoAt); exact @h) := by intros; rfl
-- END GENERATED ALIASES
