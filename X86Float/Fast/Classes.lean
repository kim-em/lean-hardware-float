/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Cmp

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Fast.infU.eq_1
  have := @IEEEFloat.Fast.isInfU.eq_1
  have := @IEEEFloat.Fast.isQNaNU.eq_1
  have := @IEEEFloat.Fast.isZeroU.eq_1
  trivial
namespace X86Float.Fast
export IEEEFloat.Fast (bexp_ne_of decode_inf finiteInt_shift infU infU_eq isInfU isInfU_eq isNaN_of_inf)
export IEEEFloat.Fast (isQNaNU isQNaNU_eq isQNaN_decode isSubnormal_of_inf isZeroU isZeroU_eq isZero_of_inf roundCore_fin)
export IEEEFloat.Fast (sig_zero sign_decode zero_bits infU.eq_1 isInfU.eq_1 isQNaNU.eq_1 isZeroU.eq_1)
end X86Float.Fast
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.infU.eq_def : type_of% (by have h : ∀ (C : IEEEFloat.Fast.Consts) (s : Bool), @Eq.{1} UInt64 (IEEEFloat.Fast.infU C s) (IEEEFloat.Fast.infU C s) := (by intros; rfl); (conv at h => ext C s; rhs; delta IEEEFloat.Fast.infU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.isInfU.eq_def : type_of% (by have h : ∀ (C : IEEEFloat.Fast.Consts) (u : UInt64), @Eq.{1} Bool (IEEEFloat.Fast.isInfU C u) (IEEEFloat.Fast.isInfU C u) := (by intros; rfl); (conv at h => ext C u; rhs; delta IEEEFloat.Fast.isInfU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.isQNaNU.eq_def : type_of% (by have h : ∀ (C : IEEEFloat.Fast.Consts) (u : UInt64), @Eq.{1} Bool (IEEEFloat.Fast.isQNaNU C u) (IEEEFloat.Fast.isQNaNU C u) := (by intros; rfl); (conv at h => ext C u; rhs; delta IEEEFloat.Fast.isQNaNU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.isZeroU.eq_def : type_of% (by have h : ∀ (C : IEEEFloat.Fast.Consts) (u : UInt64), @Eq.{1} Bool (IEEEFloat.Fast.isZeroU C u) (IEEEFloat.Fast.isZeroU C u) := (by intros; rfl); (conv at h => ext C u; rhs; delta IEEEFloat.Fast.isZeroU); exact @h) := by intros; rfl
-- END GENERATED ALIASES

/-!
The pre-split module `X86Float.Fast.Classes`: the operand classes in
`UInt64` and the exact-result lemmas are architecture-neutral and live in
`IEEEFloat.Fast.Classes`; the `X86Float` names are aliases.
-/

namespace X86Float
namespace Fast

open Ref

section
variable {f : Format}

end

end Fast
end X86Float
