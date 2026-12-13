/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Format

@[expose] public section

/-! The pre-split module `X86Float.Format`: its architecture-neutral content is in `IEEEFloat.Format`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Format.bias.eq_1
  have := @IEEEFloat.Format.emax.eq_1
  have := @IEEEFloat.Format.emin.eq_1
  have := @IEEEFloat.Format.maxBExp.eq_1
  have := @IEEEFloat.Format.width.eq_1
  have := @IEEEFloat.Format.WF.eq_1
  have := @IEEEFloat.Format.bfloat16.eq_1
  have := @IEEEFloat.Format.binary128.eq_1
  have := @IEEEFloat.Format.binary16.eq_1
  have := @IEEEFloat.Format.binary32.eq_1
  have := @IEEEFloat.Format.binary64.eq_1
  have := @IEEEFloat.Format.casesOn.eq_1.{0}
  have := @IEEEFloat.Format.ctorIdx.eq_1
  have := @IEEEFloat.Format.e.eq_1
  have := @IEEEFloat.Format.fracBits.eq_1
  have := @IEEEFloat.Format.instDecidableWF.eq_1
  have := @IEEEFloat.Format.mk.noConfusion.eq_1.{0}
  have := @IEEEFloat.Format.noConfusion.eq_1.{0}
  have := @IEEEFloat.Format.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Format.p.eq_1
  have := @IEEEFloat.Format.recOn.eq_1.{0}
  have := @IEEEFloat.Format.tiny33.eq_1
  have := @IEEEFloat.instDecidableEqFormat.eq_1
  have := @IEEEFloat.instDecidableEqFormat.decEq.eq_1
  have := @IEEEFloat.instInhabitedFormat.eq_1
  have := @IEEEFloat.instInhabitedFormat.default.eq_1
  have := @IEEEFloat.instReprFormat.eq_1
  trivial
namespace X86Float
export IEEEFloat (Format instDecidableEqFormat instInhabitedFormat instReprFormat instDecidableEqFormat.eq_1 instInhabitedFormat.eq_1 instReprFormat.eq_1)
end X86Float
namespace X86Float.Format
export IEEEFloat.Format (WF bfloat16 bfloat16_wf bfloat16_width bias binary128 binary128_wf binary16)
export IEEEFloat.Format (binary16_wf binary16_width binary32 binary32_wf binary32_width binary64 binary64_wf binary64_width)
export IEEEFloat.Format (casesOn ctorIdx e emax emin fracBits instDecidableWF maxBExp)
export IEEEFloat.Format (mk noConfusion noConfusionType p rec recOn tiny33 tiny33_wf)
export IEEEFloat.Format (width bias.eq_1 emax.eq_1 emin.eq_1 maxBExp.eq_1 width.eq_1 WF.eq_1 bfloat16.eq_1)
export IEEEFloat.Format (binary128.eq_1 binary16.eq_1 binary32.eq_1 binary64.eq_1 casesOn.eq_1 ctorIdx.eq_1 e.eq_1 fracBits.eq_1)
export IEEEFloat.Format (instDecidableWF.eq_1 noConfusion.eq_1 noConfusionType.eq_1 p.eq_1 recOn.eq_1 tiny33.eq_1)
end X86Float.Format
namespace X86Float.Format.mk
export IEEEFloat.Format.mk (inj injEq noConfusion sizeOf_spec noConfusion.eq_1)
end X86Float.Format.mk
namespace X86Float.instDecidableEqFormat
export IEEEFloat.instDecidableEqFormat (decEq decEq.eq_1)
end X86Float.instDecidableEqFormat
namespace X86Float.instInhabitedFormat
export IEEEFloat.instInhabitedFormat (default default.eq_1)
end X86Float.instInhabitedFormat
namespace X86Float.instReprFormat
export IEEEFloat.instReprFormat (repr)
end X86Float.instReprFormat
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Format.WF.eq_def : type_of% @IEEEFloat.Format.WF.eq_1 := @IEEEFloat.Format.WF.eq_1
theorem X86Float.Format.bfloat16.eq_def : type_of% @IEEEFloat.Format.bfloat16.eq_1 := @IEEEFloat.Format.bfloat16.eq_1
theorem X86Float.Format.bias.eq_def : type_of% @IEEEFloat.Format.bias.eq_1 := @IEEEFloat.Format.bias.eq_1
theorem X86Float.Format.binary128.eq_def : type_of% @IEEEFloat.Format.binary128.eq_1 := @IEEEFloat.Format.binary128.eq_1
theorem X86Float.Format.binary16.eq_def : type_of% @IEEEFloat.Format.binary16.eq_1 := @IEEEFloat.Format.binary16.eq_1
theorem X86Float.Format.binary32.eq_def : type_of% @IEEEFloat.Format.binary32.eq_1 := @IEEEFloat.Format.binary32.eq_1
theorem X86Float.Format.binary64.eq_def : type_of% @IEEEFloat.Format.binary64.eq_1 := @IEEEFloat.Format.binary64.eq_1
theorem X86Float.Format.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Format.casesOn.eq_1.{u_1} := @IEEEFloat.Format.casesOn.eq_1.{u_1}
theorem X86Float.Format.e.eq_def : type_of% @IEEEFloat.Format.e.eq_1 := @IEEEFloat.Format.e.eq_1
theorem X86Float.Format.emax.eq_def : type_of% @IEEEFloat.Format.emax.eq_1 := @IEEEFloat.Format.emax.eq_1
theorem X86Float.Format.emin.eq_def : type_of% @IEEEFloat.Format.emin.eq_1 := @IEEEFloat.Format.emin.eq_1
theorem X86Float.Format.fracBits.eq_def : type_of% @IEEEFloat.Format.fracBits.eq_1 := @IEEEFloat.Format.fracBits.eq_1
theorem X86Float.Format.instDecidableWF.eq_def : type_of% @IEEEFloat.Format.instDecidableWF.eq_1 := @IEEEFloat.Format.instDecidableWF.eq_1
theorem X86Float.Format.maxBExp.eq_def : type_of% @IEEEFloat.Format.maxBExp.eq_1 := @IEEEFloat.Format.maxBExp.eq_1
theorem X86Float.Format.mk.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Format.mk.noConfusion.eq_1.{u_1} := @IEEEFloat.Format.mk.noConfusion.eq_1.{u_1}
theorem X86Float.Format.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Format.noConfusion.eq_1.{u_1} := @IEEEFloat.Format.noConfusion.eq_1.{u_1}
theorem X86Float.Format.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Format.noConfusionType.eq_1.{u_1} := @IEEEFloat.Format.noConfusionType.eq_1.{u_1}
theorem X86Float.Format.p.eq_def : type_of% @IEEEFloat.Format.p.eq_1 := @IEEEFloat.Format.p.eq_1
theorem X86Float.Format.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Format.recOn.eq_1.{u_1} := @IEEEFloat.Format.recOn.eq_1.{u_1}
theorem X86Float.Format.tiny33.eq_def : type_of% @IEEEFloat.Format.tiny33.eq_1 := @IEEEFloat.Format.tiny33.eq_1
theorem X86Float.Format.width.eq_def : type_of% @IEEEFloat.Format.width.eq_1 := @IEEEFloat.Format.width.eq_1
theorem X86Float.instDecidableEqFormat.eq_def : type_of% @IEEEFloat.instDecidableEqFormat.eq_1 := @IEEEFloat.instDecidableEqFormat.eq_1
theorem X86Float.instInhabitedFormat.eq_def : type_of% @IEEEFloat.instInhabitedFormat.eq_1 := @IEEEFloat.instInhabitedFormat.eq_1
theorem X86Float.instInhabitedFormat.default.eq_def : type_of% @IEEEFloat.instInhabitedFormat.default.eq_1 := @IEEEFloat.instInhabitedFormat.default.eq_1
theorem X86Float.instReprFormat.eq_def : type_of% @IEEEFloat.instReprFormat.eq_1 := @IEEEFloat.instReprFormat.eq_1
set_option linter.unusedVariables false in theorem X86Float.Format.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Format.ctorIdx b_0) (nat_lit 0) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.instDecidableEqFormat.decEq.eq_def : ∀ (b_0 b_1 : IEEEFloat.Format),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Format b_0 b_1)) (IEEEFloat.instDecidableEqFormat.decEq b_0 b_1)     (IEEEFloat.instDecidableEqFormat.decEq.match_1.{1}       (fun (b_2 b_3 : IEEEFloat.Format) => Decidable (@Eq.{1} IEEEFloat.Format b_2 b_3)) b_0 b_1       fun (b_2 b_3 b_4 b_5 : Nat) =>       @dite.{1} (Decidable (@Eq.{1} IEEEFloat.Format (IEEEFloat.Format.mk b_2 b_3) (IEEEFloat.Format.mk b_4 b_5)))         (@Eq.{1} Nat b_2 b_4) (instDecidableEqNat b_2 b_4)         (fun (b_6 : @Eq.{1} Nat b_2 b_4) =>           @Eq.ndrec.{1, 1} Nat b_2             (fun (b_7 : Nat) =>               Decidable (@Eq.{1} IEEEFloat.Format (IEEEFloat.Format.mk b_2 b_3) (IEEEFloat.Format.mk b_7 b_5)))             (@dite.{1}               (Decidable (@Eq.{1} IEEEFloat.Format (IEEEFloat.Format.mk b_2 b_3) (IEEEFloat.Format.mk b_2 b_5)))               (@Eq.{1} Nat b_3 b_5) (instDecidableEqNat b_3 b_5)               (fun (b_7 : @Eq.{1} Nat b_3 b_5) =>                 @Eq.ndrec.{1, 1} Nat b_3                   (fun (b_8 : Nat) =>                     Decidable (@Eq.{1} IEEEFloat.Format (IEEEFloat.Format.mk b_2 b_3) (IEEEFloat.Format.mk b_2 b_8)))                   (@Decidable.isTrue                     (@Eq.{1} IEEEFloat.Format (IEEEFloat.Format.mk b_2 b_3) (IEEEFloat.Format.mk b_2 b_3))                     (IEEEFloat.instDecidableEqFormat.decEq._proof_1 b_2 b_3))                   b_5 b_7)               fun (b_7 : Not (@Eq.{1} Nat b_3 b_5)) =>               @Decidable.isFalse (@Eq.{1} IEEEFloat.Format (IEEEFloat.Format.mk b_2 b_3) (IEEEFloat.Format.mk b_2 b_5))                 (IEEEFloat.instDecidableEqFormat.decEq._proof_3 b_2 b_3 b_5 b_7))             b_4 b_6)         fun (b_6 : Not (@Eq.{1} Nat b_2 b_4)) =>         @Decidable.isFalse (@Eq.{1} IEEEFloat.Format (IEEEFloat.Format.mk b_2 b_3) (IEEEFloat.Format.mk b_4 b_5))           (IEEEFloat.instDecidableEqFormat.decEq._proof_4 b_2 b_3 b_4 b_5 b_6)) := by intros; rfl
-- END GENERATED ALIASES
