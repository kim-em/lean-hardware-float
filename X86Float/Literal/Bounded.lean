/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Bounded
public import X86Float.Literal.Parse
public import X86Float.Literal.Clinger

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Parse.readCore.eq_1
  have := @IEEEFloat.DLit.casesOn.eq_1.{0}
  have := @IEEEFloat.DLit.ctorIdx.eq_1
  have := @IEEEFloat.DLit.digits.eq_1
  have := @IEEEFloat.DLit.exp.eq_1
  have := @IEEEFloat.DLit.kind.eq_1
  have := @IEEEFloat.DLit.mk.noConfusion.eq_1.{0}
  have := @IEEEFloat.DLit.noConfusion.eq_1.{0}
  have := @IEEEFloat.DLit.noConfusionType.eq_1.{0}
  have := @IEEEFloat.DLit.recOn.eq_1.{0}
  have := @IEEEFloat.DLit.toLiteral.eq_1
  have := @IEEEFloat.DLit.type.eq_1
  have := @IEEEFloat.Grammar.Kind.base.eq_1
  have := @IEEEFloat.Grammar.Kind.base.eq_2
  have := @IEEEFloat.LitConv.DLit.toBits.eq_1
  have := @IEEEFloat.LitConv.decDigits.eq_1
  have := @IEEEFloat.LitConv.hexDigits.eq_1
  have := @IEEEFloat.LitConv.lowExp.eq_1
  have := @IEEEFloat.LitConv.stripZeros.eq_1
  have := @IEEEFloat.Parse.charsDs.eq_1
  have := @IEEEFloat.Parse.coreDs.eq_1
  have := @IEEEFloat.Parse.decimalDs.eq_1
  have := @IEEEFloat.Parse.hexDs.eq_1
  have := @IEEEFloat.Parse.scanBodyDs.eq_1
  have := @IEEEFloat.instInhabitedDLit.eq_1
  have := @IEEEFloat.instInhabitedDLit.default.eq_1
  have := @IEEEFloat.instReprDLit.eq_1
  have := @IEEEFloat.parseCFloatDs.eq_1
  have := @IEEEFloat.parseSignedDs.eq_1
  trivial
namespace X86Float
export IEEEFloat (DLit instInhabitedDLit instReprDLit parseCFloatDs parseCFloat_eq_ds parseSignedDs parseSigned_eq_ds instInhabitedDLit.eq_1)
export IEEEFloat (instReprDLit.eq_1 parseCFloatDs.eq_1 parseSignedDs.eq_1)
end X86Float
namespace X86Float.DLit
export IEEEFloat.DLit (casesOn ctorIdx digits exp kind mk noConfusion noConfusionType)
export IEEEFloat.DLit (rec recOn toLiteral type casesOn.eq_1 ctorIdx.eq_1 digits.eq_1 exp.eq_1)
export IEEEFloat.DLit (kind.eq_1 noConfusion.eq_1 noConfusionType.eq_1 recOn.eq_1 toLiteral.eq_1 type.eq_1)
end X86Float.DLit
namespace X86Float.DLit.mk
export IEEEFloat.DLit.mk (inj injEq noConfusion sizeOf_spec noConfusion.eq_1)
end X86Float.DLit.mk
namespace X86Float.Grammar.Kind
export IEEEFloat.Grammar.Kind (base base.eq_1 base.eq_2)
end X86Float.Grammar.Kind
namespace X86Float.LitConv.DLit
export IEEEFloat.LitConv.DLit (toBits toBits.eq_1)
end X86Float.LitConv.DLit
namespace X86Float.LitConv
export IEEEFloat.LitConv (decDigits decDigits_eq dec_lower dec_tiny hexDigits hexDigits_eq lowExp numeral_cons)
export IEEEFloat.LitConv (numeral_div_mod numeral_eq_zero_iff numeral_lt numeral_stripZeros numeral_take_drop ofHex_drop_zeros ofHex_fold pow_le_numeral)
export IEEEFloat.LitConv (round_eq_of_nat_cell stripZeros stripZeros_head ten_pow_ne_zero two_zpow_lowExp_le decDigits.eq_1 hexDigits.eq_1 lowExp.eq_1)
export IEEEFloat.LitConv (stripZeros.eq_1)
end X86Float.LitConv
namespace X86Float.Parse
export IEEEFloat.Parse (charsDs chars_eq_ds coreDs core_eq_ds decimalDs decimal_eq_ds hexDs hex_eq_ds)
export IEEEFloat.Parse (readCore scanBodyDs scanBody_eq_ds readCore.eq_1 charsDs.eq_1 coreDs.eq_1 decimalDs.eq_1 hexDs.eq_1)
export IEEEFloat.Parse (scanBodyDs.eq_1)
end X86Float.Parse
namespace X86Float.instInhabitedDLit
export IEEEFloat.instInhabitedDLit (default default.eq_1)
end X86Float.instInhabitedDLit
namespace X86Float.instReprDLit
export IEEEFloat.instReprDLit (repr)
end X86Float.instReprDLit
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.DLit.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.DLit.casesOn.eq_1.{u_1} := @IEEEFloat.DLit.casesOn.eq_1.{u_1}
theorem X86Float.DLit.digits.eq_def : type_of% @IEEEFloat.DLit.digits.eq_1 := @IEEEFloat.DLit.digits.eq_1
theorem X86Float.DLit.exp.eq_def : type_of% @IEEEFloat.DLit.exp.eq_1 := @IEEEFloat.DLit.exp.eq_1
theorem X86Float.DLit.kind.eq_def : type_of% @IEEEFloat.DLit.kind.eq_1 := @IEEEFloat.DLit.kind.eq_1
theorem X86Float.DLit.mk.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.DLit.mk.noConfusion.eq_1.{u_1} := @IEEEFloat.DLit.mk.noConfusion.eq_1.{u_1}
theorem X86Float.DLit.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.DLit.noConfusion.eq_1.{u_1} := @IEEEFloat.DLit.noConfusion.eq_1.{u_1}
theorem X86Float.DLit.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.DLit.noConfusionType.eq_1.{u_1} := @IEEEFloat.DLit.noConfusionType.eq_1.{u_1}
theorem X86Float.DLit.recOn.eq_def.{u_1} : type_of% @IEEEFloat.DLit.recOn.eq_1.{u_1} := @IEEEFloat.DLit.recOn.eq_1.{u_1}
theorem X86Float.DLit.toLiteral.eq_def : type_of% @IEEEFloat.DLit.toLiteral.eq_1 := @IEEEFloat.DLit.toLiteral.eq_1
theorem X86Float.DLit.type.eq_def : type_of% @IEEEFloat.DLit.type.eq_1 := @IEEEFloat.DLit.type.eq_1
theorem X86Float.LitConv.DLit.toBits.eq_def : type_of% @IEEEFloat.LitConv.DLit.toBits.eq_1 := @IEEEFloat.LitConv.DLit.toBits.eq_1
theorem X86Float.LitConv.decDigits.eq_def : type_of% @IEEEFloat.LitConv.decDigits.eq_1 := @IEEEFloat.LitConv.decDigits.eq_1
theorem X86Float.LitConv.hexDigits.eq_def : type_of% @IEEEFloat.LitConv.hexDigits.eq_1 := @IEEEFloat.LitConv.hexDigits.eq_1
theorem X86Float.LitConv.lowExp.eq_def : type_of% @IEEEFloat.LitConv.lowExp.eq_1 := @IEEEFloat.LitConv.lowExp.eq_1
theorem X86Float.LitConv.stripZeros.eq_def : type_of% @IEEEFloat.LitConv.stripZeros.eq_1 := @IEEEFloat.LitConv.stripZeros.eq_1
theorem X86Float.Parse.charsDs.eq_def : type_of% @IEEEFloat.Parse.charsDs.eq_1 := @IEEEFloat.Parse.charsDs.eq_1
theorem X86Float.Parse.coreDs.eq_def : type_of% @IEEEFloat.Parse.coreDs.eq_1 := @IEEEFloat.Parse.coreDs.eq_1
theorem X86Float.Parse.decimalDs.eq_def : type_of% @IEEEFloat.Parse.decimalDs.eq_1 := @IEEEFloat.Parse.decimalDs.eq_1
theorem X86Float.Parse.hexDs.eq_def : type_of% @IEEEFloat.Parse.hexDs.eq_1 := @IEEEFloat.Parse.hexDs.eq_1
theorem X86Float.Parse.readCore.eq_def : type_of% @IEEEFloat.Parse.readCore.eq_1 := @IEEEFloat.Parse.readCore.eq_1
theorem X86Float.Parse.scanBodyDs.eq_def : type_of% @IEEEFloat.Parse.scanBodyDs.eq_1 := @IEEEFloat.Parse.scanBodyDs.eq_1
theorem X86Float.instInhabitedDLit.eq_def : type_of% @IEEEFloat.instInhabitedDLit.eq_1 := @IEEEFloat.instInhabitedDLit.eq_1
theorem X86Float.instInhabitedDLit.default.eq_def : type_of% @IEEEFloat.instInhabitedDLit.default.eq_1 := @IEEEFloat.instInhabitedDLit.default.eq_1
theorem X86Float.instReprDLit.eq_def : type_of% @IEEEFloat.instReprDLit.eq_1 := @IEEEFloat.instReprDLit.eq_1
theorem X86Float.parseCFloatDs.eq_def : type_of% @IEEEFloat.parseCFloatDs.eq_1 := @IEEEFloat.parseCFloatDs.eq_1
theorem X86Float.parseSignedDs.eq_def : type_of% @IEEEFloat.parseSignedDs.eq_1 := @IEEEFloat.parseSignedDs.eq_1
set_option linter.unusedVariables false in theorem X86Float.DLit.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.DLit), @Eq.{1} Nat (IEEEFloat.DLit.ctorIdx b_0) (nat_lit 0) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Grammar.Kind.base.eq_def : ∀ (b_0 : IEEEFloat.Grammar.Kind),   @Eq.{1} Nat (IEEEFloat.Grammar.Kind.base b_0)     (IEEEFloat.Grammar.Kind.base.match_1.{1} (fun (b_1 : IEEEFloat.Grammar.Kind) => Nat) b_0       (fun (b_1 : Unit) => @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) fun (b_1 : Unit) =>       @OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))) := by intros; rfl
-- END GENERATED ALIASES

/-! The pre-split module `X86Float.Literal.Bounded`: the bounded scan-and-convert is architecture-neutral and lives in `IEEEFloat.Literal.Bounded`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

/-! ## The Clinger fast path in the bounded scan

The core `LitConv.DLit.toBits` and `Literal.parseToBits` were compiled
before `X86Float/Literal/Clinger.lean`, so they finish a decimal with
`ofDecimalImpl`.  These copies are compiled after its `@[csimp]` lemma and
finish with `ofDecimalFast`; the x86 string parsers
(`X86Float/Literal/API.lean`) call `DLit.toBitsFast`, and the `@[csimp]`
lemmas below route code compiled after this file the same way. -/

namespace X86Float.LitConv

/-- `IEEEFloat.LitConv.DLit.toBits` finishing a decimal with the Clinger
fast path. -/
def DLit.toBitsFast (f : Format) (rm : RoundingMode) (l : DLit) : Bits f × Flags :=
  IEEEFloat.LitConv.DLit.toBitsWith ofDecimalFast f rm l

theorem DLit.toBitsFast_eq (f : Format) (rm : RoundingMode) (l : DLit) :
    DLit.toBitsFast f rm l = IEEEFloat.LitConv.DLit.toBits f rm l :=
  IEEEFloat.LitConv.DLit.toBitsWith_eq (fun f rm m e => ofDecimalFast_eq f rm m e) f rm l

@[csimp] theorem DLit.toBits_eq_toBitsFast :
    @IEEEFloat.LitConv.DLit.toBits = @DLit.toBitsFast := by
  funext f rm l; exact (DLit.toBitsFast_eq f rm l).symm

/-- `IEEEFloat.Literal.parseToBits` with bounded work and the Clinger fast
path. -/
def parseToBitsFast (f : Format) (rm : RoundingMode) (s : String) :
    Except ParseError (Bits f × Flags) := do
  let l ← parseCFloatDs s
  pure (DLit.toBitsFast f rm l)

@[csimp] theorem parseToBits_eq_fast :
    @IEEEFloat.Literal.parseToBits = @parseToBitsFast := by
  funext f rm s
  rw [IEEEFloat.Literal.parseToBits_eq_impl]
  unfold IEEEFloat.Literal.parseToBitsImpl parseToBitsFast
  simp only [DLit.toBitsFast_eq]

end X86Float.LitConv
