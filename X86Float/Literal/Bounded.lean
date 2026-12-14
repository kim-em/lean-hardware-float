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
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.DLit.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.DLit → Sort u_1} (t : IEEEFloat.DLit)   (mk :     (b_2 : IEEEFloat.Grammar.Kind) →       (b_3 : List.{0} Char) → (b_4 : Int) → (b_5 : IEEEFloat.CType) → motive (IEEEFloat.DLit.mk b_2 b_3 b_4 b_5)),   @Eq.{u_1} (motive t) (@IEEEFloat.DLit.casesOn.{u_1} motive t mk) (@IEEEFloat.DLit.casesOn.{u_1} motive t mk) := (by intros; rfl); (conv at h => ext motive t mk; rhs; delta IEEEFloat.DLit.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.DLit.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.DLit), @Eq.{1} Nat (IEEEFloat.DLit.ctorIdx x) (IEEEFloat.DLit.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.DLit.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.DLit.digits.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.DLit), @Eq.{1} (List.{0} Char) (IEEEFloat.DLit.digits self) (IEEEFloat.DLit.digits self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.DLit.digits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.DLit.exp.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.DLit), @Eq.{1} Int (IEEEFloat.DLit.exp self) (IEEEFloat.DLit.exp self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.DLit.exp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.DLit.kind.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.DLit), @Eq.{1} IEEEFloat.Grammar.Kind (IEEEFloat.DLit.kind self) (IEEEFloat.DLit.kind self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.DLit.kind); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.DLit.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {kind : IEEEFloat.Grammar.Kind} {digits : List.{0} Char} {exp : Int} {type : IEEEFloat.CType}   {kind' : IEEEFloat.Grammar.Kind} {digits' : List.{0} Char} {exp' : Int} {type' : IEEEFloat.CType}   (eq : @Eq.{1} IEEEFloat.DLit (IEEEFloat.DLit.mk kind digits exp type) (IEEEFloat.DLit.mk kind' digits' exp' type'))   (k :     @Eq.{1} IEEEFloat.Grammar.Kind kind kind' →       @Eq.{1} (List.{0} Char) digits digits' → @Eq.{1} Int exp exp' → @Eq.{1} IEEEFloat.CType type type' → P),   @Eq.{u_1} P (@IEEEFloat.DLit.mk.noConfusion.{u_1} P kind digits exp type kind' digits' exp' type' eq k)     (@IEEEFloat.DLit.mk.noConfusion.{u_1} P kind digits exp type kind' digits' exp' type' eq k) := (by intros; rfl); (conv at h => ext P kind digits exp type kind' digits' exp' type' eq k; rhs; delta IEEEFloat.DLit.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.DLit.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {t t' : IEEEFloat.DLit} (eq : @Eq.{1} IEEEFloat.DLit t t'),   @Eq.{u_1} (IEEEFloat.DLit.noConfusionType.{u_1} P t t') (@IEEEFloat.DLit.noConfusion.{u_1} P t t' eq)     (@IEEEFloat.DLit.noConfusion.{u_1} P t t' eq) := (by intros; rfl); (conv at h => ext P t t' eq; rhs; delta IEEEFloat.DLit.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.DLit.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (t t' : IEEEFloat.DLit),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.DLit.noConfusionType.{u_1} P t t') (IEEEFloat.DLit.noConfusionType.{u_1} P t t') := (by intros; rfl); (conv at h => ext P t t'; rhs; delta IEEEFloat.DLit.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.DLit.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.DLit → Sort u_1} (t : IEEEFloat.DLit)   (mk :     (b_2 : IEEEFloat.Grammar.Kind) →       (b_3 : List.{0} Char) → (b_4 : Int) → (b_5 : IEEEFloat.CType) → motive (IEEEFloat.DLit.mk b_2 b_3 b_4 b_5)),   @Eq.{u_1} (motive t) (@IEEEFloat.DLit.recOn.{u_1} motive t mk) (@IEEEFloat.DLit.recOn.{u_1} motive t mk) := (by intros; rfl); (conv at h => ext motive t mk; rhs; delta IEEEFloat.DLit.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.DLit.toLiteral.eq_def : type_of% (by have h : ∀ (l : IEEEFloat.DLit), @Eq.{1} IEEEFloat.Literal (IEEEFloat.DLit.toLiteral l) (IEEEFloat.DLit.toLiteral l) := (by intros; rfl); (conv at h => ext l; rhs; delta IEEEFloat.DLit.toLiteral); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.DLit.type.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.DLit), @Eq.{1} IEEEFloat.CType (IEEEFloat.DLit.type self) (IEEEFloat.DLit.type self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.DLit.type); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.Kind.base.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Grammar.Kind), @Eq.{1} Nat (IEEEFloat.Grammar.Kind.base b_0) (IEEEFloat.Grammar.Kind.base b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Grammar.Kind.base); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.DLit.toBits.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (l : IEEEFloat.DLit),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits f) IEEEFloat.Flags) (IEEEFloat.LitConv.DLit.toBits f rm l)     (IEEEFloat.LitConv.DLit.toBits f rm l) := (by intros; rfl); (conv at h => ext f rm l; rhs; delta IEEEFloat.LitConv.DLit.toBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.decDigits.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (ds : List.{0} Char) (e : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits f) IEEEFloat.Flags) (IEEEFloat.LitConv.decDigits f rm ds e)     (IEEEFloat.LitConv.decDigits f rm ds e) := (by intros; rfl); (conv at h => ext f rm ds e; rhs; delta IEEEFloat.LitConv.decDigits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.hexDigits.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (ds : List.{0} Char) (e : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits f) IEEEFloat.Flags) (IEEEFloat.LitConv.hexDigits f rm ds e)     (IEEEFloat.LitConv.hexDigits f rm ds e) := (by intros; rfl); (conv at h => ext f rm ds e; rhs; delta IEEEFloat.LitConv.hexDigits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.lowExp.eq_def : type_of% (by have h : ∀ (D : Int), @Eq.{1} Int (IEEEFloat.LitConv.lowExp D) (IEEEFloat.LitConv.lowExp D) := (by intros; rfl); (conv at h => ext D; rhs; delta IEEEFloat.LitConv.lowExp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.stripZeros.eq_def : type_of% (by have h : ∀ (ds : List.{0} Char), @Eq.{1} (List.{0} Char) (IEEEFloat.LitConv.stripZeros ds) (IEEEFloat.LitConv.stripZeros ds) := (by intros; rfl); (conv at h => ext ds; rhs; delta IEEEFloat.LitConv.stripZeros); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Parse.charsDs.eq_def : type_of% (by have h : ∀ (cs : List.{0} Char),   @Eq.{1} (Except.{0, 0} IEEEFloat.ParseError IEEEFloat.DLit) (IEEEFloat.Parse.charsDs cs) (IEEEFloat.Parse.charsDs cs) := (by intros; rfl); (conv at h => ext cs; rhs; delta IEEEFloat.Parse.charsDs); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Parse.coreDs.eq_def : type_of% (by have h : ∀ (cs : List.{0} Char),   @Eq.{1}     (Except.{0, 0} String       (Prod.{0, 0} IEEEFloat.Grammar.Kind (Prod.{0, 0} (List.{0} Char) (Prod.{0, 0} Int (List.{0} Char)))))     (IEEEFloat.Parse.coreDs cs) (IEEEFloat.Parse.coreDs cs) := (by intros; rfl); (conv at h => ext cs; rhs; delta IEEEFloat.Parse.coreDs); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Parse.decimalDs.eq_def : type_of% (by have h : ∀ (cs : List.{0} Char),   @Eq.{1}     (Except.{0, 0} String       (Prod.{0, 0} IEEEFloat.Grammar.Kind (Prod.{0, 0} (List.{0} Char) (Prod.{0, 0} Int (List.{0} Char)))))     (IEEEFloat.Parse.decimalDs cs) (IEEEFloat.Parse.decimalDs cs) := (by intros; rfl); (conv at h => ext cs; rhs; delta IEEEFloat.Parse.decimalDs); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Parse.hexDs.eq_def : type_of% (by have h : ∀ (cs : List.{0} Char),   @Eq.{1}     (Except.{0, 0} String       (Prod.{0, 0} IEEEFloat.Grammar.Kind (Prod.{0, 0} (List.{0} Char) (Prod.{0, 0} Int (List.{0} Char)))))     (IEEEFloat.Parse.hexDs cs) (IEEEFloat.Parse.hexDs cs) := (by intros; rfl); (conv at h => ext cs; rhs; delta IEEEFloat.Parse.hexDs); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Parse.readCore.eq_def : type_of% (by have h : ∀ (x : Prod.{0, 0} IEEEFloat.Grammar.Kind (Prod.{0, 0} (List.{0} Char) (Prod.{0, 0} Int (List.{0} Char)))),   @Eq.{1} (Prod.{0, 0} IEEEFloat.Grammar.Kind (Prod.{0, 0} Nat (Prod.{0, 0} Int (List.{0} Char))))     (IEEEFloat.Parse.readCore x) (IEEEFloat.Parse.readCore x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.Parse.readCore); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Parse.scanBodyDs.eq_def : type_of% (by have h : ∀ (b : Nat) (cs : List.{0} Char),   @Eq.{1} (Prod.{0, 0} (List.{0} Char) (Prod.{0, 0} Nat (Prod.{0, 0} Nat (Prod.{0, 0} Bool (List.{0} Char)))))     (IEEEFloat.Parse.scanBodyDs b cs) (IEEEFloat.Parse.scanBodyDs b cs) := (by intros; rfl); (conv at h => ext b cs; rhs; delta IEEEFloat.Parse.scanBodyDs); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instInhabitedDLit.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.DLit) IEEEFloat.instInhabitedDLit IEEEFloat.instInhabitedDLit := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedDLit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.instInhabitedDLit.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.DLit IEEEFloat.instInhabitedDLit.default IEEEFloat.instInhabitedDLit.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedDLit.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instReprDLit.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.DLit) IEEEFloat.instReprDLit IEEEFloat.instReprDLit := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instReprDLit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.parseCFloatDs.eq_def : type_of% (by have h : ∀ (s : String),   @Eq.{1} (Except.{0, 0} IEEEFloat.ParseError IEEEFloat.DLit) (IEEEFloat.parseCFloatDs s) (IEEEFloat.parseCFloatDs s) := (by intros; rfl); (conv at h => ext s; rhs; delta IEEEFloat.parseCFloatDs); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.parseSignedDs.eq_def : type_of% (by have h : ∀ (s : String),   @Eq.{1} (Except.{0, 0} IEEEFloat.ParseError (Prod.{0, 0} Bool IEEEFloat.DLit)) (IEEEFloat.parseSignedDs s)     (IEEEFloat.parseSignedDs s) := (by intros; rfl); (conv at h => ext s; rhs; delta IEEEFloat.parseSignedDs); exact @h) := by intros; rfl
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
