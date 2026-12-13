/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Spec
public import X86Float.Spec.Round

@[expose] public section

/-! The pre-split module `X86Float.Literal.Spec`: its architecture-neutral content is in `IEEEFloat.Literal.Spec`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.ofDecimal.eq_1
  have := @IEEEFloat.ofHex.eq_1
  trivial
namespace X86Float
export IEEEFloat (ofDecimal ofHex ofDecimal.eq_1 ofHex.eq_1)
end X86Float
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.ofDecimal.eq_def : type_of% @IEEEFloat.ofDecimal.eq_1 := @IEEEFloat.ofDecimal.eq_1
theorem X86Float.ofHex.eq_def : type_of% @IEEEFloat.ofHex.eq_1 := @IEEEFloat.ofHex.eq_1
-- END GENERATED ALIASES
