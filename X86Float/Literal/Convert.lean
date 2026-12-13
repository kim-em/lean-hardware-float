/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Convert
public import X86Float.Literal.Spec
public import X86Float.Literal.RoundNat

@[expose] public section

/-! The pre-split module `X86Float.Literal.Convert`: its architecture-neutral content is in `IEEEFloat.Literal.Convert`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.LitConv
export IEEEFloat.LitConv (exactDec ofDecimalImpl ofHexImpl overflowBits tinyBits tinyMant tinyShift)
end X86Float.LitConv
-- END GENERATED ALIASES
