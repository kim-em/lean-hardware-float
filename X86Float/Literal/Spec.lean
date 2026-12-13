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
namespace X86Float
export IEEEFloat (ofDecimal ofHex)
end X86Float
-- END GENERATED ALIASES
