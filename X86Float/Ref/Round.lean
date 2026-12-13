/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Ref.Round
public import X86Float.Spec.Round

@[expose] public section

/-! The pre-split module `X86Float.Ref.Round`: its architecture-neutral content is in `IEEEFloat.Ref.Round`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Ref
export IEEEFloat.Ref (log2 round roundBits roundDiv scale)
end X86Float.Ref
-- END GENERATED ALIASES
