/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Value
public import X86Float.Spec.Ops
public import X86Float.Literal.Spec

@[expose] public section

/-! The pre-split module `X86Float.Literal.Value`: its architecture-neutral content is in `IEEEFloat.Literal.Value`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Literal
export IEEEFloat.Literal (decimalValue hexValue readSigned readSigned_false_decimal readSigned_false_hex)
end X86Float.Literal
-- END GENERATED ALIASES
