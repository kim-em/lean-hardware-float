/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.RoundNat
public import X86Float.Theory.RoundBasic

@[expose] public section

/-! The pre-split module `X86Float.Literal.RoundNat`: its architecture-neutral content is in `IEEEFloat.Literal.RoundNat`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.LitConv
export IEEEFloat.LitConv (divRound log2Q ratOf roundQ roundQBits scale tinyQ)
end X86Float.LitConv
-- END GENERATED ALIASES
