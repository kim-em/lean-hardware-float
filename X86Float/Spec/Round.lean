/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Round
public import X86Float.Spec.Value

@[expose] public section

/-! The pre-split module `X86Float.Spec.Round`: its architecture-neutral content is in `IEEEFloat.Spec.Round`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones.  The MXCSR encoding of the flags, `Flags.toNat`/`ofNat`, is x86-specific and stays here. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float
export IEEEFloat (Flags RoundingMode instDecidableEqFlags instDecidableEqRoundingMode instInhabitedFlags instInhabitedRoundingMode instReprFlags instReprRoundingMode)
export IEEEFloat (isTiny overflowValue round roundBits roundToInt)
end X86Float
namespace X86Float.Flags
export IEEEFloat.Flags (casesOn ctorIdx denormal divByZero instOrOp invalid mk noConfusion)
export IEEEFloat.Flags (noConfusionType none overflow precision rec recOn underflow)
end X86Float.Flags
namespace X86Float.Flags.mk
export IEEEFloat.Flags.mk (inj injEq noConfusion sizeOf_spec)
end X86Float.Flags.mk
namespace X86Float.Format
export IEEEFloat.Format (maxQuantumExp quantumExp)
end X86Float.Format
namespace X86Float.Rat'
export IEEEFloat.Rat' (log2)
end X86Float.Rat'
namespace X86Float.RoundingMode
export IEEEFloat.RoundingMode (casesOn ctorElim ctorElimType ctorIdx down nearestAway nearestEven noConfusion)
export IEEEFloat.RoundingMode (noConfusionType odd ofNat ofNat_ctorIdx rec recOn towardZero up)
end X86Float.RoundingMode
namespace X86Float.RoundingMode.down
export IEEEFloat.RoundingMode.down (elim sizeOf_spec)
end X86Float.RoundingMode.down
namespace X86Float.RoundingMode.nearestAway
export IEEEFloat.RoundingMode.nearestAway (elim sizeOf_spec)
end X86Float.RoundingMode.nearestAway
namespace X86Float.RoundingMode.nearestEven
export IEEEFloat.RoundingMode.nearestEven (elim sizeOf_spec)
end X86Float.RoundingMode.nearestEven
namespace X86Float.RoundingMode.odd
export IEEEFloat.RoundingMode.odd (elim sizeOf_spec)
end X86Float.RoundingMode.odd
namespace X86Float.RoundingMode.towardZero
export IEEEFloat.RoundingMode.towardZero (elim sizeOf_spec)
end X86Float.RoundingMode.towardZero
namespace X86Float.RoundingMode.up
export IEEEFloat.RoundingMode.up (elim sizeOf_spec)
end X86Float.RoundingMode.up
namespace X86Float.instDecidableEqFlags
export IEEEFloat.instDecidableEqFlags (decEq)
end X86Float.instDecidableEqFlags
namespace X86Float.instInhabitedFlags
export IEEEFloat.instInhabitedFlags (default)
end X86Float.instInhabitedFlags
namespace X86Float.instInhabitedRoundingMode
export IEEEFloat.instInhabitedRoundingMode (default)
end X86Float.instInhabitedRoundingMode
namespace X86Float.instReprFlags
export IEEEFloat.instReprFlags (repr)
end X86Float.instReprFlags
namespace X86Float.instReprRoundingMode
export IEEEFloat.instReprRoundingMode (repr)
end X86Float.instReprRoundingMode
-- END GENERATED ALIASES

/-! ## The MXCSR encoding of the flags (x86-specific) -/

namespace X86Float.Flags

/-- The flags as MXCSR bits 0–5. -/
def toNat (fl : Flags) : Nat :=
  (if fl.invalid then 1 else 0) + (if fl.denormal then 2 else 0) +
  (if fl.divByZero then 4 else 0) + (if fl.overflow then 8 else 0) +
  (if fl.underflow then 16 else 0) + (if fl.precision then 32 else 0)

def ofNat (n : Nat) : Flags :=
  ⟨n % 2 = 1, n / 2 % 2 = 1, n / 4 % 2 = 1, n / 8 % 2 = 1, n / 16 % 2 = 1, n / 32 % 2 = 1⟩

end X86Float.Flags

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Flags
export X86Float.Flags (ofNat toNat)
end IEEEFloat.Flags
-- END GENERATED METHOD ALIASES
