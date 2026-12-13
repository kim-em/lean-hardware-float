/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Value
public import X86Float.Format

@[expose] public section

/-! The pre-split module `X86Float.Spec.Value`: its architecture-neutral content is in `IEEEFloat.Spec.Value`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float
export IEEEFloat (Bits FpClass Value decode encode instDecidableEqFpClass instDecidableEqValue instInhabitedFpClass)
export IEEEFloat (instInhabitedValue instReprFpClass instReprValue)
end X86Float
namespace X86Float.Bits
export IEEEFloat.Bits (bexp cls frac isFinite isInf isNaN isQNaN isSNaN)
export IEEEFloat.Bits (isSubnormal isZero ofFields quiet quietMask sign signMask toRat?)
end X86Float.Bits
namespace X86Float.FpClass
export IEEEFloat.FpClass (casesOn ctorElim ctorElimType ctorIdx infinite noConfusion noConfusionType normal)
export IEEEFloat.FpClass (ofNat ofNat_ctorIdx qnan rec recOn snan subnormal zero)
end X86Float.FpClass
namespace X86Float.FpClass.infinite
export IEEEFloat.FpClass.infinite (elim sizeOf_spec)
end X86Float.FpClass.infinite
namespace X86Float.FpClass.normal
export IEEEFloat.FpClass.normal (elim sizeOf_spec)
end X86Float.FpClass.normal
namespace X86Float.FpClass.qnan
export IEEEFloat.FpClass.qnan (elim sizeOf_spec)
end X86Float.FpClass.qnan
namespace X86Float.FpClass.snan
export IEEEFloat.FpClass.snan (elim sizeOf_spec)
end X86Float.FpClass.snan
namespace X86Float.FpClass.subnormal
export IEEEFloat.FpClass.subnormal (elim sizeOf_spec)
end X86Float.FpClass.subnormal
namespace X86Float.FpClass.zero
export IEEEFloat.FpClass.zero (elim sizeOf_spec)
end X86Float.FpClass.zero
namespace X86Float.Value
export IEEEFloat.Value (Valid casesOn cls ctorElim ctorElimType ctorIdx finite inf)
export IEEEFloat.Value (instDecidableValid isFinite isInf isNaN isQNaN isSNaN isSubnormal isZero)
export IEEEFloat.Value (maxFinite nan noConfusion noConfusionType qexp quietBit rec recOn)
export IEEEFloat.Value (sig sign signRat toRat? zero)
end X86Float.Value
namespace X86Float.Value.finite
export IEEEFloat.Value.finite (elim inj injEq noConfusion sizeOf_spec)
end X86Float.Value.finite
namespace X86Float.Value.inf
export IEEEFloat.Value.inf (elim inj injEq noConfusion sizeOf_spec)
end X86Float.Value.inf
namespace X86Float.Value.nan
export IEEEFloat.Value.nan (elim inj injEq noConfusion sizeOf_spec)
end X86Float.Value.nan
namespace X86Float.instDecidableEqValue
export IEEEFloat.instDecidableEqValue (decEq)
end X86Float.instDecidableEqValue
namespace X86Float.instInhabitedFpClass
export IEEEFloat.instInhabitedFpClass (default)
end X86Float.instInhabitedFpClass
namespace X86Float.instInhabitedValue
export IEEEFloat.instInhabitedValue (default)
end X86Float.instInhabitedValue
namespace X86Float.instReprFpClass
export IEEEFloat.instReprFpClass (repr)
end X86Float.instReprFpClass
namespace X86Float.instReprValue
export IEEEFloat.instReprValue (repr)
end X86Float.instReprValue
-- END GENERATED ALIASES

namespace X86Float

/-- QNaN floating-point indefinite, the x86 default NaN: sign 1, quiet bit
set, payload 0. -/
def Value.defaultNaN (f : Format) : Value f := .nan true (Value.quietBit f)

/-- The x86 default NaN encoding. -/
def Bits.defaultNaN (f : Format) : Bits f := encode (Value.defaultNaN f)

end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Bits
export X86Float.Bits (defaultNaN)
end IEEEFloat.Bits
namespace IEEEFloat.Value
export X86Float.Value (defaultNaN)
end IEEEFloat.Value
-- END GENERATED METHOD ALIASES
