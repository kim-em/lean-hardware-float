/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Format

@[expose] public section

/-! The pre-split module `X86Float.Format`: its architecture-neutral content is in `IEEEFloat.Format`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float
export IEEEFloat (Format instDecidableEqFormat instInhabitedFormat instReprFormat)
end X86Float
namespace X86Float.Format
export IEEEFloat.Format (WF bfloat16 bfloat16_wf bfloat16_width bias binary128 binary128_wf binary16)
export IEEEFloat.Format (binary16_wf binary16_width binary32 binary32_wf binary32_width binary64 binary64_wf binary64_width)
export IEEEFloat.Format (casesOn ctorIdx e emax emin fracBits instDecidableWF maxBExp)
export IEEEFloat.Format (mk noConfusion noConfusionType p rec recOn tiny33 tiny33_wf)
export IEEEFloat.Format (width)
end X86Float.Format
namespace X86Float.Format.mk
export IEEEFloat.Format.mk (inj injEq noConfusion sizeOf_spec)
end X86Float.Format.mk
namespace X86Float.instDecidableEqFormat
export IEEEFloat.instDecidableEqFormat (decEq)
end X86Float.instDecidableEqFormat
namespace X86Float.instInhabitedFormat
export IEEEFloat.instInhabitedFormat (default)
end X86Float.instInhabitedFormat
namespace X86Float.instReprFormat
export IEEEFloat.instReprFormat (repr)
end X86Float.instReprFormat
-- END GENERATED ALIASES
