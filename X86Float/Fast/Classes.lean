/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Cmp

open IEEEFloat

@[expose] public section

/-!
The pre-split module `X86Float.Fast.Classes`: the operand classes in
`UInt64` and the exact-result lemmas are architecture-neutral and live in
`X86Float.Fast.Classes`; the `X86Float` names are aliases.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

open Ref

section
variable {f : Format}

end

end Fast
end X86Float
