/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float

/-!
# Erased calls for `F128CsimpCheck`

Under `import AArch64Float` (with all hooks), each definition here names an
entry point in its elaborated value, but the compiler erases the unused
`let`: the compiled code never calls it.  `F128CsimpCheck` must not count
any as a probe of its entry.  `erased` names the binary128 hex parser
(an entry with no hook and no fast implementation to reach), `erasedC` the
C view's evaluator `binEval` (no reach target either), `erasedInlined` the
C view's `isfinite` (hooked to an `@[inline]` word-level function, so a
call of it leaves only that function's computation).  Test code only.
-/

public section

namespace HardwareFloatTest.F128CsimpErasedFixture

def erased (s : String) : Option IEEEFloat.F128 :=
  let _ := AArch64Float.F128.parseHexOutput s
  none

def erasedC (op : IEEEFloat.C.BinOp) (a b : IEEEFloat.F128) : IEEEFloat.F128 :=
  let _ := AArch64Float.C.LongDouble.binEval op a b
  a

def erasedInlined (a : IEEEFloat.F128) : Bool :=
  let _ := AArch64Float.C.LongDouble.isfinite a
  false

end HardwareFloatTest.F128CsimpErasedFixture
