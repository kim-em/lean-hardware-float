/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C

open IEEEFloat

/-!
# The C view under a narrow import

A downstream `module` that imports only `X86Float.C` (not `X86Float`) can
use the C view and the equation lemmas of the core C functions it is built
on.
-/

open IEEEFloat X86Float

example : type_of% @IEEEFloat.C.fmin.eq_1 := @IEEEFloat.C.fmin.eq_1

-- usable as a rewrite rule
example {f : Format} (a : Bits f) (h : a.isNaN = false) : IEEEFloat.C.fmin a a = a := by
  rw [IEEEFloat.C.fmin.eq_1]
  simp [h]

example (a b : C.Double.T) : C.Double.fmin a b = IEEEFloat.C.fmin (f := Format.binary64) a b := rfl
