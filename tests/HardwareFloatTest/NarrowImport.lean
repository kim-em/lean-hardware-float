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
use the C view, the comparison predicates, `long double` (`C.LongDouble`)
and the `printf` conversions,
and the equation lemmas of the core C functions they are built on.
-/

open IEEEFloat X86Float

example : type_of% @IEEEFloat.C.fmin.eq_1 := @IEEEFloat.C.fmin.eq_1

-- usable as a rewrite rule
example {f : Format} (a : Bits f) (h : a.isNaN = false) : IEEEFloat.C.fmin a a = a := by
  rw [IEEEFloat.C.fmin.eq_1]
  simp [h]

example (a b : C.Double.T) :
    C.Double.fmin a b = .ofBits (IEEEFloat.C.fmin (f := Format.binary64) a.toBits b.toBits) := rfl

example (p : CmpPred) (a b : C.Double.T) : C.Double.cmpPred p a b = F64.cmpPred p a b := rfl
example (p : CmpPred) (a b : C.Single.T) : Bool := C.Single.cmpPred p a b
example (a b : C.LongDouble.T) : C.LongDouble.T := C.LongDouble.add a b

-- the `printf` conversions
example (cs : Printf.ConvSpec) (a : F64) (b : F32) (c : X87.Ext) : List String :=
  [X86Float.C.formatDouble cs a, X86Float.C.formatFloatWith .up cs b, X86Float.C.formatLongDouble cs c]
