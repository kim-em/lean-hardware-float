/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.FastExec

open IEEEFloat

@[expose] public section

/-!
# `@[csimp]` hooks: the x87 instructions under the full control word run the fast implementations

Each theorem states that a function of `X86Float/X87/Exec/Basic.lean` that
computes a tininess or a bias-adjusted result equals its
`X86Float.X87.Fast` counterpart (`FastExec.lean`), which computes them from
the exact result's rounding input, only when the underflow or overflow
exception is unmasked.  The other instructions of `Exec/Basic.lean` call
the hooked operations of `X86Float.X87.PC` and `X86Float.X87.Arith`
directly.
-/

namespace X86Float
namespace X87

@[csimp] theorem execArith_eq_fast : @execArith = @Fast.execArith := by
  funext env op x y; rw [Fast.execArith_eq]
@[csimp] theorem execArithReg_eq_fast : @execArithReg = @Fast.execArithReg := by
  funext env op x y; rw [Fast.execArithReg_eq]
@[csimp] theorem execArithM32_eq_fast : @execArithM32 = @Fast.execArithM32 := by
  funext env op x m; rw [Fast.execArithM32_eq]
@[csimp] theorem execArithM64_eq_fast : @execArithM64 = @Fast.execArithM64 := by
  funext env op x m; rw [Fast.execArithM64_eq]
@[csimp] theorem execArithInt_eq_fast : @execArithInt = @Fast.execArithInt := by
  funext env op w x n; rw [Fast.execArithInt_eq]
@[csimp] theorem execFst32_eq_fast : @execFst32 = @Fast.execFst32 := by
  funext env x; rw [Fast.execFst32_eq]
@[csimp] theorem execFst64_eq_fast : @execFst64 = @Fast.execFst64 := by
  funext env x; rw [Fast.execFst64_eq]
@[csimp] theorem storeTiny_eq_fast : @storeTiny = @Fast.storeTiny := by
  funext dst rm x; rw [Fast.storeTiny_eq]

end X87
end X86Float
