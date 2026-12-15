/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.FastFma
public import X86Float.X87.FastCmp

open IEEEFloat

@[expose] public section

/-!
# `@[csimp]` hooks: the x87 arithmetic runs the fast implementations

Each theorem states that a public function of `X86Float/X87/Arith/Basic.lean`
equals its `X86Float.X87.Fast` counterpart; the compiler then uses the fast
version wherever these hooks are visible (`import X86Float`).  The fast
versions take the kernels on normal operands and the specification's
definitions otherwise.  Every public function has its own hook: a function
compiled in `Arith.lean` calls the specification's compiled code.
-/

namespace X86Float
namespace X87

@[csimp] theorem add_eq_fast : @add = @Fast.add := by
  funext rm x y; rw [Fast.add_eq]
@[csimp] theorem sub_eq_fast : @sub = @Fast.sub := by
  funext rm x y; rw [Fast.sub_eq]
@[csimp] theorem mul_eq_fast : @mul = @Fast.mul := by
  funext rm x y; rw [Fast.mul_eq]
@[csimp] theorem div_eq_fast : @div = @Fast.div := by
  funext rm x y; rw [Fast.div_eq]
@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.sqrt := by
  funext rm x; rw [Fast.sqrt_eq]
@[csimp] theorem arith_eq_fast : @arith = @Fast.arith := by
  funext op rm x y; rw [Fast.arith_eq]
@[csimp] theorem arithReg_eq_fast : @arithReg = @Fast.arithReg := by
  funext op rm x y; rw [Fast.arithReg_eq]
@[csimp] theorem arithM32_eq_fast : @arithM32 = @Fast.arithM32 := by
  funext op rm x m; rw [Fast.arithM32_eq]
@[csimp] theorem arithM64_eq_fast : @arithM64 = @Fast.arithM64 := by
  funext op rm x m; rw [Fast.arithM64_eq]
@[csimp] theorem arithInt_eq_fast : @arithInt = @Fast.arithInt := by
  funext op rm w x n; rw [Fast.arithInt_eq]
@[csimp] theorem fsqrt_eq_fast : @fsqrt = @Fast.fsqrt := by
  funext rm x; rw [Fast.fsqrt_eq]
@[csimp] theorem fma_eq_fast : @fma = @Fast.fma := by
  funext rm x y z; rw [Fast.fma_eq]
@[csimp] theorem compare_eq_fast : @compare = @Fast.compare := by
  funext s x y; rw [Fast.compare_eq]
@[csimp] theorem fcom_eq_fast : @fcom = @Fast.fcom := by
  funext x y; rw [Fast.fcom_eq]
@[csimp] theorem fucom_eq_fast : @fucom = @Fast.fucom := by
  funext x y; rw [Fast.fucom_eq]
@[csimp] theorem fcomi_eq_fast : @fcomi = @Fast.fcomi := by
  funext x y; rw [Fast.fcomi_eq]
@[csimp] theorem fucomi_eq_fast : @fucomi = @Fast.fucomi := by
  funext x y; rw [Fast.fucomi_eq]
@[csimp] theorem ftst_eq_fast : @ftst = @Fast.ftst := by
  funext x; rw [Fast.ftst_eq]
@[csimp] theorem fcomM32_eq_fast : @fcomM32 = @Fast.fcomM32 := by
  funext x m; rw [Fast.fcomM32_eq]
@[csimp] theorem fcomM64_eq_fast : @fcomM64 = @Fast.fcomM64 := by
  funext x m; rw [Fast.fcomM64_eq]
@[csimp] theorem cmpPredWith_eq_fast : @cmpPredWith = @Fast.cmpPredWith := by
  funext s p x y; rw [Fast.cmpPredWith_eq]
@[csimp] theorem cmpPred_eq_fast : @cmpPred = @Fast.cmpPred := by
  funext p x y; rw [Fast.cmpPred_eq]

end X87
end X86Float
