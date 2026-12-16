/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.FastPCSqrt

open IEEEFloat

@[expose] public section

/-!
# `@[csimp]` hooks: the x87 arithmetic under precision control runs the fast implementations

Each theorem states that a public function of `X86Float/X87/PC/Basic.lean`
equals its `X86Float.X87.Fast` counterpart (`FastPC.lean`,
`FastPCSqrt.lean`); the compiler then uses the fast version wherever these
hooks are visible (`import X86Float.X87.PC`).  At precision control
extended the fast versions are milestone 20c's; at single and double they
take the kernels `addWP`, `mulWP`, `divWP` and `sqrtWP` on normal operands
and the specification's definitions otherwise.
-/

namespace X86Float
namespace X87

@[csimp] theorem addBitsPC_eq_fast : @addBitsPC = @Fast.addBitsPC := by
  funext pc rm a b; rw [Fast.addBitsPC_eq]
@[csimp] theorem subBitsPC_eq_fast : @subBitsPC = @Fast.subBitsPC := by
  funext pc rm a b; rw [Fast.subBitsPC_eq]
@[csimp] theorem mulBitsPC_eq_fast : @mulBitsPC = @Fast.mulBitsPC := by
  funext pc rm a b; rw [Fast.mulBitsPC_eq]
@[csimp] theorem divBitsPC_eq_fast : @divBitsPC = @Fast.divBitsPC := by
  funext pc rm a b; rw [Fast.divBitsPC_eq]
@[csimp] theorem sqrtBitsPC_eq_fast : @sqrtBitsPC = @Fast.sqrtBitsPC := by
  funext pc rm a; rw [Fast.sqrtBitsPC_eq]
@[csimp] theorem addPC_eq_fast : @addPC = @Fast.addPC := by
  funext pc rm x y; rw [Fast.addPC_eq]
@[csimp] theorem subPC_eq_fast : @subPC = @Fast.subPC := by
  funext pc rm x y; rw [Fast.subPC_eq]
@[csimp] theorem mulPC_eq_fast : @mulPC = @Fast.mulPC := by
  funext pc rm x y; rw [Fast.mulPC_eq]
@[csimp] theorem divPC_eq_fast : @divPC = @Fast.divPC := by
  funext pc rm x y; rw [Fast.divPC_eq]
@[csimp] theorem sqrtPC_eq_fast : @sqrtPC = @Fast.sqrtPC := by
  funext pc rm x; rw [Fast.sqrtPC_eq]
@[csimp] theorem arithPC_eq_fast : @arithPC = @Fast.arithPC := by
  funext op pc rm x y; rw [Fast.arithPC_eq]
@[csimp] theorem arithRegPC_eq_fast : @arithRegPC = @Fast.arithRegPC := by
  funext op pc rm x y; rw [Fast.arithRegPC_eq]
@[csimp] theorem arithM32PC_eq_fast : @arithM32PC = @Fast.arithM32PC := by
  funext op pc rm x m; rw [Fast.arithM32PC_eq]
@[csimp] theorem arithM64PC_eq_fast : @arithM64PC = @Fast.arithM64PC := by
  funext op pc rm x m; rw [Fast.arithM64PC_eq]
@[csimp] theorem arithIntPC_eq_fast : @arithIntPC = @Fast.arithIntPC := by
  funext op pc rm w x n; rw [Fast.arithIntPC_eq]
@[csimp] theorem fsqrtPC_eq_fast : @fsqrtPC = @Fast.fsqrtPC := by
  funext pc rm x; rw [Fast.fsqrtPC_eq]

end X87
end X86Float
