/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.FastAPI

@[expose] public section

/-!
# `@[csimp]` hooks: compiled binary128 code runs the integer kernels

For every operation of `AArch64Float/F128/Basic.lean`,
`F128.<name>_eq_fast : @F128.<name> = @Fast.F128.<name>`, proved from the
kernels' equations with the specification (`Fast.F128.add_spec` …, through
the reference implementation).  Code compiled where these hooks are
visible (anything importing `AArch64Float.F128` or `AArch64Float`) runs the
`Nat` kernels instead of the specification over `Rat`; the kernel
(`decide +kernel`) still evaluates the specification.  Each default form
(`add`, compiled in `Basic.lean` as a projection of `addWith`) has its own
hook.
-/

namespace AArch64Float
namespace F128

open IEEEFloat Fast.F128

theorem wf : fmt.WF := by decide

@[csimp] theorem addWith_eq_fast : @addWith = @Fast.F128.addWith := by
  funext env a b
  exact (add_spec wf env.mode a b).symm

@[csimp] theorem add_eq_fast : @add = @Fast.F128.add := by
  funext a b
  exact congrArg Prod.fst (add_spec wf Env.default.mode a b).symm

@[csimp] theorem subWith_eq_fast : @subWith = @Fast.F128.subWith := by
  funext env a b
  exact (sub_spec wf env.mode a b).symm

@[csimp] theorem sub_eq_fast : @sub = @Fast.F128.sub := by
  funext a b
  exact congrArg Prod.fst (sub_spec wf Env.default.mode a b).symm

@[csimp] theorem mulWith_eq_fast : @mulWith = @Fast.F128.mulWith := by
  funext env a b
  exact (mul_spec wf env.mode a b).symm

@[csimp] theorem mul_eq_fast : @mul = @Fast.F128.mul := by
  funext a b
  exact congrArg Prod.fst (mul_spec wf Env.default.mode a b).symm

@[csimp] theorem divWith_eq_fast : @divWith = @Fast.F128.divWith := by
  funext env a b
  exact (div_spec wf env.mode a b).symm

@[csimp] theorem div_eq_fast : @div = @Fast.F128.div := by
  funext a b
  exact congrArg Prod.fst (div_spec wf Env.default.mode a b).symm

/-- binary128's subnormals reach far enough for the guard-free square root. -/
theorem sqrtRange : (fmt.fracBits : Int) ≤ -fmt.emin := by decide

@[csimp] theorem sqrtWith_eq_fast : @sqrtWith = @Fast.F128.sqrtWith := by
  funext env a
  exact (sqrt_spec wf sqrtRange env.mode a).symm

@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.F128.sqrt := by
  funext a
  exact congrArg Prod.fst (sqrt_spec wf sqrtRange Env.default.mode a).symm

@[csimp] theorem fmaWith_eq_fast : @fmaWith = @Fast.F128.fmaWith := by
  funext env x y z
  exact (fma_spec wf env.mode x y z).symm

@[csimp] theorem fma_eq_fast : @fma = @Fast.F128.fma := by
  funext x y z
  exact congrArg Prod.fst (fma_spec wf Env.default.mode x y z).symm

@[csimp] theorem neg_eq_fast : @neg = @Fast.F128.neg := by
  funext a
  rfl

@[csimp] theorem abs_eq_fast : @abs = @Fast.F128.abs := by
  funext a
  rfl

@[csimp] theorem compareWith_eq_fast : @compareWith = @Fast.F128.compareWith := by
  funext s a b
  exact (compareG_eq wf s a b).symm

@[csimp] theorem cmp_eq_fast : @cmp = @Fast.F128.cmp := by
  funext a b
  exact congrArg Prod.fst (compareG_eq wf false a b).symm

@[csimp] theorem eqWith_eq_fast : @eqWith = @Fast.F128.eqWith := by
  funext a b
  exact (eqG_eq wf a b).symm

@[csimp] theorem eq_eq_fast : @eq = @Fast.F128.eq := by
  funext a b
  exact congrArg Prod.fst (eqG_eq wf a b).symm

@[csimp] theorem ltWith_eq_fast : @ltWith = @Fast.F128.ltWith := by
  funext a b
  exact (ltG_eq wf a b).symm

@[csimp] theorem lt_eq_fast : @lt = @Fast.F128.lt := by
  funext a b
  exact congrArg Prod.fst (ltG_eq wf a b).symm

@[csimp] theorem leWith_eq_fast : @leWith = @Fast.F128.leWith := by
  funext a b
  exact (leG_eq wf a b).symm

@[csimp] theorem le_eq_fast : @le = @Fast.F128.le := by
  funext a b
  exact congrArg Prod.fst (leG_eq wf a b).symm

@[csimp] theorem unorderedWith_eq_fast : @unorderedWith = @Fast.F128.unorderedWith := by
  funext a b
  exact (unorderedG_eq wf a b).symm

@[csimp] theorem unordered_eq_fast : @unordered = @Fast.F128.unordered := by
  funext a b
  exact congrArg Prod.fst (unorderedG_eq wf a b).symm

@[csimp] theorem isNaN_eq_fast : @isNaN = @Fast.F128.isNaN := by
  funext a
  exact (isNaNG_eq (f := fmt) a).symm

@[csimp] theorem isSNaN_eq_fast : @isSNaN = @Fast.F128.isSNaN := by
  funext a
  exact (isSNaNG_eq (f := fmt) a).symm

@[csimp] theorem isInf_eq_fast : @isInf = @Fast.F128.isInf := by
  funext a
  exact (isInfG_eq (f := fmt) a).symm

@[csimp] theorem isFinite_eq_fast : @isFinite = @Fast.F128.isFinite := by
  funext a
  exact (isFiniteG_eq (f := fmt) a).symm

@[csimp] theorem isZero_eq_fast : @isZero = @Fast.F128.isZero := by
  funext a
  exact (isZeroG_eq wf a).symm

@[csimp] theorem isSubnormal_eq_fast : @isSubnormal = @Fast.F128.isSubnormal := by
  funext a
  exact (isSubnormalG_eq wf a).symm

@[csimp] theorem signbit_eq_fast : @signbit = @Fast.F128.signbit := by
  funext a
  exact (signbitG_eq (f := fmt) a).symm

@[csimp] theorem toF16With_eq_fast : @toF16With = @Fast.F128.toF16With := by
  funext env a
  exact (conv_spec fmt Format.binary16 env.mode a).symm

@[csimp] theorem toF16_eq_fast : @toF16 = @Fast.F128.toF16 := by
  funext a
  exact congrArg Prod.fst (conv_spec fmt Format.binary16 Env.default.mode a).symm

@[csimp] theorem ofF16With_eq_fast : @ofF16With = @Fast.F128.ofF16With := by
  funext env a
  exact (conv_spec Format.binary16 fmt env.mode a).symm

@[csimp] theorem ofF16_eq_fast : @ofF16 = @Fast.F128.ofF16 := by
  funext a
  exact congrArg Prod.fst (conv_spec Format.binary16 fmt Env.default.mode a).symm

@[csimp] theorem toF32With_eq_fast : @toF32With = @Fast.F128.toF32With := by
  funext env a
  exact (conv_spec fmt Format.binary32 env.mode a).symm

@[csimp] theorem toF32_eq_fast : @toF32 = @Fast.F128.toF32 := by
  funext a
  exact congrArg Prod.fst (conv_spec fmt Format.binary32 Env.default.mode a).symm

@[csimp] theorem ofF32With_eq_fast : @ofF32With = @Fast.F128.ofF32With := by
  funext env a
  exact (conv_spec Format.binary32 fmt env.mode a).symm

@[csimp] theorem ofF32_eq_fast : @ofF32 = @Fast.F128.ofF32 := by
  funext a
  exact congrArg Prod.fst (conv_spec Format.binary32 fmt Env.default.mode a).symm

@[csimp] theorem toF64With_eq_fast : @toF64With = @Fast.F128.toF64With := by
  funext env a
  exact (conv_spec fmt Format.binary64 env.mode a).symm

@[csimp] theorem toF64_eq_fast : @toF64 = @Fast.F128.toF64 := by
  funext a
  exact congrArg Prod.fst (conv_spec fmt Format.binary64 Env.default.mode a).symm

@[csimp] theorem ofF64With_eq_fast : @ofF64With = @Fast.F128.ofF64With := by
  funext env a
  exact (conv_spec Format.binary64 fmt env.mode a).symm

@[csimp] theorem ofF64_eq_fast : @ofF64 = @Fast.F128.ofF64 := by
  funext a
  exact congrArg Prod.fst (conv_spec Format.binary64 fmt Env.default.mode a).symm

@[csimp] theorem ofInt32With_eq_fast : @ofInt32With = @Fast.F128.ofInt32With := by
  funext env x
  exact (ofInt_spec (f := fmt) env.mode x.toInt).symm

@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @Fast.F128.ofInt32 := by
  funext x
  exact congrArg Prod.fst (ofInt_spec (f := fmt) Env.default.mode x.toInt).symm

@[csimp] theorem ofInt64With_eq_fast : @ofInt64With = @Fast.F128.ofInt64With := by
  funext env x
  exact (ofInt_spec (f := fmt) env.mode x.toInt).symm

@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.F128.ofInt64 := by
  funext x
  exact congrArg Prod.fst (ofInt_spec (f := fmt) Env.default.mode x.toInt).symm

@[csimp] theorem ofInt128With_eq_fast : @ofInt128With = @Fast.F128.ofInt128With := by
  funext env x
  exact (ofInt_spec (f := fmt) env.mode x.toInt).symm

@[csimp] theorem ofInt128_eq_fast : @ofInt128 = @Fast.F128.ofInt128 := by
  funext x
  exact congrArg Prod.fst (ofInt_spec (f := fmt) Env.default.mode x.toInt).symm

@[csimp] theorem ofUInt32With_eq_fast : @ofUInt32With = @Fast.F128.ofUInt32With := by
  funext env x
  exact (ofInt_spec (f := fmt) env.mode (x.toNat : Int)).symm

@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @Fast.F128.ofUInt32 := by
  funext x
  exact congrArg Prod.fst (ofInt_spec (f := fmt) Env.default.mode (x.toNat : Int)).symm

@[csimp] theorem ofUInt64With_eq_fast : @ofUInt64With = @Fast.F128.ofUInt64With := by
  funext env x
  exact (ofInt_spec (f := fmt) env.mode (x.toNat : Int)).symm

@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.F128.ofUInt64 := by
  funext x
  exact congrArg Prod.fst (ofInt_spec (f := fmt) Env.default.mode (x.toNat : Int)).symm

@[csimp] theorem ofUInt128With_eq_fast : @ofUInt128With = @Fast.F128.ofUInt128With := by
  funext env x
  exact (ofInt_spec (f := fmt) env.mode (x.toNat : Int)).symm

@[csimp] theorem ofUInt128_eq_fast : @ofUInt128 = @Fast.F128.ofUInt128 := by
  funext x
  exact congrArg Prod.fst (ofInt_spec (f := fmt) Env.default.mode (x.toNat : Int)).symm

@[csimp] theorem truncInt32_eq_fast : @truncInt32 = @Fast.F128.truncInt32 := by
  funext a
  exact (trunc_spec (f := fmt) true 32 a).symm

@[csimp] theorem truncInt64_eq_fast : @truncInt64 = @Fast.F128.truncInt64 := by
  funext a
  exact (trunc_spec (f := fmt) true 64 a).symm

@[csimp] theorem truncInt128_eq_fast : @truncInt128 = @Fast.F128.truncInt128 := by
  funext a
  exact (trunc_spec (f := fmt) true 128 a).symm

@[csimp] theorem truncUInt32_eq_fast : @truncUInt32 = @Fast.F128.truncUInt32 := by
  funext a
  exact (trunc_spec (f := fmt) false 32 a).symm

@[csimp] theorem truncUInt64_eq_fast : @truncUInt64 = @Fast.F128.truncUInt64 := by
  funext a
  exact (trunc_spec (f := fmt) false 64 a).symm

@[csimp] theorem truncUInt128_eq_fast : @truncUInt128 = @Fast.F128.truncUInt128 := by
  funext a
  exact (trunc_spec (f := fmt) false 128 a).symm

@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.F128.toInt32? := by
  funext a
  unfold toInt32? Fast.F128.toInt32?
  rw [toIntQ_spec (f := fmt) 32 (-(2 ^ 31)) (2 ^ 31 - 1) (by decide) (by decide) a]

@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.F128.toInt64? := by
  funext a
  unfold toInt64? Fast.F128.toInt64?
  rw [toIntQ_spec (f := fmt) 64 (-(2 ^ 63)) (2 ^ 63 - 1) (by decide) (by decide) a]

@[csimp] theorem toInt128?_eq_fast : @toInt128? = @Fast.F128.toInt128? := by
  funext a
  unfold toInt128? Fast.F128.toInt128?
  rw [toIntQ_spec (f := fmt) 128 (-(2 ^ 127)) (2 ^ 127 - 1) (by decide) (by decide) a]

@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.F128.toUInt32? := by
  funext a
  unfold toUInt32? Fast.F128.toUInt32?
  rw [toIntQ_spec (f := fmt) 32 0 (2 ^ 32 - 1) (by decide) (by decide) a]

@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.F128.toUInt64? := by
  funext a
  unfold toUInt64? Fast.F128.toUInt64?
  rw [toIntQ_spec (f := fmt) 64 0 (2 ^ 64 - 1) (by decide) (by decide) a]

@[csimp] theorem toUInt128?_eq_fast : @toUInt128? = @Fast.F128.toUInt128? := by
  funext a
  unfold toUInt128? Fast.F128.toUInt128?
  rw [toIntQ_spec (f := fmt) 128 0 (2 ^ 128 - 1) (by decide) (by decide) a]

end F128
end AArch64Float
