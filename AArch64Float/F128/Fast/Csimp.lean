/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Fast.API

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
open IEEEFloat.F128 (lift)

theorem wf : fmt.WF := by decide

/-- binary128's subnormals reach far enough for the guard-free square root. -/
theorem sqrtRange : (fmt.fracBits : Int) ≤ -fmt.emin := by decide

@[csimp] theorem addWith_eq_fast : @addWith = @Fast.F128.addWith := by
  funext rm a b
  exact congrArg lift ((addW_addG rm false a b).trans (add_spec wf rm a.toBits b.toBits)).symm

@[csimp] theorem add_eq_fast : @add = @Fast.F128.add := by
  funext a b
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((addW_addG .nearestEven false a b).trans (add_spec wf .nearestEven a.toBits b.toBits)).symm

@[csimp] theorem subWith_eq_fast : @subWith = @Fast.F128.subWith := by
  funext rm a b
  exact congrArg lift ((addW_addG rm true a b).trans (sub_spec wf rm a.toBits b.toBits)).symm

@[csimp] theorem sub_eq_fast : @sub = @Fast.F128.sub := by
  funext a b
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((addW_addG .nearestEven true a b).trans (sub_spec wf .nearestEven a.toBits b.toBits)).symm

@[csimp] theorem mulWith_eq_fast : @mulWith = @Fast.F128.mulWith := by
  funext rm a b
  exact congrArg lift ((mulW_mulG rm a b).trans (mul_spec wf rm a.toBits b.toBits)).symm

@[csimp] theorem mul_eq_fast : @mul = @Fast.F128.mul := by
  funext a b
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((mulW_mulG .nearestEven a b).trans (mul_spec wf .nearestEven a.toBits b.toBits)).symm

@[csimp] theorem divWith_eq_fast : @divWith = @Fast.F128.divWith := by
  funext rm a b
  exact congrArg lift ((divW_divG rm a b).trans (div_spec wf rm a.toBits b.toBits)).symm

@[csimp] theorem div_eq_fast : @div = @Fast.F128.div := by
  funext a b
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((divW_divG .nearestEven a b).trans (div_spec wf .nearestEven a.toBits b.toBits)).symm

@[csimp] theorem sqrtWith_eq_fast : @sqrtWith = @Fast.F128.sqrtWith := by
  funext rm a
  exact congrArg lift ((sqrtW_sqrtG rm a).trans (sqrt_spec wf sqrtRange rm a.toBits)).symm

@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.F128.sqrt := by
  funext a
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((sqrtW_sqrtG .nearestEven a).trans (sqrt_spec wf sqrtRange .nearestEven a.toBits)).symm

@[csimp] theorem fmaWith_eq_fast : @fmaWith = @Fast.F128.fmaWith := by
  funext rm x y z
  exact congrArg lift ((fmaW_fmaG rm x y z).trans (fma_spec wf rm x.toBits y.toBits z.toBits)).symm

@[csimp] theorem fma_eq_fast : @fma = @Fast.F128.fma := by
  funext x y z
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((fmaW_fmaG .nearestEven x y z).trans (fma_spec wf .nearestEven x.toBits y.toBits z.toBits)).symm

@[csimp] theorem compareWith_eq_fast : @compareWith = @Fast.F128.compareWith := by
  funext s a b
  exact ((compareWith_cmpG s a b).trans (compareG_eq wf s a.toBits b.toBits)).symm

@[csimp] theorem cmp_eq_fast : @cmp = @Fast.F128.cmp := by
  funext a b
  exact ((cmp_cmpG a b).trans (congrArg Prod.fst (compareG_eq wf false a.toBits b.toBits))).symm

@[csimp] theorem eqWith_eq_fast : @eqWith = @Fast.F128.eqWith := by
  funext a b
  exact ((eqWith_eqG a b).trans (eqG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem eq_eq_fast : @eq = @Fast.F128.eq := by
  funext a b
  exact congrArg Prod.fst ((eqWith_eqG a b).trans (eqG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem ltWith_eq_fast : @ltWith = @Fast.F128.ltWith := by
  funext a b
  exact ((ltWith_ltG a b).trans (ltG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem lt_eq_fast : @lt = @Fast.F128.lt := by
  funext a b
  exact congrArg Prod.fst ((ltWith_ltG a b).trans (ltG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem leWith_eq_fast : @leWith = @Fast.F128.leWith := by
  funext a b
  exact ((leWith_leG a b).trans (leG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem le_eq_fast : @le = @Fast.F128.le := by
  funext a b
  exact congrArg Prod.fst ((leWith_leG a b).trans (leG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem unorderedWith_eq_fast : @unorderedWith = @Fast.F128.unorderedWith := by
  funext a b
  exact ((unorderedWith_unorderedG a b).trans (unorderedG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem unordered_eq_fast : @unordered = @Fast.F128.unordered := by
  funext a b
  exact congrArg Prod.fst ((unorderedWith_unorderedG a b).trans (unorderedG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem toF16With_eq_fast : @toF16With = @Fast.F128.toF16With := by
  funext rm a
  exact congrArg F16.lift ((narrow_convG _ rm a).trans (conv_spec fmt Format.binary16 rm a.toBits)).symm

@[csimp] theorem toF16_eq_fast : @toF16 = @Fast.F128.toF16 := by
  funext a
  exact congrArg (fun r => F16.ofBits r.1)
    ((narrow_convG _ .nearestEven a).trans (conv_spec fmt Format.binary16 .nearestEven a.toBits)).symm

@[csimp] theorem ofF16With_eq_fast : @ofF16With = @Fast.F128.ofF16With := by
  funext a
  exact congrArg lift (conv_spec Format.binary16 fmt .nearestEven a.toBits).symm

@[csimp] theorem ofF16_eq_fast : @ofF16 = @Fast.F128.ofF16 := by
  funext a
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (conv_spec Format.binary16 fmt .nearestEven a.toBits).symm

@[csimp] theorem toF32With_eq_fast : @toF32With = @Fast.F128.toF32With := by
  funext rm a
  exact congrArg F32.lift ((narrow_convG _ rm a).trans (conv_spec fmt Format.binary32 rm a.toBits)).symm

@[csimp] theorem toF32_eq_fast : @toF32 = @Fast.F128.toF32 := by
  funext a
  exact congrArg (fun r => F32.ofBits r.1)
    ((narrow_convG _ .nearestEven a).trans (conv_spec fmt Format.binary32 .nearestEven a.toBits)).symm

@[csimp] theorem ofF32With_eq_fast : @ofF32With = @Fast.F128.ofF32With := by
  funext a
  exact congrArg lift (conv_spec Format.binary32 fmt .nearestEven a.toBits).symm

@[csimp] theorem ofF32_eq_fast : @ofF32 = @Fast.F128.ofF32 := by
  funext a
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (conv_spec Format.binary32 fmt .nearestEven a.toBits).symm

@[csimp] theorem toF64With_eq_fast : @toF64With = @Fast.F128.toF64With := by
  funext rm a
  exact congrArg F64.lift ((narrow_convG _ rm a).trans (conv_spec fmt Format.binary64 rm a.toBits)).symm

@[csimp] theorem toF64_eq_fast : @toF64 = @Fast.F128.toF64 := by
  funext a
  exact congrArg (fun r => F64.ofBits r.1)
    ((narrow_convG _ .nearestEven a).trans (conv_spec fmt Format.binary64 .nearestEven a.toBits)).symm

@[csimp] theorem ofF64With_eq_fast : @ofF64With = @Fast.F128.ofF64With := by
  funext a
  exact congrArg lift (conv_spec Format.binary64 fmt .nearestEven a.toBits).symm

@[csimp] theorem ofF64_eq_fast : @ofF64 = @Fast.F128.ofF64 := by
  funext a
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (conv_spec Format.binary64 fmt .nearestEven a.toBits).symm

@[csimp] theorem ofInt32With_eq_fast : @ofInt32With = @Fast.F128.ofInt32With := by
  funext x
  exact congrArg lift (ofInt_spec (f := fmt) .nearestEven x.toInt).symm

@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @Fast.F128.ofInt32 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1) (ofInt_spec (f := fmt) .nearestEven x.toInt).symm

@[csimp] theorem ofInt64With_eq_fast : @ofInt64With = @Fast.F128.ofInt64With := by
  funext x
  exact congrArg lift (ofInt_spec (f := fmt) .nearestEven x.toInt).symm

@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.F128.ofInt64 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1) (ofInt_spec (f := fmt) .nearestEven x.toInt).symm

@[csimp] theorem ofInt128With_eq_fast : @ofInt128With = @Fast.F128.ofInt128With := by
  funext rm x
  exact congrArg lift (ofInt_spec (f := fmt) rm x.toInt).symm

@[csimp] theorem ofInt128_eq_fast : @ofInt128 = @Fast.F128.ofInt128 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1) (ofInt_spec (f := fmt) .nearestEven x.toInt).symm

@[csimp] theorem ofUInt32With_eq_fast : @ofUInt32With = @Fast.F128.ofUInt32With := by
  funext x
  exact congrArg lift (ofInt_spec (f := fmt) .nearestEven (x.toNat : Int)).symm

@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @Fast.F128.ofUInt32 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (ofInt_spec (f := fmt) .nearestEven (x.toNat : Int)).symm

@[csimp] theorem ofUInt64With_eq_fast : @ofUInt64With = @Fast.F128.ofUInt64With := by
  funext x
  exact congrArg lift (ofInt_spec (f := fmt) .nearestEven (x.toNat : Int)).symm

@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.F128.ofUInt64 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (ofInt_spec (f := fmt) .nearestEven (x.toNat : Int)).symm

@[csimp] theorem ofUInt128With_eq_fast : @ofUInt128With = @Fast.F128.ofUInt128With := by
  funext rm x
  exact congrArg lift (ofInt_spec (f := fmt) rm (x.toNat : Int)).symm

@[csimp] theorem ofUInt128_eq_fast : @ofUInt128 = @Fast.F128.ofUInt128 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (ofInt_spec (f := fmt) .nearestEven (x.toNat : Int)).symm

@[csimp] theorem truncInt32With_eq_fast : @truncInt32With = @Fast.F128.truncInt32With := by
  funext a
  exact congrArg (fun r => (Int32.ofBitVec r.1, r.2))
    ((trunc_truncG true 32 a).trans (trunc_spec (f := fmt) true 32 a.toBits)).symm

@[csimp] theorem truncInt32_eq_fast : @truncInt32 = @Fast.F128.truncInt32 := by
  funext a
  exact congrArg (fun r => Int32.ofBitVec r.1)
    ((trunc_truncG true 32 a).trans (trunc_spec (f := fmt) true 32 a.toBits)).symm

@[csimp] theorem truncInt64With_eq_fast : @truncInt64With = @Fast.F128.truncInt64With := by
  funext a
  exact congrArg (fun r => (Int64.ofBitVec r.1, r.2))
    ((trunc_truncG true 64 a).trans (trunc_spec (f := fmt) true 64 a.toBits)).symm

@[csimp] theorem truncInt64_eq_fast : @truncInt64 = @Fast.F128.truncInt64 := by
  funext a
  exact congrArg (fun r => Int64.ofBitVec r.1)
    ((trunc_truncG true 64 a).trans (trunc_spec (f := fmt) true 64 a.toBits)).symm

@[csimp] theorem truncInt128With_eq_fast : @truncInt128With = @Fast.F128.truncInt128With := by
  funext a
  exact ((trunc_truncG true 128 a).trans (trunc_spec (f := fmt) true 128 a.toBits)).symm

@[csimp] theorem truncInt128_eq_fast : @truncInt128 = @Fast.F128.truncInt128 := by
  funext a
  exact congrArg Prod.fst ((trunc_truncG true 128 a).trans (trunc_spec (f := fmt) true 128 a.toBits)).symm

@[csimp] theorem truncUInt32With_eq_fast : @truncUInt32With = @Fast.F128.truncUInt32With := by
  funext a
  exact congrArg (fun r => (UInt32.ofBitVec r.1, r.2))
    ((trunc_truncG false 32 a).trans (trunc_spec (f := fmt) false 32 a.toBits)).symm

@[csimp] theorem truncUInt32_eq_fast : @truncUInt32 = @Fast.F128.truncUInt32 := by
  funext a
  exact congrArg (fun r => UInt32.ofBitVec r.1)
    ((trunc_truncG false 32 a).trans (trunc_spec (f := fmt) false 32 a.toBits)).symm

@[csimp] theorem truncUInt64With_eq_fast : @truncUInt64With = @Fast.F128.truncUInt64With := by
  funext a
  exact congrArg (fun r => (UInt64.ofBitVec r.1, r.2))
    ((trunc_truncG false 64 a).trans (trunc_spec (f := fmt) false 64 a.toBits)).symm

@[csimp] theorem truncUInt64_eq_fast : @truncUInt64 = @Fast.F128.truncUInt64 := by
  funext a
  exact congrArg (fun r => UInt64.ofBitVec r.1)
    ((trunc_truncG false 64 a).trans (trunc_spec (f := fmt) false 64 a.toBits)).symm

@[csimp] theorem truncUInt128With_eq_fast : @truncUInt128With = @Fast.F128.truncUInt128With := by
  funext a
  exact ((trunc_truncG false 128 a).trans (trunc_spec (f := fmt) false 128 a.toBits)).symm

@[csimp] theorem truncUInt128_eq_fast : @truncUInt128 = @Fast.F128.truncUInt128 := by
  funext a
  exact congrArg Prod.fst ((trunc_truncG false 128 a).trans (trunc_spec (f := fmt) false 128 a.toBits)).symm

@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.F128.toInt32? := by
  funext a
  unfold toInt32? Fast.F128.toInt32?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 32 (-(2 ^ 31)) (2 ^ 31 - 1) (by decide) (by decide) a.toBits]

@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.F128.toInt64? := by
  funext a
  unfold toInt64? Fast.F128.toInt64?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 64 (-(2 ^ 63)) (2 ^ 63 - 1) (by decide) (by decide) a.toBits]

@[csimp] theorem toInt128?_eq_fast : @toInt128? = @Fast.F128.toInt128? := by
  funext a
  unfold toInt128? Fast.F128.toInt128?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 128 (-(2 ^ 127)) (2 ^ 127 - 1) (by decide) (by decide) a.toBits]

@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.F128.toUInt32? := by
  funext a
  unfold toUInt32? Fast.F128.toUInt32?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 32 0 (2 ^ 32 - 1) (by decide) (by decide) a.toBits]

@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.F128.toUInt64? := by
  funext a
  unfold toUInt64? Fast.F128.toUInt64?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 64 0 (2 ^ 64 - 1) (by decide) (by decide) a.toBits]

@[csimp] theorem toUInt128?_eq_fast : @toUInt128? = @Fast.F128.toUInt128? := by
  funext a
  unfold toUInt128? Fast.F128.toUInt128?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 128 0 (2 ^ 128 - 1) (by decide) (by decide) a.toBits]

end F128
end AArch64Float
