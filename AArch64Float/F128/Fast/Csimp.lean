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
`F128.<name>_eq_fast : @F128.<name> = @F128.Fast.<name>`, proved from the
kernels' equations with the specification (`F128.Fast.add_spec` …, through
the reference implementation).  Code compiled where these hooks are
visible (anything importing `AArch64Float.F128` or `AArch64Float`) runs the
`Nat` kernels instead of the specification over `Rat`; the kernel
(`decide +kernel`) still evaluates the specification.  Each default form
(`add`, compiled in `Basic.lean` as a projection of `addWith`) has its own
hook.
-/

namespace AArch64Float
namespace F128

open IEEEFloat F128.Fast
open IEEEFloat.F128 (lift)

theorem wf : fmt.WF := by decide

/-- binary128's subnormals reach far enough for the guard-free square root. -/
theorem sqrtRange : (fmt.fracBits : Int) ≤ -fmt.emin := by decide

@[csimp] theorem addWith_eq_fast : @addWith = @F128.Fast.addWith := by
  funext rm a b
  exact congrArg lift ((addW_addG rm false a b).trans (add_spec wf rm a.toBits b.toBits)).symm

@[csimp] theorem add_eq_fast : @add = @F128.Fast.add := by
  funext a b
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((addW_addG .nearestEven false a b).trans (add_spec wf .nearestEven a.toBits b.toBits)).symm

@[csimp] theorem subWith_eq_fast : @subWith = @F128.Fast.subWith := by
  funext rm a b
  exact congrArg lift ((addW_addG rm true a b).trans (sub_spec wf rm a.toBits b.toBits)).symm

@[csimp] theorem sub_eq_fast : @sub = @F128.Fast.sub := by
  funext a b
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((addW_addG .nearestEven true a b).trans (sub_spec wf .nearestEven a.toBits b.toBits)).symm

@[csimp] theorem mulWith_eq_fast : @mulWith = @F128.Fast.mulWith := by
  funext rm a b
  exact congrArg lift ((mulW_mulG rm a b).trans (mul_spec wf rm a.toBits b.toBits)).symm

@[csimp] theorem mul_eq_fast : @mul = @F128.Fast.mul := by
  funext a b
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((mulW_mulG .nearestEven a b).trans (mul_spec wf .nearestEven a.toBits b.toBits)).symm

@[csimp] theorem divWith_eq_fast : @divWith = @F128.Fast.divWith := by
  funext rm a b
  exact congrArg lift ((divW_divG rm a b).trans (div_spec wf rm a.toBits b.toBits)).symm

@[csimp] theorem div_eq_fast : @div = @F128.Fast.div := by
  funext a b
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((divW_divG .nearestEven a b).trans (div_spec wf .nearestEven a.toBits b.toBits)).symm

@[csimp] theorem sqrtWith_eq_fast : @sqrtWith = @F128.Fast.sqrtWith := by
  funext rm a
  exact congrArg lift ((sqrtW_sqrtG rm a).trans (sqrt_spec wf sqrtRange rm a.toBits)).symm

@[csimp] theorem sqrt_eq_fast : @sqrt = @F128.Fast.sqrt := by
  funext a
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((sqrtW_sqrtG .nearestEven a).trans (sqrt_spec wf sqrtRange .nearestEven a.toBits)).symm

@[csimp] theorem fmaWith_eq_fast : @fmaWith = @F128.Fast.fmaWith := by
  funext rm x y z
  exact congrArg lift ((fmaW_fmaG rm x y z).trans (fma_spec wf rm x.toBits y.toBits z.toBits)).symm

@[csimp] theorem fma_eq_fast : @fma = @F128.Fast.fma := by
  funext x y z
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    ((fmaW_fmaG .nearestEven x y z).trans (fma_spec wf .nearestEven x.toBits y.toBits z.toBits)).symm

@[csimp] theorem compareWith_eq_fast : @compareWith = @F128.Fast.compareWith := by
  funext s a b
  exact ((compareWith_cmpG s a b).trans (compareG_eq wf s a.toBits b.toBits)).symm

@[csimp] theorem cmp_eq_fast : @cmp = @F128.Fast.cmp := by
  funext a b
  exact ((cmp_cmpG a b).trans (congrArg Prod.fst (compareG_eq wf false a.toBits b.toBits))).symm

@[csimp] theorem eqWith_eq_fast : @eqWith = @F128.Fast.eqWith := by
  funext a b
  exact ((eqWith_eqG a b).trans (eqG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem eq_eq_fast : @eq = @F128.Fast.eq := by
  funext a b
  exact congrArg Prod.fst ((eqWith_eqG a b).trans (eqG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem ltWith_eq_fast : @ltWith = @F128.Fast.ltWith := by
  funext a b
  exact ((ltWith_ltG a b).trans (ltG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem lt_eq_fast : @lt = @F128.Fast.lt := by
  funext a b
  exact congrArg Prod.fst ((ltWith_ltG a b).trans (ltG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem leWith_eq_fast : @leWith = @F128.Fast.leWith := by
  funext a b
  exact ((leWith_leG a b).trans (leG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem le_eq_fast : @le = @F128.Fast.le := by
  funext a b
  exact congrArg Prod.fst ((leWith_leG a b).trans (leG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem unorderedWith_eq_fast : @unorderedWith = @F128.Fast.unorderedWith := by
  funext a b
  exact ((unorderedWith_unorderedG a b).trans (unorderedG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem unordered_eq_fast : @unordered = @F128.Fast.unordered := by
  funext a b
  exact congrArg Prod.fst ((unorderedWith_unorderedG a b).trans (unorderedG_eq wf a.toBits b.toBits)).symm

@[csimp] theorem toF16With_eq_fast : @toF16With = @F128.Fast.toF16With := by
  funext rm a
  exact congrArg F16.lift ((narrow_convG _ rm a).trans (conv_spec fmt Format.binary16 rm a.toBits)).symm

@[csimp] theorem toF16_eq_fast : @toF16 = @F128.Fast.toF16 := by
  funext a
  exact congrArg (fun r => F16.ofBits r.1)
    ((narrow_convG _ .nearestEven a).trans (conv_spec fmt Format.binary16 .nearestEven a.toBits)).symm

@[csimp] theorem ofF16With_eq_fast : @ofF16With = @F128.Fast.ofF16With := by
  funext a
  exact congrArg lift (conv_spec Format.binary16 fmt .nearestEven a.toBits).symm

@[csimp] theorem ofF16_eq_fast : @ofF16 = @F128.Fast.ofF16 := by
  funext a
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (conv_spec Format.binary16 fmt .nearestEven a.toBits).symm

@[csimp] theorem toF32With_eq_fast : @toF32With = @F128.Fast.toF32With := by
  funext rm a
  exact congrArg F32.lift ((narrow_convG _ rm a).trans (conv_spec fmt Format.binary32 rm a.toBits)).symm

@[csimp] theorem toF32_eq_fast : @toF32 = @F128.Fast.toF32 := by
  funext a
  exact congrArg (fun r => F32.ofBits r.1)
    ((narrow_convG _ .nearestEven a).trans (conv_spec fmt Format.binary32 .nearestEven a.toBits)).symm

@[csimp] theorem ofF32With_eq_fast : @ofF32With = @F128.Fast.ofF32With := by
  funext a
  exact congrArg lift (conv_spec Format.binary32 fmt .nearestEven a.toBits).symm

@[csimp] theorem ofF32_eq_fast : @ofF32 = @F128.Fast.ofF32 := by
  funext a
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (conv_spec Format.binary32 fmt .nearestEven a.toBits).symm

@[csimp] theorem toF64With_eq_fast : @toF64With = @F128.Fast.toF64With := by
  funext rm a
  exact congrArg F64.lift ((narrow_convG _ rm a).trans (conv_spec fmt Format.binary64 rm a.toBits)).symm

@[csimp] theorem toF64_eq_fast : @toF64 = @F128.Fast.toF64 := by
  funext a
  exact congrArg (fun r => F64.ofBits r.1)
    ((narrow_convG _ .nearestEven a).trans (conv_spec fmt Format.binary64 .nearestEven a.toBits)).symm

@[csimp] theorem ofF64With_eq_fast : @ofF64With = @F128.Fast.ofF64With := by
  funext a
  exact congrArg lift (conv_spec Format.binary64 fmt .nearestEven a.toBits).symm

@[csimp] theorem ofF64_eq_fast : @ofF64 = @F128.Fast.ofF64 := by
  funext a
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (conv_spec Format.binary64 fmt .nearestEven a.toBits).symm

@[csimp] theorem ofInt32With_eq_fast : @ofInt32With = @F128.Fast.ofInt32With := by
  funext x
  exact congrArg lift (ofInt_spec (f := fmt) .nearestEven x.toInt).symm

@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @F128.Fast.ofInt32 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1) (ofInt_spec (f := fmt) .nearestEven x.toInt).symm

@[csimp] theorem ofInt64With_eq_fast : @ofInt64With = @F128.Fast.ofInt64With := by
  funext x
  exact congrArg lift (ofInt_spec (f := fmt) .nearestEven x.toInt).symm

@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @F128.Fast.ofInt64 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1) (ofInt_spec (f := fmt) .nearestEven x.toInt).symm

@[csimp] theorem ofInt128With_eq_fast : @ofInt128With = @F128.Fast.ofInt128With := by
  funext rm x
  exact congrArg lift (ofInt_spec (f := fmt) rm x.toInt).symm

@[csimp] theorem ofInt128_eq_fast : @ofInt128 = @F128.Fast.ofInt128 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1) (ofInt_spec (f := fmt) .nearestEven x.toInt).symm

@[csimp] theorem ofUInt32With_eq_fast : @ofUInt32With = @F128.Fast.ofUInt32With := by
  funext x
  exact congrArg lift (ofInt_spec (f := fmt) .nearestEven (x.toNat : Int)).symm

@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @F128.Fast.ofUInt32 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (ofInt_spec (f := fmt) .nearestEven (x.toNat : Int)).symm

@[csimp] theorem ofUInt64With_eq_fast : @ofUInt64With = @F128.Fast.ofUInt64With := by
  funext x
  exact congrArg lift (ofInt_spec (f := fmt) .nearestEven (x.toNat : Int)).symm

@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @F128.Fast.ofUInt64 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (ofInt_spec (f := fmt) .nearestEven (x.toNat : Int)).symm

@[csimp] theorem ofUInt128With_eq_fast : @ofUInt128With = @F128.Fast.ofUInt128With := by
  funext rm x
  exact congrArg lift (ofInt_spec (f := fmt) rm (x.toNat : Int)).symm

@[csimp] theorem ofUInt128_eq_fast : @ofUInt128 = @F128.Fast.ofUInt128 := by
  funext x
  exact congrArg (fun r => IEEEFloat.F128.ofBits r.1)
    (ofInt_spec (f := fmt) .nearestEven (x.toNat : Int)).symm

@[csimp] theorem truncInt32With_eq_fast : @truncInt32With = @F128.Fast.truncInt32With := by
  funext a
  exact congrArg (fun r => (Int32.ofBitVec r.1, r.2))
    ((trunc_truncG true 32 a).trans (trunc_spec (f := fmt) true 32 a.toBits)).symm

@[csimp] theorem truncInt32_eq_fast : @truncInt32 = @F128.Fast.truncInt32 := by
  funext a
  exact congrArg (fun r => Int32.ofBitVec r.1)
    ((trunc_truncG true 32 a).trans (trunc_spec (f := fmt) true 32 a.toBits)).symm

@[csimp] theorem truncInt64With_eq_fast : @truncInt64With = @F128.Fast.truncInt64With := by
  funext a
  exact congrArg (fun r => (Int64.ofBitVec r.1, r.2))
    ((trunc_truncG true 64 a).trans (trunc_spec (f := fmt) true 64 a.toBits)).symm

@[csimp] theorem truncInt64_eq_fast : @truncInt64 = @F128.Fast.truncInt64 := by
  funext a
  exact congrArg (fun r => Int64.ofBitVec r.1)
    ((trunc_truncG true 64 a).trans (trunc_spec (f := fmt) true 64 a.toBits)).symm

@[csimp] theorem truncInt128With_eq_fast : @truncInt128With = @F128.Fast.truncInt128With := by
  funext a
  exact ((trunc_truncG true 128 a).trans (trunc_spec (f := fmt) true 128 a.toBits)).symm

@[csimp] theorem truncInt128_eq_fast : @truncInt128 = @F128.Fast.truncInt128 := by
  funext a
  exact congrArg Prod.fst ((trunc_truncG true 128 a).trans (trunc_spec (f := fmt) true 128 a.toBits)).symm

@[csimp] theorem truncUInt32With_eq_fast : @truncUInt32With = @F128.Fast.truncUInt32With := by
  funext a
  exact congrArg (fun r => (UInt32.ofBitVec r.1, r.2))
    ((trunc_truncG false 32 a).trans (trunc_spec (f := fmt) false 32 a.toBits)).symm

@[csimp] theorem truncUInt32_eq_fast : @truncUInt32 = @F128.Fast.truncUInt32 := by
  funext a
  exact congrArg (fun r => UInt32.ofBitVec r.1)
    ((trunc_truncG false 32 a).trans (trunc_spec (f := fmt) false 32 a.toBits)).symm

@[csimp] theorem truncUInt64With_eq_fast : @truncUInt64With = @F128.Fast.truncUInt64With := by
  funext a
  exact congrArg (fun r => (UInt64.ofBitVec r.1, r.2))
    ((trunc_truncG false 64 a).trans (trunc_spec (f := fmt) false 64 a.toBits)).symm

@[csimp] theorem truncUInt64_eq_fast : @truncUInt64 = @F128.Fast.truncUInt64 := by
  funext a
  exact congrArg (fun r => UInt64.ofBitVec r.1)
    ((trunc_truncG false 64 a).trans (trunc_spec (f := fmt) false 64 a.toBits)).symm

@[csimp] theorem truncUInt128With_eq_fast : @truncUInt128With = @F128.Fast.truncUInt128With := by
  funext a
  exact ((trunc_truncG false 128 a).trans (trunc_spec (f := fmt) false 128 a.toBits)).symm

@[csimp] theorem truncUInt128_eq_fast : @truncUInt128 = @F128.Fast.truncUInt128 := by
  funext a
  exact congrArg Prod.fst ((trunc_truncG false 128 a).trans (trunc_spec (f := fmt) false 128 a.toBits)).symm

@[csimp] theorem toInt32?_eq_fast : @toInt32? = @F128.Fast.toInt32? := by
  funext a
  unfold toInt32? F128.Fast.toInt32?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 32 (-(2 ^ 31)) (2 ^ 31 - 1) (by decide) (by decide) a.toBits]

@[csimp] theorem toInt64?_eq_fast : @toInt64? = @F128.Fast.toInt64? := by
  funext a
  unfold toInt64? F128.Fast.toInt64?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 64 (-(2 ^ 63)) (2 ^ 63 - 1) (by decide) (by decide) a.toBits]

@[csimp] theorem toInt128?_eq_fast : @toInt128? = @F128.Fast.toInt128? := by
  funext a
  unfold toInt128? F128.Fast.toInt128?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 128 (-(2 ^ 127)) (2 ^ 127 - 1) (by decide) (by decide) a.toBits]

@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @F128.Fast.toUInt32? := by
  funext a
  unfold toUInt32? F128.Fast.toUInt32?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 32 0 (2 ^ 32 - 1) (by decide) (by decide) a.toBits]

@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @F128.Fast.toUInt64? := by
  funext a
  unfold toUInt64? F128.Fast.toUInt64?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 64 0 (2 ^ 64 - 1) (by decide) (by decide) a.toBits]

@[csimp] theorem toUInt128?_eq_fast : @toUInt128? = @F128.Fast.toUInt128? := by
  funext a
  unfold toUInt128? F128.Fast.toUInt128?
  rw [toIntW_toIntQ, toIntQ_spec (f := fmt) 128 0 (2 ^ 128 - 1) (by decide) (by decide) a.toBits]

end F128
end AArch64Float
