/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Half
public import X86Float.Ref.Correct

open IEEEFloat

@[expose] public section

/-!
# `@[csimp]` hooks: the binary16 and bfloat16 API runs the fast implementations

Each theorem states that a public `X86Float.F16` / `X86Float.BF16`
function (defined as the specification at `x86Policy`) equals its
`X86Float.Fast` counterpart (`X86Float/Fast/Half.lean`); the compiler then
uses the fast version.  The proofs go through `Fast.*_eq_ref` and
`IEEEFloat.Ref.*_eq_spec`.  As for `F32`/`F64` (`X86Float/Fast/Csimp.lean`),
the default-rounding projections have hooks of their own, and
`defaultNaN` is a constant and needs none.
-/

namespace X86Float

namespace F16

@[csimp] theorem addWith_eq_fast : @addWith = @Fast.F16.addWith := by
  funext rm a b; rw [Fast.F16.addWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.add_eq_spec ..).symm
@[csimp] theorem subWith_eq_fast : @subWith = @Fast.F16.subWith := by
  funext rm a b; rw [Fast.F16.subWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.sub_eq_spec ..).symm
@[csimp] theorem mulWith_eq_fast : @mulWith = @Fast.F16.mulWith := by
  funext rm a b; rw [Fast.F16.mulWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.mul_eq_spec ..).symm
@[csimp] theorem divWith_eq_fast : @divWith = @Fast.F16.divWith := by
  funext rm a b; rw [Fast.F16.divWith_eq_ref]; exact congrArg _ (SSE.ref_div_eq_spec ..).symm
@[csimp] theorem sqrtWith_eq_fast : @sqrtWith = @Fast.F16.sqrtWith := by
  funext rm a; rw [Fast.F16.sqrtWith_eq_ref]; exact congrArg _ (SSE.ref_sqrt_eq_spec ..).symm
@[csimp] theorem fmaWith_eq_fast : @fmaWith = @Fast.F16.fmaWith := by
  funext rm x y z; rw [Fast.F16.fmaWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.fma_eq_spec ..).symm
@[csimp] theorem ofInt32With_eq_fast : @ofInt32With = @Fast.F16.ofInt32With := by
  funext rm n; rw [Fast.F16.ofInt32With, Fast.F16.ofIntWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.ofInt_eq_spec ..).symm
@[csimp] theorem ofInt64With_eq_fast : @ofInt64With = @Fast.F16.ofInt64With := by
  funext rm n; rw [Fast.F16.ofInt64With, Fast.F16.ofIntWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.ofInt_eq_spec ..).symm
@[csimp] theorem ofUInt32With_eq_fast : @ofUInt32With = @Fast.F16.ofUInt32With := by
  funext rm n; rw [Fast.F16.ofUInt32With, Fast.F16.ofIntWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.ofInt_eq_spec ..).symm
@[csimp] theorem ofUInt64With_eq_fast : @ofUInt64With = @Fast.F16.ofUInt64With := by
  funext rm n; rw [Fast.F16.ofUInt64With, Fast.F16.ofIntWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.ofInt_eq_spec ..).symm
@[csimp] theorem toF32With_eq_fast : @toF32With = @Fast.F16.toF32With := by
  funext a; rw [Fast.F16.toF32With_eq_ref]; exact congrArg _ (IEEEFloat.Ref.convert_eq_spec ..).symm
@[csimp] theorem toF64With_eq_fast : @toF64With = @Fast.F16.toF64With := by
  funext a; rw [Fast.F16.toF64With_eq_ref]; exact congrArg _ (IEEEFloat.Ref.convert_eq_spec ..).symm
@[csimp] theorem ofF32With_eq_fast : @ofF32With = @Fast.F16.ofF32With := by
  funext rm a; rw [Fast.F16.ofF32With_eq_ref]; exact congrArg _ (IEEEFloat.Ref.convert_eq_spec ..).symm
@[csimp] theorem ofF64With_eq_fast : @ofF64With = @Fast.F16.ofF64With := by
  funext rm a; rw [Fast.F16.ofF64With_eq_ref]; exact congrArg _ (IEEEFloat.Ref.convert_eq_spec ..).symm

@[csimp] theorem cmp_eq_fast : @cmp = @Fast.F16.cmp := by
  funext a b; rw [Fast.F16.cmp_eq_spec]; rfl
@[csimp] theorem ucomi_eq_fast : @ucomi = @Fast.F16.ucomi := by
  funext a b; rw [Fast.F16.ucomi_eq_spec]; rfl
@[csimp] theorem comi_eq_fast : @comi = @Fast.F16.comi := by
  funext a b; rw [Fast.F16.comi_eq_spec]; rfl
@[csimp] theorem minWith_eq_fast : @minWith = @Fast.F16.minWith := by
  funext a b; rw [Fast.F16.minWith_eq_spec]; rfl
@[csimp] theorem maxWith_eq_fast : @maxWith = @Fast.F16.maxWith := by
  funext a b; rw [Fast.F16.maxWith_eq_spec]; rfl
@[csimp] theorem eq_eq_fast : @eq = @Fast.F16.eq := by
  funext a b; simp only [eq, Fast.F16.eq, Fast.F16.cmp_eq_spec]; rfl
@[csimp] theorem lt_eq_fast : @lt = @Fast.F16.lt := by
  funext a b; simp only [lt, Fast.F16.lt, Fast.F16.cmp_eq_spec]; rfl
@[csimp] theorem le_eq_fast : @le = @Fast.F16.le := by
  funext a b; simp only [le, Fast.F16.le, Fast.F16.cmp_eq_spec]; rfl
@[csimp] theorem unordered_eq_fast : @unordered = @Fast.F16.unordered := by
  funext a b; simp only [unordered, Fast.F16.unordered, Fast.F16.cmp_eq_spec]; rfl

@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.F16.toInt32? := by
  funext a; exact (Fast.F16.toInt32?_eq a).symm
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.F16.toInt64? := by
  funext a; exact (Fast.F16.toInt64?_eq a).symm
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.F16.toUInt32? := by
  funext a; exact (Fast.F16.toUInt32?_eq a).symm
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.F16.toUInt64? := by
  funext a; exact (Fast.F16.toUInt64?_eq a).symm

/-! The default-rounding projections, compiled in `X86Float/APIHalf/Basic.lean` where the
hooks above are not visible. -/

@[csimp] theorem add_eq_fast : @add = @Fast.F16.add := by
  funext a b; simp only [add, Fast.F16.add, addWith_eq_fast]
@[csimp] theorem sub_eq_fast : @sub = @Fast.F16.sub := by
  funext a b; simp only [sub, Fast.F16.sub, subWith_eq_fast]
@[csimp] theorem mul_eq_fast : @mul = @Fast.F16.mul := by
  funext a b; simp only [mul, Fast.F16.mul, mulWith_eq_fast]
@[csimp] theorem div_eq_fast : @div = @Fast.F16.div := by
  funext a b; simp only [div, Fast.F16.div, divWith_eq_fast]
@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.F16.sqrt := by
  funext a; simp only [sqrt, Fast.F16.sqrt, sqrtWith_eq_fast]
@[csimp] theorem fma_eq_fast : @fma = @Fast.F16.fma := by
  funext x y z; simp only [fma, Fast.F16.fma, fmaWith_eq_fast]
@[csimp] theorem min_eq_fast : @min = @Fast.F16.min := by
  funext a b; simp only [min, Fast.F16.min, minWith_eq_fast, Fast.F16.minWith]
@[csimp] theorem max_eq_fast : @max = @Fast.F16.max := by
  funext a b; simp only [max, Fast.F16.max, maxWith_eq_fast, Fast.F16.maxWith]
@[csimp] theorem cmpRflags_eq_fast : @cmpRflags = @Fast.F16.cmpRflags := by
  funext a b; simp only [cmpRflags, Fast.F16.cmpRflags, cmp_eq_fast]
@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @Fast.F16.ofInt32 := by
  funext n; simp only [ofInt32, Fast.F16.ofInt32, ofInt32With_eq_fast, Fast.F16.ofInt32With]
@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.F16.ofInt64 := by
  funext n; simp only [ofInt64, Fast.F16.ofInt64, ofInt64With_eq_fast, Fast.F16.ofInt64With]
@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @Fast.F16.ofUInt32 := by
  funext n; simp only [ofUInt32, Fast.F16.ofUInt32, ofUInt32With_eq_fast, Fast.F16.ofUInt32With]
@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.F16.ofUInt64 := by
  funext n; simp only [ofUInt64, Fast.F16.ofUInt64, ofUInt64With_eq_fast, Fast.F16.ofUInt64With]
@[csimp] theorem toF32_eq_fast : @toF32 = @Fast.F16.toF32 := by
  funext a; simp only [toF32, Fast.F16.toF32, toF32With_eq_fast]
@[csimp] theorem toF64_eq_fast : @toF64 = @Fast.F16.toF64 := by
  funext a; simp only [toF64, Fast.F16.toF64, toF64With_eq_fast]
@[csimp] theorem ofF32_eq_fast : @ofF32 = @Fast.F16.ofF32 := by
  funext a; simp only [ofF32, Fast.F16.ofF32, ofF32With_eq_fast]
@[csimp] theorem ofF64_eq_fast : @ofF64 = @Fast.F16.ofF64 := by
  funext a; simp only [ofF64, Fast.F16.ofF64, ofF64With_eq_fast]

end F16

namespace BF16

@[csimp] theorem addWith_eq_fast : @addWith = @Fast.BF16.addWith := by
  funext rm a b; rw [Fast.BF16.addWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.add_eq_spec ..).symm
@[csimp] theorem subWith_eq_fast : @subWith = @Fast.BF16.subWith := by
  funext rm a b; rw [Fast.BF16.subWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.sub_eq_spec ..).symm
@[csimp] theorem mulWith_eq_fast : @mulWith = @Fast.BF16.mulWith := by
  funext rm a b; rw [Fast.BF16.mulWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.mul_eq_spec ..).symm
@[csimp] theorem divWith_eq_fast : @divWith = @Fast.BF16.divWith := by
  funext rm a b; rw [Fast.BF16.divWith_eq_ref]; exact congrArg _ (SSE.ref_div_eq_spec ..).symm
@[csimp] theorem sqrtWith_eq_fast : @sqrtWith = @Fast.BF16.sqrtWith := by
  funext rm a; rw [Fast.BF16.sqrtWith_eq_ref]; exact congrArg _ (SSE.ref_sqrt_eq_spec ..).symm
@[csimp] theorem fmaWith_eq_fast : @fmaWith = @Fast.BF16.fmaWith := by
  funext rm x y z; rw [Fast.BF16.fmaWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.fma_eq_spec ..).symm
@[csimp] theorem ofInt32With_eq_fast : @ofInt32With = @Fast.BF16.ofInt32With := by
  funext rm n; rw [Fast.BF16.ofInt32With, Fast.BF16.ofIntWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.ofInt_eq_spec ..).symm
@[csimp] theorem ofInt64With_eq_fast : @ofInt64With = @Fast.BF16.ofInt64With := by
  funext rm n; rw [Fast.BF16.ofInt64With, Fast.BF16.ofIntWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.ofInt_eq_spec ..).symm
@[csimp] theorem ofUInt32With_eq_fast : @ofUInt32With = @Fast.BF16.ofUInt32With := by
  funext rm n; rw [Fast.BF16.ofUInt32With, Fast.BF16.ofIntWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.ofInt_eq_spec ..).symm
@[csimp] theorem ofUInt64With_eq_fast : @ofUInt64With = @Fast.BF16.ofUInt64With := by
  funext rm n; rw [Fast.BF16.ofUInt64With, Fast.BF16.ofIntWith_eq_ref]; exact congrArg _ (IEEEFloat.Ref.ofInt_eq_spec ..).symm
@[csimp] theorem toF32With_eq_fast : @toF32With = @Fast.BF16.toF32With := by
  funext a; rw [Fast.BF16.toF32With_eq_ref]; exact congrArg _ (IEEEFloat.Ref.convert_eq_spec ..).symm
@[csimp] theorem toF64With_eq_fast : @toF64With = @Fast.BF16.toF64With := by
  funext a; rw [Fast.BF16.toF64With_eq_ref]; exact congrArg _ (IEEEFloat.Ref.convert_eq_spec ..).symm
@[csimp] theorem ofF32With_eq_fast : @ofF32With = @Fast.BF16.ofF32With := by
  funext rm a; rw [Fast.BF16.ofF32With_eq_ref]; exact congrArg _ (IEEEFloat.Ref.convert_eq_spec ..).symm
@[csimp] theorem ofF64With_eq_fast : @ofF64With = @Fast.BF16.ofF64With := by
  funext rm a; rw [Fast.BF16.ofF64With_eq_ref]; exact congrArg _ (IEEEFloat.Ref.convert_eq_spec ..).symm

@[csimp] theorem cmp_eq_fast : @cmp = @Fast.BF16.cmp := by
  funext a b; rw [Fast.BF16.cmp_eq_spec]; rfl
@[csimp] theorem ucomi_eq_fast : @ucomi = @Fast.BF16.ucomi := by
  funext a b; rw [Fast.BF16.ucomi_eq_spec]; rfl
@[csimp] theorem comi_eq_fast : @comi = @Fast.BF16.comi := by
  funext a b; rw [Fast.BF16.comi_eq_spec]; rfl
@[csimp] theorem minWith_eq_fast : @minWith = @Fast.BF16.minWith := by
  funext a b; rw [Fast.BF16.minWith_eq_spec]; rfl
@[csimp] theorem maxWith_eq_fast : @maxWith = @Fast.BF16.maxWith := by
  funext a b; rw [Fast.BF16.maxWith_eq_spec]; rfl
@[csimp] theorem eq_eq_fast : @eq = @Fast.BF16.eq := by
  funext a b; simp only [eq, Fast.BF16.eq, Fast.BF16.cmp_eq_spec]; rfl
@[csimp] theorem lt_eq_fast : @lt = @Fast.BF16.lt := by
  funext a b; simp only [lt, Fast.BF16.lt, Fast.BF16.cmp_eq_spec]; rfl
@[csimp] theorem le_eq_fast : @le = @Fast.BF16.le := by
  funext a b; simp only [le, Fast.BF16.le, Fast.BF16.cmp_eq_spec]; rfl
@[csimp] theorem unordered_eq_fast : @unordered = @Fast.BF16.unordered := by
  funext a b; simp only [unordered, Fast.BF16.unordered, Fast.BF16.cmp_eq_spec]; rfl

@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.BF16.toInt32? := by
  funext a; exact (Fast.BF16.toInt32?_eq a).symm
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.BF16.toInt64? := by
  funext a; exact (Fast.BF16.toInt64?_eq a).symm
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.BF16.toUInt32? := by
  funext a; exact (Fast.BF16.toUInt32?_eq a).symm
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.BF16.toUInt64? := by
  funext a; exact (Fast.BF16.toUInt64?_eq a).symm

/-! The default-rounding projections, compiled in `X86Float/APIHalf/Basic.lean` where the
hooks above are not visible. -/

@[csimp] theorem add_eq_fast : @add = @Fast.BF16.add := by
  funext a b; simp only [add, Fast.BF16.add, addWith_eq_fast]
@[csimp] theorem sub_eq_fast : @sub = @Fast.BF16.sub := by
  funext a b; simp only [sub, Fast.BF16.sub, subWith_eq_fast]
@[csimp] theorem mul_eq_fast : @mul = @Fast.BF16.mul := by
  funext a b; simp only [mul, Fast.BF16.mul, mulWith_eq_fast]
@[csimp] theorem div_eq_fast : @div = @Fast.BF16.div := by
  funext a b; simp only [div, Fast.BF16.div, divWith_eq_fast]
@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.BF16.sqrt := by
  funext a; simp only [sqrt, Fast.BF16.sqrt, sqrtWith_eq_fast]
@[csimp] theorem fma_eq_fast : @fma = @Fast.BF16.fma := by
  funext x y z; simp only [fma, Fast.BF16.fma, fmaWith_eq_fast]
@[csimp] theorem min_eq_fast : @min = @Fast.BF16.min := by
  funext a b; simp only [min, Fast.BF16.min, minWith_eq_fast, Fast.BF16.minWith]
@[csimp] theorem max_eq_fast : @max = @Fast.BF16.max := by
  funext a b; simp only [max, Fast.BF16.max, maxWith_eq_fast, Fast.BF16.maxWith]
@[csimp] theorem cmpRflags_eq_fast : @cmpRflags = @Fast.BF16.cmpRflags := by
  funext a b; simp only [cmpRflags, Fast.BF16.cmpRflags, cmp_eq_fast]
@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @Fast.BF16.ofInt32 := by
  funext n; simp only [ofInt32, Fast.BF16.ofInt32, ofInt32With_eq_fast, Fast.BF16.ofInt32With]
@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.BF16.ofInt64 := by
  funext n; simp only [ofInt64, Fast.BF16.ofInt64, ofInt64With_eq_fast, Fast.BF16.ofInt64With]
@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @Fast.BF16.ofUInt32 := by
  funext n; simp only [ofUInt32, Fast.BF16.ofUInt32, ofUInt32With_eq_fast, Fast.BF16.ofUInt32With]
@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.BF16.ofUInt64 := by
  funext n; simp only [ofUInt64, Fast.BF16.ofUInt64, ofUInt64With_eq_fast, Fast.BF16.ofUInt64With]
@[csimp] theorem toF32_eq_fast : @toF32 = @Fast.BF16.toF32 := by
  funext a; simp only [toF32, Fast.BF16.toF32, toF32With_eq_fast]
@[csimp] theorem toF64_eq_fast : @toF64 = @Fast.BF16.toF64 := by
  funext a; simp only [toF64, Fast.BF16.toF64, toF64With_eq_fast]
@[csimp] theorem ofF32_eq_fast : @ofF32 = @Fast.BF16.ofF32 := by
  funext a; simp only [ofF32, Fast.BF16.ofF32, ofF32With_eq_fast]
@[csimp] theorem ofF64_eq_fast : @ofF64 = @Fast.BF16.ofF64 := by
  funext a; simp only [ofF64, Fast.BF16.ofF64, ofF64With_eq_fast]

end BF16

end X86Float
