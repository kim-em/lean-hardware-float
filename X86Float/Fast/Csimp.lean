/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.APIRest
public import X86Float.Ref.Correct

open IEEEFloat

@[expose] public section

/-!
# `@[csimp]` hooks: the public API runs the fast implementations

Each theorem states that a public `X86Float.F32` / `X86Float.F64` function
(defined via `Spec`) equals its `X86Float.Fast` counterpart; the compiler
then uses the fast version.  The proofs go through `Fast.*_eq_ref` and the
`Ref.*_eq_spec` equalities of `X86Float/Ref/Correct.lean`.

A hook applies only to code compiled where it is visible.  The
default-rounding projections (`F64.add`, ...) are compiled in
`X86Float/API.lean`, so each has its own hook here; likewise the C view
(`X86Float/Fast/C.lean`) and the environment operations
(`X86Float/Fast/Env.lean`).  `F32.defaultNaN` / `F64.defaultNaN` are
constants and need none.
-/

namespace X86Float


namespace F64

@[csimp] theorem addWith_eq_fast : @addWith = @Fast.F64.addWith := by
  funext rm a b; rw [Fast.F64.addWith_eq_ref, X86Float.Ref.add_eq_spec]; rfl
@[csimp] theorem subWith_eq_fast : @subWith = @Fast.F64.subWith := by
  funext rm a b; rw [Fast.F64.subWith_eq_ref, X86Float.Ref.sub_eq_spec]; rfl
@[csimp] theorem mulWith_eq_fast : @mulWith = @Fast.F64.mulWith := by
  funext rm a b; rw [Fast.F64.mulWith_eq_ref, X86Float.Ref.mul_eq_spec]; rfl
@[csimp] theorem divWith_eq_fast : @divWith = @Fast.F64.divWith := by
  funext rm a b; rw [Fast.F64.divWith_eq_ref, X86Float.Ref.div_eq_spec]; rfl
@[csimp] theorem sqrtWith_eq_fast : @sqrtWith = @Fast.F64.sqrtWith := by
  funext rm a; rw [Fast.F64.sqrtWith_eq_ref, X86Float.Ref.sqrt_eq_spec]; rfl
@[csimp] theorem ofInt32With_eq_fast : @ofInt32With = @Fast.F64.ofInt32With := by
  funext rm n; rw [Fast.F64.ofInt32With, Fast.F64.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofInt64With_eq_fast : @ofInt64With = @Fast.F64.ofInt64With := by
  funext rm n; rw [Fast.F64.ofInt64With, Fast.F64.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofUInt32With_eq_fast : @ofUInt32With = @Fast.F64.ofUInt32With := by
  funext rm n; rw [Fast.F64.ofUInt32With, Fast.F64.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofUInt64With_eq_fast : @ofUInt64With = @Fast.F64.ofUInt64With := by
  funext rm n; rw [Fast.F64.ofUInt64With, Fast.F64.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofInt128With_eq_fast : @ofInt128With = @Fast.F64.ofInt128With := by
  funext rm n; rw [Fast.F64.ofInt128With, Fast.F64.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofUInt128With_eq_fast : @ofUInt128With = @Fast.F64.ofUInt128With := by
  funext rm n; rw [Fast.F64.ofUInt128With, Fast.F64.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem toF32With_eq_fast : @toF32With = @Fast.F64.toF32With := by
  funext rm a; rw [Fast.F64.toF32With_eq_ref, X86Float.Ref.convert_eq_spec]; rfl

@[csimp] theorem cmp_eq_fast : @cmp = @Fast.F64.cmp := by
  funext a b; rw [Fast.F64.cmp_eq_ref, IEEEFloat.Ref.cmp_eq_spec]; rfl
@[csimp] theorem ucomi_eq_fast : @ucomi = @Fast.F64.ucomi := by
  funext a b; rw [Fast.F64.ucomi_eq_ref, X86Float.Ref.ucomi_eq_spec]; rfl
@[csimp] theorem comi_eq_fast : @comi = @Fast.F64.comi := by
  funext a b; rw [Fast.F64.comi_eq_ref, X86Float.Ref.comi_eq_spec]; rfl
@[csimp] theorem minWith_eq_fast : @minWith = @Fast.F64.minWith := by
  funext a b; rw [Fast.F64.minWith_eq_ref, X86Float.Ref.min_eq_spec]; rfl
@[csimp] theorem maxWith_eq_fast : @maxWith = @Fast.F64.maxWith := by
  funext a b; rw [Fast.F64.maxWith_eq_ref, X86Float.Ref.max_eq_spec]; rfl
@[csimp] theorem eq_eq_fast : @eq = @Fast.F64.eq := by
  funext a b; simp only [eq, Spec.eq, Fast.F64.eq, Fast.F64.cmp_eq_ref, IEEEFloat.Ref.cmp_eq_spec]
@[csimp] theorem lt_eq_fast : @lt = @Fast.F64.lt := by
  funext a b; simp only [lt, Spec.lt, Fast.F64.lt, Fast.F64.cmp_eq_ref, IEEEFloat.Ref.cmp_eq_spec]
@[csimp] theorem le_eq_fast : @le = @Fast.F64.le := by
  funext a b; simp only [le, Spec.le, Fast.F64.le, Fast.F64.cmp_eq_ref, IEEEFloat.Ref.cmp_eq_spec]
@[csimp] theorem unordered_eq_fast : @unordered = @Fast.F64.unordered := by
  funext a b
  simp only [unordered, Spec.unordered, Fast.F64.unordered, Fast.F64.cmp_eq_ref, IEEEFloat.Ref.cmp_eq_spec]

@[csimp] theorem cvtt32With_eq_fast : @cvtt32With = @Fast.F64.cvtt32With := by
  funext a; rw [Fast.F64.cvtt32With_eq_ref, X86Float.Ref.cvtt_eq_spec]; rfl
@[csimp] theorem cvtt64With_eq_fast : @cvtt64With = @Fast.F64.cvtt64With := by
  funext a; rw [Fast.F64.cvtt64With_eq_ref, X86Float.Ref.cvtt_eq_spec]; rfl

@[csimp] theorem fmaWith_eq_fast : @fmaWith = @Fast.F64.fmaWith := by
  funext rm x y z; rw [Fast.F64.fmaWith_eq_ref, X86Float.Ref.fma_eq_spec]; rfl
@[csimp] theorem fmadd132With_eq_fast : @fmadd132With = @Fast.F64.fmadd132With := by
  funext rm a b c; rw [Fast.F64.fmadd132With, Fast.F64.fmaWith_eq_ref, X86Float.Ref.fma_eq_spec]; rfl
@[csimp] theorem fmadd213With_eq_fast : @fmadd213With = @Fast.F64.fmadd213With := by
  funext rm a b c; rw [Fast.F64.fmadd213With, Fast.F64.fmaWith_eq_ref, X86Float.Ref.fma_eq_spec]; rfl
@[csimp] theorem fmadd231With_eq_fast : @fmadd231With = @Fast.F64.fmadd231With := by
  funext rm a b c; rw [Fast.F64.fmadd231With, Fast.F64.fmaWith_eq_ref, X86Float.Ref.fma_eq_spec]; rfl

/-! The default-rounding projections, compiled in `X86Float/API.lean` where the hooks above are
not visible. -/

@[csimp] theorem add_eq_fast : @add = @Fast.F64.add := by
  funext a b; simp only [add, Fast.F64.add, addWith_eq_fast]
@[csimp] theorem sub_eq_fast : @sub = @Fast.F64.sub := by
  funext a b; simp only [sub, Fast.F64.sub, subWith_eq_fast]
@[csimp] theorem mul_eq_fast : @mul = @Fast.F64.mul := by
  funext a b; simp only [mul, Fast.F64.mul, mulWith_eq_fast]
@[csimp] theorem div_eq_fast : @div = @Fast.F64.div := by
  funext a b; simp only [div, Fast.F64.div, divWith_eq_fast]
@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.F64.sqrt := by
  funext a; simp only [sqrt, Fast.F64.sqrt, sqrtWith_eq_fast]
@[csimp] theorem fma_eq_fast : @fma = @Fast.F64.fma := by
  funext x y z; simp only [fma, Fast.F64.fma, fmaWith_eq_fast]
@[csimp] theorem fmadd132_eq_fast : @fmadd132 = @Fast.F64.fmadd132 := by
  funext a b c; simp only [fmadd132, Fast.F64.fmadd132, fmadd132With_eq_fast, Fast.F64.fmadd132With]
@[csimp] theorem fmadd213_eq_fast : @fmadd213 = @Fast.F64.fmadd213 := by
  funext a b c; simp only [fmadd213, Fast.F64.fmadd213, fmadd213With_eq_fast, Fast.F64.fmadd213With]
@[csimp] theorem fmadd231_eq_fast : @fmadd231 = @Fast.F64.fmadd231 := by
  funext a b c; simp only [fmadd231, Fast.F64.fmadd231, fmadd231With_eq_fast, Fast.F64.fmadd231With]
@[csimp] theorem min_eq_fast : @min = @Fast.F64.min := by
  funext a b; simp only [min, Fast.F64.min, minWith_eq_fast, Fast.F64.minWith]
@[csimp] theorem max_eq_fast : @max = @Fast.F64.max := by
  funext a b; simp only [max, Fast.F64.max, maxWith_eq_fast, Fast.F64.maxWith]
@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @Fast.F64.ofInt32 := by
  funext n; simp only [ofInt32, Fast.F64.ofInt32, ofInt32With_eq_fast, Fast.F64.ofInt32With]
@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.F64.ofInt64 := by
  funext n; simp only [ofInt64, Fast.F64.ofInt64, ofInt64With_eq_fast, Fast.F64.ofInt64With]
@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @Fast.F64.ofUInt32 := by
  funext n; simp only [ofUInt32, Fast.F64.ofUInt32, ofUInt32With_eq_fast, Fast.F64.ofUInt32With]
@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.F64.ofUInt64 := by
  funext n; simp only [ofUInt64, Fast.F64.ofUInt64, ofUInt64With_eq_fast, Fast.F64.ofUInt64With]
@[csimp] theorem ofInt128_eq_fast : @ofInt128 = @Fast.F64.ofInt128 := by
  funext n; simp only [ofInt128, Fast.F64.ofInt128, ofInt128With_eq_fast, Fast.F64.ofInt128With]
@[csimp] theorem ofUInt128_eq_fast : @ofUInt128 = @Fast.F64.ofUInt128 := by
  funext n; simp only [ofUInt128, Fast.F64.ofUInt128, ofUInt128With_eq_fast, Fast.F64.ofUInt128With]
@[csimp] theorem cvtt32_eq_fast : @cvtt32 = @Fast.F64.cvtt32 := by
  funext a; simp only [cvtt32, Fast.F64.cvtt32, cvtt32With_eq_fast]
@[csimp] theorem cvtt64_eq_fast : @cvtt64 = @Fast.F64.cvtt64 := by
  funext a; simp only [cvtt64, Fast.F64.cvtt64, cvtt64With_eq_fast]
@[csimp] theorem toF32_eq_fast : @toF32 = @Fast.F64.toF32 := by
  funext a; simp only [toF32, Fast.F64.toF32, toF32With_eq_fast]
@[csimp] theorem cmpRflags_eq_fast : @cmpRflags = @Fast.F64.cmpRflags := by
  funext a b; simp only [cmpRflags, Fast.F64.cmpRflags, cmp_eq_fast]

/-! Sign operations, classification, float to integer and to `Rat`. -/

@[csimp] theorem neg_eq_fast : @neg = @Fast.F64.neg := by
  funext a; exact (Fast.F64.neg_eq a).symm
@[csimp] theorem abs_eq_fast : @abs = @Fast.F64.abs := by
  funext a; exact (Fast.F64.abs_eq a).symm
@[csimp] theorem cls_eq_fast : @cls = @Fast.F64.cls := by
  funext a; exact (Fast.F64.cls_eq a).symm
@[csimp] theorem isNaN_eq_fast : @isNaN = @Fast.F64.isNaN := by
  funext a; exact (Fast.F64.isNaN_eq a).symm
@[csimp] theorem isSNaN_eq_fast : @isSNaN = @Fast.F64.isSNaN := by
  funext a; exact (Fast.F64.isSNaN_eq a).symm
@[csimp] theorem isInf_eq_fast : @isInf = @Fast.F64.isInf := by
  funext a; exact (Fast.F64.isInf_eq a).symm
@[csimp] theorem isZero_eq_fast : @isZero = @Fast.F64.isZero := by
  funext a; exact (Fast.F64.isZero_eq a).symm
@[csimp] theorem isFinite_eq_fast : @isFinite = @Fast.F64.isFinite := by
  funext a; exact (Fast.F64.isFinite_eq a).symm
@[csimp] theorem isSubnormal_eq_fast : @isSubnormal = @Fast.F64.isSubnormal := by
  funext a; exact (Fast.F64.isSubnormal_eq a).symm
@[csimp] theorem toRat?_eq_fast : @toRat? = @Fast.F64.toRat? := by
  funext a; exact (Fast.F64.toRat?_eq a).symm
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.F64.toInt32? := by
  funext a; exact (Fast.F64.toInt32?_eq a).symm
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.F64.toInt64? := by
  funext a; exact (Fast.F64.toInt64?_eq a).symm
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.F64.toUInt32? := by
  funext a; exact (Fast.F64.toUInt32?_eq a).symm
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.F64.toUInt64? := by
  funext a; exact (Fast.F64.toUInt64?_eq a).symm

end F64

namespace F32

@[csimp] theorem addWith_eq_fast : @addWith = @Fast.F32.addWith := by
  funext rm a b; rw [Fast.F32.addWith_eq_ref, X86Float.Ref.add_eq_spec]; rfl
@[csimp] theorem subWith_eq_fast : @subWith = @Fast.F32.subWith := by
  funext rm a b; rw [Fast.F32.subWith_eq_ref, X86Float.Ref.sub_eq_spec]; rfl
@[csimp] theorem mulWith_eq_fast : @mulWith = @Fast.F32.mulWith := by
  funext rm a b; rw [Fast.F32.mulWith_eq_ref, X86Float.Ref.mul_eq_spec]; rfl
@[csimp] theorem divWith_eq_fast : @divWith = @Fast.F32.divWith := by
  funext rm a b; rw [Fast.F32.divWith_eq_ref, X86Float.Ref.div_eq_spec]; rfl
@[csimp] theorem sqrtWith_eq_fast : @sqrtWith = @Fast.F32.sqrtWith := by
  funext rm a; rw [Fast.F32.sqrtWith_eq_ref, X86Float.Ref.sqrt_eq_spec]; rfl
@[csimp] theorem ofInt32With_eq_fast : @ofInt32With = @Fast.F32.ofInt32With := by
  funext rm n; rw [Fast.F32.ofInt32With, Fast.F32.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofInt64With_eq_fast : @ofInt64With = @Fast.F32.ofInt64With := by
  funext rm n; rw [Fast.F32.ofInt64With, Fast.F32.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofUInt32With_eq_fast : @ofUInt32With = @Fast.F32.ofUInt32With := by
  funext rm n; rw [Fast.F32.ofUInt32With, Fast.F32.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofUInt64With_eq_fast : @ofUInt64With = @Fast.F32.ofUInt64With := by
  funext rm n; rw [Fast.F32.ofUInt64With, Fast.F32.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofInt128With_eq_fast : @ofInt128With = @Fast.F32.ofInt128With := by
  funext rm n; rw [Fast.F32.ofInt128With, Fast.F32.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofUInt128With_eq_fast : @ofUInt128With = @Fast.F32.ofUInt128With := by
  funext rm n; rw [Fast.F32.ofUInt128With, Fast.F32.ofIntWith_eq_ref, X86Float.Ref.ofInt_eq_spec]; rfl
@[csimp] theorem toF64With_eq_fast : @toF64With = @Fast.F32.toF64With := by
  funext a; rw [Fast.F32.toF64With_eq_ref, X86Float.Ref.convert_eq_spec]; rfl

@[csimp] theorem cmp_eq_fast : @cmp = @Fast.F32.cmp := by
  funext a b; rw [Fast.F32.cmp_eq_ref, IEEEFloat.Ref.cmp_eq_spec]; rfl
@[csimp] theorem ucomi_eq_fast : @ucomi = @Fast.F32.ucomi := by
  funext a b; rw [Fast.F32.ucomi_eq_ref, X86Float.Ref.ucomi_eq_spec]; rfl
@[csimp] theorem comi_eq_fast : @comi = @Fast.F32.comi := by
  funext a b; rw [Fast.F32.comi_eq_ref, X86Float.Ref.comi_eq_spec]; rfl
@[csimp] theorem minWith_eq_fast : @minWith = @Fast.F32.minWith := by
  funext a b; rw [Fast.F32.minWith_eq_ref, X86Float.Ref.min_eq_spec]; rfl
@[csimp] theorem maxWith_eq_fast : @maxWith = @Fast.F32.maxWith := by
  funext a b; rw [Fast.F32.maxWith_eq_ref, X86Float.Ref.max_eq_spec]; rfl
@[csimp] theorem eq_eq_fast : @eq = @Fast.F32.eq := by
  funext a b; simp only [eq, Spec.eq, Fast.F32.eq, Fast.F32.cmp_eq_ref, IEEEFloat.Ref.cmp_eq_spec]
@[csimp] theorem lt_eq_fast : @lt = @Fast.F32.lt := by
  funext a b; simp only [lt, Spec.lt, Fast.F32.lt, Fast.F32.cmp_eq_ref, IEEEFloat.Ref.cmp_eq_spec]
@[csimp] theorem le_eq_fast : @le = @Fast.F32.le := by
  funext a b; simp only [le, Spec.le, Fast.F32.le, Fast.F32.cmp_eq_ref, IEEEFloat.Ref.cmp_eq_spec]
@[csimp] theorem unordered_eq_fast : @unordered = @Fast.F32.unordered := by
  funext a b
  simp only [unordered, Spec.unordered, Fast.F32.unordered, Fast.F32.cmp_eq_ref, IEEEFloat.Ref.cmp_eq_spec]

@[csimp] theorem cvtt32With_eq_fast : @cvtt32With = @Fast.F32.cvtt32With := by
  funext a; rw [Fast.F32.cvtt32With_eq_ref, X86Float.Ref.cvtt_eq_spec]; rfl
@[csimp] theorem cvtt64With_eq_fast : @cvtt64With = @Fast.F32.cvtt64With := by
  funext a; rw [Fast.F32.cvtt64With_eq_ref, X86Float.Ref.cvtt_eq_spec]; rfl

@[csimp] theorem fmaWith_eq_fast : @fmaWith = @Fast.F32.fmaWith := by
  funext rm x y z; rw [Fast.F32.fmaWith_eq_ref, X86Float.Ref.fma_eq_spec]; rfl
@[csimp] theorem fmadd132With_eq_fast : @fmadd132With = @Fast.F32.fmadd132With := by
  funext rm a b c; rw [Fast.F32.fmadd132With, Fast.F32.fmaWith_eq_ref, X86Float.Ref.fma_eq_spec]; rfl
@[csimp] theorem fmadd213With_eq_fast : @fmadd213With = @Fast.F32.fmadd213With := by
  funext rm a b c; rw [Fast.F32.fmadd213With, Fast.F32.fmaWith_eq_ref, X86Float.Ref.fma_eq_spec]; rfl
@[csimp] theorem fmadd231With_eq_fast : @fmadd231With = @Fast.F32.fmadd231With := by
  funext rm a b c; rw [Fast.F32.fmadd231With, Fast.F32.fmaWith_eq_ref, X86Float.Ref.fma_eq_spec]; rfl

/-! The default-rounding projections, compiled in `X86Float/API.lean` where the hooks above are
not visible. -/

@[csimp] theorem add_eq_fast : @add = @Fast.F32.add := by
  funext a b; simp only [add, Fast.F32.add, addWith_eq_fast]
@[csimp] theorem sub_eq_fast : @sub = @Fast.F32.sub := by
  funext a b; simp only [sub, Fast.F32.sub, subWith_eq_fast]
@[csimp] theorem mul_eq_fast : @mul = @Fast.F32.mul := by
  funext a b; simp only [mul, Fast.F32.mul, mulWith_eq_fast]
@[csimp] theorem div_eq_fast : @div = @Fast.F32.div := by
  funext a b; simp only [div, Fast.F32.div, divWith_eq_fast]
@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.F32.sqrt := by
  funext a; simp only [sqrt, Fast.F32.sqrt, sqrtWith_eq_fast]
@[csimp] theorem fma_eq_fast : @fma = @Fast.F32.fma := by
  funext x y z; simp only [fma, Fast.F32.fma, fmaWith_eq_fast]
@[csimp] theorem fmadd132_eq_fast : @fmadd132 = @Fast.F32.fmadd132 := by
  funext a b c; simp only [fmadd132, Fast.F32.fmadd132, fmadd132With_eq_fast, Fast.F32.fmadd132With]
@[csimp] theorem fmadd213_eq_fast : @fmadd213 = @Fast.F32.fmadd213 := by
  funext a b c; simp only [fmadd213, Fast.F32.fmadd213, fmadd213With_eq_fast, Fast.F32.fmadd213With]
@[csimp] theorem fmadd231_eq_fast : @fmadd231 = @Fast.F32.fmadd231 := by
  funext a b c; simp only [fmadd231, Fast.F32.fmadd231, fmadd231With_eq_fast, Fast.F32.fmadd231With]
@[csimp] theorem min_eq_fast : @min = @Fast.F32.min := by
  funext a b; simp only [min, Fast.F32.min, minWith_eq_fast, Fast.F32.minWith]
@[csimp] theorem max_eq_fast : @max = @Fast.F32.max := by
  funext a b; simp only [max, Fast.F32.max, maxWith_eq_fast, Fast.F32.maxWith]
@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @Fast.F32.ofInt32 := by
  funext n; simp only [ofInt32, Fast.F32.ofInt32, ofInt32With_eq_fast, Fast.F32.ofInt32With]
@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.F32.ofInt64 := by
  funext n; simp only [ofInt64, Fast.F32.ofInt64, ofInt64With_eq_fast, Fast.F32.ofInt64With]
@[csimp] theorem ofUInt32_eq_fast : @ofUInt32 = @Fast.F32.ofUInt32 := by
  funext n; simp only [ofUInt32, Fast.F32.ofUInt32, ofUInt32With_eq_fast, Fast.F32.ofUInt32With]
@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.F32.ofUInt64 := by
  funext n; simp only [ofUInt64, Fast.F32.ofUInt64, ofUInt64With_eq_fast, Fast.F32.ofUInt64With]
@[csimp] theorem ofInt128_eq_fast : @ofInt128 = @Fast.F32.ofInt128 := by
  funext n; simp only [ofInt128, Fast.F32.ofInt128, ofInt128With_eq_fast, Fast.F32.ofInt128With]
@[csimp] theorem ofUInt128_eq_fast : @ofUInt128 = @Fast.F32.ofUInt128 := by
  funext n; simp only [ofUInt128, Fast.F32.ofUInt128, ofUInt128With_eq_fast, Fast.F32.ofUInt128With]
@[csimp] theorem cvtt32_eq_fast : @cvtt32 = @Fast.F32.cvtt32 := by
  funext a; simp only [cvtt32, Fast.F32.cvtt32, cvtt32With_eq_fast]
@[csimp] theorem cvtt64_eq_fast : @cvtt64 = @Fast.F32.cvtt64 := by
  funext a; simp only [cvtt64, Fast.F32.cvtt64, cvtt64With_eq_fast]
@[csimp] theorem toF64_eq_fast : @toF64 = @Fast.F32.toF64 := by
  funext a; simp only [toF64, Fast.F32.toF64, toF64With_eq_fast]
@[csimp] theorem cmpRflags_eq_fast : @cmpRflags = @Fast.F32.cmpRflags := by
  funext a b; simp only [cmpRflags, Fast.F32.cmpRflags, cmp_eq_fast]

/-! Sign operations, classification, float to integer and to `Rat`. -/

@[csimp] theorem neg_eq_fast : @neg = @Fast.F32.neg := by
  funext a; exact (Fast.F32.neg_eq a).symm
@[csimp] theorem abs_eq_fast : @abs = @Fast.F32.abs := by
  funext a; exact (Fast.F32.abs_eq a).symm
@[csimp] theorem cls_eq_fast : @cls = @Fast.F32.cls := by
  funext a; exact (Fast.F32.cls_eq a).symm
@[csimp] theorem isNaN_eq_fast : @isNaN = @Fast.F32.isNaN := by
  funext a; exact (Fast.F32.isNaN_eq a).symm
@[csimp] theorem isSNaN_eq_fast : @isSNaN = @Fast.F32.isSNaN := by
  funext a; exact (Fast.F32.isSNaN_eq a).symm
@[csimp] theorem isInf_eq_fast : @isInf = @Fast.F32.isInf := by
  funext a; exact (Fast.F32.isInf_eq a).symm
@[csimp] theorem isZero_eq_fast : @isZero = @Fast.F32.isZero := by
  funext a; exact (Fast.F32.isZero_eq a).symm
@[csimp] theorem isFinite_eq_fast : @isFinite = @Fast.F32.isFinite := by
  funext a; exact (Fast.F32.isFinite_eq a).symm
@[csimp] theorem isSubnormal_eq_fast : @isSubnormal = @Fast.F32.isSubnormal := by
  funext a; exact (Fast.F32.isSubnormal_eq a).symm
@[csimp] theorem toRat?_eq_fast : @toRat? = @Fast.F32.toRat? := by
  funext a; exact (Fast.F32.toRat?_eq a).symm
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.F32.toInt32? := by
  funext a; exact (Fast.F32.toInt32?_eq a).symm
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.F32.toInt64? := by
  funext a; exact (Fast.F32.toInt64?_eq a).symm
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.F32.toUInt32? := by
  funext a; exact (Fast.F32.toUInt32?_eq a).symm
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.F32.toUInt64? := by
  funext a; exact (Fast.F32.toUInt64?_eq a).symm

end F32

end X86Float
