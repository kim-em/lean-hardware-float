/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Theory
public import AArch64Float.API

open IEEEFloat

@[expose] public section

/-!
# Default-environment projections of the API

For every operation `op` of `AArch64Float.F16`/`F32`/`F64` with an
environment form: under `Env.default` (FPCR = 0), `opEnv` completes, with
the default result `op` and the flags of `opWith` (at `.nearestEven` for the
rounding operations): `F64.addEnv_default`, …, for every `TrapImpl`.
-/

namespace AArch64Float

namespace F16

@[simp] theorem addEnv_default (a b : F16) (impl : TrapImpl) :
    addEnv Env.default a b impl = .ok (add a b) (addWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem subEnv_default (a b : F16) (impl : TrapImpl) :
    subEnv Env.default a b impl = .ok (sub a b) (subWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem mulEnv_default (a b : F16) (impl : TrapImpl) :
    mulEnv Env.default a b impl = .ok (mul a b) (mulWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem divEnv_default (a b : F16) (impl : TrapImpl) :
    divEnv Env.default a b impl = .ok (div a b) (divWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem nmulEnv_default (a b : F16) (impl : TrapImpl) :
    nmulEnv Env.default a b impl = .ok (nmul a b) (nmulWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem minEnv_default (a b : F16) (impl : TrapImpl) :
    minEnv Env.default a b impl = .ok (min a b) (minWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem maxEnv_default (a b : F16) (impl : TrapImpl) :
    maxEnv Env.default a b impl = .ok (max a b) (maxWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem minnmEnv_default (a b : F16) (impl : TrapImpl) :
    minnmEnv Env.default a b impl = .ok (minnm a b) (minnmWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem maxnmEnv_default (a b : F16) (impl : TrapImpl) :
    maxnmEnv Env.default a b impl = .ok (maxnm a b) (maxnmWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem sqrtEnv_default (a : F16) (impl : TrapImpl) :
    sqrtEnv Env.default a impl = .ok (sqrt a) (sqrtWith .nearestEven a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem maddEnv_default (n m a : F16) (impl : TrapImpl) :
    maddEnv Env.default n m a impl = .ok (madd n m a) (maddWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem msubEnv_default (n m a : F16) (impl : TrapImpl) :
    msubEnv Env.default n m a impl = .ok (msub n m a) (msubWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem nmaddEnv_default (n m a : F16) (impl : TrapImpl) :
    nmaddEnv Env.default n m a impl = .ok (nmadd n m a) (nmaddWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem nmsubEnv_default (n m a : F16) (impl : TrapImpl) :
    nmsubEnv Env.default n m a impl = .ok (nmsub n m a) (nmsubWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cmpEnv_default (a b : F16) (impl : TrapImpl) :
    cmpEnv Env.default a b impl = .ok (cmp a b) (cmpWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem cmpeEnv_default (a b : F16) (impl : TrapImpl) :
    cmpeEnv Env.default a b impl = .ok (cmpe a b) (cmpeWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem eqEnv_default (a b : F16) (impl : TrapImpl) :
    eqEnv Env.default a b impl = .ok (eq a b) (eqWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem ltEnv_default (a b : F16) (impl : TrapImpl) :
    ltEnv Env.default a b impl = .ok (lt a b) (ltWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem leEnv_default (a b : F16) (impl : TrapImpl) :
    leEnv Env.default a b impl = .ok (le a b) (leWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem unorderedEnv_default (a b : F16) (impl : TrapImpl) :
    unorderedEnv Env.default a b impl = .ok (unordered a b) (unorderedWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem toF32Env_default (a : F16) (impl : TrapImpl) :
    toF32Env Env.default a impl = .ok (toF32 a) (toF32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem toF64Env_default (a : F16) (impl : TrapImpl) :
    toF64Env Env.default a impl = .ok (toF64 a) (toF64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofInt32Env_default (n : Int32) (impl : TrapImpl) :
    ofInt32Env Env.default n impl = .ok (ofInt32 n) (ofInt32With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofInt64Env_default (n : Int64) (impl : TrapImpl) :
    ofInt64Env Env.default n impl = .ok (ofInt64 n) (ofInt64With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofUInt32Env_default (n : UInt32) (impl : TrapImpl) :
    ofUInt32Env Env.default n impl = .ok (ofUInt32 n) (ofUInt32With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofUInt64Env_default (n : UInt64) (impl : TrapImpl) :
    ofUInt64Env Env.default n impl = .ok (ofUInt64 n) (ofUInt64With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzs32Env_default (a : F16) (impl : TrapImpl) :
    cvtzs32Env Env.default a impl = .ok (cvtzs32 a) (cvtzs32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzs64Env_default (a : F16) (impl : TrapImpl) :
    cvtzs64Env Env.default a impl = .ok (cvtzs64 a) (cvtzs64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzu32Env_default (a : F16) (impl : TrapImpl) :
    cvtzu32Env Env.default a impl = .ok (cvtzu32 a) (cvtzu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzu64Env_default (a : F16) (impl : TrapImpl) :
    cvtzu64Env Env.default a impl = .ok (cvtzu64 a) (cvtzu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtns32Env_default (a : F16) (impl : TrapImpl) :
    cvtns32Env Env.default a impl = .ok (cvtns32 a) (cvtns32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtns64Env_default (a : F16) (impl : TrapImpl) :
    cvtns64Env Env.default a impl = .ok (cvtns64 a) (cvtns64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtnu32Env_default (a : F16) (impl : TrapImpl) :
    cvtnu32Env Env.default a impl = .ok (cvtnu32 a) (cvtnu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtnu64Env_default (a : F16) (impl : TrapImpl) :
    cvtnu64Env Env.default a impl = .ok (cvtnu64 a) (cvtnu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtas32Env_default (a : F16) (impl : TrapImpl) :
    cvtas32Env Env.default a impl = .ok (cvtas32 a) (cvtas32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtas64Env_default (a : F16) (impl : TrapImpl) :
    cvtas64Env Env.default a impl = .ok (cvtas64 a) (cvtas64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtau32Env_default (a : F16) (impl : TrapImpl) :
    cvtau32Env Env.default a impl = .ok (cvtau32 a) (cvtau32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtau64Env_default (a : F16) (impl : TrapImpl) :
    cvtau64Env Env.default a impl = .ok (cvtau64 a) (cvtau64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtms32Env_default (a : F16) (impl : TrapImpl) :
    cvtms32Env Env.default a impl = .ok (cvtms32 a) (cvtms32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtms64Env_default (a : F16) (impl : TrapImpl) :
    cvtms64Env Env.default a impl = .ok (cvtms64 a) (cvtms64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtmu32Env_default (a : F16) (impl : TrapImpl) :
    cvtmu32Env Env.default a impl = .ok (cvtmu32 a) (cvtmu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtmu64Env_default (a : F16) (impl : TrapImpl) :
    cvtmu64Env Env.default a impl = .ok (cvtmu64 a) (cvtmu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtps32Env_default (a : F16) (impl : TrapImpl) :
    cvtps32Env Env.default a impl = .ok (cvtps32 a) (cvtps32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtps64Env_default (a : F16) (impl : TrapImpl) :
    cvtps64Env Env.default a impl = .ok (cvtps64 a) (cvtps64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtpu32Env_default (a : F16) (impl : TrapImpl) :
    cvtpu32Env Env.default a impl = .ok (cvtpu32 a) (cvtpu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtpu64Env_default (a : F16) (impl : TrapImpl) :
    cvtpu64Env Env.default a impl = .ok (cvtpu64 a) (cvtpu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

end F16

namespace F32

@[simp] theorem addEnv_default (a b : F32) (impl : TrapImpl) :
    addEnv Env.default a b impl = .ok (add a b) (addWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem subEnv_default (a b : F32) (impl : TrapImpl) :
    subEnv Env.default a b impl = .ok (sub a b) (subWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem mulEnv_default (a b : F32) (impl : TrapImpl) :
    mulEnv Env.default a b impl = .ok (mul a b) (mulWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem divEnv_default (a b : F32) (impl : TrapImpl) :
    divEnv Env.default a b impl = .ok (div a b) (divWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem nmulEnv_default (a b : F32) (impl : TrapImpl) :
    nmulEnv Env.default a b impl = .ok (nmul a b) (nmulWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem minEnv_default (a b : F32) (impl : TrapImpl) :
    minEnv Env.default a b impl = .ok (min a b) (minWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem maxEnv_default (a b : F32) (impl : TrapImpl) :
    maxEnv Env.default a b impl = .ok (max a b) (maxWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem minnmEnv_default (a b : F32) (impl : TrapImpl) :
    minnmEnv Env.default a b impl = .ok (minnm a b) (minnmWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem maxnmEnv_default (a b : F32) (impl : TrapImpl) :
    maxnmEnv Env.default a b impl = .ok (maxnm a b) (maxnmWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem sqrtEnv_default (a : F32) (impl : TrapImpl) :
    sqrtEnv Env.default a impl = .ok (sqrt a) (sqrtWith .nearestEven a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem maddEnv_default (n m a : F32) (impl : TrapImpl) :
    maddEnv Env.default n m a impl = .ok (madd n m a) (maddWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem msubEnv_default (n m a : F32) (impl : TrapImpl) :
    msubEnv Env.default n m a impl = .ok (msub n m a) (msubWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem nmaddEnv_default (n m a : F32) (impl : TrapImpl) :
    nmaddEnv Env.default n m a impl = .ok (nmadd n m a) (nmaddWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem nmsubEnv_default (n m a : F32) (impl : TrapImpl) :
    nmsubEnv Env.default n m a impl = .ok (nmsub n m a) (nmsubWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cmpEnv_default (a b : F32) (impl : TrapImpl) :
    cmpEnv Env.default a b impl = .ok (cmp a b) (cmpWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem cmpeEnv_default (a b : F32) (impl : TrapImpl) :
    cmpeEnv Env.default a b impl = .ok (cmpe a b) (cmpeWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem eqEnv_default (a b : F32) (impl : TrapImpl) :
    eqEnv Env.default a b impl = .ok (eq a b) (eqWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem ltEnv_default (a b : F32) (impl : TrapImpl) :
    ltEnv Env.default a b impl = .ok (lt a b) (ltWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem leEnv_default (a b : F32) (impl : TrapImpl) :
    leEnv Env.default a b impl = .ok (le a b) (leWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem unorderedEnv_default (a b : F32) (impl : TrapImpl) :
    unorderedEnv Env.default a b impl = .ok (unordered a b) (unorderedWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem toF16Env_default (a : F32) (impl : TrapImpl) :
    toF16Env Env.default a impl = .ok (toF16 a) (toF16With .nearestEven a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem toF64Env_default (a : F32) (impl : TrapImpl) :
    toF64Env Env.default a impl = .ok (toF64 a) (toF64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem toBF16Env_default (a : F32) (impl : TrapImpl) :
    toBF16Env Env.default a impl = .ok (toBF16 a) (toBF16With .nearestEven a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofInt32Env_default (n : Int32) (impl : TrapImpl) :
    ofInt32Env Env.default n impl = .ok (ofInt32 n) (ofInt32With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofInt64Env_default (n : Int64) (impl : TrapImpl) :
    ofInt64Env Env.default n impl = .ok (ofInt64 n) (ofInt64With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofUInt32Env_default (n : UInt32) (impl : TrapImpl) :
    ofUInt32Env Env.default n impl = .ok (ofUInt32 n) (ofUInt32With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofUInt64Env_default (n : UInt64) (impl : TrapImpl) :
    ofUInt64Env Env.default n impl = .ok (ofUInt64 n) (ofUInt64With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofInt128Env_default (n : BitVec 128) (impl : TrapImpl) :
    ofInt128Env Env.default n impl = .ok (ofInt128 n) (ofInt128With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofUInt128Env_default (n : BitVec 128) (impl : TrapImpl) :
    ofUInt128Env Env.default n impl = .ok (ofUInt128 n) (ofUInt128With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzs32Env_default (a : F32) (impl : TrapImpl) :
    cvtzs32Env Env.default a impl = .ok (cvtzs32 a) (cvtzs32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzs64Env_default (a : F32) (impl : TrapImpl) :
    cvtzs64Env Env.default a impl = .ok (cvtzs64 a) (cvtzs64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzu32Env_default (a : F32) (impl : TrapImpl) :
    cvtzu32Env Env.default a impl = .ok (cvtzu32 a) (cvtzu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzu64Env_default (a : F32) (impl : TrapImpl) :
    cvtzu64Env Env.default a impl = .ok (cvtzu64 a) (cvtzu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtns32Env_default (a : F32) (impl : TrapImpl) :
    cvtns32Env Env.default a impl = .ok (cvtns32 a) (cvtns32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtns64Env_default (a : F32) (impl : TrapImpl) :
    cvtns64Env Env.default a impl = .ok (cvtns64 a) (cvtns64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtnu32Env_default (a : F32) (impl : TrapImpl) :
    cvtnu32Env Env.default a impl = .ok (cvtnu32 a) (cvtnu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtnu64Env_default (a : F32) (impl : TrapImpl) :
    cvtnu64Env Env.default a impl = .ok (cvtnu64 a) (cvtnu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtas32Env_default (a : F32) (impl : TrapImpl) :
    cvtas32Env Env.default a impl = .ok (cvtas32 a) (cvtas32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtas64Env_default (a : F32) (impl : TrapImpl) :
    cvtas64Env Env.default a impl = .ok (cvtas64 a) (cvtas64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtau32Env_default (a : F32) (impl : TrapImpl) :
    cvtau32Env Env.default a impl = .ok (cvtau32 a) (cvtau32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtau64Env_default (a : F32) (impl : TrapImpl) :
    cvtau64Env Env.default a impl = .ok (cvtau64 a) (cvtau64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtms32Env_default (a : F32) (impl : TrapImpl) :
    cvtms32Env Env.default a impl = .ok (cvtms32 a) (cvtms32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtms64Env_default (a : F32) (impl : TrapImpl) :
    cvtms64Env Env.default a impl = .ok (cvtms64 a) (cvtms64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtmu32Env_default (a : F32) (impl : TrapImpl) :
    cvtmu32Env Env.default a impl = .ok (cvtmu32 a) (cvtmu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtmu64Env_default (a : F32) (impl : TrapImpl) :
    cvtmu64Env Env.default a impl = .ok (cvtmu64 a) (cvtmu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtps32Env_default (a : F32) (impl : TrapImpl) :
    cvtps32Env Env.default a impl = .ok (cvtps32 a) (cvtps32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtps64Env_default (a : F32) (impl : TrapImpl) :
    cvtps64Env Env.default a impl = .ok (cvtps64 a) (cvtps64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtpu32Env_default (a : F32) (impl : TrapImpl) :
    cvtpu32Env Env.default a impl = .ok (cvtpu32 a) (cvtpu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtpu64Env_default (a : F32) (impl : TrapImpl) :
    cvtpu64Env Env.default a impl = .ok (cvtpu64 a) (cvtpu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

end F32

namespace F64

@[simp] theorem addEnv_default (a b : F64) (impl : TrapImpl) :
    addEnv Env.default a b impl = .ok (add a b) (addWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem subEnv_default (a b : F64) (impl : TrapImpl) :
    subEnv Env.default a b impl = .ok (sub a b) (subWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem mulEnv_default (a b : F64) (impl : TrapImpl) :
    mulEnv Env.default a b impl = .ok (mul a b) (mulWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem divEnv_default (a b : F64) (impl : TrapImpl) :
    divEnv Env.default a b impl = .ok (div a b) (divWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem nmulEnv_default (a b : F64) (impl : TrapImpl) :
    nmulEnv Env.default a b impl = .ok (nmul a b) (nmulWith .nearestEven a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem minEnv_default (a b : F64) (impl : TrapImpl) :
    minEnv Env.default a b impl = .ok (min a b) (minWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem maxEnv_default (a b : F64) (impl : TrapImpl) :
    maxEnv Env.default a b impl = .ok (max a b) (maxWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem minnmEnv_default (a b : F64) (impl : TrapImpl) :
    minnmEnv Env.default a b impl = .ok (minnm a b) (minnmWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem maxnmEnv_default (a b : F64) (impl : TrapImpl) :
    maxnmEnv Env.default a b impl = .ok (maxnm a b) (maxnmWith a b).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem sqrtEnv_default (a : F64) (impl : TrapImpl) :
    sqrtEnv Env.default a impl = .ok (sqrt a) (sqrtWith .nearestEven a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem maddEnv_default (n m a : F64) (impl : TrapImpl) :
    maddEnv Env.default n m a impl = .ok (madd n m a) (maddWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem msubEnv_default (n m a : F64) (impl : TrapImpl) :
    msubEnv Env.default n m a impl = .ok (msub n m a) (msubWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem nmaddEnv_default (n m a : F64) (impl : TrapImpl) :
    nmaddEnv Env.default n m a impl = .ok (nmadd n m a) (nmaddWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem nmsubEnv_default (n m a : F64) (impl : TrapImpl) :
    nmsubEnv Env.default n m a impl = .ok (nmsub n m a) (nmsubWith .nearestEven n m a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cmpEnv_default (a b : F64) (impl : TrapImpl) :
    cmpEnv Env.default a b impl = .ok (cmp a b) (cmpWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem cmpeEnv_default (a b : F64) (impl : TrapImpl) :
    cmpeEnv Env.default a b impl = .ok (cmpe a b) (cmpeWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem eqEnv_default (a b : F64) (impl : TrapImpl) :
    eqEnv Env.default a b impl = .ok (eq a b) (eqWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem ltEnv_default (a b : F64) (impl : TrapImpl) :
    ltEnv Env.default a b impl = .ok (lt a b) (ltWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem leEnv_default (a b : F64) (impl : TrapImpl) :
    leEnv Env.default a b impl = .ok (le a b) (leWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem unorderedEnv_default (a b : F64) (impl : TrapImpl) :
    unorderedEnv Env.default a b impl = .ok (unordered a b) (unorderedWith a b).2 :=
  EnvOps.finish_default _ _ _

@[simp] theorem toF16Env_default (a : F64) (impl : TrapImpl) :
    toF16Env Env.default a impl = .ok (toF16 a) (toF16With .nearestEven a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem toF32Env_default (a : F64) (impl : TrapImpl) :
    toF32Env Env.default a impl = .ok (toF32 a) (toF32With .nearestEven a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofInt32Env_default (n : Int32) (impl : TrapImpl) :
    ofInt32Env Env.default n impl = .ok (ofInt32 n) (ofInt32With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofInt64Env_default (n : Int64) (impl : TrapImpl) :
    ofInt64Env Env.default n impl = .ok (ofInt64 n) (ofInt64With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofUInt32Env_default (n : UInt32) (impl : TrapImpl) :
    ofUInt32Env Env.default n impl = .ok (ofUInt32 n) (ofUInt32With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofUInt64Env_default (n : UInt64) (impl : TrapImpl) :
    ofUInt64Env Env.default n impl = .ok (ofUInt64 n) (ofUInt64With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofInt128Env_default (n : BitVec 128) (impl : TrapImpl) :
    ofInt128Env Env.default n impl = .ok (ofInt128 n) (ofInt128With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem ofUInt128Env_default (n : BitVec 128) (impl : TrapImpl) :
    ofUInt128Env Env.default n impl = .ok (ofUInt128 n) (ofUInt128With .nearestEven n).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzs32Env_default (a : F64) (impl : TrapImpl) :
    cvtzs32Env Env.default a impl = .ok (cvtzs32 a) (cvtzs32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzs64Env_default (a : F64) (impl : TrapImpl) :
    cvtzs64Env Env.default a impl = .ok (cvtzs64 a) (cvtzs64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzu32Env_default (a : F64) (impl : TrapImpl) :
    cvtzu32Env Env.default a impl = .ok (cvtzu32 a) (cvtzu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtzu64Env_default (a : F64) (impl : TrapImpl) :
    cvtzu64Env Env.default a impl = .ok (cvtzu64 a) (cvtzu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtns32Env_default (a : F64) (impl : TrapImpl) :
    cvtns32Env Env.default a impl = .ok (cvtns32 a) (cvtns32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtns64Env_default (a : F64) (impl : TrapImpl) :
    cvtns64Env Env.default a impl = .ok (cvtns64 a) (cvtns64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtnu32Env_default (a : F64) (impl : TrapImpl) :
    cvtnu32Env Env.default a impl = .ok (cvtnu32 a) (cvtnu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtnu64Env_default (a : F64) (impl : TrapImpl) :
    cvtnu64Env Env.default a impl = .ok (cvtnu64 a) (cvtnu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtas32Env_default (a : F64) (impl : TrapImpl) :
    cvtas32Env Env.default a impl = .ok (cvtas32 a) (cvtas32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtas64Env_default (a : F64) (impl : TrapImpl) :
    cvtas64Env Env.default a impl = .ok (cvtas64 a) (cvtas64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtau32Env_default (a : F64) (impl : TrapImpl) :
    cvtau32Env Env.default a impl = .ok (cvtau32 a) (cvtau32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtau64Env_default (a : F64) (impl : TrapImpl) :
    cvtau64Env Env.default a impl = .ok (cvtau64 a) (cvtau64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtms32Env_default (a : F64) (impl : TrapImpl) :
    cvtms32Env Env.default a impl = .ok (cvtms32 a) (cvtms32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtms64Env_default (a : F64) (impl : TrapImpl) :
    cvtms64Env Env.default a impl = .ok (cvtms64 a) (cvtms64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtmu32Env_default (a : F64) (impl : TrapImpl) :
    cvtmu32Env Env.default a impl = .ok (cvtmu32 a) (cvtmu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtmu64Env_default (a : F64) (impl : TrapImpl) :
    cvtmu64Env Env.default a impl = .ok (cvtmu64 a) (cvtmu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtps32Env_default (a : F64) (impl : TrapImpl) :
    cvtps32Env Env.default a impl = .ok (cvtps32 a) (cvtps32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtps64Env_default (a : F64) (impl : TrapImpl) :
    cvtps64Env Env.default a impl = .ok (cvtps64 a) (cvtps64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtpu32Env_default (a : F64) (impl : TrapImpl) :
    cvtpu32Env Env.default a impl = .ok (cvtpu32 a) (cvtpu32With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

@[simp] theorem cvtpu64Env_default (a : F64) (impl : TrapImpl) :
    cvtpu64Env Env.default a impl = .ok (cvtpu64 a) (cvtpu64With a).2 :=
  congrArg _ (EnvOps.finish_default _ _ _)

end F64

end AArch64Float
