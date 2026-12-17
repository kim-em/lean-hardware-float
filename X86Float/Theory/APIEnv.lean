/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.APIEnv
public import X86Float.Theory.Env

open IEEEFloat

@[expose] public section

/-!
# The API in the default environment

Under `Env.default` (MXCSR `0x1F80`) each environment form of the API never
faults and returns the default-environment operation with its flags:
`F64.addEnv Env.default a b = .ok (F64.add a b) (F64.addWith .nearestEven a b).2`
(`F64.addEnv_default`), and so on for every operation with both forms, for
binary32 and binary64.  These are `@[simp]` lemmas.
-/

namespace X86Float

namespace F32

@[simp] theorem addEnv_default (a b : F32) :
    addEnv Env.default a b = .ok (add a b) (addWith .nearestEven a b).2 :=
  by unfold addEnv; exact (congrArg (Outcome.map _) (EnvOps.add_default (f := fmt) ..)).trans rfl

@[simp] theorem subEnv_default (a b : F32) :
    subEnv Env.default a b = .ok (sub a b) (subWith .nearestEven a b).2 :=
  by unfold subEnv; exact (congrArg (Outcome.map _) (EnvOps.sub_default (f := fmt) ..)).trans rfl

@[simp] theorem mulEnv_default (a b : F32) :
    mulEnv Env.default a b = .ok (mul a b) (mulWith .nearestEven a b).2 :=
  by unfold mulEnv; exact (congrArg (Outcome.map _) (EnvOps.mul_default (f := fmt) ..)).trans rfl

@[simp] theorem divEnv_default (a b : F32) :
    divEnv Env.default a b = .ok (div a b) (divWith .nearestEven a b).2 :=
  by unfold divEnv; exact (congrArg (Outcome.map _) (EnvOps.div_default (f := fmt) ..)).trans rfl

@[simp] theorem sqrtEnv_default (a : F32) :
    sqrtEnv Env.default a = .ok (sqrt a) (sqrtWith .nearestEven a).2 :=
  by unfold sqrtEnv; exact (congrArg (Outcome.map _) (EnvOps.sqrt_default (f := fmt) ..)).trans rfl

@[simp] theorem fmaEnv_default (x y z : F32) :
    fmaEnv Env.default x y z = .ok (fma x y z) (fmaWith .nearestEven x y z).2 :=
  by unfold fmaEnv; exact (congrArg (Outcome.map _) (EnvOps.fma_default (f := fmt) ..)).trans rfl

@[simp] theorem fmadd132Env_default (a b c : F32) :
    fmadd132Env Env.default a b c = .ok (fmadd132 a b c) (fmadd132With .nearestEven a b c).2 :=
  by unfold fmadd132Env; exact (congrArg (Outcome.map _) (EnvOps.fma_default (f := fmt) ..)).trans rfl

@[simp] theorem fmadd213Env_default (a b c : F32) :
    fmadd213Env Env.default a b c = .ok (fmadd213 a b c) (fmadd213With .nearestEven a b c).2 :=
  by unfold fmadd213Env; exact (congrArg (Outcome.map _) (EnvOps.fma_default (f := fmt) ..)).trans rfl

@[simp] theorem fmadd231Env_default (a b c : F32) :
    fmadd231Env Env.default a b c = .ok (fmadd231 a b c) (fmadd231With .nearestEven a b c).2 :=
  by unfold fmadd231Env; exact (congrArg (Outcome.map _) (EnvOps.fma_default (f := fmt) ..)).trans rfl

@[simp] theorem minEnv_default (a b : F32) :
    minEnv Env.default a b = .ok (min a b) (minWith a b).2 :=
  by unfold minEnv; exact (congrArg (Outcome.map _) (EnvOps.min_default (f := fmt) ..)).trans rfl

@[simp] theorem maxEnv_default (a b : F32) :
    maxEnv Env.default a b = .ok (max a b) (maxWith a b).2 :=
  by unfold maxEnv; exact (congrArg (Outcome.map _) (EnvOps.max_default (f := fmt) ..)).trans rfl

@[simp] theorem ucomiEnv_default (a b : F32) :
    ucomiEnv Env.default a b = .ok ((ucomi a b).1) (ucomi a b).2 :=
  by unfold ucomiEnv; exact EnvOps.ucomi_default (f := fmt) ..

@[simp] theorem comiEnv_default (a b : F32) :
    comiEnv Env.default a b = .ok ((comi a b).1) (comi a b).2 :=
  by unfold comiEnv; exact EnvOps.comi_default (f := fmt) ..

@[simp] theorem ofInt32Env_default (n : Int32) :
    ofInt32Env Env.default n = .ok (ofInt32 n) (ofInt32With .nearestEven n).2 :=
  by unfold ofInt32Env; exact (congrArg (Outcome.map _) (EnvOps.ofInt_default (f := fmt) ..)).trans rfl

@[simp] theorem ofInt64Env_default (n : Int64) :
    ofInt64Env Env.default n = .ok (ofInt64 n) (ofInt64With .nearestEven n).2 :=
  by unfold ofInt64Env; exact (congrArg (Outcome.map _) (EnvOps.ofInt_default (f := fmt) ..)).trans rfl

@[simp] theorem ofUInt32Env_default (n : UInt32) :
    ofUInt32Env Env.default n = .ok (ofUInt32 n) (ofUInt32With .nearestEven n).2 :=
  by unfold ofUInt32Env; exact (congrArg (Outcome.map _) (EnvOps.ofInt_default (f := fmt) ..)).trans rfl

@[simp] theorem ofUInt64Env_default (n : UInt64) :
    ofUInt64Env Env.default n = .ok (ofUInt64 n) (ofUInt64With .nearestEven n).2 :=
  by unfold ofUInt64Env; exact (congrArg (Outcome.map _) (EnvOps.ofInt_default (f := fmt) ..)).trans rfl

@[simp] theorem cvtt32Env_default (a : F32) :
    cvtt32Env Env.default a = .ok (cvtt32 a) (cvtt32With a).2 :=
  by unfold cvtt32Env; exact (congrArg (Outcome.map _) (EnvOps.cvtt_default (f := fmt) ..)).trans rfl

@[simp] theorem cvtt64Env_default (a : F32) :
    cvtt64Env Env.default a = .ok (cvtt64 a) (cvtt64With a).2 :=
  by unfold cvtt64Env; exact (congrArg (Outcome.map _) (EnvOps.cvtt_default (f := fmt) ..)).trans rfl

@[simp] theorem toF64Env_default (a : F32) :
    toF64Env Env.default a = .ok (toF64 a) (toF64With a).2 :=
  by unfold toF64Env; exact (congrArg (Outcome.map _) (EnvOps.convert_default Format.binary32 Format.binary64 ..)).trans rfl

end F32

namespace F64

@[simp] theorem addEnv_default (a b : F64) :
    addEnv Env.default a b = .ok (add a b) (addWith .nearestEven a b).2 :=
  by unfold addEnv; exact (congrArg (Outcome.map _) (EnvOps.add_default (f := fmt) ..)).trans rfl

@[simp] theorem subEnv_default (a b : F64) :
    subEnv Env.default a b = .ok (sub a b) (subWith .nearestEven a b).2 :=
  by unfold subEnv; exact (congrArg (Outcome.map _) (EnvOps.sub_default (f := fmt) ..)).trans rfl

@[simp] theorem mulEnv_default (a b : F64) :
    mulEnv Env.default a b = .ok (mul a b) (mulWith .nearestEven a b).2 :=
  by unfold mulEnv; exact (congrArg (Outcome.map _) (EnvOps.mul_default (f := fmt) ..)).trans rfl

@[simp] theorem divEnv_default (a b : F64) :
    divEnv Env.default a b = .ok (div a b) (divWith .nearestEven a b).2 :=
  by unfold divEnv; exact (congrArg (Outcome.map _) (EnvOps.div_default (f := fmt) ..)).trans rfl

@[simp] theorem sqrtEnv_default (a : F64) :
    sqrtEnv Env.default a = .ok (sqrt a) (sqrtWith .nearestEven a).2 :=
  by unfold sqrtEnv; exact (congrArg (Outcome.map _) (EnvOps.sqrt_default (f := fmt) ..)).trans rfl

@[simp] theorem fmaEnv_default (x y z : F64) :
    fmaEnv Env.default x y z = .ok (fma x y z) (fmaWith .nearestEven x y z).2 :=
  by unfold fmaEnv; exact (congrArg (Outcome.map _) (EnvOps.fma_default (f := fmt) ..)).trans rfl

@[simp] theorem fmadd132Env_default (a b c : F64) :
    fmadd132Env Env.default a b c = .ok (fmadd132 a b c) (fmadd132With .nearestEven a b c).2 :=
  by unfold fmadd132Env; exact (congrArg (Outcome.map _) (EnvOps.fma_default (f := fmt) ..)).trans rfl

@[simp] theorem fmadd213Env_default (a b c : F64) :
    fmadd213Env Env.default a b c = .ok (fmadd213 a b c) (fmadd213With .nearestEven a b c).2 :=
  by unfold fmadd213Env; exact (congrArg (Outcome.map _) (EnvOps.fma_default (f := fmt) ..)).trans rfl

@[simp] theorem fmadd231Env_default (a b c : F64) :
    fmadd231Env Env.default a b c = .ok (fmadd231 a b c) (fmadd231With .nearestEven a b c).2 :=
  by unfold fmadd231Env; exact (congrArg (Outcome.map _) (EnvOps.fma_default (f := fmt) ..)).trans rfl

@[simp] theorem minEnv_default (a b : F64) :
    minEnv Env.default a b = .ok (min a b) (minWith a b).2 :=
  by unfold minEnv; exact (congrArg (Outcome.map _) (EnvOps.min_default (f := fmt) ..)).trans rfl

@[simp] theorem maxEnv_default (a b : F64) :
    maxEnv Env.default a b = .ok (max a b) (maxWith a b).2 :=
  by unfold maxEnv; exact (congrArg (Outcome.map _) (EnvOps.max_default (f := fmt) ..)).trans rfl

@[simp] theorem ucomiEnv_default (a b : F64) :
    ucomiEnv Env.default a b = .ok ((ucomi a b).1) (ucomi a b).2 :=
  by unfold ucomiEnv; exact EnvOps.ucomi_default (f := fmt) ..

@[simp] theorem comiEnv_default (a b : F64) :
    comiEnv Env.default a b = .ok ((comi a b).1) (comi a b).2 :=
  by unfold comiEnv; exact EnvOps.comi_default (f := fmt) ..

@[simp] theorem ofInt32Env_default (n : Int32) :
    ofInt32Env Env.default n = .ok (ofInt32 n) (ofInt32With .nearestEven n).2 :=
  by unfold ofInt32Env; exact (congrArg (Outcome.map _) (EnvOps.ofInt_default (f := fmt) ..)).trans rfl

@[simp] theorem ofInt64Env_default (n : Int64) :
    ofInt64Env Env.default n = .ok (ofInt64 n) (ofInt64With .nearestEven n).2 :=
  by unfold ofInt64Env; exact (congrArg (Outcome.map _) (EnvOps.ofInt_default (f := fmt) ..)).trans rfl

@[simp] theorem ofUInt32Env_default (n : UInt32) :
    ofUInt32Env Env.default n = .ok (ofUInt32 n) (ofUInt32With .nearestEven n).2 :=
  by unfold ofUInt32Env; exact (congrArg (Outcome.map _) (EnvOps.ofInt_default (f := fmt) ..)).trans rfl

@[simp] theorem ofUInt64Env_default (n : UInt64) :
    ofUInt64Env Env.default n = .ok (ofUInt64 n) (ofUInt64With .nearestEven n).2 :=
  by unfold ofUInt64Env; exact (congrArg (Outcome.map _) (EnvOps.ofInt_default (f := fmt) ..)).trans rfl

@[simp] theorem cvtt32Env_default (a : F64) :
    cvtt32Env Env.default a = .ok (cvtt32 a) (cvtt32With a).2 :=
  by unfold cvtt32Env; exact (congrArg (Outcome.map _) (EnvOps.cvtt_default (f := fmt) ..)).trans rfl

@[simp] theorem cvtt64Env_default (a : F64) :
    cvtt64Env Env.default a = .ok (cvtt64 a) (cvtt64With a).2 :=
  by unfold cvtt64Env; exact (congrArg (Outcome.map _) (EnvOps.cvtt_default (f := fmt) ..)).trans rfl

@[simp] theorem toF32Env_default (a : F64) :
    toF32Env Env.default a = .ok (toF32 a) (toF32With .nearestEven a).2 :=
  by unfold toF32Env; exact (congrArg (Outcome.map _) (EnvOps.convert_default Format.binary64 Format.binary32 ..)).trans rfl

end F64

end X86Float
