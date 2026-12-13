/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.APIEnv
public import X86Float.Theory.Env

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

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

@[simp] theorem addEnv_default (a b : BitVec 32) :
    addEnv Env.default a b = .ok (add a b) (addWith .nearestEven a b).2 :=
  EnvOps.add_default ..

@[simp] theorem subEnv_default (a b : BitVec 32) :
    subEnv Env.default a b = .ok (sub a b) (subWith .nearestEven a b).2 :=
  EnvOps.sub_default ..

@[simp] theorem mulEnv_default (a b : BitVec 32) :
    mulEnv Env.default a b = .ok (mul a b) (mulWith .nearestEven a b).2 :=
  EnvOps.mul_default ..

@[simp] theorem divEnv_default (a b : BitVec 32) :
    divEnv Env.default a b = .ok (div a b) (divWith .nearestEven a b).2 :=
  EnvOps.div_default ..

@[simp] theorem sqrtEnv_default (a : BitVec 32) :
    sqrtEnv Env.default a = .ok (sqrt a) (sqrtWith .nearestEven a).2 :=
  EnvOps.sqrt_default ..

@[simp] theorem fmaEnv_default (x y z : BitVec 32) :
    fmaEnv Env.default x y z = .ok (fma x y z) (fmaWith .nearestEven x y z).2 :=
  EnvOps.fma_default ..

@[simp] theorem fmadd132Env_default (a b c : BitVec 32) :
    fmadd132Env Env.default a b c = .ok (fmadd132 a b c) (fmadd132With .nearestEven a b c).2 :=
  EnvOps.fma_default ..

@[simp] theorem fmadd213Env_default (a b c : BitVec 32) :
    fmadd213Env Env.default a b c = .ok (fmadd213 a b c) (fmadd213With .nearestEven a b c).2 :=
  EnvOps.fma_default ..

@[simp] theorem fmadd231Env_default (a b c : BitVec 32) :
    fmadd231Env Env.default a b c = .ok (fmadd231 a b c) (fmadd231With .nearestEven a b c).2 :=
  EnvOps.fma_default ..

@[simp] theorem minEnv_default (a b : BitVec 32) :
    minEnv Env.default a b = .ok (min a b) (minWith a b).2 :=
  EnvOps.min_default ..

@[simp] theorem maxEnv_default (a b : BitVec 32) :
    maxEnv Env.default a b = .ok (max a b) (maxWith a b).2 :=
  EnvOps.max_default ..

@[simp] theorem ucomiEnv_default (a b : BitVec 32) :
    ucomiEnv Env.default a b = .ok ((ucomi a b).1) (ucomi a b).2 :=
  EnvOps.ucomi_default ..

@[simp] theorem comiEnv_default (a b : BitVec 32) :
    comiEnv Env.default a b = .ok ((comi a b).1) (comi a b).2 :=
  EnvOps.comi_default ..

@[simp] theorem ofInt32Env_default (n : BitVec 32) :
    ofInt32Env Env.default n = .ok (ofInt32 n) (ofInt32With .nearestEven n).2 :=
  EnvOps.ofInt_default ..

@[simp] theorem ofInt64Env_default (n : BitVec 64) :
    ofInt64Env Env.default n = .ok (ofInt64 n) (ofInt64With .nearestEven n).2 :=
  EnvOps.ofInt_default ..

@[simp] theorem ofUInt32Env_default (n : BitVec 32) :
    ofUInt32Env Env.default n = .ok (ofUInt32 n) (ofUInt32With .nearestEven n).2 :=
  EnvOps.ofInt_default ..

@[simp] theorem ofUInt64Env_default (n : BitVec 64) :
    ofUInt64Env Env.default n = .ok (ofUInt64 n) (ofUInt64With .nearestEven n).2 :=
  EnvOps.ofInt_default ..

@[simp] theorem cvtt32Env_default (a : BitVec 32) :
    cvtt32Env Env.default a = .ok (cvtt32 a) (cvtt32With a).2 :=
  EnvOps.cvtt_default ..

@[simp] theorem cvtt64Env_default (a : BitVec 32) :
    cvtt64Env Env.default a = .ok (cvtt64 a) (cvtt64With a).2 :=
  EnvOps.cvtt_default ..

@[simp] theorem toF64Env_default (a : BitVec 32) :
    toF64Env Env.default a = .ok (toF64 a) (toF64With a).2 :=
  EnvOps.convert_default ..

end F32

namespace F64

@[simp] theorem addEnv_default (a b : BitVec 64) :
    addEnv Env.default a b = .ok (add a b) (addWith .nearestEven a b).2 :=
  EnvOps.add_default ..

@[simp] theorem subEnv_default (a b : BitVec 64) :
    subEnv Env.default a b = .ok (sub a b) (subWith .nearestEven a b).2 :=
  EnvOps.sub_default ..

@[simp] theorem mulEnv_default (a b : BitVec 64) :
    mulEnv Env.default a b = .ok (mul a b) (mulWith .nearestEven a b).2 :=
  EnvOps.mul_default ..

@[simp] theorem divEnv_default (a b : BitVec 64) :
    divEnv Env.default a b = .ok (div a b) (divWith .nearestEven a b).2 :=
  EnvOps.div_default ..

@[simp] theorem sqrtEnv_default (a : BitVec 64) :
    sqrtEnv Env.default a = .ok (sqrt a) (sqrtWith .nearestEven a).2 :=
  EnvOps.sqrt_default ..

@[simp] theorem fmaEnv_default (x y z : BitVec 64) :
    fmaEnv Env.default x y z = .ok (fma x y z) (fmaWith .nearestEven x y z).2 :=
  EnvOps.fma_default ..

@[simp] theorem fmadd132Env_default (a b c : BitVec 64) :
    fmadd132Env Env.default a b c = .ok (fmadd132 a b c) (fmadd132With .nearestEven a b c).2 :=
  EnvOps.fma_default ..

@[simp] theorem fmadd213Env_default (a b c : BitVec 64) :
    fmadd213Env Env.default a b c = .ok (fmadd213 a b c) (fmadd213With .nearestEven a b c).2 :=
  EnvOps.fma_default ..

@[simp] theorem fmadd231Env_default (a b c : BitVec 64) :
    fmadd231Env Env.default a b c = .ok (fmadd231 a b c) (fmadd231With .nearestEven a b c).2 :=
  EnvOps.fma_default ..

@[simp] theorem minEnv_default (a b : BitVec 64) :
    minEnv Env.default a b = .ok (min a b) (minWith a b).2 :=
  EnvOps.min_default ..

@[simp] theorem maxEnv_default (a b : BitVec 64) :
    maxEnv Env.default a b = .ok (max a b) (maxWith a b).2 :=
  EnvOps.max_default ..

@[simp] theorem ucomiEnv_default (a b : BitVec 64) :
    ucomiEnv Env.default a b = .ok ((ucomi a b).1) (ucomi a b).2 :=
  EnvOps.ucomi_default ..

@[simp] theorem comiEnv_default (a b : BitVec 64) :
    comiEnv Env.default a b = .ok ((comi a b).1) (comi a b).2 :=
  EnvOps.comi_default ..

@[simp] theorem ofInt32Env_default (n : BitVec 32) :
    ofInt32Env Env.default n = .ok (ofInt32 n) (ofInt32With .nearestEven n).2 :=
  EnvOps.ofInt_default ..

@[simp] theorem ofInt64Env_default (n : BitVec 64) :
    ofInt64Env Env.default n = .ok (ofInt64 n) (ofInt64With .nearestEven n).2 :=
  EnvOps.ofInt_default ..

@[simp] theorem ofUInt32Env_default (n : BitVec 32) :
    ofUInt32Env Env.default n = .ok (ofUInt32 n) (ofUInt32With .nearestEven n).2 :=
  EnvOps.ofInt_default ..

@[simp] theorem ofUInt64Env_default (n : BitVec 64) :
    ofUInt64Env Env.default n = .ok (ofUInt64 n) (ofUInt64With .nearestEven n).2 :=
  EnvOps.ofInt_default ..

@[simp] theorem cvtt32Env_default (a : BitVec 64) :
    cvtt32Env Env.default a = .ok (cvtt32 a) (cvtt32With a).2 :=
  EnvOps.cvtt_default ..

@[simp] theorem cvtt64Env_default (a : BitVec 64) :
    cvtt64Env Env.default a = .ok (cvtt64 a) (cvtt64With a).2 :=
  EnvOps.cvtt_default ..

@[simp] theorem toF32Env_default (a : BitVec 64) :
    toF32Env Env.default a = .ok (toF32 a) (toF32With .nearestEven a).2 :=
  EnvOps.convert_default ..

end F64

end X86Float
