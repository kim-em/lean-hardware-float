/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.API.Basic
public import X86Float.Env

open IEEEFloat

@[expose] public section

/-!
# Public API in the MXCSR environment

`F64.addEnv env a b : Outcome F64` and so on: the operation in the
environment `env` (rounding control, FTZ, DAZ, masks), returning the result
and raised flags, or a fault for an unmasked exception.  Combine with
`Env.update` to accumulate the sticky flags.  Under `Env.default` each is
the default-environment operation (`X86Float/Theory/Env.lean`).
-/

namespace X86Float

namespace F32

/-- `addss` in an environment. -/
def addEnv (env : Env) (a b : F32) : Outcome F32 := (EnvOps.add fmt env a.toBits b.toBits).map F32.ofBits
/-- `subss` in an environment. -/
def subEnv (env : Env) (a b : F32) : Outcome F32 := (EnvOps.sub fmt env a.toBits b.toBits).map F32.ofBits
/-- `mulss` in an environment. -/
def mulEnv (env : Env) (a b : F32) : Outcome F32 := (EnvOps.mul fmt env a.toBits b.toBits).map F32.ofBits
/-- `divss` in an environment. -/
def divEnv (env : Env) (a b : F32) : Outcome F32 := (EnvOps.div fmt env a.toBits b.toBits).map F32.ofBits
/-- `sqrtss` in an environment. -/
def sqrtEnv (env : Env) (a : F32) : Outcome F32 := (EnvOps.sqrt fmt env a.toBits).map F32.ofBits
/-- `x * y + z` in an environment. -/
def fmaEnv (env : Env) (x y z : F32) : Outcome F32 :=
  (EnvOps.fma fmt env x.toBits y.toBits z.toBits).map F32.ofBits
def fmadd132Env (env : Env) (a b c : F32) : Outcome F32 := fmaEnv env a c b
def fmadd213Env (env : Env) (a b c : F32) : Outcome F32 := fmaEnv env b a c
def fmadd231Env (env : Env) (a b c : F32) : Outcome F32 := fmaEnv env b c a
def minEnv (env : Env) (a b : F32) : Outcome F32 := (EnvOps.min fmt env a.toBits b.toBits).map F32.ofBits
def maxEnv (env : Env) (a b : F32) : Outcome F32 := (EnvOps.max fmt env a.toBits b.toBits).map F32.ofBits
def ucomiEnv (env : Env) (a b : F32) : Outcome Spec.Cmp := EnvOps.ucomi fmt env a.toBits b.toBits
def comiEnv (env : Env) (a b : F32) : Outcome Spec.Cmp := EnvOps.comi fmt env a.toBits b.toBits
def ofInt32Env (env : Env) (n : Int32) : Outcome F32 := (EnvOps.ofInt fmt env n.toInt).map F32.ofBits
def ofInt64Env (env : Env) (n : Int64) : Outcome F32 := (EnvOps.ofInt fmt env n.toInt).map F32.ofBits
def ofUInt32Env (env : Env) (n : UInt32) : Outcome F32 := (EnvOps.ofInt fmt env n.toNat).map F32.ofBits
def ofUInt64Env (env : Env) (n : UInt64) : Outcome F32 := (EnvOps.ofInt fmt env n.toNat).map F32.ofBits
def cvtt32Env (env : Env) (a : F32) : Outcome Int32 := (EnvOps.cvtt fmt env 32 a.toBits).map Int32.ofBitVec
def cvtt64Env (env : Env) (a : F32) : Outcome Int64 := (EnvOps.cvtt fmt env 64 a.toBits).map Int64.ofBitVec
/-- `cvtss2sd` in an environment. -/
def toF64Env (env : Env) (a : F32) : Outcome F64 :=
  (EnvOps.convert Format.binary32 Format.binary64 env a.toBits).map F64.ofBits

end F32

namespace F64

/-- `addsd` in an environment. -/
def addEnv (env : Env) (a b : F64) : Outcome F64 := (EnvOps.add fmt env a.toBits b.toBits).map F64.ofBits
/-- `subsd` in an environment. -/
def subEnv (env : Env) (a b : F64) : Outcome F64 := (EnvOps.sub fmt env a.toBits b.toBits).map F64.ofBits
/-- `mulsd` in an environment. -/
def mulEnv (env : Env) (a b : F64) : Outcome F64 := (EnvOps.mul fmt env a.toBits b.toBits).map F64.ofBits
/-- `divsd` in an environment. -/
def divEnv (env : Env) (a b : F64) : Outcome F64 := (EnvOps.div fmt env a.toBits b.toBits).map F64.ofBits
/-- `sqrtsd` in an environment. -/
def sqrtEnv (env : Env) (a : F64) : Outcome F64 := (EnvOps.sqrt fmt env a.toBits).map F64.ofBits
/-- `x * y + z` in an environment. -/
def fmaEnv (env : Env) (x y z : F64) : Outcome F64 :=
  (EnvOps.fma fmt env x.toBits y.toBits z.toBits).map F64.ofBits
def fmadd132Env (env : Env) (a b c : F64) : Outcome F64 := fmaEnv env a c b
def fmadd213Env (env : Env) (a b c : F64) : Outcome F64 := fmaEnv env b a c
def fmadd231Env (env : Env) (a b c : F64) : Outcome F64 := fmaEnv env b c a
def minEnv (env : Env) (a b : F64) : Outcome F64 := (EnvOps.min fmt env a.toBits b.toBits).map F64.ofBits
def maxEnv (env : Env) (a b : F64) : Outcome F64 := (EnvOps.max fmt env a.toBits b.toBits).map F64.ofBits
def ucomiEnv (env : Env) (a b : F64) : Outcome Spec.Cmp := EnvOps.ucomi fmt env a.toBits b.toBits
def comiEnv (env : Env) (a b : F64) : Outcome Spec.Cmp := EnvOps.comi fmt env a.toBits b.toBits
def ofInt32Env (env : Env) (n : Int32) : Outcome F64 := (EnvOps.ofInt fmt env n.toInt).map F64.ofBits
def ofInt64Env (env : Env) (n : Int64) : Outcome F64 := (EnvOps.ofInt fmt env n.toInt).map F64.ofBits
def ofUInt32Env (env : Env) (n : UInt32) : Outcome F64 := (EnvOps.ofInt fmt env n.toNat).map F64.ofBits
def ofUInt64Env (env : Env) (n : UInt64) : Outcome F64 := (EnvOps.ofInt fmt env n.toNat).map F64.ofBits
def cvtt32Env (env : Env) (a : F64) : Outcome Int32 := (EnvOps.cvtt fmt env 32 a.toBits).map Int32.ofBitVec
def cvtt64Env (env : Env) (a : F64) : Outcome Int64 := (EnvOps.cvtt fmt env 64 a.toBits).map Int64.ofBitVec
/-- `cvtsd2ss` in an environment. -/
def toF32Env (env : Env) (a : F64) : Outcome F32 :=
  (EnvOps.convert Format.binary64 Format.binary32 env a.toBits).map F32.ofBits

end F64

end X86Float
