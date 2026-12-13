/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.API
public import X86Float.Env

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

/-!
# Public API in the MXCSR environment

`F64.addEnv env a b : Outcome (BitVec 64)` and so on: the operation in the
environment `env` (rounding control, FTZ, DAZ, masks), returning the result
and raised flags, or a fault for an unmasked exception.  Combine with
`Env.update` to accumulate the sticky flags.  Under `Env.default` each is
the default-environment operation (`X86Float/Theory/Env.lean`).
-/

namespace X86Float

namespace F32

/-- `addss` in an environment. -/
def addEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) := EnvOps.add Format.binary32 env a b
/-- `subss` in an environment. -/
def subEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) := EnvOps.sub Format.binary32 env a b
/-- `mulss` in an environment. -/
def mulEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) := EnvOps.mul Format.binary32 env a b
/-- `divss` in an environment. -/
def divEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) := EnvOps.div Format.binary32 env a b
/-- `sqrtss` in an environment. -/
def sqrtEnv (env : Env) (a : BitVec 32) : Outcome (BitVec 32) := EnvOps.sqrt Format.binary32 env a
/-- `x * y + z` in an environment. -/
def fmaEnv (env : Env) (x y z : BitVec 32) : Outcome (BitVec 32) := EnvOps.fma Format.binary32 env x y z
def fmadd132Env (env : Env) (a b c : BitVec 32) : Outcome (BitVec 32) := EnvOps.fma Format.binary32 env a c b
def fmadd213Env (env : Env) (a b c : BitVec 32) : Outcome (BitVec 32) := EnvOps.fma Format.binary32 env b a c
def fmadd231Env (env : Env) (a b c : BitVec 32) : Outcome (BitVec 32) := EnvOps.fma Format.binary32 env b c a
def minEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) := EnvOps.min Format.binary32 env a b
def maxEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) := EnvOps.max Format.binary32 env a b
def ucomiEnv (env : Env) (a b : BitVec 32) : Outcome Spec.Cmp := EnvOps.ucomi Format.binary32 env a b
def comiEnv (env : Env) (a b : BitVec 32) : Outcome Spec.Cmp := EnvOps.comi Format.binary32 env a b
def ofInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 32) := EnvOps.ofInt Format.binary32 env n.toInt
def ofInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 32) := EnvOps.ofInt Format.binary32 env n.toInt
def ofUInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 32) := EnvOps.ofInt Format.binary32 env n.toNat
def ofUInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 32) := EnvOps.ofInt Format.binary32 env n.toNat
def cvtt32Env (env : Env) (a : BitVec 32) : Outcome (BitVec 32) := EnvOps.cvtt Format.binary32 env 32 a
def cvtt64Env (env : Env) (a : BitVec 32) : Outcome (BitVec 64) := EnvOps.cvtt Format.binary32 env 64 a
/-- `cvtss2sd` in an environment. -/
def toF64Env (env : Env) (a : BitVec 32) : Outcome (BitVec 64) :=
  EnvOps.convert Format.binary32 Format.binary64 env a

end F32

namespace F64

/-- `addsd` in an environment. -/
def addEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) := EnvOps.add Format.binary64 env a b
/-- `subsd` in an environment. -/
def subEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) := EnvOps.sub Format.binary64 env a b
/-- `mulsd` in an environment. -/
def mulEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) := EnvOps.mul Format.binary64 env a b
/-- `divsd` in an environment. -/
def divEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) := EnvOps.div Format.binary64 env a b
/-- `sqrtsd` in an environment. -/
def sqrtEnv (env : Env) (a : BitVec 64) : Outcome (BitVec 64) := EnvOps.sqrt Format.binary64 env a
/-- `x * y + z` in an environment. -/
def fmaEnv (env : Env) (x y z : BitVec 64) : Outcome (BitVec 64) := EnvOps.fma Format.binary64 env x y z
def fmadd132Env (env : Env) (a b c : BitVec 64) : Outcome (BitVec 64) := EnvOps.fma Format.binary64 env a c b
def fmadd213Env (env : Env) (a b c : BitVec 64) : Outcome (BitVec 64) := EnvOps.fma Format.binary64 env b a c
def fmadd231Env (env : Env) (a b c : BitVec 64) : Outcome (BitVec 64) := EnvOps.fma Format.binary64 env b c a
def minEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) := EnvOps.min Format.binary64 env a b
def maxEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) := EnvOps.max Format.binary64 env a b
def ucomiEnv (env : Env) (a b : BitVec 64) : Outcome Spec.Cmp := EnvOps.ucomi Format.binary64 env a b
def comiEnv (env : Env) (a b : BitVec 64) : Outcome Spec.Cmp := EnvOps.comi Format.binary64 env a b
def ofInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 64) := EnvOps.ofInt Format.binary64 env n.toInt
def ofInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 64) := EnvOps.ofInt Format.binary64 env n.toInt
def ofUInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 64) := EnvOps.ofInt Format.binary64 env n.toNat
def ofUInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 64) := EnvOps.ofInt Format.binary64 env n.toNat
def cvtt32Env (env : Env) (a : BitVec 64) : Outcome (BitVec 32) := EnvOps.cvtt Format.binary64 env 32 a
def cvtt64Env (env : Env) (a : BitVec 64) : Outcome (BitVec 64) := EnvOps.cvtt Format.binary64 env 64 a
/-- `cvtsd2ss` in an environment. -/
def toF32Env (env : Env) (a : BitVec 64) : Outcome (BitVec 32) :=
  EnvOps.convert Format.binary64 Format.binary32 env a

end F64

end X86Float
