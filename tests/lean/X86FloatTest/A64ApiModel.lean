/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import X86FloatTest.A64Hw

open IEEEFloat

/-!
# The public A64 API as a model of the hardware driver (model `api`)

Each driver op is mapped to its `AArch64Float.F16`/`F32`/`F64` functions:
the `…Env env` form (the `Outcome`, trapped exceptions included) gives the
prediction, and the `…With env` form (and, under `Env.default`, the
default-environment projection) must agree with it, or the model returns
an impossible result so that the run fails.  This module is compiled with
the `@[csimp]` hooks of `AArch64Float/Csimp.lean` visible, so every call
runs the fast implementation (`AArch64Float.Fast.F64` and the rest), as it does in a
consumer.
-/
namespace X86FloatTest.A64.ApiModel

open IEEEFloat AArch64Float

/-- An impossible destination value (wider than 64 bits): the reply of an
inconsistent API. -/
def inconsistent : Expect := { result := some (2 ^ 64 + 1), fpsr := some 0 }

/-- The prediction from the `…Env` outcome `o`, checked against the
`…With` result `w` and (under `Env.default`) the projection `d`. -/
def check {α : Type} [BEq α] (toN : α → Nat) (fpsrIn : Nat) (env : Env) (o : Outcome α)
    (w : α × Flags) (d : α) : Expect :=
  match o with
  | .ok r fl =>
    if !(r == w.1 && fl == w.2) then inconsistent
    else if env == Env.default && !(d == r) then inconsistent
    else { result := some (toN r), fpsr := some (fpsrIn ||| (fpsrOfFlags fl).toNat) }
  | .trap rep fl =>
    { result := none, fpsr := some (fpsrIn ||| (fpsrOfFlags fl).toNat), trap := true,
      reported := some (fpsrOfFlags rep).toNat }

def bvN {n : Nat} (x : BitVec n) : Nat := x.toNat

/-- The two-operand and fused instructions at `F16`. -/
def arithF16 (mn : String) (env : Env) (fpsrIn a b c : Nat) : Option Expect :=
  let x := BitVec.ofNat 16 a
  let y := BitVec.ofNat 16 b
  let z := BitVec.ofNat 16 c
  let ck := @check (BitVec 16) _ bvN fpsrIn env
  match mn with
  | "fadd" => some (ck (F16.addEnv env x y) (F16.addWith env x y) (F16.add x y))
  | "fsub" => some (ck (F16.subEnv env x y) (F16.subWith env x y) (F16.sub x y))
  | "fmul" => some (ck (F16.mulEnv env x y) (F16.mulWith env x y) (F16.mul x y))
  | "fdiv" => some (ck (F16.divEnv env x y) (F16.divWith env x y) (F16.div x y))
  | "fnmul" => some (ck (F16.nmulEnv env x y) (F16.nmulWith env x y) (F16.nmul x y))
  | "fmin" => some (ck (F16.minEnv env x y) (F16.minWith env x y) (F16.min x y))
  | "fmax" => some (ck (F16.maxEnv env x y) (F16.maxWith env x y) (F16.max x y))
  | "fminnm" => some (ck (F16.minnmEnv env x y) (F16.minnmWith env x y) (F16.minnm x y))
  | "fmaxnm" => some (ck (F16.maxnmEnv env x y) (F16.maxnmWith env x y) (F16.maxnm x y))
  | "fsqrt" => some (ck (F16.sqrtEnv env x) (F16.sqrtWith env x) (F16.sqrt x))
  | "fmadd" => some (ck (F16.maddEnv env x y z) (F16.maddWith env x y z) (F16.madd x y z))
  | "fmsub" => some (ck (F16.msubEnv env x y z) (F16.msubWith env x y z) (F16.msub x y z))
  | "fnmadd" => some (ck (F16.nmaddEnv env x y z) (F16.nmaddWith env x y z) (F16.nmadd x y z))
  | "fnmsub" => some (ck (F16.nmsubEnv env x y z) (F16.nmsubWith env x y z) (F16.nmsub x y z))
  | "fneg" => some { result := some (F16.neg x).toNat, fpsr := some fpsrIn }
  | "fabs" => some { result := some (F16.abs x).toNat, fpsr := some fpsrIn }
  | "fcmp" => some (@check (BitVec 4) _ bvN fpsrIn env (F16.cmpEnv env x y) (F16.cmpWith env x y) (F16.cmp x y))
  | "fcmpe" => some (@check (BitVec 4) _ bvN fpsrIn env (F16.cmpeEnv env x y) (F16.cmpeWith env x y) (F16.cmpe x y))
  | _ => none

/-- The conversions from `F16` (`fcvt`, float to integer). -/
def fromF16 (op : String) (env : Env) (fpsrIn a : Nat) : Option Expect :=
  let x := BitVec.ofNat 16 a
  match op with
  | "fcvt_h2s" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.toF32Env env x) (F16.toF32With env x) (F16.toF32 x))
  | "fcvt_h2d" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.toF64Env env x) (F16.toF64With env x) (F16.toF64 x))
  | "fcvtzs_h2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.cvtzs32Env env x) (F16.cvtzs32With env x) (F16.cvtzs32 x))
  | "fcvtzs_h2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.cvtzs64Env env x) (F16.cvtzs64With env x) (F16.cvtzs64 x))
  | "fcvtzu_h2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.cvtzu32Env env x) (F16.cvtzu32With env x) (F16.cvtzu32 x))
  | "fcvtzu_h2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.cvtzu64Env env x) (F16.cvtzu64With env x) (F16.cvtzu64 x))
  | "fcvtns_h2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.cvtns32Env env x) (F16.cvtns32With env x) (F16.cvtns32 x))
  | "fcvtns_h2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.cvtns64Env env x) (F16.cvtns64With env x) (F16.cvtns64 x))
  | "fcvtnu_h2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.cvtnu32Env env x) (F16.cvtnu32With env x) (F16.cvtnu32 x))
  | "fcvtnu_h2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.cvtnu64Env env x) (F16.cvtnu64With env x) (F16.cvtnu64 x))
  | "fcvtas_h2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.cvtas32Env env x) (F16.cvtas32With env x) (F16.cvtas32 x))
  | "fcvtas_h2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.cvtas64Env env x) (F16.cvtas64With env x) (F16.cvtas64 x))
  | "fcvtau_h2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.cvtau32Env env x) (F16.cvtau32With env x) (F16.cvtau32 x))
  | "fcvtau_h2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.cvtau64Env env x) (F16.cvtau64With env x) (F16.cvtau64 x))
  | "fcvtms_h2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.cvtms32Env env x) (F16.cvtms32With env x) (F16.cvtms32 x))
  | "fcvtms_h2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.cvtms64Env env x) (F16.cvtms64With env x) (F16.cvtms64 x))
  | "fcvtmu_h2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.cvtmu32Env env x) (F16.cvtmu32With env x) (F16.cvtmu32 x))
  | "fcvtmu_h2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.cvtmu64Env env x) (F16.cvtmu64With env x) (F16.cvtmu64 x))
  | "fcvtps_h2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.cvtps32Env env x) (F16.cvtps32With env x) (F16.cvtps32 x))
  | "fcvtps_h2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.cvtps64Env env x) (F16.cvtps64With env x) (F16.cvtps64 x))
  | "fcvtpu_h2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F16.cvtpu32Env env x) (F16.cvtpu32With env x) (F16.cvtpu32 x))
  | "fcvtpu_h2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F16.cvtpu64Env env x) (F16.cvtpu64With env x) (F16.cvtpu64 x))
  | _ => none

/-- `scvtf`/`ucvtf` to `F16`. -/
def toF16 (op : String) (env : Env) (fpsrIn a : Nat) : Option Expect :=
  let ck := @check (BitVec 16) _ bvN fpsrIn env
  match op with
  | "scvtf_w2h" => let v := BitVec.ofNat 32 a; some (ck (F16.ofInt32Env env v) (F16.ofInt32With env v) (F16.ofInt32 v))
  | "scvtf_x2h" => let v := BitVec.ofNat 64 a; some (ck (F16.ofInt64Env env v) (F16.ofInt64With env v) (F16.ofInt64 v))
  | "ucvtf_w2h" => let v := BitVec.ofNat 32 a; some (ck (F16.ofUInt32Env env v) (F16.ofUInt32With env v) (F16.ofUInt32 v))
  | "ucvtf_x2h" => let v := BitVec.ofNat 64 a; some (ck (F16.ofUInt64Env env v) (F16.ofUInt64With env v) (F16.ofUInt64 v))
  | _ => none

/-- The two-operand and fused instructions at `F32`. -/
def arithF32 (mn : String) (env : Env) (fpsrIn a b c : Nat) : Option Expect :=
  let x := BitVec.ofNat 32 a
  let y := BitVec.ofNat 32 b
  let z := BitVec.ofNat 32 c
  let ck := @check (BitVec 32) _ bvN fpsrIn env
  match mn with
  | "fadd" => some (ck (F32.addEnv env x y) (F32.addWith env x y) (F32.add x y))
  | "fsub" => some (ck (F32.subEnv env x y) (F32.subWith env x y) (F32.sub x y))
  | "fmul" => some (ck (F32.mulEnv env x y) (F32.mulWith env x y) (F32.mul x y))
  | "fdiv" => some (ck (F32.divEnv env x y) (F32.divWith env x y) (F32.div x y))
  | "fnmul" => some (ck (F32.nmulEnv env x y) (F32.nmulWith env x y) (F32.nmul x y))
  | "fmin" => some (ck (F32.minEnv env x y) (F32.minWith env x y) (F32.min x y))
  | "fmax" => some (ck (F32.maxEnv env x y) (F32.maxWith env x y) (F32.max x y))
  | "fminnm" => some (ck (F32.minnmEnv env x y) (F32.minnmWith env x y) (F32.minnm x y))
  | "fmaxnm" => some (ck (F32.maxnmEnv env x y) (F32.maxnmWith env x y) (F32.maxnm x y))
  | "fsqrt" => some (ck (F32.sqrtEnv env x) (F32.sqrtWith env x) (F32.sqrt x))
  | "fmadd" => some (ck (F32.maddEnv env x y z) (F32.maddWith env x y z) (F32.madd x y z))
  | "fmsub" => some (ck (F32.msubEnv env x y z) (F32.msubWith env x y z) (F32.msub x y z))
  | "fnmadd" => some (ck (F32.nmaddEnv env x y z) (F32.nmaddWith env x y z) (F32.nmadd x y z))
  | "fnmsub" => some (ck (F32.nmsubEnv env x y z) (F32.nmsubWith env x y z) (F32.nmsub x y z))
  | "fneg" => some { result := some (F32.neg x).toNat, fpsr := some fpsrIn }
  | "fabs" => some { result := some (F32.abs x).toNat, fpsr := some fpsrIn }
  | "fcmp" => some (@check (BitVec 4) _ bvN fpsrIn env (F32.cmpEnv env x y) (F32.cmpWith env x y) (F32.cmp x y))
  | "fcmpe" => some (@check (BitVec 4) _ bvN fpsrIn env (F32.cmpeEnv env x y) (F32.cmpeWith env x y) (F32.cmpe x y))
  | _ => none

/-- The conversions from `F32` (`fcvt`, float to integer). -/
def fromF32 (op : String) (env : Env) (fpsrIn a : Nat) : Option Expect :=
  let x := BitVec.ofNat 32 a
  match op with
  | "fcvt_s2h" => some (@check (BitVec 16) _ bvN fpsrIn env (F32.toF16Env env x) (F32.toF16With env x) (F32.toF16 x))
  | "fcvt_s2d" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.toF64Env env x) (F32.toF64With env x) (F32.toF64 x))
  | "fcvtzs_s2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F32.cvtzs32Env env x) (F32.cvtzs32With env x) (F32.cvtzs32 x))
  | "fcvtzs_s2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.cvtzs64Env env x) (F32.cvtzs64With env x) (F32.cvtzs64 x))
  | "fcvtzu_s2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F32.cvtzu32Env env x) (F32.cvtzu32With env x) (F32.cvtzu32 x))
  | "fcvtzu_s2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.cvtzu64Env env x) (F32.cvtzu64With env x) (F32.cvtzu64 x))
  | "fcvtns_s2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F32.cvtns32Env env x) (F32.cvtns32With env x) (F32.cvtns32 x))
  | "fcvtns_s2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.cvtns64Env env x) (F32.cvtns64With env x) (F32.cvtns64 x))
  | "fcvtnu_s2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F32.cvtnu32Env env x) (F32.cvtnu32With env x) (F32.cvtnu32 x))
  | "fcvtnu_s2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.cvtnu64Env env x) (F32.cvtnu64With env x) (F32.cvtnu64 x))
  | "fcvtas_s2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F32.cvtas32Env env x) (F32.cvtas32With env x) (F32.cvtas32 x))
  | "fcvtas_s2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.cvtas64Env env x) (F32.cvtas64With env x) (F32.cvtas64 x))
  | "fcvtau_s2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F32.cvtau32Env env x) (F32.cvtau32With env x) (F32.cvtau32 x))
  | "fcvtau_s2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.cvtau64Env env x) (F32.cvtau64With env x) (F32.cvtau64 x))
  | "fcvtms_s2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F32.cvtms32Env env x) (F32.cvtms32With env x) (F32.cvtms32 x))
  | "fcvtms_s2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.cvtms64Env env x) (F32.cvtms64With env x) (F32.cvtms64 x))
  | "fcvtmu_s2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F32.cvtmu32Env env x) (F32.cvtmu32With env x) (F32.cvtmu32 x))
  | "fcvtmu_s2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.cvtmu64Env env x) (F32.cvtmu64With env x) (F32.cvtmu64 x))
  | "fcvtps_s2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F32.cvtps32Env env x) (F32.cvtps32With env x) (F32.cvtps32 x))
  | "fcvtps_s2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.cvtps64Env env x) (F32.cvtps64With env x) (F32.cvtps64 x))
  | "fcvtpu_s2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F32.cvtpu32Env env x) (F32.cvtpu32With env x) (F32.cvtpu32 x))
  | "fcvtpu_s2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F32.cvtpu64Env env x) (F32.cvtpu64With env x) (F32.cvtpu64 x))
  | "bfcvt" => some (@check (BitVec 16) _ bvN fpsrIn env (F32.toBF16Env env x) (F32.toBF16With env x) (F32.toBF16 x))
  | _ => none

/-- `scvtf`/`ucvtf` to `F32`. -/
def toF32 (op : String) (env : Env) (fpsrIn a : Nat) : Option Expect :=
  let ck := @check (BitVec 32) _ bvN fpsrIn env
  match op with
  | "scvtf_w2s" => let v := BitVec.ofNat 32 a; some (ck (F32.ofInt32Env env v) (F32.ofInt32With env v) (F32.ofInt32 v))
  | "scvtf_x2s" => let v := BitVec.ofNat 64 a; some (ck (F32.ofInt64Env env v) (F32.ofInt64With env v) (F32.ofInt64 v))
  | "ucvtf_w2s" => let v := BitVec.ofNat 32 a; some (ck (F32.ofUInt32Env env v) (F32.ofUInt32With env v) (F32.ofUInt32 v))
  | "ucvtf_x2s" => let v := BitVec.ofNat 64 a; some (ck (F32.ofUInt64Env env v) (F32.ofUInt64With env v) (F32.ofUInt64 v))
  | _ => none

/-- The two-operand and fused instructions at `F64`. -/
def arithF64 (mn : String) (env : Env) (fpsrIn a b c : Nat) : Option Expect :=
  let x := BitVec.ofNat 64 a
  let y := BitVec.ofNat 64 b
  let z := BitVec.ofNat 64 c
  let ck := @check (BitVec 64) _ bvN fpsrIn env
  match mn with
  | "fadd" => some (ck (F64.addEnv env x y) (F64.addWith env x y) (F64.add x y))
  | "fsub" => some (ck (F64.subEnv env x y) (F64.subWith env x y) (F64.sub x y))
  | "fmul" => some (ck (F64.mulEnv env x y) (F64.mulWith env x y) (F64.mul x y))
  | "fdiv" => some (ck (F64.divEnv env x y) (F64.divWith env x y) (F64.div x y))
  | "fnmul" => some (ck (F64.nmulEnv env x y) (F64.nmulWith env x y) (F64.nmul x y))
  | "fmin" => some (ck (F64.minEnv env x y) (F64.minWith env x y) (F64.min x y))
  | "fmax" => some (ck (F64.maxEnv env x y) (F64.maxWith env x y) (F64.max x y))
  | "fminnm" => some (ck (F64.minnmEnv env x y) (F64.minnmWith env x y) (F64.minnm x y))
  | "fmaxnm" => some (ck (F64.maxnmEnv env x y) (F64.maxnmWith env x y) (F64.maxnm x y))
  | "fsqrt" => some (ck (F64.sqrtEnv env x) (F64.sqrtWith env x) (F64.sqrt x))
  | "fmadd" => some (ck (F64.maddEnv env x y z) (F64.maddWith env x y z) (F64.madd x y z))
  | "fmsub" => some (ck (F64.msubEnv env x y z) (F64.msubWith env x y z) (F64.msub x y z))
  | "fnmadd" => some (ck (F64.nmaddEnv env x y z) (F64.nmaddWith env x y z) (F64.nmadd x y z))
  | "fnmsub" => some (ck (F64.nmsubEnv env x y z) (F64.nmsubWith env x y z) (F64.nmsub x y z))
  | "fneg" => some { result := some (F64.neg x).toNat, fpsr := some fpsrIn }
  | "fabs" => some { result := some (F64.abs x).toNat, fpsr := some fpsrIn }
  | "fcmp" => some (@check (BitVec 4) _ bvN fpsrIn env (F64.cmpEnv env x y) (F64.cmpWith env x y) (F64.cmp x y))
  | "fcmpe" => some (@check (BitVec 4) _ bvN fpsrIn env (F64.cmpeEnv env x y) (F64.cmpeWith env x y) (F64.cmpe x y))
  | _ => none

/-- The conversions from `F64` (`fcvt`, float to integer). -/
def fromF64 (op : String) (env : Env) (fpsrIn a : Nat) : Option Expect :=
  let x := BitVec.ofNat 64 a
  match op with
  | "fcvt_d2h" => some (@check (BitVec 16) _ bvN fpsrIn env (F64.toF16Env env x) (F64.toF16With env x) (F64.toF16 x))
  | "fcvt_d2s" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.toF32Env env x) (F64.toF32With env x) (F64.toF32 x))
  | "fcvtzs_d2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.cvtzs32Env env x) (F64.cvtzs32With env x) (F64.cvtzs32 x))
  | "fcvtzs_d2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F64.cvtzs64Env env x) (F64.cvtzs64With env x) (F64.cvtzs64 x))
  | "fcvtzu_d2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.cvtzu32Env env x) (F64.cvtzu32With env x) (F64.cvtzu32 x))
  | "fcvtzu_d2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F64.cvtzu64Env env x) (F64.cvtzu64With env x) (F64.cvtzu64 x))
  | "fcvtns_d2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.cvtns32Env env x) (F64.cvtns32With env x) (F64.cvtns32 x))
  | "fcvtns_d2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F64.cvtns64Env env x) (F64.cvtns64With env x) (F64.cvtns64 x))
  | "fcvtnu_d2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.cvtnu32Env env x) (F64.cvtnu32With env x) (F64.cvtnu32 x))
  | "fcvtnu_d2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F64.cvtnu64Env env x) (F64.cvtnu64With env x) (F64.cvtnu64 x))
  | "fcvtas_d2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.cvtas32Env env x) (F64.cvtas32With env x) (F64.cvtas32 x))
  | "fcvtas_d2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F64.cvtas64Env env x) (F64.cvtas64With env x) (F64.cvtas64 x))
  | "fcvtau_d2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.cvtau32Env env x) (F64.cvtau32With env x) (F64.cvtau32 x))
  | "fcvtau_d2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F64.cvtau64Env env x) (F64.cvtau64With env x) (F64.cvtau64 x))
  | "fcvtms_d2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.cvtms32Env env x) (F64.cvtms32With env x) (F64.cvtms32 x))
  | "fcvtms_d2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F64.cvtms64Env env x) (F64.cvtms64With env x) (F64.cvtms64 x))
  | "fcvtmu_d2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.cvtmu32Env env x) (F64.cvtmu32With env x) (F64.cvtmu32 x))
  | "fcvtmu_d2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F64.cvtmu64Env env x) (F64.cvtmu64With env x) (F64.cvtmu64 x))
  | "fcvtps_d2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.cvtps32Env env x) (F64.cvtps32With env x) (F64.cvtps32 x))
  | "fcvtps_d2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F64.cvtps64Env env x) (F64.cvtps64With env x) (F64.cvtps64 x))
  | "fcvtpu_d2w" => some (@check (BitVec 32) _ bvN fpsrIn env (F64.cvtpu32Env env x) (F64.cvtpu32With env x) (F64.cvtpu32 x))
  | "fcvtpu_d2x" => some (@check (BitVec 64) _ bvN fpsrIn env (F64.cvtpu64Env env x) (F64.cvtpu64With env x) (F64.cvtpu64 x))
  | _ => none

/-- `scvtf`/`ucvtf` to `F64`. -/
def toF64 (op : String) (env : Env) (fpsrIn a : Nat) : Option Expect :=
  let ck := @check (BitVec 64) _ bvN fpsrIn env
  match op with
  | "scvtf_w2d" => let v := BitVec.ofNat 32 a; some (ck (F64.ofInt32Env env v) (F64.ofInt32With env v) (F64.ofInt32 v))
  | "scvtf_x2d" => let v := BitVec.ofNat 64 a; some (ck (F64.ofInt64Env env v) (F64.ofInt64With env v) (F64.ofInt64 v))
  | "ucvtf_w2d" => let v := BitVec.ofNat 32 a; some (ck (F64.ofUInt32Env env v) (F64.ofUInt32With env v) (F64.ofUInt32 v))
  | "ucvtf_x2d" => let v := BitVec.ofNat 64 a; some (ck (F64.ofUInt64Env env v) (F64.ofUInt64With env v) (F64.ofUInt64 v))
  | _ => none

/-- The `api` model: `none` for an op it does not know. -/
def model (op : AOp) (c : Cmd) : Option Expect :=
  let env := Env.ofFPCR (BitVec.ofNat 64 c.fpcr)
  match op.src, op.dst with
  | .h, .h | .h, .nzcv => arithF16 op.mn env c.fpsrIn c.a c.b c.c
  | .s, .s | .s, .nzcv => arithF32 op.mn env c.fpsrIn c.a c.b c.c
  | .d, .d | .d, .nzcv => arithF64 op.mn env c.fpsrIn c.a c.b c.c
  | .h, _ => fromF16 op.name env c.fpsrIn c.a
  | .s, _ => fromF32 op.name env c.fpsrIn c.a
  | .d, _ => fromF64 op.name env c.fpsrIn c.a
  | _, .h => toF16 op.name env c.fpsrIn c.a
  | _, .s => toF32 op.name env c.fpsrIn c.a
  | _, .d => toF64 op.name env c.fpsrIn c.a
  | _, _ => none

end X86FloatTest.A64.ApiModel
