/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Theory.APIEnv
public import AArch64Float.Theory.Env

open IEEEFloat

@[expose] public section

/-!
# The API with no trap enabled

For every operation `op` of `AArch64Float.F16`/`F32`/`F64` with an
environment form: under any FPCR with no trap enable set (`env.traps = {}`,
for example `Env.untrapped env`, the FPCR as seen on a machine where no
enable sticks) `opEnv env` completes with the result and flags of the
specification in `env` (`Spec.fadd fmt env` for `F64.addEnv_noTraps`, …),
for every `TrapImpl`.  The FPSR after it is `Outcome.fpsr_eq`.
-/

namespace AArch64Float

namespace F16

theorem addEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    addEnv env a b impl = .ok (F16.ofBits (Spec.fadd fmt env a.toBits b.toBits).1)
      (Spec.fadd fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem subEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    subEnv env a b impl = .ok (F16.ofBits (Spec.fsub fmt env a.toBits b.toBits).1)
      (Spec.fsub fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem mulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    mulEnv env a b impl = .ok (F16.ofBits (Spec.fmul fmt env a.toBits b.toBits).1)
      (Spec.fmul fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem divEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    divEnv env a b impl = .ok (F16.ofBits (Spec.fdiv fmt env a.toBits b.toBits).1)
      (Spec.fdiv fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem nmulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    nmulEnv env a b impl = .ok (F16.ofBits (Spec.fnmul fmt env a.toBits b.toBits).1)
      (Spec.fnmul fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem minEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    minEnv env a b impl = .ok (F16.ofBits (Spec.fmin fmt env a.toBits b.toBits).1)
      (Spec.fmin fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem maxEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    maxEnv env a b impl = .ok (F16.ofBits (Spec.fmax fmt env a.toBits b.toBits).1)
      (Spec.fmax fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem minnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    minnmEnv env a b impl = .ok (F16.ofBits (Spec.fminnm fmt env a.toBits b.toBits).1)
      (Spec.fminnm fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem maxnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    maxnmEnv env a b impl = .ok (F16.ofBits (Spec.fmaxnm fmt env a.toBits b.toBits).1)
      (Spec.fmaxnm fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem sqrtEnv_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    sqrtEnv env a impl = .ok (F16.ofBits (Spec.fsqrt fmt env a.toBits).1)
      (Spec.fsqrt fmt env a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem maddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F16) (impl : TrapImpl) :
    maddEnv env n m a impl = .ok (F16.ofBits (Spec.fmadd fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fmadd fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem msubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F16) (impl : TrapImpl) :
    msubEnv env n m a impl = .ok (F16.ofBits (Spec.fmsub fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fmsub fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem nmaddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F16) (impl : TrapImpl) :
    nmaddEnv env n m a impl = .ok (F16.ofBits (Spec.fnmadd fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fnmadd fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem nmsubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F16) (impl : TrapImpl) :
    nmsubEnv env n m a impl = .ok (F16.ofBits (Spec.fnmsub fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fnmsub fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cmpEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    cmpEnv env a b impl = .ok (Spec.fcmp fmt env a.toBits b.toBits).1
      (Spec.fcmp fmt env a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem cmpeEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    cmpeEnv env a b impl = .ok (Spec.fcmpe fmt env a.toBits b.toBits).1
      (Spec.fcmpe fmt env a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem eqEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    eqEnv env a b impl = .ok (IEEEFloat.Spec.eq (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.eq (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem ltEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    ltEnv env a b impl = .ok (IEEEFloat.Spec.lt (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.lt (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem leEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    leEnv env a b impl = .ok (IEEEFloat.Spec.le (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.le (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem unorderedEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F16) (impl : TrapImpl) :
    unorderedEnv env a b impl = .ok (IEEEFloat.Spec.unordered (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.unordered (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem toF32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    toF32Env env a impl = .ok (F32.ofBits (Spec.fcvt env fmt Format.binary32 a.toBits).1)
      (Spec.fcvt env fmt Format.binary32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem toF64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    toF64Env env a impl = .ok (F64.ofBits (Spec.fcvt env fmt Format.binary64 a.toBits).1)
      (Spec.fcvt env fmt Format.binary64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofInt32Env_noTraps {env : Env} (h : env.traps = {}) (n : Int32) (impl : TrapImpl) :
    ofInt32Env env n impl = .ok (F16.ofBits (Spec.scvtf fmt env n.toBitVec).1)
      (Spec.scvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofInt64Env_noTraps {env : Env} (h : env.traps = {}) (n : Int64) (impl : TrapImpl) :
    ofInt64Env env n impl = .ok (F16.ofBits (Spec.scvtf fmt env n.toBitVec).1)
      (Spec.scvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofUInt32Env_noTraps {env : Env} (h : env.traps = {}) (n : UInt32) (impl : TrapImpl) :
    ofUInt32Env env n impl = .ok (F16.ofBits (Spec.ucvtf fmt env n.toBitVec).1)
      (Spec.ucvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofUInt64Env_noTraps {env : Env} (h : env.traps = {}) (n : UInt64) (impl : TrapImpl) :
    ofUInt64Env env n impl = .ok (F16.ofBits (Spec.ucvtf fmt env n.toBitVec).1)
      (Spec.ucvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzs32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtzs32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .towardZero true 32 a.toBits).1)
      (Spec.toFixed fmt env .towardZero true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzs64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtzs64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .towardZero true 64 a.toBits).1)
      (Spec.toFixed fmt env .towardZero true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtzu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .towardZero false 32 a.toBits).1)
      (Spec.toFixed fmt env .towardZero false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtzu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .towardZero false 64 a.toBits).1)
      (Spec.toFixed fmt env .towardZero false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtns32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtns32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .nearestEven true 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtns64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtns64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .nearestEven true 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtnu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtnu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .nearestEven false 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtnu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtnu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .nearestEven false 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtas32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtas32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .nearestAway true 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtas64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtas64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .nearestAway true 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtau32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtau32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .nearestAway false 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtau64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtau64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .nearestAway false 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtms32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtms32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .down true 32 a.toBits).1)
      (Spec.toFixed fmt env .down true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtms64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtms64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .down true 64 a.toBits).1)
      (Spec.toFixed fmt env .down true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtmu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtmu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .down false 32 a.toBits).1)
      (Spec.toFixed fmt env .down false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtmu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtmu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .down false 64 a.toBits).1)
      (Spec.toFixed fmt env .down false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtps32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtps32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .up true 32 a.toBits).1)
      (Spec.toFixed fmt env .up true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtps64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtps64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .up true 64 a.toBits).1)
      (Spec.toFixed fmt env .up true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtpu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtpu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .up false 32 a.toBits).1)
      (Spec.toFixed fmt env .up false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtpu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F16) (impl : TrapImpl) :
    cvtpu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .up false 64 a.toBits).1)
      (Spec.toFixed fmt env .up false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

end F16

namespace F32

theorem addEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    addEnv env a b impl = .ok (F32.ofBits (Spec.fadd fmt env a.toBits b.toBits).1)
      (Spec.fadd fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem subEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    subEnv env a b impl = .ok (F32.ofBits (Spec.fsub fmt env a.toBits b.toBits).1)
      (Spec.fsub fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem mulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    mulEnv env a b impl = .ok (F32.ofBits (Spec.fmul fmt env a.toBits b.toBits).1)
      (Spec.fmul fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem divEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    divEnv env a b impl = .ok (F32.ofBits (Spec.fdiv fmt env a.toBits b.toBits).1)
      (Spec.fdiv fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem nmulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    nmulEnv env a b impl = .ok (F32.ofBits (Spec.fnmul fmt env a.toBits b.toBits).1)
      (Spec.fnmul fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem minEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    minEnv env a b impl = .ok (F32.ofBits (Spec.fmin fmt env a.toBits b.toBits).1)
      (Spec.fmin fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem maxEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    maxEnv env a b impl = .ok (F32.ofBits (Spec.fmax fmt env a.toBits b.toBits).1)
      (Spec.fmax fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem minnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    minnmEnv env a b impl = .ok (F32.ofBits (Spec.fminnm fmt env a.toBits b.toBits).1)
      (Spec.fminnm fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem maxnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    maxnmEnv env a b impl = .ok (F32.ofBits (Spec.fmaxnm fmt env a.toBits b.toBits).1)
      (Spec.fmaxnm fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem sqrtEnv_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    sqrtEnv env a impl = .ok (F32.ofBits (Spec.fsqrt fmt env a.toBits).1)
      (Spec.fsqrt fmt env a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem maddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F32) (impl : TrapImpl) :
    maddEnv env n m a impl = .ok (F32.ofBits (Spec.fmadd fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fmadd fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem msubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F32) (impl : TrapImpl) :
    msubEnv env n m a impl = .ok (F32.ofBits (Spec.fmsub fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fmsub fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem nmaddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F32) (impl : TrapImpl) :
    nmaddEnv env n m a impl = .ok (F32.ofBits (Spec.fnmadd fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fnmadd fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem nmsubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F32) (impl : TrapImpl) :
    nmsubEnv env n m a impl = .ok (F32.ofBits (Spec.fnmsub fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fnmsub fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cmpEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    cmpEnv env a b impl = .ok (Spec.fcmp fmt env a.toBits b.toBits).1
      (Spec.fcmp fmt env a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem cmpeEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    cmpeEnv env a b impl = .ok (Spec.fcmpe fmt env a.toBits b.toBits).1
      (Spec.fcmpe fmt env a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem eqEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    eqEnv env a b impl = .ok (IEEEFloat.Spec.eq (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.eq (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem ltEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    ltEnv env a b impl = .ok (IEEEFloat.Spec.lt (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.lt (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem leEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    leEnv env a b impl = .ok (IEEEFloat.Spec.le (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.le (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem unorderedEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F32) (impl : TrapImpl) :
    unorderedEnv env a b impl = .ok (IEEEFloat.Spec.unordered (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.unordered (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem toF16Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    toF16Env env a impl = .ok (F16.ofBits (Spec.fcvt env fmt Format.binary16 a.toBits).1)
      (Spec.fcvt env fmt Format.binary16 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem toF64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    toF64Env env a impl = .ok (F64.ofBits (Spec.fcvt env fmt Format.binary64 a.toBits).1)
      (Spec.fcvt env fmt Format.binary64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem toBF16Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    toBF16Env env a impl = .ok (BF16.ofBits (Spec.bfcvt env a.toBits).1)
      (Spec.bfcvt env a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofInt32Env_noTraps {env : Env} (h : env.traps = {}) (n : Int32) (impl : TrapImpl) :
    ofInt32Env env n impl = .ok (F32.ofBits (Spec.scvtf fmt env n.toBitVec).1)
      (Spec.scvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofInt64Env_noTraps {env : Env} (h : env.traps = {}) (n : Int64) (impl : TrapImpl) :
    ofInt64Env env n impl = .ok (F32.ofBits (Spec.scvtf fmt env n.toBitVec).1)
      (Spec.scvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofUInt32Env_noTraps {env : Env} (h : env.traps = {}) (n : UInt32) (impl : TrapImpl) :
    ofUInt32Env env n impl = .ok (F32.ofBits (Spec.ucvtf fmt env n.toBitVec).1)
      (Spec.ucvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofUInt64Env_noTraps {env : Env} (h : env.traps = {}) (n : UInt64) (impl : TrapImpl) :
    ofUInt64Env env n impl = .ok (F32.ofBits (Spec.ucvtf fmt env n.toBitVec).1)
      (Spec.ucvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofInt128Env_noTraps {env : Env} (h : env.traps = {}) (n : BitVec 128) (impl : TrapImpl) :
    ofInt128Env env n impl = .ok (F32.ofBits (Spec.scvtf fmt env n).1)
      (Spec.scvtf fmt env n).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofUInt128Env_noTraps {env : Env} (h : env.traps = {}) (n : BitVec 128) (impl : TrapImpl) :
    ofUInt128Env env n impl = .ok (F32.ofBits (Spec.ucvtf fmt env n).1)
      (Spec.ucvtf fmt env n).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzs32Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtzs32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .towardZero true 32 a.toBits).1)
      (Spec.toFixed fmt env .towardZero true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzs64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtzs64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .towardZero true 64 a.toBits).1)
      (Spec.toFixed fmt env .towardZero true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtzu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .towardZero false 32 a.toBits).1)
      (Spec.toFixed fmt env .towardZero false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtzu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .towardZero false 64 a.toBits).1)
      (Spec.toFixed fmt env .towardZero false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtns32Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtns32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .nearestEven true 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtns64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtns64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .nearestEven true 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtnu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtnu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .nearestEven false 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtnu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtnu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .nearestEven false 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtas32Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtas32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .nearestAway true 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtas64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtas64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .nearestAway true 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtau32Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtau32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .nearestAway false 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtau64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtau64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .nearestAway false 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtms32Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtms32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .down true 32 a.toBits).1)
      (Spec.toFixed fmt env .down true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtms64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtms64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .down true 64 a.toBits).1)
      (Spec.toFixed fmt env .down true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtmu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtmu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .down false 32 a.toBits).1)
      (Spec.toFixed fmt env .down false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtmu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtmu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .down false 64 a.toBits).1)
      (Spec.toFixed fmt env .down false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtps32Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtps32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .up true 32 a.toBits).1)
      (Spec.toFixed fmt env .up true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtps64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtps64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .up true 64 a.toBits).1)
      (Spec.toFixed fmt env .up true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtpu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtpu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .up false 32 a.toBits).1)
      (Spec.toFixed fmt env .up false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtpu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F32) (impl : TrapImpl) :
    cvtpu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .up false 64 a.toBits).1)
      (Spec.toFixed fmt env .up false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

end F32

namespace F64

theorem addEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    addEnv env a b impl = .ok (F64.ofBits (Spec.fadd fmt env a.toBits b.toBits).1)
      (Spec.fadd fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem subEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    subEnv env a b impl = .ok (F64.ofBits (Spec.fsub fmt env a.toBits b.toBits).1)
      (Spec.fsub fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem mulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    mulEnv env a b impl = .ok (F64.ofBits (Spec.fmul fmt env a.toBits b.toBits).1)
      (Spec.fmul fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem divEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    divEnv env a b impl = .ok (F64.ofBits (Spec.fdiv fmt env a.toBits b.toBits).1)
      (Spec.fdiv fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem nmulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    nmulEnv env a b impl = .ok (F64.ofBits (Spec.fnmul fmt env a.toBits b.toBits).1)
      (Spec.fnmul fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem minEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    minEnv env a b impl = .ok (F64.ofBits (Spec.fmin fmt env a.toBits b.toBits).1)
      (Spec.fmin fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem maxEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    maxEnv env a b impl = .ok (F64.ofBits (Spec.fmax fmt env a.toBits b.toBits).1)
      (Spec.fmax fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem minnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    minnmEnv env a b impl = .ok (F64.ofBits (Spec.fminnm fmt env a.toBits b.toBits).1)
      (Spec.fminnm fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem maxnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    maxnmEnv env a b impl = .ok (F64.ofBits (Spec.fmaxnm fmt env a.toBits b.toBits).1)
      (Spec.fmaxnm fmt env a.toBits b.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem sqrtEnv_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    sqrtEnv env a impl = .ok (F64.ofBits (Spec.fsqrt fmt env a.toBits).1)
      (Spec.fsqrt fmt env a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem maddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F64) (impl : TrapImpl) :
    maddEnv env n m a impl = .ok (F64.ofBits (Spec.fmadd fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fmadd fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem msubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F64) (impl : TrapImpl) :
    msubEnv env n m a impl = .ok (F64.ofBits (Spec.fmsub fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fmsub fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem nmaddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F64) (impl : TrapImpl) :
    nmaddEnv env n m a impl = .ok (F64.ofBits (Spec.fnmadd fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fnmadd fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem nmsubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : F64) (impl : TrapImpl) :
    nmsubEnv env n m a impl = .ok (F64.ofBits (Spec.fnmsub fmt env n.toBits m.toBits a.toBits).1)
      (Spec.fnmsub fmt env n.toBits m.toBits a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cmpEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    cmpEnv env a b impl = .ok (Spec.fcmp fmt env a.toBits b.toBits).1
      (Spec.fcmp fmt env a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem cmpeEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    cmpeEnv env a b impl = .ok (Spec.fcmpe fmt env a.toBits b.toBits).1
      (Spec.fcmpe fmt env a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem eqEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    eqEnv env a b impl = .ok (IEEEFloat.Spec.eq (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.eq (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem ltEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    ltEnv env a b impl = .ok (IEEEFloat.Spec.lt (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.lt (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem leEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    leEnv env a b impl = .ok (IEEEFloat.Spec.le (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.le (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem unorderedEnv_noTraps {env : Env} (h : env.traps = {}) (a b : F64) (impl : TrapImpl) :
    unorderedEnv env a b impl = .ok (IEEEFloat.Spec.unordered (aarch64Policy env) fmt a.toBits b.toBits).1
      (IEEEFloat.Spec.unordered (aarch64Policy env) fmt a.toBits b.toBits).2 :=
  finish_noTraps impl h _ _

theorem toF16Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    toF16Env env a impl = .ok (F16.ofBits (Spec.fcvt env fmt Format.binary16 a.toBits).1)
      (Spec.fcvt env fmt Format.binary16 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem toF32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    toF32Env env a impl = .ok (F32.ofBits (Spec.fcvt env fmt Format.binary32 a.toBits).1)
      (Spec.fcvt env fmt Format.binary32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofInt32Env_noTraps {env : Env} (h : env.traps = {}) (n : Int32) (impl : TrapImpl) :
    ofInt32Env env n impl = .ok (F64.ofBits (Spec.scvtf fmt env n.toBitVec).1)
      (Spec.scvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofInt64Env_noTraps {env : Env} (h : env.traps = {}) (n : Int64) (impl : TrapImpl) :
    ofInt64Env env n impl = .ok (F64.ofBits (Spec.scvtf fmt env n.toBitVec).1)
      (Spec.scvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofUInt32Env_noTraps {env : Env} (h : env.traps = {}) (n : UInt32) (impl : TrapImpl) :
    ofUInt32Env env n impl = .ok (F64.ofBits (Spec.ucvtf fmt env n.toBitVec).1)
      (Spec.ucvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofUInt64Env_noTraps {env : Env} (h : env.traps = {}) (n : UInt64) (impl : TrapImpl) :
    ofUInt64Env env n impl = .ok (F64.ofBits (Spec.ucvtf fmt env n.toBitVec).1)
      (Spec.ucvtf fmt env n.toBitVec).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofInt128Env_noTraps {env : Env} (h : env.traps = {}) (n : BitVec 128) (impl : TrapImpl) :
    ofInt128Env env n impl = .ok (F64.ofBits (Spec.scvtf fmt env n).1)
      (Spec.scvtf fmt env n).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem ofUInt128Env_noTraps {env : Env} (h : env.traps = {}) (n : BitVec 128) (impl : TrapImpl) :
    ofUInt128Env env n impl = .ok (F64.ofBits (Spec.ucvtf fmt env n).1)
      (Spec.ucvtf fmt env n).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzs32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtzs32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .towardZero true 32 a.toBits).1)
      (Spec.toFixed fmt env .towardZero true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzs64Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtzs64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .towardZero true 64 a.toBits).1)
      (Spec.toFixed fmt env .towardZero true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtzu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .towardZero false 32 a.toBits).1)
      (Spec.toFixed fmt env .towardZero false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtzu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtzu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .towardZero false 64 a.toBits).1)
      (Spec.toFixed fmt env .towardZero false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtns32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtns32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .nearestEven true 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtns64Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtns64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .nearestEven true 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtnu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtnu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .nearestEven false 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtnu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtnu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .nearestEven false 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestEven false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtas32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtas32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .nearestAway true 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtas64Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtas64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .nearestAway true 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtau32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtau32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .nearestAway false 32 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtau64Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtau64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .nearestAway false 64 a.toBits).1)
      (Spec.toFixed fmt env .nearestAway false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtms32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtms32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .down true 32 a.toBits).1)
      (Spec.toFixed fmt env .down true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtms64Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtms64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .down true 64 a.toBits).1)
      (Spec.toFixed fmt env .down true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtmu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtmu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .down false 32 a.toBits).1)
      (Spec.toFixed fmt env .down false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtmu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtmu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .down false 64 a.toBits).1)
      (Spec.toFixed fmt env .down false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtps32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtps32Env env a impl = .ok (Int32.ofBitVec (Spec.toFixed fmt env .up true 32 a.toBits).1)
      (Spec.toFixed fmt env .up true 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtps64Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtps64Env env a impl = .ok (Int64.ofBitVec (Spec.toFixed fmt env .up true 64 a.toBits).1)
      (Spec.toFixed fmt env .up true 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtpu32Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtpu32Env env a impl = .ok (UInt32.ofBitVec (Spec.toFixed fmt env .up false 32 a.toBits).1)
      (Spec.toFixed fmt env .up false 32 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

theorem cvtpu64Env_noTraps {env : Env} (h : env.traps = {}) (a : F64) (impl : TrapImpl) :
    cvtpu64Env env a impl = .ok (UInt64.ofBitVec (Spec.toFixed fmt env .up false 64 a.toBits).1)
      (Spec.toFixed fmt env .up false 64 a.toBits).2 :=
  congrArg _ (finish_noTraps impl h _ _)

end F64

end AArch64Float
