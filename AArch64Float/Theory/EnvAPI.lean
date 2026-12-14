/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.APIEnv
public import AArch64Float.Theory.Env

open IEEEFloat

@[expose] public section

/-!
# The API with no trap enabled

For every operation `op` of `AArch64Float.F16`/`F32`/`F64` with an
environment form: under any FPCR with no trap enable set (`env.traps = {}`,
for example `Env.untrapped env`, the FPCR as seen on a machine where no
enable sticks) `opEnv env` completes with the result and flags of
`opWith env` (`F64.addEnv_noTraps`, …), for every `TrapImpl`.  The FPSR
after it is `Outcome.fpsr_eq`.
-/

namespace AArch64Float

namespace F16

theorem addEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    addEnv env a b impl = .ok (addWith env a b).1 (addWith env a b).2 :=
  finish_noTraps impl h _ _

theorem subEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    subEnv env a b impl = .ok (subWith env a b).1 (subWith env a b).2 :=
  finish_noTraps impl h _ _

theorem mulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    mulEnv env a b impl = .ok (mulWith env a b).1 (mulWith env a b).2 :=
  finish_noTraps impl h _ _

theorem divEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    divEnv env a b impl = .ok (divWith env a b).1 (divWith env a b).2 :=
  finish_noTraps impl h _ _

theorem nmulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    nmulEnv env a b impl = .ok (nmulWith env a b).1 (nmulWith env a b).2 :=
  finish_noTraps impl h _ _

theorem minEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    minEnv env a b impl = .ok (minWith env a b).1 (minWith env a b).2 :=
  finish_noTraps impl h _ _

theorem maxEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    maxEnv env a b impl = .ok (maxWith env a b).1 (maxWith env a b).2 :=
  finish_noTraps impl h _ _

theorem minnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    minnmEnv env a b impl = .ok (minnmWith env a b).1 (minnmWith env a b).2 :=
  finish_noTraps impl h _ _

theorem maxnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    maxnmEnv env a b impl = .ok (maxnmWith env a b).1 (maxnmWith env a b).2 :=
  finish_noTraps impl h _ _

theorem sqrtEnv_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    sqrtEnv env a impl = .ok (sqrtWith env a).1 (sqrtWith env a).2 :=
  finish_noTraps impl h _ _

theorem maddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 16) (impl : TrapImpl) :
    maddEnv env n m a impl = .ok (maddWith env n m a).1 (maddWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem msubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 16) (impl : TrapImpl) :
    msubEnv env n m a impl = .ok (msubWith env n m a).1 (msubWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem nmaddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 16) (impl : TrapImpl) :
    nmaddEnv env n m a impl = .ok (nmaddWith env n m a).1 (nmaddWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem nmsubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 16) (impl : TrapImpl) :
    nmsubEnv env n m a impl = .ok (nmsubWith env n m a).1 (nmsubWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem cmpEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    cmpEnv env a b impl = .ok (cmpWith env a b).1 (cmpWith env a b).2 :=
  finish_noTraps impl h _ _

theorem cmpeEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 16) (impl : TrapImpl) :
    cmpeEnv env a b impl = .ok (cmpeWith env a b).1 (cmpeWith env a b).2 :=
  finish_noTraps impl h _ _

theorem toF32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    toF32Env env a impl = .ok (toF32With env a).1 (toF32With env a).2 :=
  finish_noTraps impl h _ _

theorem toF64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    toF64Env env a impl = .ok (toF64With env a).1 (toF64With env a).2 :=
  finish_noTraps impl h _ _

theorem ofInt32Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 32) (impl : TrapImpl) :
    ofInt32Env env x impl = .ok (ofInt32With env x).1 (ofInt32With env x).2 :=
  finish_noTraps impl h _ _

theorem ofInt64Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 64) (impl : TrapImpl) :
    ofInt64Env env x impl = .ok (ofInt64With env x).1 (ofInt64With env x).2 :=
  finish_noTraps impl h _ _

theorem ofUInt32Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 32) (impl : TrapImpl) :
    ofUInt32Env env x impl = .ok (ofUInt32With env x).1 (ofUInt32With env x).2 :=
  finish_noTraps impl h _ _

theorem ofUInt64Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 64) (impl : TrapImpl) :
    ofUInt64Env env x impl = .ok (ofUInt64With env x).1 (ofUInt64With env x).2 :=
  finish_noTraps impl h _ _

theorem cvtzs32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtzs32Env env a impl = .ok (cvtzs32With env a).1 (cvtzs32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtzs64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtzs64Env env a impl = .ok (cvtzs64With env a).1 (cvtzs64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtzu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtzu32Env env a impl = .ok (cvtzu32With env a).1 (cvtzu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtzu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtzu64Env env a impl = .ok (cvtzu64With env a).1 (cvtzu64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtns32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtns32Env env a impl = .ok (cvtns32With env a).1 (cvtns32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtns64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtns64Env env a impl = .ok (cvtns64With env a).1 (cvtns64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtnu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtnu32Env env a impl = .ok (cvtnu32With env a).1 (cvtnu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtnu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtnu64Env env a impl = .ok (cvtnu64With env a).1 (cvtnu64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtas32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtas32Env env a impl = .ok (cvtas32With env a).1 (cvtas32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtas64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtas64Env env a impl = .ok (cvtas64With env a).1 (cvtas64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtau32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtau32Env env a impl = .ok (cvtau32With env a).1 (cvtau32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtau64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtau64Env env a impl = .ok (cvtau64With env a).1 (cvtau64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtms32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtms32Env env a impl = .ok (cvtms32With env a).1 (cvtms32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtms64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtms64Env env a impl = .ok (cvtms64With env a).1 (cvtms64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtmu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtmu32Env env a impl = .ok (cvtmu32With env a).1 (cvtmu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtmu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtmu64Env env a impl = .ok (cvtmu64With env a).1 (cvtmu64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtps32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtps32Env env a impl = .ok (cvtps32With env a).1 (cvtps32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtps64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtps64Env env a impl = .ok (cvtps64With env a).1 (cvtps64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtpu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtpu32Env env a impl = .ok (cvtpu32With env a).1 (cvtpu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtpu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 16) (impl : TrapImpl) :
    cvtpu64Env env a impl = .ok (cvtpu64With env a).1 (cvtpu64With env a).2 :=
  finish_noTraps impl h _ _

end F16

namespace F32

theorem addEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    addEnv env a b impl = .ok (addWith env a b).1 (addWith env a b).2 :=
  finish_noTraps impl h _ _

theorem subEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    subEnv env a b impl = .ok (subWith env a b).1 (subWith env a b).2 :=
  finish_noTraps impl h _ _

theorem mulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    mulEnv env a b impl = .ok (mulWith env a b).1 (mulWith env a b).2 :=
  finish_noTraps impl h _ _

theorem divEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    divEnv env a b impl = .ok (divWith env a b).1 (divWith env a b).2 :=
  finish_noTraps impl h _ _

theorem nmulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    nmulEnv env a b impl = .ok (nmulWith env a b).1 (nmulWith env a b).2 :=
  finish_noTraps impl h _ _

theorem minEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    minEnv env a b impl = .ok (minWith env a b).1 (minWith env a b).2 :=
  finish_noTraps impl h _ _

theorem maxEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    maxEnv env a b impl = .ok (maxWith env a b).1 (maxWith env a b).2 :=
  finish_noTraps impl h _ _

theorem minnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    minnmEnv env a b impl = .ok (minnmWith env a b).1 (minnmWith env a b).2 :=
  finish_noTraps impl h _ _

theorem maxnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    maxnmEnv env a b impl = .ok (maxnmWith env a b).1 (maxnmWith env a b).2 :=
  finish_noTraps impl h _ _

theorem sqrtEnv_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    sqrtEnv env a impl = .ok (sqrtWith env a).1 (sqrtWith env a).2 :=
  finish_noTraps impl h _ _

theorem maddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 32) (impl : TrapImpl) :
    maddEnv env n m a impl = .ok (maddWith env n m a).1 (maddWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem msubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 32) (impl : TrapImpl) :
    msubEnv env n m a impl = .ok (msubWith env n m a).1 (msubWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem nmaddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 32) (impl : TrapImpl) :
    nmaddEnv env n m a impl = .ok (nmaddWith env n m a).1 (nmaddWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem nmsubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 32) (impl : TrapImpl) :
    nmsubEnv env n m a impl = .ok (nmsubWith env n m a).1 (nmsubWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem cmpEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    cmpEnv env a b impl = .ok (cmpWith env a b).1 (cmpWith env a b).2 :=
  finish_noTraps impl h _ _

theorem cmpeEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 32) (impl : TrapImpl) :
    cmpeEnv env a b impl = .ok (cmpeWith env a b).1 (cmpeWith env a b).2 :=
  finish_noTraps impl h _ _

theorem toF16Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    toF16Env env a impl = .ok (toF16With env a).1 (toF16With env a).2 :=
  finish_noTraps impl h _ _

theorem toF64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    toF64Env env a impl = .ok (toF64With env a).1 (toF64With env a).2 :=
  finish_noTraps impl h _ _

theorem toBF16Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    toBF16Env env a impl = .ok (toBF16With env a).1 (toBF16With env a).2 :=
  finish_noTraps impl h _ _

theorem ofInt32Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 32) (impl : TrapImpl) :
    ofInt32Env env x impl = .ok (ofInt32With env x).1 (ofInt32With env x).2 :=
  finish_noTraps impl h _ _

theorem ofInt64Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 64) (impl : TrapImpl) :
    ofInt64Env env x impl = .ok (ofInt64With env x).1 (ofInt64With env x).2 :=
  finish_noTraps impl h _ _

theorem ofUInt32Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 32) (impl : TrapImpl) :
    ofUInt32Env env x impl = .ok (ofUInt32With env x).1 (ofUInt32With env x).2 :=
  finish_noTraps impl h _ _

theorem ofUInt64Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 64) (impl : TrapImpl) :
    ofUInt64Env env x impl = .ok (ofUInt64With env x).1 (ofUInt64With env x).2 :=
  finish_noTraps impl h _ _

theorem cvtzs32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtzs32Env env a impl = .ok (cvtzs32With env a).1 (cvtzs32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtzs64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtzs64Env env a impl = .ok (cvtzs64With env a).1 (cvtzs64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtzu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtzu32Env env a impl = .ok (cvtzu32With env a).1 (cvtzu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtzu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtzu64Env env a impl = .ok (cvtzu64With env a).1 (cvtzu64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtns32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtns32Env env a impl = .ok (cvtns32With env a).1 (cvtns32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtns64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtns64Env env a impl = .ok (cvtns64With env a).1 (cvtns64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtnu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtnu32Env env a impl = .ok (cvtnu32With env a).1 (cvtnu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtnu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtnu64Env env a impl = .ok (cvtnu64With env a).1 (cvtnu64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtas32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtas32Env env a impl = .ok (cvtas32With env a).1 (cvtas32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtas64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtas64Env env a impl = .ok (cvtas64With env a).1 (cvtas64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtau32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtau32Env env a impl = .ok (cvtau32With env a).1 (cvtau32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtau64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtau64Env env a impl = .ok (cvtau64With env a).1 (cvtau64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtms32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtms32Env env a impl = .ok (cvtms32With env a).1 (cvtms32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtms64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtms64Env env a impl = .ok (cvtms64With env a).1 (cvtms64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtmu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtmu32Env env a impl = .ok (cvtmu32With env a).1 (cvtmu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtmu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtmu64Env env a impl = .ok (cvtmu64With env a).1 (cvtmu64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtps32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtps32Env env a impl = .ok (cvtps32With env a).1 (cvtps32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtps64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtps64Env env a impl = .ok (cvtps64With env a).1 (cvtps64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtpu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtpu32Env env a impl = .ok (cvtpu32With env a).1 (cvtpu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtpu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 32) (impl : TrapImpl) :
    cvtpu64Env env a impl = .ok (cvtpu64With env a).1 (cvtpu64With env a).2 :=
  finish_noTraps impl h _ _

end F32

namespace F64

theorem addEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    addEnv env a b impl = .ok (addWith env a b).1 (addWith env a b).2 :=
  finish_noTraps impl h _ _

theorem subEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    subEnv env a b impl = .ok (subWith env a b).1 (subWith env a b).2 :=
  finish_noTraps impl h _ _

theorem mulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    mulEnv env a b impl = .ok (mulWith env a b).1 (mulWith env a b).2 :=
  finish_noTraps impl h _ _

theorem divEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    divEnv env a b impl = .ok (divWith env a b).1 (divWith env a b).2 :=
  finish_noTraps impl h _ _

theorem nmulEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    nmulEnv env a b impl = .ok (nmulWith env a b).1 (nmulWith env a b).2 :=
  finish_noTraps impl h _ _

theorem minEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    minEnv env a b impl = .ok (minWith env a b).1 (minWith env a b).2 :=
  finish_noTraps impl h _ _

theorem maxEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    maxEnv env a b impl = .ok (maxWith env a b).1 (maxWith env a b).2 :=
  finish_noTraps impl h _ _

theorem minnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    minnmEnv env a b impl = .ok (minnmWith env a b).1 (minnmWith env a b).2 :=
  finish_noTraps impl h _ _

theorem maxnmEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    maxnmEnv env a b impl = .ok (maxnmWith env a b).1 (maxnmWith env a b).2 :=
  finish_noTraps impl h _ _

theorem sqrtEnv_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    sqrtEnv env a impl = .ok (sqrtWith env a).1 (sqrtWith env a).2 :=
  finish_noTraps impl h _ _

theorem maddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 64) (impl : TrapImpl) :
    maddEnv env n m a impl = .ok (maddWith env n m a).1 (maddWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem msubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 64) (impl : TrapImpl) :
    msubEnv env n m a impl = .ok (msubWith env n m a).1 (msubWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem nmaddEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 64) (impl : TrapImpl) :
    nmaddEnv env n m a impl = .ok (nmaddWith env n m a).1 (nmaddWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem nmsubEnv_noTraps {env : Env} (h : env.traps = {}) (n m a : BitVec 64) (impl : TrapImpl) :
    nmsubEnv env n m a impl = .ok (nmsubWith env n m a).1 (nmsubWith env n m a).2 :=
  finish_noTraps impl h _ _

theorem cmpEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    cmpEnv env a b impl = .ok (cmpWith env a b).1 (cmpWith env a b).2 :=
  finish_noTraps impl h _ _

theorem cmpeEnv_noTraps {env : Env} (h : env.traps = {}) (a b : BitVec 64) (impl : TrapImpl) :
    cmpeEnv env a b impl = .ok (cmpeWith env a b).1 (cmpeWith env a b).2 :=
  finish_noTraps impl h _ _

theorem toF16Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    toF16Env env a impl = .ok (toF16With env a).1 (toF16With env a).2 :=
  finish_noTraps impl h _ _

theorem toF32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    toF32Env env a impl = .ok (toF32With env a).1 (toF32With env a).2 :=
  finish_noTraps impl h _ _

theorem ofInt32Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 32) (impl : TrapImpl) :
    ofInt32Env env x impl = .ok (ofInt32With env x).1 (ofInt32With env x).2 :=
  finish_noTraps impl h _ _

theorem ofInt64Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 64) (impl : TrapImpl) :
    ofInt64Env env x impl = .ok (ofInt64With env x).1 (ofInt64With env x).2 :=
  finish_noTraps impl h _ _

theorem ofUInt32Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 32) (impl : TrapImpl) :
    ofUInt32Env env x impl = .ok (ofUInt32With env x).1 (ofUInt32With env x).2 :=
  finish_noTraps impl h _ _

theorem ofUInt64Env_noTraps {env : Env} (h : env.traps = {}) (x : BitVec 64) (impl : TrapImpl) :
    ofUInt64Env env x impl = .ok (ofUInt64With env x).1 (ofUInt64With env x).2 :=
  finish_noTraps impl h _ _

theorem cvtzs32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtzs32Env env a impl = .ok (cvtzs32With env a).1 (cvtzs32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtzs64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtzs64Env env a impl = .ok (cvtzs64With env a).1 (cvtzs64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtzu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtzu32Env env a impl = .ok (cvtzu32With env a).1 (cvtzu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtzu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtzu64Env env a impl = .ok (cvtzu64With env a).1 (cvtzu64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtns32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtns32Env env a impl = .ok (cvtns32With env a).1 (cvtns32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtns64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtns64Env env a impl = .ok (cvtns64With env a).1 (cvtns64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtnu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtnu32Env env a impl = .ok (cvtnu32With env a).1 (cvtnu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtnu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtnu64Env env a impl = .ok (cvtnu64With env a).1 (cvtnu64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtas32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtas32Env env a impl = .ok (cvtas32With env a).1 (cvtas32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtas64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtas64Env env a impl = .ok (cvtas64With env a).1 (cvtas64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtau32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtau32Env env a impl = .ok (cvtau32With env a).1 (cvtau32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtau64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtau64Env env a impl = .ok (cvtau64With env a).1 (cvtau64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtms32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtms32Env env a impl = .ok (cvtms32With env a).1 (cvtms32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtms64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtms64Env env a impl = .ok (cvtms64With env a).1 (cvtms64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtmu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtmu32Env env a impl = .ok (cvtmu32With env a).1 (cvtmu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtmu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtmu64Env env a impl = .ok (cvtmu64With env a).1 (cvtmu64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtps32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtps32Env env a impl = .ok (cvtps32With env a).1 (cvtps32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtps64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtps64Env env a impl = .ok (cvtps64With env a).1 (cvtps64With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtpu32Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtpu32Env env a impl = .ok (cvtpu32With env a).1 (cvtpu32With env a).2 :=
  finish_noTraps impl h _ _

theorem cvtpu64Env_noTraps {env : Env} (h : env.traps = {}) (a : BitVec 64) (impl : TrapImpl) :
    cvtpu64Env env a impl = .ok (cvtpu64With env a).1 (cvtpu64With env a).2 :=
  finish_noTraps impl h _ _

end F64

end AArch64Float
