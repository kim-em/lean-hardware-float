/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.APIEnv
public import X86Float.Fast.Csimp

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

/-!
# Fast MXCSR-environment operations

`EnvOps.rounded env narrow wide` needs the unbounded-exponent result `wide`
(the operation in `f.wide`, `Format.convWide` or `Format.intWide`, wider
than 64 bits) only when FTZ is set or overflow or underflow is unmasked
(`plain`).  Otherwise it is
`roundedNarrow env narrow`.  The fast environment operations
(`Fast.F64.addEnv`, ...) compute the masked result with the `UInt64`
implementation, and the wide result, when needed, with the reference
implementation in that format (`Ref.*`, proved equal to `Spec.*` for every
format).  DAZ uses the `UInt64` classification.  The `@[csimp]` hooks
replacing `F64.addEnv` etc. are at the end.
-/

namespace X86Float
namespace Fast

variable {f : Format}

/-- `EnvOps.rounded` does not look at the wide result: FTZ clear, overflow
and underflow masked. -/
@[inline] def plain (env : Env) : Bool := !env.ftz && env.masks.overflow && env.masks.underflow

/-- `EnvOps.rounded` without the wide result, for `plain` environments. -/
@[inline] def roundedNarrow (env : Env) (narrow : Bits f × Flags) : Outcome (Bits f) :=
  let (r, fl) := narrow
  if EnvOps.preFault env fl then .fault (EnvOps.preFlags fl)
  else if fl.precision && !env.masks.precision then .fault fl else .ok r fl

/-- `EnvOps.rounded`, computing the wide result only when it is needed. -/
@[inline] def roundedF {w : Format} (env : Env) (narrow : Bits f × Flags) (wide : Unit → Bits w × Flags) :
    Outcome (Bits f) :=
  if plain env then roundedNarrow env narrow else EnvOps.rounded env narrow (wide ())

theorem roundedF_eq {w : Format} (env : Env) (narrow : Bits f × Flags) (wide : Unit → Bits w × Flags) :
    roundedF env narrow wide = EnvOps.rounded env narrow (wide ()) := by
  unfold roundedF
  split
  · rename_i h
    simp only [plain, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨r, fl⟩ := narrow
    simp [roundedNarrow, EnvOps.rounded, h1, h2, h3]
  · rfl

theorem roundedF_fn :
    @roundedF = fun f w env narrow wide => @EnvOps.rounded f w env narrow (wide ()) := by
  funext f w env narrow wide; exact roundedF_eq env narrow wide

/-- Exact widening into `f.wide`, by the reference conversion. -/
@[inline] def widenR (a : Bits f) : Bits f.wide := (Ref.convert f f.wide .nearestEven a).1

theorem widenR_fn : @widenR = @EnvOps.widen := by
  funext f a; simp only [widenR, EnvOps.widen, Ref.convert_eq_spec]

theorem roundedF_congr {w : Format} {env : Env} {narrow narrow' : Bits f × Flags}
    {wide : Unit → Bits w × Flags} {wide' : Bits w × Flags} (hn : narrow = narrow') (hw : wide () = wide') :
    roundedF env narrow wide = EnvOps.rounded env narrow' wide' := by
  rw [roundedF_eq, hn, hw]

namespace F64

/-- DAZ with the fast classification. -/
@[inline] def daz (env : Env) (a : BitVec 64) : BitVec 64 :=
  if env.daz && isSubnormal a then encode (f := Format.binary64) (Value.zero (signbit a)) else a

theorem daz_eq (env : Env) (a : BitVec 64) : daz env a = EnvOps.daz (f := Format.binary64) env a := by
  simp only [daz, EnvOps.daz, isSubnormal_eq, signbit_eq]; rfl
theorem daz_fn : @daz = @EnvOps.daz Format.binary64 := by funext env a; exact daz_eq env a

def addEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) :=
  let a := daz env a
  let b := daz env b
  roundedF (f := Format.binary64) env (addWith env.mode a b)
    (fun _ => Ref.add Format.binary64.wide env.mode (widenR a) (widenR b))
def subEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) :=
  let a := daz env a
  let b := daz env b
  roundedF (f := Format.binary64) env (subWith env.mode a b)
    (fun _ => Ref.sub Format.binary64.wide env.mode (widenR a) (widenR b))
def mulEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) :=
  let a := daz env a
  let b := daz env b
  roundedF (f := Format.binary64) env (mulWith env.mode a b)
    (fun _ => Ref.mul Format.binary64.wide env.mode (widenR a) (widenR b))
def divEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) :=
  let a := daz env a
  let b := daz env b
  roundedF (f := Format.binary64) env (divWith env.mode a b)
    (fun _ => Ref.div Format.binary64.wide env.mode (widenR a) (widenR b))
def sqrtEnv (env : Env) (a : BitVec 64) : Outcome (BitVec 64) :=
  let a := daz env a
  roundedF (f := Format.binary64) env (sqrtWith env.mode a)
    (fun _ => Ref.sqrt Format.binary64.wide env.mode (widenR a))
def fmaEnv (env : Env) (x y z : BitVec 64) : Outcome (BitVec 64) :=
  let x := daz env x
  let y := daz env y
  let z := daz env z
  roundedF (f := Format.binary64) env (fmaWith env.mode x y z)
    (fun _ => Ref.fma Format.binary64.wide env.mode (widenR x) (widenR y) (widenR z))
def fmadd132Env (env : Env) (a b c : BitVec 64) : Outcome (BitVec 64) := fmaEnv env a c b
def fmadd213Env (env : Env) (a b c : BitVec 64) : Outcome (BitVec 64) := fmaEnv env b a c
def fmadd231Env (env : Env) (a b c : BitVec 64) : Outcome (BitVec 64) := fmaEnv env b c a
def minEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) :=
  EnvOps.unrounded env (minWith (daz env a) (daz env b))
def maxEnv (env : Env) (a b : BitVec 64) : Outcome (BitVec 64) :=
  EnvOps.unrounded env (maxWith (daz env a) (daz env b))
def ucomiEnv (env : Env) (a b : BitVec 64) : Outcome Spec.Cmp :=
  EnvOps.unrounded env (ucomi (daz env a) (daz env b))
def comiEnv (env : Env) (a b : BitVec 64) : Outcome Spec.Cmp :=
  EnvOps.unrounded env (comi (daz env a) (daz env b))
theorem ofIntWith_fn : @ofIntWith = @Ref.ofInt Format.binary64 := by
  funext rm n; exact ofIntWith_eq_ref rm n

def ofIntEnv (env : Env) (n : Int) : Outcome (BitVec 64) :=
  roundedF (f := Format.binary64) env (ofIntWith env.mode n)
    (fun _ => Ref.ofInt (Format.binary64.intWide n) env.mode n)
def ofInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 64) := ofIntEnv env n.toInt
def ofInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 64) := ofIntEnv env n.toInt
def ofUInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 64) := ofIntEnv env n.toNat
def ofUInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 64) := ofIntEnv env n.toNat
def cvtt32Env (env : Env) (a : BitVec 64) : Outcome (BitVec 32) :=
  EnvOps.unrounded env (cvtt32With (daz env a))
def cvtt64Env (env : Env) (a : BitVec 64) : Outcome (BitVec 64) :=
  EnvOps.unrounded env (cvtt64With (daz env a))
def toF32Env (env : Env) (a : BitVec 64) : Outcome (BitVec 32) :=
  let a := daz env a
  roundedF (f := Format.binary32) env (toF32With env.mode a)
    (fun _ => Ref.convert Format.binary64 (Format.convWide .binary64 .binary32) env.mode a)

end F64

namespace F32

/-- DAZ with the fast classification. -/
@[inline] def daz (env : Env) (a : BitVec 32) : BitVec 32 :=
  if env.daz && isSubnormal a then encode (f := Format.binary32) (Value.zero (signbit a)) else a

theorem daz_eq (env : Env) (a : BitVec 32) : daz env a = EnvOps.daz (f := Format.binary32) env a := by
  simp only [daz, EnvOps.daz, isSubnormal_eq, signbit_eq]; rfl
theorem daz_fn : @daz = @EnvOps.daz Format.binary32 := by funext env a; exact daz_eq env a

/-- `cvtss2sd` in any rounding mode (it is exact). -/
def toF64WithRm (rm : RoundingMode) (a : BitVec 32) : BitVec 64 × Flags :=
  out64 (convertU Format.binary32 Format.binary64 C32 C64 rm a.toNat.toUInt64)
theorem toF64WithRm_eq_ref (rm : RoundingMode) (a : BitVec 32) :
    toF64WithRm rm a = Ref.convert Format.binary32 Format.binary64 rm a := by
  rw [← convertU_eq good_binary32 good_binary64 rm a]
  simp only [toF64WithRm, out64, C64, C32, toBitVec_eq64]; rfl
theorem toF64WithRm_fn : @toF64WithRm = @Ref.convert Format.binary32 Format.binary64 := by
  funext rm a; exact toF64WithRm_eq_ref rm a

def addEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) :=
  let a := daz env a
  let b := daz env b
  roundedF (f := Format.binary32) env (addWith env.mode a b)
    (fun _ => Ref.add Format.binary32.wide env.mode (widenR a) (widenR b))
def subEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) :=
  let a := daz env a
  let b := daz env b
  roundedF (f := Format.binary32) env (subWith env.mode a b)
    (fun _ => Ref.sub Format.binary32.wide env.mode (widenR a) (widenR b))
def mulEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) :=
  let a := daz env a
  let b := daz env b
  roundedF (f := Format.binary32) env (mulWith env.mode a b)
    (fun _ => Ref.mul Format.binary32.wide env.mode (widenR a) (widenR b))
def divEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) :=
  let a := daz env a
  let b := daz env b
  roundedF (f := Format.binary32) env (divWith env.mode a b)
    (fun _ => Ref.div Format.binary32.wide env.mode (widenR a) (widenR b))
def sqrtEnv (env : Env) (a : BitVec 32) : Outcome (BitVec 32) :=
  let a := daz env a
  roundedF (f := Format.binary32) env (sqrtWith env.mode a)
    (fun _ => Ref.sqrt Format.binary32.wide env.mode (widenR a))
def fmaEnv (env : Env) (x y z : BitVec 32) : Outcome (BitVec 32) :=
  let x := daz env x
  let y := daz env y
  let z := daz env z
  roundedF (f := Format.binary32) env (fmaWith env.mode x y z)
    (fun _ => Ref.fma Format.binary32.wide env.mode (widenR x) (widenR y) (widenR z))
def fmadd132Env (env : Env) (a b c : BitVec 32) : Outcome (BitVec 32) := fmaEnv env a c b
def fmadd213Env (env : Env) (a b c : BitVec 32) : Outcome (BitVec 32) := fmaEnv env b a c
def fmadd231Env (env : Env) (a b c : BitVec 32) : Outcome (BitVec 32) := fmaEnv env b c a
def minEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) :=
  EnvOps.unrounded env (minWith (daz env a) (daz env b))
def maxEnv (env : Env) (a b : BitVec 32) : Outcome (BitVec 32) :=
  EnvOps.unrounded env (maxWith (daz env a) (daz env b))
def ucomiEnv (env : Env) (a b : BitVec 32) : Outcome Spec.Cmp :=
  EnvOps.unrounded env (ucomi (daz env a) (daz env b))
def comiEnv (env : Env) (a b : BitVec 32) : Outcome Spec.Cmp :=
  EnvOps.unrounded env (comi (daz env a) (daz env b))
theorem ofIntWith_fn : @ofIntWith = @Ref.ofInt Format.binary32 := by
  funext rm n; exact ofIntWith_eq_ref rm n

def ofIntEnv (env : Env) (n : Int) : Outcome (BitVec 32) :=
  roundedF (f := Format.binary32) env (ofIntWith env.mode n)
    (fun _ => Ref.ofInt (Format.binary32.intWide n) env.mode n)
def ofInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 32) := ofIntEnv env n.toInt
def ofInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 32) := ofIntEnv env n.toInt
def ofUInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 32) := ofIntEnv env n.toNat
def ofUInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 32) := ofIntEnv env n.toNat
def cvtt32Env (env : Env) (a : BitVec 32) : Outcome (BitVec 32) :=
  EnvOps.unrounded env (cvtt32With (daz env a))
def cvtt64Env (env : Env) (a : BitVec 32) : Outcome (BitVec 64) :=
  EnvOps.unrounded env (cvtt64With (daz env a))
def toF64Env (env : Env) (a : BitVec 32) : Outcome (BitVec 64) :=
  let a := daz env a
  roundedF (f := Format.binary64) env (toF64WithRm env.mode a)
    (fun _ => Ref.convert Format.binary32 (Format.convWide .binary32 .binary64) env.mode a)

end F32

end Fast

namespace F64

@[csimp] theorem addEnv_eq_fast : @addEnv = @Fast.F64.addEnv := by
  funext env a b
  rw [Fast.F64.addEnv, Fast.roundedF_fn, Fast.F64.daz_fn, ← addWith_eq_fast, Ref.add_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem subEnv_eq_fast : @subEnv = @Fast.F64.subEnv := by
  funext env a b
  rw [Fast.F64.subEnv, Fast.roundedF_fn, Fast.F64.daz_fn, ← subWith_eq_fast, Ref.sub_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem mulEnv_eq_fast : @mulEnv = @Fast.F64.mulEnv := by
  funext env a b
  rw [Fast.F64.mulEnv, Fast.roundedF_fn, Fast.F64.daz_fn, ← mulWith_eq_fast, Ref.mul_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem divEnv_eq_fast : @divEnv = @Fast.F64.divEnv := by
  funext env a b
  rw [Fast.F64.divEnv, Fast.roundedF_fn, Fast.F64.daz_fn, ← divWith_eq_fast, Ref.div_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem sqrtEnv_eq_fast : @sqrtEnv = @Fast.F64.sqrtEnv := by
  funext env a
  rw [Fast.F64.sqrtEnv, Fast.roundedF_fn, Fast.F64.daz_fn, ← sqrtWith_eq_fast, Ref.sqrt_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem fmaEnv_eq_fast : @fmaEnv = @Fast.F64.fmaEnv := by
  funext env x y z
  rw [Fast.F64.fmaEnv, Fast.roundedF_fn, Fast.F64.daz_fn, ← fmaWith_eq_fast, Ref.fma_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem fmadd132Env_eq_fast : @fmadd132Env = @Fast.F64.fmadd132Env := by
  funext env a b c; rw [Fast.F64.fmadd132Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem fmadd213Env_eq_fast : @fmadd213Env = @Fast.F64.fmadd213Env := by
  funext env a b c; rw [Fast.F64.fmadd213Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem fmadd231Env_eq_fast : @fmadd231Env = @Fast.F64.fmadd231Env := by
  funext env a b c; rw [Fast.F64.fmadd231Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem minEnv_eq_fast : @minEnv = @Fast.F64.minEnv := by
  funext env a b; rw [Fast.F64.minEnv, Fast.F64.daz_fn, ← minWith_eq_fast]; rfl
@[csimp] theorem maxEnv_eq_fast : @maxEnv = @Fast.F64.maxEnv := by
  funext env a b; rw [Fast.F64.maxEnv, Fast.F64.daz_fn, ← maxWith_eq_fast]; rfl
@[csimp] theorem ucomiEnv_eq_fast : @ucomiEnv = @Fast.F64.ucomiEnv := by
  funext env a b; rw [Fast.F64.ucomiEnv, Fast.F64.daz_fn, ← ucomi_eq_fast]; rfl
@[csimp] theorem comiEnv_eq_fast : @comiEnv = @Fast.F64.comiEnv := by
  funext env a b; rw [Fast.F64.comiEnv, Fast.F64.daz_fn, ← comi_eq_fast]; rfl
@[csimp] theorem ofInt32Env_eq_fast : @ofInt32Env = @Fast.F64.ofInt32Env := by
  funext env n
  rw [Fast.F64.ofInt32Env, Fast.F64.ofIntEnv, Fast.roundedF_fn, Fast.F64.ofIntWith_fn, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofInt64Env_eq_fast : @ofInt64Env = @Fast.F64.ofInt64Env := by
  funext env n
  rw [Fast.F64.ofInt64Env, Fast.F64.ofIntEnv, Fast.roundedF_fn, Fast.F64.ofIntWith_fn, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofUInt32Env_eq_fast : @ofUInt32Env = @Fast.F64.ofUInt32Env := by
  funext env n
  rw [Fast.F64.ofUInt32Env, Fast.F64.ofIntEnv, Fast.roundedF_fn, Fast.F64.ofIntWith_fn, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofUInt64Env_eq_fast : @ofUInt64Env = @Fast.F64.ofUInt64Env := by
  funext env n
  rw [Fast.F64.ofUInt64Env, Fast.F64.ofIntEnv, Fast.roundedF_fn, Fast.F64.ofIntWith_fn, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem cvtt32Env_eq_fast : @cvtt32Env = @Fast.F64.cvtt32Env := by
  funext env a; rw [Fast.F64.cvtt32Env, Fast.F64.daz_fn, ← cvtt32With_eq_fast]; rfl
@[csimp] theorem cvtt64Env_eq_fast : @cvtt64Env = @Fast.F64.cvtt64Env := by
  funext env a; rw [Fast.F64.cvtt64Env, Fast.F64.daz_fn, ← cvtt64With_eq_fast]; rfl
@[csimp] theorem toF32Env_eq_fast : @toF32Env = @Fast.F64.toF32Env := by
  funext env a
  rw [Fast.F64.toF32Env, Fast.roundedF_fn, Fast.F64.daz_fn, ← toF32With_eq_fast, Ref.convert_eq_spec]
  rfl

end F64

namespace F32

@[csimp] theorem addEnv_eq_fast : @addEnv = @Fast.F32.addEnv := by
  funext env a b
  rw [Fast.F32.addEnv, Fast.roundedF_fn, Fast.F32.daz_fn, ← addWith_eq_fast, Ref.add_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem subEnv_eq_fast : @subEnv = @Fast.F32.subEnv := by
  funext env a b
  rw [Fast.F32.subEnv, Fast.roundedF_fn, Fast.F32.daz_fn, ← subWith_eq_fast, Ref.sub_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem mulEnv_eq_fast : @mulEnv = @Fast.F32.mulEnv := by
  funext env a b
  rw [Fast.F32.mulEnv, Fast.roundedF_fn, Fast.F32.daz_fn, ← mulWith_eq_fast, Ref.mul_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem divEnv_eq_fast : @divEnv = @Fast.F32.divEnv := by
  funext env a b
  rw [Fast.F32.divEnv, Fast.roundedF_fn, Fast.F32.daz_fn, ← divWith_eq_fast, Ref.div_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem sqrtEnv_eq_fast : @sqrtEnv = @Fast.F32.sqrtEnv := by
  funext env a
  rw [Fast.F32.sqrtEnv, Fast.roundedF_fn, Fast.F32.daz_fn, ← sqrtWith_eq_fast, Ref.sqrt_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem fmaEnv_eq_fast : @fmaEnv = @Fast.F32.fmaEnv := by
  funext env x y z
  rw [Fast.F32.fmaEnv, Fast.roundedF_fn, Fast.F32.daz_fn, ← fmaWith_eq_fast, Ref.fma_eq_spec,
    Fast.widenR_fn]
  rfl
@[csimp] theorem fmadd132Env_eq_fast : @fmadd132Env = @Fast.F32.fmadd132Env := by
  funext env a b c; rw [Fast.F32.fmadd132Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem fmadd213Env_eq_fast : @fmadd213Env = @Fast.F32.fmadd213Env := by
  funext env a b c; rw [Fast.F32.fmadd213Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem fmadd231Env_eq_fast : @fmadd231Env = @Fast.F32.fmadd231Env := by
  funext env a b c; rw [Fast.F32.fmadd231Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem minEnv_eq_fast : @minEnv = @Fast.F32.minEnv := by
  funext env a b; rw [Fast.F32.minEnv, Fast.F32.daz_fn, ← minWith_eq_fast]; rfl
@[csimp] theorem maxEnv_eq_fast : @maxEnv = @Fast.F32.maxEnv := by
  funext env a b; rw [Fast.F32.maxEnv, Fast.F32.daz_fn, ← maxWith_eq_fast]; rfl
@[csimp] theorem ucomiEnv_eq_fast : @ucomiEnv = @Fast.F32.ucomiEnv := by
  funext env a b; rw [Fast.F32.ucomiEnv, Fast.F32.daz_fn, ← ucomi_eq_fast]; rfl
@[csimp] theorem comiEnv_eq_fast : @comiEnv = @Fast.F32.comiEnv := by
  funext env a b; rw [Fast.F32.comiEnv, Fast.F32.daz_fn, ← comi_eq_fast]; rfl
@[csimp] theorem ofInt32Env_eq_fast : @ofInt32Env = @Fast.F32.ofInt32Env := by
  funext env n
  rw [Fast.F32.ofInt32Env, Fast.F32.ofIntEnv, Fast.roundedF_fn, Fast.F32.ofIntWith_fn, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofInt64Env_eq_fast : @ofInt64Env = @Fast.F32.ofInt64Env := by
  funext env n
  rw [Fast.F32.ofInt64Env, Fast.F32.ofIntEnv, Fast.roundedF_fn, Fast.F32.ofIntWith_fn, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofUInt32Env_eq_fast : @ofUInt32Env = @Fast.F32.ofUInt32Env := by
  funext env n
  rw [Fast.F32.ofUInt32Env, Fast.F32.ofIntEnv, Fast.roundedF_fn, Fast.F32.ofIntWith_fn, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofUInt64Env_eq_fast : @ofUInt64Env = @Fast.F32.ofUInt64Env := by
  funext env n
  rw [Fast.F32.ofUInt64Env, Fast.F32.ofIntEnv, Fast.roundedF_fn, Fast.F32.ofIntWith_fn, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem cvtt32Env_eq_fast : @cvtt32Env = @Fast.F32.cvtt32Env := by
  funext env a; rw [Fast.F32.cvtt32Env, Fast.F32.daz_fn, ← cvtt32With_eq_fast]; rfl
@[csimp] theorem cvtt64Env_eq_fast : @cvtt64Env = @Fast.F32.cvtt64Env := by
  funext env a; rw [Fast.F32.cvtt64Env, Fast.F32.daz_fn, ← cvtt64With_eq_fast]; rfl
@[csimp] theorem toF64Env_eq_fast : @toF64Env = @Fast.F32.toF64Env := by
  funext env a
  rw [Fast.F32.toF64Env, Fast.roundedF_fn, Fast.F32.daz_fn, Fast.F32.toF64WithRm_fn, Ref.convert_eq_spec]
  rfl

end F32

end X86Float
