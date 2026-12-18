/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.APIEnv.Basic
public import X86Float.Fast.Csimp

open IEEEFloat

@[expose] public section

/-!
# Fast MXCSR-environment operations

`EnvOps.rounded env narrow wide` needs the unbounded-exponent result `wide`
(the operation in `f.wide`, `Format.convWide` or `Format.intWide`, wider
than 64 bits) only when FTZ is set or overflow or underflow is unmasked
(`plain`).  Otherwise it is
`roundedNarrow env narrow`, which passes the value through and so works on
the value types directly (`roundedV`).  The fast environment operations
(`Fast.F64.addEnv`, ...) compute the masked result with the `UInt64`
implementation on the field, and the wide result, when needed, with the
reference implementation in that format (`IEEEFloat.Ref.* x86Policy`, proved
equal to `Spec.*` for every format).  DAZ uses the `UInt64` classification.  The `@[csimp]` hooks
replacing `F64.addEnv` etc. are at the end.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

variable {f : Format}

/-- `EnvOps.rounded` does not look at the wide result: FTZ clear, overflow
and underflow masked. -/
@[inline] def plain (env : Env) : Bool := !env.ftz && env.masks.overflow && env.masks.underflow

/-- `EnvOps.rounded` without the wide result, for `plain` environments. -/
@[inline] def roundedNarrow {α : Type} (env : Env) (narrow : α × Flags) : Outcome α :=
  let (r, fl) := narrow
  if EnvOps.preFault env fl then .fault (EnvOps.preFlags fl)
  else if fl.precision && !env.masks.precision then .fault fl else .ok r fl

/-- `EnvOps.rounded`, computing the wide result only when it is needed. -/
@[inline] def roundedF {w : Format} (env : Env) (narrow : Bits f × Flags) (wide : Unit → Bits w × Flags) :
    Outcome (Bits f) :=
  if plain env then roundedNarrow env narrow else EnvOps.rounded env narrow (wide ())

theorem roundedF_eq :
    @roundedF = fun f w env narrow wide => @EnvOps.rounded f w env narrow (wide ()) := by
  funext f w env narrow wide
  unfold roundedF
  split
  · rename_i h
    simp only [plain, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨r, fl⟩ := narrow
    simp [roundedNarrow, EnvOps.rounded, h1, h2, h3]
  · rfl

/-- Exact widening into `f.wide`, by the reference conversion. -/
@[inline] def widenR (a : Bits f) : Bits f.wide := (Ref.convert x86Policy .nearestEven f f.wide a).1

theorem widenR_eq : @widenR = @EnvOps.widen := by
  funext f a; simp only [widenR, EnvOps.widen, Ref.convert_eq_spec]

/-- `roundedF` on a value type with the bit-pattern boundary `toB`/`ofB`:
the narrow result stays a value unless the wide result is needed. -/
@[inline] def roundedV {α : Type} {w : Format} (toB : α → Bits f) (ofB : Bits f → α) (env : Env)
    (narrow : α × Flags) (wide : Unit → Bits w × Flags) : Outcome α :=
  if plain env then roundedNarrow env narrow
  else (EnvOps.rounded env (toB narrow.1, narrow.2) (wide ())).map ofB

private theorem roundedV_eq {α : Type} {w : Format} (toB : α → Bits f) (ofB : Bits f → α)
    (h : ∀ x, ofB (toB x) = x) (env : Env) (narrow : α × Flags) (wide : Unit → Bits w × Flags) :
    roundedV toB ofB env narrow wide = (EnvOps.rounded env (toB narrow.1, narrow.2) (wide ())).map ofB := by
  unfold roundedV
  split
  · rename_i hp
    simp only [plain, Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨r, fl⟩ := narrow
    unfold roundedNarrow EnvOps.rounded
    by_cases hp : EnvOps.preFault env fl = true
    · simp [hp]
    · by_cases hq : (fl.precision && !env.masks.precision) = true
      · simp [hp, hq, h1, h2, h3]
      · simp [hp, hq, h1, h2, h3, h]
  · rfl

/-- `EnvOps.unrounded` commutes with mapping the result. -/
theorem unrounded_map {α β : Type} (g : α → β) (env : Env) (r : α × Flags) :
    EnvOps.unrounded env (g r.1, r.2) = (EnvOps.unrounded env r).map g := by
  obtain ⟨x, fl⟩ := r
  unfold EnvOps.unrounded
  by_cases hp : EnvOps.preFault env fl = true
  · simp [hp]
  · by_cases hq : (fl.precision && !env.masks.precision) = true
    · simp [hp, hq]
    · simp [hp, hq]

theorem roundedF_congr {w : Format} {env : Env} {narrow narrow' : Bits f × Flags}
    {wide : Unit → Bits w × Flags} {wide' : Bits w × Flags} (hn : narrow = narrow') (hw : wide () = wide') :
    roundedF env narrow wide = EnvOps.rounded env narrow' wide' := by
  simp only [roundedF_eq, hn, hw]

/-- `roundedV` for binary64 values. -/
@[inline] def F64.rounded (env : Env) (narrow : F64 × Flags) {w : Format} (wide : Unit → Bits w × Flags) :
    Outcome F64 :=
  roundedV (f := Format.binary64) F64.toBits F64.ofBits env narrow wide

private theorem F64.rounded_eq (env : Env) (narrow : F64 × Flags) {w : Format} (wide : Unit → Bits w × Flags) :
    F64.rounded env narrow wide =
      (EnvOps.rounded (f := Format.binary64) env (narrow.1.toBits, narrow.2) (wide ())).map F64.ofBits :=
  roundedV_eq _ _ F64.ofBits_toBits env narrow wide

/-- `roundedV` for binary32 values. -/
@[inline] def F32.rounded (env : Env) (narrow : F32 × Flags) {w : Format} (wide : Unit → Bits w × Flags) :
    Outcome F32 :=
  roundedV (f := Format.binary32) F32.toBits F32.ofBits env narrow wide

private theorem F32.rounded_eq (env : Env) (narrow : F32 × Flags) {w : Format} (wide : Unit → Bits w × Flags) :
    F32.rounded env narrow wide =
      (EnvOps.rounded (f := Format.binary32) env (narrow.1.toBits, narrow.2) (wide ())).map F32.ofBits :=
  roundedV_eq _ _ F32.ofBits_toBits env narrow wide

namespace F64

/-- DAZ with the fast classification. -/
@[inline] def daz (env : Env) (a : F64) : F64 :=
  if env.daz && a.isSubnormal then (if a.sign then ⟨0x8000000000000000⟩ else ⟨0⟩) else a

private theorem toBits_daz (env : Env) (a : F64) : (daz env a).toBits = EnvOps.daz (f := Format.binary64) env a.toBits := by
  have hz : (if a.sign then (⟨0x8000000000000000⟩ : F64) else ⟨0⟩).toBits =
      encode (f := Format.binary64) (Value.zero a.sign) := by
    cases a.sign
    · exact (by decide : (0#64 : BitVec 64) = (show BitVec 64 from encode (f := Format.binary64) (Value.zero false)))
    · exact (by decide : (0x8000000000000000#64 : BitVec 64) = (show BitVec 64 from encode (f := Format.binary64) (Value.zero true)))
  exact (apply_ite F64.toBits _ _ _).trans (by rw [hz]; rfl)


def addEnv (env : Env) (a b : F64) : Outcome F64 :=
  let a := daz env a
  let b := daz env b
  Fast.F64.rounded env (addWith env.mode a b)
    (fun _ => Ref.add x86Policy Format.binary64.wide env.mode (widenR a.toBits) (widenR b.toBits))
def subEnv (env : Env) (a b : F64) : Outcome F64 :=
  let a := daz env a
  let b := daz env b
  Fast.F64.rounded env (subWith env.mode a b)
    (fun _ => Ref.sub x86Policy Format.binary64.wide env.mode (widenR a.toBits) (widenR b.toBits))
def mulEnv (env : Env) (a b : F64) : Outcome F64 :=
  let a := daz env a
  let b := daz env b
  Fast.F64.rounded env (mulWith env.mode a b)
    (fun _ => Ref.mul x86Policy Format.binary64.wide env.mode (widenR a.toBits) (widenR b.toBits))
def divEnv (env : Env) (a b : F64) : Outcome F64 :=
  let a := daz env a
  let b := daz env b
  Fast.F64.rounded env (divWith env.mode a b)
    (fun _ => Ref.div x86Policy Format.binary64.wide env.mode (widenR a.toBits) (widenR b.toBits))
def sqrtEnv (env : Env) (a : F64) : Outcome F64 :=
  let a := daz env a
  Fast.F64.rounded env (sqrtWith env.mode a)
    (fun _ => Ref.sqrt x86Policy Format.binary64.wide env.mode (widenR a.toBits))
def fmaEnv (env : Env) (x y z : F64) : Outcome F64 :=
  let x := daz env x
  let y := daz env y
  let z := daz env z
  Fast.F64.rounded env (fmaWith env.mode x y z)
    (fun _ => Ref.fma x86Policy Format.binary64.wide env.mode (widenR x.toBits) (widenR y.toBits) (widenR z.toBits))
def fmadd132Env (env : Env) (a b c : F64) : Outcome F64 := fmaEnv env a c b
def fmadd213Env (env : Env) (a b c : F64) : Outcome F64 := fmaEnv env b a c
def fmadd231Env (env : Env) (a b c : F64) : Outcome F64 := fmaEnv env b c a
def minEnv (env : Env) (a b : F64) : Outcome F64 :=
  EnvOps.unrounded env (minWith (daz env a) (daz env b))
def maxEnv (env : Env) (a b : F64) : Outcome F64 :=
  EnvOps.unrounded env (maxWith (daz env a) (daz env b))
def ucomiEnv (env : Env) (a b : F64) : Outcome Spec.Cmp :=
  EnvOps.unrounded env (ucomi (daz env a) (daz env b))
def comiEnv (env : Env) (a b : F64) : Outcome Spec.Cmp :=
  EnvOps.unrounded env (comi (daz env a) (daz env b))

def ofIntEnv (env : Env) (n : Int) : Outcome F64 :=
  Fast.F64.rounded env (ofIntWith env.mode n)
    (fun _ => Ref.ofInt x86Policy (Format.binary64.intWide n) env.mode n)
def ofInt32Env (env : Env) (n : Int32) : Outcome F64 := ofIntEnv env n.toInt
def ofInt64Env (env : Env) (n : Int64) : Outcome F64 := ofIntEnv env n.toInt
def ofUInt32Env (env : Env) (n : UInt32) : Outcome F64 := ofIntEnv env n.toNat
def ofUInt64Env (env : Env) (n : UInt64) : Outcome F64 := ofIntEnv env n.toNat
def cvtt32Env (env : Env) (a : F64) : Outcome Int32 :=
  EnvOps.unrounded env (cvtt32With (daz env a))
def cvtt64Env (env : Env) (a : F64) : Outcome Int64 :=
  EnvOps.unrounded env (cvtt64With (daz env a))
def toF32Env (env : Env) (a : F64) : Outcome F32 :=
  let a := daz env a
  Fast.F32.rounded env (toF32With env.mode a)
    (fun _ => Ref.convert x86Policy env.mode Format.binary64 (Format.convWide .binary64 .binary32) a.toBits)

end F64

namespace F32

/-- DAZ with the fast classification. -/
@[inline] def daz (env : Env) (a : F32) : F32 :=
  if env.daz && a.isSubnormal then (if a.sign then ⟨0x80000000⟩ else ⟨0⟩) else a

private theorem toBits_daz (env : Env) (a : F32) : (daz env a).toBits = EnvOps.daz (f := Format.binary32) env a.toBits := by
  have hz : (if a.sign then (⟨0x80000000⟩ : F32) else ⟨0⟩).toBits =
      encode (f := Format.binary32) (Value.zero a.sign) := by
    cases a.sign
    · exact (by decide : (0#32 : BitVec 32) = (show BitVec 32 from encode (f := Format.binary32) (Value.zero false)))
    · exact (by decide : (0x80000000#32 : BitVec 32) = (show BitVec 32 from encode (f := Format.binary32) (Value.zero true)))
  exact (apply_ite F32.toBits _ _ _).trans (by rw [hz]; rfl)


def addEnv (env : Env) (a b : F32) : Outcome F32 :=
  let a := daz env a
  let b := daz env b
  Fast.F32.rounded env (addWith env.mode a b)
    (fun _ => Ref.add x86Policy Format.binary32.wide env.mode (widenR a.toBits) (widenR b.toBits))
def subEnv (env : Env) (a b : F32) : Outcome F32 :=
  let a := daz env a
  let b := daz env b
  Fast.F32.rounded env (subWith env.mode a b)
    (fun _ => Ref.sub x86Policy Format.binary32.wide env.mode (widenR a.toBits) (widenR b.toBits))
def mulEnv (env : Env) (a b : F32) : Outcome F32 :=
  let a := daz env a
  let b := daz env b
  Fast.F32.rounded env (mulWith env.mode a b)
    (fun _ => Ref.mul x86Policy Format.binary32.wide env.mode (widenR a.toBits) (widenR b.toBits))
def divEnv (env : Env) (a b : F32) : Outcome F32 :=
  let a := daz env a
  let b := daz env b
  Fast.F32.rounded env (divWith env.mode a b)
    (fun _ => Ref.div x86Policy Format.binary32.wide env.mode (widenR a.toBits) (widenR b.toBits))
def sqrtEnv (env : Env) (a : F32) : Outcome F32 :=
  let a := daz env a
  Fast.F32.rounded env (sqrtWith env.mode a)
    (fun _ => Ref.sqrt x86Policy Format.binary32.wide env.mode (widenR a.toBits))
def fmaEnv (env : Env) (x y z : F32) : Outcome F32 :=
  let x := daz env x
  let y := daz env y
  let z := daz env z
  Fast.F32.rounded env (fmaWith env.mode x y z)
    (fun _ => Ref.fma x86Policy Format.binary32.wide env.mode (widenR x.toBits) (widenR y.toBits) (widenR z.toBits))
def fmadd132Env (env : Env) (a b c : F32) : Outcome F32 := fmaEnv env a c b
def fmadd213Env (env : Env) (a b c : F32) : Outcome F32 := fmaEnv env b a c
def fmadd231Env (env : Env) (a b c : F32) : Outcome F32 := fmaEnv env b c a
def minEnv (env : Env) (a b : F32) : Outcome F32 :=
  EnvOps.unrounded env (minWith (daz env a) (daz env b))
def maxEnv (env : Env) (a b : F32) : Outcome F32 :=
  EnvOps.unrounded env (maxWith (daz env a) (daz env b))
def ucomiEnv (env : Env) (a b : F32) : Outcome Spec.Cmp :=
  EnvOps.unrounded env (ucomi (daz env a) (daz env b))
def comiEnv (env : Env) (a b : F32) : Outcome Spec.Cmp :=
  EnvOps.unrounded env (comi (daz env a) (daz env b))

def ofIntEnv (env : Env) (n : Int) : Outcome F32 :=
  Fast.F32.rounded env (ofIntWith env.mode n)
    (fun _ => Ref.ofInt x86Policy (Format.binary32.intWide n) env.mode n)
def ofInt32Env (env : Env) (n : Int32) : Outcome F32 := ofIntEnv env n.toInt
def ofInt64Env (env : Env) (n : Int64) : Outcome F32 := ofIntEnv env n.toInt
def ofUInt32Env (env : Env) (n : UInt32) : Outcome F32 := ofIntEnv env n.toNat
def ofUInt64Env (env : Env) (n : UInt64) : Outcome F32 := ofIntEnv env n.toNat
def cvtt32Env (env : Env) (a : F32) : Outcome Int32 :=
  EnvOps.unrounded env (cvtt32With (daz env a))
def cvtt64Env (env : Env) (a : F32) : Outcome Int64 :=
  EnvOps.unrounded env (cvtt64With (daz env a))
/-- `cvtss2sd` in any rounding mode (it is exact). -/
def toF64WithRm (rm : RoundingMode) (a : F32) : F64 × Flags :=
  out64 (convertU Format.binary32 Format.binary64 C32 C64 rm (w32 a))
theorem toF64WithRm_eq_ref (rm : RoundingMode) (a : F32) :
    toF64WithRm rm a = F64.lift (Ref.convert x86Policy rm Format.binary32 Format.binary64 a.toBits) := by
  rw [← convertU_eq good_binary32 good_binary64 rm a.toBits, toNat_w32', toF64WithRm, out64_eq]; rfl

def toF64Env (env : Env) (a : F32) : Outcome F64 :=
  let a := daz env a
  Fast.F64.rounded env (toF64WithRm env.mode a)
    (fun _ => Ref.convert x86Policy env.mode Format.binary32 (Format.convWide .binary32 .binary64) a.toBits)

end F32

end Fast

namespace F64

@[csimp] theorem addEnv_eq_fast : @addEnv = @Fast.F64.addEnv := by
  funext env a b
  rw [Fast.F64.addEnv, Fast.F64.rounded_eq, Fast.F64.addWith_eq_ref, Fast.F64.toBits_daz, Fast.F64.toBits_daz,
    Ref.add_eq_spec, Ref.add_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem subEnv_eq_fast : @subEnv = @Fast.F64.subEnv := by
  funext env a b
  rw [Fast.F64.subEnv, Fast.F64.rounded_eq, Fast.F64.subWith_eq_ref, Fast.F64.toBits_daz, Fast.F64.toBits_daz,
    Ref.sub_eq_spec, Ref.sub_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem mulEnv_eq_fast : @mulEnv = @Fast.F64.mulEnv := by
  funext env a b
  rw [Fast.F64.mulEnv, Fast.F64.rounded_eq, Fast.F64.mulWith_eq_ref, Fast.F64.toBits_daz, Fast.F64.toBits_daz,
    Ref.mul_eq_spec, Ref.mul_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem divEnv_eq_fast : @divEnv = @Fast.F64.divEnv := by
  funext env a b
  rw [Fast.F64.divEnv, Fast.F64.rounded_eq, Fast.F64.divWith_eq_ref, Fast.F64.toBits_daz, Fast.F64.toBits_daz,
    SSE.ref_div_eq_spec, SSE.ref_div_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem sqrtEnv_eq_fast : @sqrtEnv = @Fast.F64.sqrtEnv := by
  funext env a
  rw [Fast.F64.sqrtEnv, Fast.F64.rounded_eq, Fast.F64.sqrtWith_eq_ref, Fast.F64.toBits_daz,
    SSE.ref_sqrt_eq_spec, SSE.ref_sqrt_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem fmaEnv_eq_fast : @fmaEnv = @Fast.F64.fmaEnv := by
  funext env x y z
  rw [Fast.F64.fmaEnv, Fast.F64.rounded_eq, Fast.F64.fmaWith_eq_ref, Fast.F64.toBits_daz, Fast.F64.toBits_daz, Fast.F64.toBits_daz,
    Ref.fma_eq_spec, Ref.fma_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem fmadd132Env_eq_fast : @fmadd132Env = @Fast.F64.fmadd132Env := by
  funext env a b c; rw [Fast.F64.fmadd132Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem fmadd213Env_eq_fast : @fmadd213Env = @Fast.F64.fmadd213Env := by
  funext env a b c; rw [Fast.F64.fmadd213Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem fmadd231Env_eq_fast : @fmadd231Env = @Fast.F64.fmadd231Env := by
  funext env a b c; rw [Fast.F64.fmadd231Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem minEnv_eq_fast : @minEnv = @Fast.F64.minEnv := by
  funext env a b
  rw [Fast.F64.minEnv, Fast.F64.minWith_eq_spec, Fast.F64.toBits_daz, Fast.F64.toBits_daz]
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem maxEnv_eq_fast : @maxEnv = @Fast.F64.maxEnv := by
  funext env a b
  rw [Fast.F64.maxEnv, Fast.F64.maxWith_eq_spec, Fast.F64.toBits_daz, Fast.F64.toBits_daz]
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem ucomiEnv_eq_fast : @ucomiEnv = @Fast.F64.ucomiEnv := by
  funext env a b; rw [Fast.F64.ucomiEnv, Fast.F64.ucomi_eq_spec, Fast.F64.toBits_daz, Fast.F64.toBits_daz]; rfl
@[csimp] theorem comiEnv_eq_fast : @comiEnv = @Fast.F64.comiEnv := by
  funext env a b; rw [Fast.F64.comiEnv, Fast.F64.comi_eq_spec, Fast.F64.toBits_daz, Fast.F64.toBits_daz]; rfl
@[csimp] theorem ofInt32Env_eq_fast : @ofInt32Env = @Fast.F64.ofInt32Env := by
  funext env n
  rw [Fast.F64.ofInt32Env, Fast.F64.ofIntEnv, Fast.F64.rounded_eq, Fast.F64.ofIntWith_eq_ref, Ref.ofInt_eq_spec, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofInt64Env_eq_fast : @ofInt64Env = @Fast.F64.ofInt64Env := by
  funext env n
  rw [Fast.F64.ofInt64Env, Fast.F64.ofIntEnv, Fast.F64.rounded_eq, Fast.F64.ofIntWith_eq_ref, Ref.ofInt_eq_spec, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofUInt32Env_eq_fast : @ofUInt32Env = @Fast.F64.ofUInt32Env := by
  funext env n
  rw [Fast.F64.ofUInt32Env, Fast.F64.ofIntEnv, Fast.F64.rounded_eq, Fast.F64.ofIntWith_eq_ref, Ref.ofInt_eq_spec, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofUInt64Env_eq_fast : @ofUInt64Env = @Fast.F64.ofUInt64Env := by
  funext env n
  rw [Fast.F64.ofUInt64Env, Fast.F64.ofIntEnv, Fast.F64.rounded_eq, Fast.F64.ofIntWith_eq_ref, Ref.ofInt_eq_spec, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem cvtt32Env_eq_fast : @cvtt32Env = @Fast.F64.cvtt32Env := by
  funext env a
  rw [Fast.F64.cvtt32Env, Fast.F64.cvtt32With_eq_spec, X86Float.F64.cvtt32With, Fast.F64.toBits_daz]
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem cvtt64Env_eq_fast : @cvtt64Env = @Fast.F64.cvtt64Env := by
  funext env a
  rw [Fast.F64.cvtt64Env, Fast.F64.cvtt64With_eq_spec, X86Float.F64.cvtt64With, Fast.F64.toBits_daz]
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem toF32Env_eq_fast : @toF32Env = @Fast.F64.toF32Env := by
  funext env a
  rw [Fast.F64.toF32Env, Fast.F32.rounded_eq, Fast.F64.toF32With_eq_ref, Fast.F64.toBits_daz,
    Ref.convert_eq_spec, Ref.convert_eq_spec]; rfl

end F64

namespace F32

@[csimp] theorem addEnv_eq_fast : @addEnv = @Fast.F32.addEnv := by
  funext env a b
  rw [Fast.F32.addEnv, Fast.F32.rounded_eq, Fast.F32.addWith_eq_ref, Fast.F32.toBits_daz, Fast.F32.toBits_daz,
    Ref.add_eq_spec, Ref.add_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem subEnv_eq_fast : @subEnv = @Fast.F32.subEnv := by
  funext env a b
  rw [Fast.F32.subEnv, Fast.F32.rounded_eq, Fast.F32.subWith_eq_ref, Fast.F32.toBits_daz, Fast.F32.toBits_daz,
    Ref.sub_eq_spec, Ref.sub_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem mulEnv_eq_fast : @mulEnv = @Fast.F32.mulEnv := by
  funext env a b
  rw [Fast.F32.mulEnv, Fast.F32.rounded_eq, Fast.F32.mulWith_eq_ref, Fast.F32.toBits_daz, Fast.F32.toBits_daz,
    Ref.mul_eq_spec, Ref.mul_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem divEnv_eq_fast : @divEnv = @Fast.F32.divEnv := by
  funext env a b
  rw [Fast.F32.divEnv, Fast.F32.rounded_eq, Fast.F32.divWith_eq_ref, Fast.F32.toBits_daz, Fast.F32.toBits_daz,
    SSE.ref_div_eq_spec, SSE.ref_div_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem sqrtEnv_eq_fast : @sqrtEnv = @Fast.F32.sqrtEnv := by
  funext env a
  rw [Fast.F32.sqrtEnv, Fast.F32.rounded_eq, Fast.F32.sqrtWith_eq_ref, Fast.F32.toBits_daz,
    SSE.ref_sqrt_eq_spec, SSE.ref_sqrt_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem fmaEnv_eq_fast : @fmaEnv = @Fast.F32.fmaEnv := by
  funext env x y z
  rw [Fast.F32.fmaEnv, Fast.F32.rounded_eq, Fast.F32.fmaWith_eq_ref, Fast.F32.toBits_daz, Fast.F32.toBits_daz, Fast.F32.toBits_daz,
    Ref.fma_eq_spec, Ref.fma_eq_spec, Fast.widenR_eq]; rfl
@[csimp] theorem fmadd132Env_eq_fast : @fmadd132Env = @Fast.F32.fmadd132Env := by
  funext env a b c; rw [Fast.F32.fmadd132Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem fmadd213Env_eq_fast : @fmadd213Env = @Fast.F32.fmadd213Env := by
  funext env a b c; rw [Fast.F32.fmadd213Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem fmadd231Env_eq_fast : @fmadd231Env = @Fast.F32.fmadd231Env := by
  funext env a b c; rw [Fast.F32.fmadd231Env, ← fmaEnv_eq_fast]; rfl
@[csimp] theorem minEnv_eq_fast : @minEnv = @Fast.F32.minEnv := by
  funext env a b
  rw [Fast.F32.minEnv, Fast.F32.minWith_eq_spec, Fast.F32.toBits_daz, Fast.F32.toBits_daz]
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem maxEnv_eq_fast : @maxEnv = @Fast.F32.maxEnv := by
  funext env a b
  rw [Fast.F32.maxEnv, Fast.F32.maxWith_eq_spec, Fast.F32.toBits_daz, Fast.F32.toBits_daz]
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem ucomiEnv_eq_fast : @ucomiEnv = @Fast.F32.ucomiEnv := by
  funext env a b; rw [Fast.F32.ucomiEnv, Fast.F32.ucomi_eq_spec, Fast.F32.toBits_daz, Fast.F32.toBits_daz]; rfl
@[csimp] theorem comiEnv_eq_fast : @comiEnv = @Fast.F32.comiEnv := by
  funext env a b; rw [Fast.F32.comiEnv, Fast.F32.comi_eq_spec, Fast.F32.toBits_daz, Fast.F32.toBits_daz]; rfl
@[csimp] theorem ofInt32Env_eq_fast : @ofInt32Env = @Fast.F32.ofInt32Env := by
  funext env n
  rw [Fast.F32.ofInt32Env, Fast.F32.ofIntEnv, Fast.F32.rounded_eq, Fast.F32.ofIntWith_eq_ref, Ref.ofInt_eq_spec, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofInt64Env_eq_fast : @ofInt64Env = @Fast.F32.ofInt64Env := by
  funext env n
  rw [Fast.F32.ofInt64Env, Fast.F32.ofIntEnv, Fast.F32.rounded_eq, Fast.F32.ofIntWith_eq_ref, Ref.ofInt_eq_spec, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofUInt32Env_eq_fast : @ofUInt32Env = @Fast.F32.ofUInt32Env := by
  funext env n
  rw [Fast.F32.ofUInt32Env, Fast.F32.ofIntEnv, Fast.F32.rounded_eq, Fast.F32.ofIntWith_eq_ref, Ref.ofInt_eq_spec, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem ofUInt64Env_eq_fast : @ofUInt64Env = @Fast.F32.ofUInt64Env := by
  funext env n
  rw [Fast.F32.ofUInt64Env, Fast.F32.ofIntEnv, Fast.F32.rounded_eq, Fast.F32.ofIntWith_eq_ref, Ref.ofInt_eq_spec, Ref.ofInt_eq_spec]
  rfl
@[csimp] theorem cvtt32Env_eq_fast : @cvtt32Env = @Fast.F32.cvtt32Env := by
  funext env a
  rw [Fast.F32.cvtt32Env, Fast.F32.cvtt32With_eq_spec, X86Float.F32.cvtt32With, Fast.F32.toBits_daz]
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem cvtt64Env_eq_fast : @cvtt64Env = @Fast.F32.cvtt64Env := by
  funext env a
  rw [Fast.F32.cvtt64Env, Fast.F32.cvtt64With_eq_spec, X86Float.F32.cvtt64With, Fast.F32.toBits_daz]
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem toF64Env_eq_fast : @toF64Env = @Fast.F32.toF64Env := by
  funext env a
  rw [Fast.F32.toF64Env, Fast.F64.rounded_eq, Fast.F32.toF64WithRm_eq_ref, Fast.F32.toBits_daz,
    Ref.convert_eq_spec, Ref.convert_eq_spec]; rfl

end F32

end X86Float
