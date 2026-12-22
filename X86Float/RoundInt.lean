/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.API.Basic
public import X86Float.Env
public import X86Float.Fast.Cvtt
public import X86Float.Fast.API
public import X86Float.Fast.Env
public import IEEEFloat.Fast.RoundIntegral

open IEEEFloat

@[expose] public section

/-!
# Rounding to an integral value on x86: `roundss`/`roundsd`, `cvtss2si`/`cvtsd2si`

`roundss`/`roundsd` (SSE4.1; Intel SDM Vol. 2B, ROUNDSD/ROUNDSS, and the
rounding-control table of the same pages) take an immediate `imm`:

* `imm[1:0]` is the rounding mode: `00` nearest even, `01` down, `10` up,
  `11` toward zero;
* `imm[2] = 1` uses `MXCSR.RC` instead of `imm[1:0]`;
* `imm[3] = 1` suppresses the precision exception;
* `imm[7:4]` are ignored (checked on hardware).

The result is `Spec.roundIntegral x86Policy` in the selected mode, as
`roundToIntegralExact` when `imm[3] = 0` and `roundToIntegral` otherwise.
Invalid is raised only for a signalling NaN, which is quieted as the other
SSE operations quiet it.  The SDM lists no denormal-operand exception for
these instructions, and the hardware raises none.  Under DAZ a subnormal
operand is a zero (no precision exception); FTZ cannot apply, since no
result is tiny.

`cvtss2si`/`cvtsd2si` (Vol. 2A, CVTSD2SI) convert to a 32- or 64-bit signed
integer rounding by `MXCSR.RC`: `Spec.toInt x86Policy f rm true w`, the
integer indefinite value with invalid for a NaN, an infinity or an
out-of-range result, and precision when inexact.

The `…With rm` forms take `rm` for `MXCSR.RC`; the default forms use round
to nearest; the `…Env env` forms take the whole MXCSR.  Compiled code runs
the integer kernels (`IEEEFloat.Fast.roundIntegralN`, `Fast.cvtW`) through
the `@[csimp]` hooks on the `…With` and `…Env` forms; the default forms are
defined after the hooks.
-/

namespace X86Float

namespace SSE

/-- The rounding mode `roundss`/`roundsd` use: `imm[1:0]`, or `MXCSR.RC`
(`rc`) when `imm[2]` is set. -/
def roundMode (imm : UInt8) (rc : RoundingMode) : RoundingMode :=
  if imm &&& 4 != 0 then rc else
  match (imm &&& 3).toNat with
  | 0 => .nearestEven
  | 1 => .down
  | 2 => .up
  | _ => .towardZero

/-- `imm[3] = 0`: the precision exception is not suppressed. -/
def roundExact (imm : UInt8) : Bool := imm &&& 8 == 0

/-- `roundss`/`roundsd` with immediate `imm` and `MXCSR.RC = rc`, every
exception masked. -/
def round (f : Format) (rc : RoundingMode) (imm : UInt8) (a : Bits f) : Bits f × Flags :=
  Spec.roundIntegral x86Policy f (roundMode imm rc) (roundExact imm) a

end SSE

namespace EnvOps

variable (f : Format)

/-- `roundss`/`roundsd` in an environment: DAZ on the operand, faults for an
unmasked invalid or precision exception. -/
def round (env : Env) (imm : UInt8) (a : Bits f) : Outcome (Bits f) :=
  unrounded env (SSE.round f env.mode imm (daz env a))

/-- `cvtss2si`/`cvtsd2si` in an environment. -/
def cvt (env : Env) (w : Nat) (a : Bits f) : Outcome (BitVec w) :=
  unrounded env (Spec.toInt x86Policy f env.mode true w (daz env a))

end EnvOps

namespace F32
open IEEEFloat.F32 (lift)

/-- `roundss` with immediate `imm`, `rm` standing for `MXCSR.RC`. -/
def roundssWith (rm : RoundingMode) (imm : UInt8) (a : F32) : F32 × Flags :=
  lift (SSE.round fmt rm imm a.toBits)
/-- `roundss` in an environment. -/
def roundssEnv (env : Env) (imm : UInt8) (a : F32) : Outcome F32 :=
  (EnvOps.round fmt env imm a.toBits).map F32.ofBits

/-- `cvtss2si` with a 32-bit destination, rounding by `rm` (`MXCSR.RC`). -/
def cvt32With (rm : RoundingMode) (a : F32) : Int32 × Flags :=
  let r := Spec.toInt x86Policy fmt rm true 32 a.toBits
  (Int32.ofBitVec r.1, r.2)
/-- `cvtss2si` with a 64-bit destination. -/
def cvt64With (rm : RoundingMode) (a : F32) : Int64 × Flags :=
  let r := Spec.toInt x86Policy fmt rm true 64 a.toBits
  (Int64.ofBitVec r.1, r.2)
def cvt32Env (env : Env) (a : F32) : Outcome Int32 := (EnvOps.cvt fmt env 32 a.toBits).map Int32.ofBitVec
def cvt64Env (env : Env) (a : F32) : Outcome Int64 := (EnvOps.cvt fmt env 64 a.toBits).map Int64.ofBitVec

end F32

namespace F64
open IEEEFloat.F64 (lift)

/-- `roundsd` with immediate `imm`, `rm` standing for `MXCSR.RC`. -/
def roundsdWith (rm : RoundingMode) (imm : UInt8) (a : F64) : F64 × Flags :=
  lift (SSE.round fmt rm imm a.toBits)
/-- `roundsd` in an environment. -/
def roundsdEnv (env : Env) (imm : UInt8) (a : F64) : Outcome F64 :=
  (EnvOps.round fmt env imm a.toBits).map F64.ofBits

/-- `cvtsd2si` with a 32-bit destination, rounding by `rm` (`MXCSR.RC`). -/
def cvt32With (rm : RoundingMode) (a : F64) : Int32 × Flags :=
  let r := Spec.toInt x86Policy fmt rm true 32 a.toBits
  (Int32.ofBitVec r.1, r.2)
/-- `cvtsd2si` with a 64-bit destination. -/
def cvt64With (rm : RoundingMode) (a : F64) : Int64 × Flags :=
  let r := Spec.toInt x86Policy fmt rm true 64 a.toBits
  (Int64.ofBitVec r.1, r.2)
def cvt32Env (env : Env) (a : F64) : Outcome Int32 := (EnvOps.cvt fmt env 32 a.toBits).map Int32.ofBitVec
def cvt64Env (env : Env) (a : F64) : Outcome Int64 := (EnvOps.cvt fmt env 64 a.toBits).map Int64.ofBitVec

end F64

/-! ## The integer implementation -/

namespace Fast
open IEEEFloat.Fast

section
variable {f : Format}

/-- `cvts*2si` to a `w`-bit integer (`1 ≤ w ≤ 64`) rounding in mode `rm`, on
an encoding in `UInt64`: the kernel of `cvttW` in mode `rm`. -/
@[inline] def cvtW (C : Consts) (rm : RoundingMode) (w : Nat) (ua : UInt64) : UInt64 × Flags :=
  if bexpU C ua != C.maxBE && toIntInRange C rm true w ua then toIntFinW C rm w ua
  else ((1 : UInt64) <<< (w - 1).toUInt64, { invalid := true })

theorem toInt_x86 (rm : RoundingMode) (w : Nat) (a : Bits f) : Spec.toInt x86Policy f rm true w a =
    match Spec.toIntRound? f rm (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
    | none => (intIndefinite w, { invalid := true })
    | some t => (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) }) := rfl

/-- **`cvts*2si`** is `cvtW`, as the zero-extended bit pattern. -/
theorem cvtW_eq_spec (hf : Good f) (rm : RoundingMode) (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64)
    (a : Bits f) :
    cvtW (Consts.of f) rm w a.toNat.toUInt64 =
      ((Spec.toInt x86Policy f rm true w a).1.toNat.toUInt64, (Spec.toInt x86Policy f rm true w a).2) := by
  unfold cvtW
  by_cases hm : a.bexp = f.maxBExp
  · have : (bexpU (Consts.of f) a.toNat.toUInt64 != (Consts.of f).maxBE) = false := by
      rw [maxBE_eq hf]; simp [hm]
    rw [this, Bool.false_and, ite_eq_right (by simp)]
    have hn : Spec.toIntRound? f rm (-(2 ^ (w - 1))) (2 ^ (w - 1) - 1) a = none := by
      rw [← Ref.toIntRoundI?_eq]
      unfold Ref.toIntRoundI?; simp only [decode_eq_decodeFields, decodeFields]; simp only [hm, ite_true]
      by_cases h0 : a.frac = 0 <;> simp [h0]
    rw [toInt_x86, hn, intIndefinite_toUInt64 w h1 h2]
  have hne : (bexpU (Consts.of f) a.toNat.toUInt64 != (Consts.of f).maxBE) = true := by
    rw [maxBE_eq hf]; simp [hm]
  rw [hne, Bool.true_and]
  cases hr : toIntInRange (Consts.of f) rm true w a.toNat.toUInt64
  · have hn := toIntInRange_false hf rm true w h1 h2 a hm hr
    simp only [Bool.cond_true] at hn
    rw [Ref.toIntRoundI?_eq] at hn
    rw [toInt_x86, hn, intIndefinite_toUInt64 w h1 h2]; rfl
  · have hg : toIntGuard x86Policy f (Consts.of f) rm true w a.toNat.toUInt64 = true := by
      unfold toIntGuard unflushedU
      simp [hne, hr, h1, h2, x86Policy]
    have hu := toIntUP_eq x86Policy hf rm true w a
    unfold toIntUP at hu
    rw [ite_eq_left hg, Ref.toInt_eq_spec] at hu
    rw [ite_eq_left rfl, hu]

end

namespace F32
def roundssWith (rm : RoundingMode) (imm : UInt8) (a : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (roundIntegralN x86Policy Format.binary32 (SSE.roundMode imm rm) (SSE.roundExact imm) a.toBits)
def cvt32With (rm : RoundingMode) (a : IEEEFloat.F32) : Int32 × Flags :=
  let r := cvtW C32 rm 32 (w32 a); (r.1.toUInt32.toInt32, r.2)
def cvt64With (rm : RoundingMode) (a : IEEEFloat.F32) : Int64 × Flags :=
  let r := cvtW C32 rm 64 (w32 a); (r.1.toInt64, r.2)
def roundssEnv (env : Env) (imm : UInt8) (a : IEEEFloat.F32) : Outcome IEEEFloat.F32 :=
  EnvOps.unrounded env (roundssWith env.mode imm (daz env a))
def cvt32Env (env : Env) (a : IEEEFloat.F32) : Outcome Int32 :=
  EnvOps.unrounded env (cvt32With env.mode (daz env a))
def cvt64Env (env : Env) (a : IEEEFloat.F32) : Outcome Int64 :=
  EnvOps.unrounded env (cvt64With env.mode (daz env a))

theorem toBits_daz' (env : Env) (a : IEEEFloat.F32) :
    (daz env a).toBits = EnvOps.daz (f := Format.binary32) env a.toBits := by
  have hz : (if a.sign then (⟨0x80000000⟩ : IEEEFloat.F32) else ⟨0⟩).toBits =
      encode (f := Format.binary32) (Value.zero a.sign) := by
    cases a.sign
    · exact (by decide : (0#32 : BitVec 32) = (show BitVec 32 from encode (f := Format.binary32) (Value.zero false)))
    · exact (by decide : (0x80000000#32 : BitVec 32) = (show BitVec 32 from encode (f := Format.binary32) (Value.zero true)))
  exact (apply_ite IEEEFloat.F32.toBits _ _ _).trans (by rw [hz]; rfl)
end F32

namespace F64
def roundsdWith (rm : RoundingMode) (imm : UInt8) (a : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (roundIntegralN x86Policy Format.binary64 (SSE.roundMode imm rm) (SSE.roundExact imm) a.toBits)
def cvt32With (rm : RoundingMode) (a : IEEEFloat.F64) : Int32 × Flags :=
  let r := cvtW C64 rm 32 a.bits; (r.1.toUInt32.toInt32, r.2)
def cvt64With (rm : RoundingMode) (a : IEEEFloat.F64) : Int64 × Flags :=
  let r := cvtW C64 rm 64 a.bits; (r.1.toInt64, r.2)
def roundsdEnv (env : Env) (imm : UInt8) (a : IEEEFloat.F64) : Outcome IEEEFloat.F64 :=
  EnvOps.unrounded env (roundsdWith env.mode imm (daz env a))
def cvt32Env (env : Env) (a : IEEEFloat.F64) : Outcome Int32 :=
  EnvOps.unrounded env (cvt32With env.mode (daz env a))
def cvt64Env (env : Env) (a : IEEEFloat.F64) : Outcome Int64 :=
  EnvOps.unrounded env (cvt64With env.mode (daz env a))

theorem toBits_daz' (env : Env) (a : IEEEFloat.F64) :
    (daz env a).toBits = EnvOps.daz (f := Format.binary64) env a.toBits := by
  have hz : (if a.sign then (⟨0x8000000000000000⟩ : IEEEFloat.F64) else ⟨0⟩).toBits =
      encode (f := Format.binary64) (Value.zero a.sign) := by
    cases a.sign
    · exact (by decide : (0#64 : BitVec 64) = (show BitVec 64 from encode (f := Format.binary64) (Value.zero false)))
    · exact (by decide : (0x8000000000000000#64 : BitVec 64) = (show BitVec 64 from encode (f := Format.binary64) (Value.zero true)))
  exact (apply_ite IEEEFloat.F64.toBits _ _ _).trans (by rw [hz]; rfl)
end F64

end Fast

/-! ## Hooks -/

namespace F32
@[csimp] theorem roundssWith_eq_fast : @roundssWith = @Fast.F32.roundssWith := by
  funext rm imm a
  simp only [roundssWith, Fast.F32.roundssWith, SSE.round,
]
  exact congrArg _ (IEEEFloat.Fast.roundIntegralN_eq x86Policy (f := Format.binary32) (by decide) (by decide) _ _ _).symm
@[csimp] theorem cvt32With_eq_fast : @cvt32With = @Fast.F32.cvt32With := by
  funext rm a
  have h := Fast.cvtW_eq_spec IEEEFloat.Fast.good_binary32 rm 32 (by decide) (by decide) a.toBits
  rw [Fast.toNat_w32'] at h
  simp only [cvt32With, Fast.F32.cvt32With, Fast.C32, h, Fast.pat32]
@[csimp] theorem cvt64With_eq_fast : @cvt64With = @Fast.F32.cvt64With := by
  funext rm a
  have h := Fast.cvtW_eq_spec IEEEFloat.Fast.good_binary32 rm 64 (by decide) (by decide) a.toBits
  rw [Fast.toNat_w32'] at h
  simp only [cvt64With, Fast.F32.cvt64With, Fast.C32, h, Fast.pat64]
@[csimp] theorem roundssEnv_eq_fast : @roundssEnv = @Fast.F32.roundssEnv := by
  funext env imm a
  rw [Fast.F32.roundssEnv, ← roundssWith_eq_fast]
  unfold roundssWith roundssEnv EnvOps.round
  rw [Fast.F32.toBits_daz']
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem cvt32Env_eq_fast : @cvt32Env = @Fast.F32.cvt32Env := by
  funext env a
  rw [Fast.F32.cvt32Env, ← cvt32With_eq_fast]
  unfold cvt32With cvt32Env EnvOps.cvt
  rw [Fast.F32.toBits_daz']
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem cvt64Env_eq_fast : @cvt64Env = @Fast.F32.cvt64Env := by
  funext env a
  rw [Fast.F32.cvt64Env, ← cvt64With_eq_fast]
  unfold cvt64With cvt64Env EnvOps.cvt
  rw [Fast.F32.toBits_daz']
  exact (Fast.unrounded_map _ env _).symm
end F32

namespace F64
@[csimp] theorem roundsdWith_eq_fast : @roundsdWith = @Fast.F64.roundsdWith := by
  funext rm imm a
  simp only [roundsdWith, Fast.F64.roundsdWith, SSE.round,
]
  exact congrArg _ (IEEEFloat.Fast.roundIntegralN_eq x86Policy (f := Format.binary64) (by decide) (by decide) _ _ _).symm
@[csimp] theorem cvt32With_eq_fast : @cvt32With = @Fast.F64.cvt32With := by
  funext rm a
  have h := Fast.cvtW_eq_spec IEEEFloat.Fast.good_binary64 rm 32 (by decide) (by decide) a.toBits
  rw [Fast.toNat_bits64] at h
  simp only [cvt32With, Fast.F64.cvt32With, Fast.C64, h, Fast.pat32]
@[csimp] theorem cvt64With_eq_fast : @cvt64With = @Fast.F64.cvt64With := by
  funext rm a
  have h := Fast.cvtW_eq_spec IEEEFloat.Fast.good_binary64 rm 64 (by decide) (by decide) a.toBits
  rw [Fast.toNat_bits64] at h
  simp only [cvt64With, Fast.F64.cvt64With, Fast.C64, h, Fast.pat64]
@[csimp] theorem roundsdEnv_eq_fast : @roundsdEnv = @Fast.F64.roundsdEnv := by
  funext env imm a
  rw [Fast.F64.roundsdEnv, ← roundsdWith_eq_fast]
  unfold roundsdWith roundsdEnv EnvOps.round
  rw [Fast.F64.toBits_daz']
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem cvt32Env_eq_fast : @cvt32Env = @Fast.F64.cvt32Env := by
  funext env a
  rw [Fast.F64.cvt32Env, ← cvt32With_eq_fast]
  unfold cvt32With cvt32Env EnvOps.cvt
  rw [Fast.F64.toBits_daz']
  exact (Fast.unrounded_map _ env _).symm
@[csimp] theorem cvt64Env_eq_fast : @cvt64Env = @Fast.F64.cvt64Env := by
  funext env a
  rw [Fast.F64.cvt64Env, ← cvt64With_eq_fast]
  unfold cvt64With cvt64Env EnvOps.cvt
  rw [Fast.F64.toBits_daz']
  exact (Fast.unrounded_map _ env _).symm
end F64

/-! ## The value-only forms, compiled after the hooks -/

namespace F32
/-- `roundss` with immediate `imm` in round to nearest (`MXCSR.RC` = 0). -/
def roundss (imm : UInt8) (a : F32) : F32 := (roundssWith .nearestEven imm a).1
/-- `cvtss2si` to 32 bits in round to nearest. -/
def cvt32 (a : F32) : Int32 := (cvt32With .nearestEven a).1
/-- `cvtss2si` to 64 bits in round to nearest. -/
def cvt64 (a : F32) : Int64 := (cvt64With .nearestEven a).1
end F32

namespace F64
/-- `roundsd` with immediate `imm` in round to nearest (`MXCSR.RC` = 0). -/
def roundsd (imm : UInt8) (a : F64) : F64 := (roundsdWith .nearestEven imm a).1
/-- `cvtsd2si` to 32 bits in round to nearest. -/
def cvt32 (a : F64) : Int32 := (cvt32With .nearestEven a).1
/-- `cvtsd2si` to 64 bits in round to nearest. -/
def cvt64 (a : F64) : Int64 := (cvt64With .nearestEven a).1
end F64

end X86Float
