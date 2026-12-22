/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API.Basic
public import AArch64Float.Fast.API
public import IEEEFloat.Fast.RoundIntegral
public import IEEEFloat.Fast.ToIntOpt

open IEEEFloat

@[expose] public section

/-!
# Rounding to an integral value on A64: `FRINT*`

The Arm ARM (DDI 0487, the `FRINTA`, `FRINTI`, `FRINTM`, `FRINTN`,
`FRINTP`, `FRINTX`, `FRINTZ` pages and the pseudocode function
`FPRoundInt`) rounds the operand to an integral value:

* `frintn` (ties to even), `frinta` (ties away), `frintp` (toward +∞),
  `frintm` (toward −∞) and `frintz` (toward zero) in a fixed direction,
  `frinti` and `frintx` in `FPCR.RMode`; only `frintx` raises IXC, when the
  result differs from the operand;
* the operand is unpacked by `FPUnpack`: with `FZ` (`FZ16` at half
  precision) a subnormal is a zero of its sign, raising IDC;
* a NaN is processed by `FPProcessNaN` (a signalling NaN is quieted with
  IOC; `FPCR.DN` gives the default NaN); an infinity or a zero is returned
  unchanged; a zero result has the sign of the operand.

This is `Spec.roundIntegral (aarch64Policy env)`.

`frint32z`, `frint32x`, `frint64z`, `frint64x` (`FEAT_FRINTTS`, single and
double precision only; the pages of those names and `FPRoundIntN`) round
toward zero (`…z`) or in `FPCR.RMode` (`…x`) to an integral value that fits
a signed 32- or 64-bit integer.  A NaN or an infinity, or a rounded value
outside that range, gives the most negative integer `−2^31` or `−2^63` as a
floating-point value, raising IOC (no IXC); otherwise the result is that
of `frintz`/`frintx` with IXC when inexact, for the `…z` forms too
(`FPRoundIntN` has no exact switch; the `x` names the rounding mode).

The forms follow the rest of the A64 API: `F64.frintnWith a` returns the
result and the flags, `F64.frintn a` the result in the default environment,
`F64.frintnEnv env a` the outcome under the whole FPCR; `frinti`, `frintx`,
`frint32x` and `frint64x` take the rounding mode in their `…With` form.
Compiled code runs `IEEEFloat.Fast.roundIntegralN` through the `@[csimp]`
hooks on the base forms `frintWith`, `frintEnv`, `frintNWith` and
`frintNEnv`; the instruction forms are defined after them.
-/

namespace AArch64Float

namespace Spec

variable (f : Format) (env : Env)

/-- `FRINT*` in direction `rm`; `exact` for `frintx`. -/
def frint (rm : RoundingMode) (exact : Bool) (a : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.roundIntegral (aarch64Policy env) f rm exact a

/-- `−2^(n-1)` in format `f`. -/
def minIntBits (n : Nat) : Bits f := (IEEEFloat.Spec.finite f .nearestEven (-(2 ^ (n - 1) : Int) : Rat) true).1

/-- `FPRoundIntN` on an unpacked operand. -/
def frintNCore (rm : RoundingMode) (exact : Bool) (n : Nat) (a : Bits f) : Bits f × Flags :=
  match IEEEFloat.Spec.toIntRound? f rm (-(2 ^ (n - 1) : Int)) (2 ^ (n - 1) - 1) a with
  | none => (minIntBits f n, { invalid := true })
  | some _ => IEEEFloat.Spec.roundIntegralCore f rm exact a

/-- `FRINT32*`/`FRINT64*` (`n` = 32, 64) in direction `rm`. -/
def frintN (rm : RoundingMode) (exact : Bool) (n : Nat) (a : Bits f) : Bits f × Flags :=
  (aarch64Policy env).unpack1 a (frintNCore f rm exact n)

end Spec

namespace EnvOps

variable (impl : TrapImpl) (f : Format) (env : Env)

def frint (rm : RoundingMode) (exact : Bool) (a : Bits f) : Outcome (Bits f) :=
  finish impl env false (Spec.frint f env rm exact a)
def frintN (rm : RoundingMode) (exact : Bool) (n : Nat) (a : Bits f) : Outcome (Bits f) :=
  finish impl env false (Spec.frintN f env rm exact n a)

end EnvOps

/-! ## The integer implementation -/

namespace Fast
open IEEEFloat.Fast

section
variable {f : Format}

/-- `FPRoundIntN` in integer arithmetic, for a format with `Good f`:
`minBits` is the encoding of `−2^(n-1)`. -/
@[inline] def frintNN (P : Policy) (f : Format) (C : Consts) (rm : RoundingMode) (exact : Bool)
    (n : Nat) (minBits : Bits f) (a : Bits f) : Bits f × Flags :=
  P.unpack1 a fun a =>
  if a.bexp != f.maxBExp && toIntInRange C rm true n a.toNat.toUInt64 then roundIntFinN f rm exact a
  else (minBits, { invalid := true })

theorem frintNN_eq (env : Env) {minBits : Bits f} (hf : Good f)
    (hP : (aarch64Policy Env.default).flushInput f = none) (hwf : f.WF) (hpe : f.fracBits ≤ f.bias)
    (rm : RoundingMode) (exact : Bool) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 64)
    (hmin : Spec.minIntBits f n = minBits) (a : Bits f) :
    frintNN (aarch64Policy env) f (Consts.of f) rm exact n minBits a =
      Spec.frintN f env rm exact n a := by
  unfold frintNN Spec.frintN
  congr 1; funext a
  unfold Spec.frintNCore
  by_cases hm : a.bexp = f.maxBExp
  · have hn : IEEEFloat.Spec.toIntRound? f rm (-(2 ^ (n - 1))) (2 ^ (n - 1) - 1) a = none := by
      rw [← Ref.toIntRoundI?_eq]
      unfold Ref.toIntRoundI?; simp only [decode_eq_decodeFields, decodeFields]; simp only [hm, ite_true]
      by_cases h0 : a.frac = 0 <;> simp [h0]
    rw [hn, hmin]; simp [hm]
  · cases hr : toIntInRange (Consts.of f) rm true n a.toNat.toUInt64
    · have hn := toIntInRange_false hf rm true n h1 h2 a hm hr
      simp only [Bool.cond_true] at hn
      rw [Ref.toIntRoundI?_eq] at hn
      rw [hn, hmin]; simp
    · have hs := toIntRound?_isSome_of_inRange (aarch64Policy Env.default) hf hP
        (fun _ => rfl) rm h1 h2 a hm hr
      cases ho : IEEEFloat.Spec.toIntRound? f rm (-(2 ^ (n - 1))) (2 ^ (n - 1) - 1) a with
      | none => exact absurd ho hs
      | some _ =>
        rw [ite_eq_left (by simp [hm])]
        exact roundIntFinN_eq hwf hpe rm exact a hm

end

namespace F16
def frintWith (rm : RoundingMode) (exact : Bool) (a : IEEEFloat.F16) : IEEEFloat.F16 × Flags :=
  IEEEFloat.F16.lift (roundIntegralN (aarch64Policy Env.default) Format.binary16 rm exact a.toBits)
def frintEnv (env : Env) (rm : RoundingMode) (dyn exact : Bool) (a : IEEEFloat.F16) (impl : TrapImpl := {}) :
    Outcome IEEEFloat.F16 :=
  (finish impl env false (roundIntegralN (aarch64Policy env) Format.binary16
    (if dyn then env.mode else rm) exact a.toBits)).map IEEEFloat.F16.ofBits
end F16

namespace F32
def frintWith (rm : RoundingMode) (exact : Bool) (a : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  IEEEFloat.F32.lift (roundIntegralN (aarch64Policy Env.default) Format.binary32 rm exact a.toBits)
def frintEnv (env : Env) (rm : RoundingMode) (dyn exact : Bool) (a : IEEEFloat.F32) (impl : TrapImpl := {}) :
    Outcome IEEEFloat.F32 :=
  (finish impl env false (roundIntegralN (aarch64Policy env) Format.binary32
    (if dyn then env.mode else rm) exact a.toBits)).map IEEEFloat.F32.ofBits
/-- `−2^31` and `−2^63` in binary32. -/
def minBits (n : Nat) : Bits Format.binary32 := if n = 32 then 0xCF000000#32 else 0xDF000000#32
def frintNWith (rm : RoundingMode) (exact : Bool) (n : Nat) (a : IEEEFloat.F32) : IEEEFloat.F32 × Flags :=
  if n = 32 ∨ n = 64 then
    IEEEFloat.F32.lift (frintNN (aarch64Policy Env.default) Format.binary32 (Consts.of Format.binary32)
      rm exact n (minBits n) a.toBits)
  else IEEEFloat.F32.lift (Spec.frintN Format.binary32 Env.default rm exact n a.toBits)
def frintNEnv (env : Env) (rm : RoundingMode) (dyn exact : Bool) (n : Nat) (a : IEEEFloat.F32)
    (impl : TrapImpl := {}) : Outcome IEEEFloat.F32 :=
  if n = 32 ∨ n = 64 then
    (finish impl env false (frintNN (aarch64Policy env) Format.binary32 (Consts.of Format.binary32)
      (if dyn then env.mode else rm) exact n (minBits n) a.toBits)).map IEEEFloat.F32.ofBits
  else (EnvOps.frintN impl Format.binary32 env (if dyn then env.mode else rm) exact n a.toBits).map IEEEFloat.F32.ofBits
end F32

namespace F64
def frintWith (rm : RoundingMode) (exact : Bool) (a : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  IEEEFloat.F64.lift (roundIntegralN (aarch64Policy Env.default) Format.binary64 rm exact a.toBits)
def frintEnv (env : Env) (rm : RoundingMode) (dyn exact : Bool) (a : IEEEFloat.F64) (impl : TrapImpl := {}) :
    Outcome IEEEFloat.F64 :=
  (finish impl env false (roundIntegralN (aarch64Policy env) Format.binary64
    (if dyn then env.mode else rm) exact a.toBits)).map IEEEFloat.F64.ofBits
/-- `−2^31` and `−2^63` in binary64. -/
def minBits (n : Nat) : Bits Format.binary64 :=
  if n = 32 then 0xC1E0000000000000#64 else 0xC3E0000000000000#64
def frintNWith (rm : RoundingMode) (exact : Bool) (n : Nat) (a : IEEEFloat.F64) : IEEEFloat.F64 × Flags :=
  if n = 32 ∨ n = 64 then
    IEEEFloat.F64.lift (frintNN (aarch64Policy Env.default) Format.binary64 (Consts.of Format.binary64)
      rm exact n (minBits n) a.toBits)
  else IEEEFloat.F64.lift (Spec.frintN Format.binary64 Env.default rm exact n a.toBits)
def frintNEnv (env : Env) (rm : RoundingMode) (dyn exact : Bool) (n : Nat) (a : IEEEFloat.F64)
    (impl : TrapImpl := {}) : Outcome IEEEFloat.F64 :=
  if n = 32 ∨ n = 64 then
    (finish impl env false (frintNN (aarch64Policy env) Format.binary64 (Consts.of Format.binary64)
      (if dyn then env.mode else rm) exact n (minBits n) a.toBits)).map IEEEFloat.F64.ofBits
  else (EnvOps.frintN impl Format.binary64 env (if dyn then env.mode else rm) exact n a.toBits).map IEEEFloat.F64.ofBits
end F64

theorem minIntBits_32_32 : Spec.minIntBits Format.binary32 32 = F32.minBits 32 := by decide +kernel
theorem minIntBits_32_64 : Spec.minIntBits Format.binary32 64 = F32.minBits 64 := by decide +kernel
theorem minIntBits_64_32 : Spec.minIntBits Format.binary64 32 = F64.minBits 32 := by decide +kernel
theorem minIntBits_64_64 : Spec.minIntBits Format.binary64 64 = F64.minBits 64 := by decide +kernel

end Fast

/-! ## The API -/

namespace F16
open IEEEFloat.F16 (lift)

/-- `frint*` in direction `rm`, with the flags (`exact` for `frintx`). -/
def frintWith (rm : RoundingMode) (exact : Bool) (a : F16) : F16 × Flags :=
  lift (Spec.frint fmt Env.default rm exact a.toBits)
/-- `frint*` under the whole FPCR; `dyn` takes the direction from `FPCR.RMode`. -/
def frintEnv (env : Env) (rm : RoundingMode) (dyn exact : Bool) (a : F16) (impl : TrapImpl := {}) :
    Outcome F16 :=
  (EnvOps.frint impl fmt env (if dyn then env.mode else rm) exact a.toBits).map F16.ofBits

end F16

namespace F32
open IEEEFloat.F32 (lift)

def frintWith (rm : RoundingMode) (exact : Bool) (a : F32) : F32 × Flags :=
  lift (Spec.frint fmt Env.default rm exact a.toBits)
def frintEnv (env : Env) (rm : RoundingMode) (dyn exact : Bool) (a : F32) (impl : TrapImpl := {}) :
    Outcome F32 :=
  (EnvOps.frint impl fmt env (if dyn then env.mode else rm) exact a.toBits).map F32.ofBits
/-- `frint32*`/`frint64*` in direction `rm`, with the flags. -/
def frintNWith (rm : RoundingMode) (exact : Bool) (n : Nat) (a : F32) : F32 × Flags :=
  lift (Spec.frintN fmt Env.default rm exact n a.toBits)
def frintNEnv (env : Env) (rm : RoundingMode) (dyn exact : Bool) (n : Nat) (a : F32)
    (impl : TrapImpl := {}) : Outcome F32 :=
  (EnvOps.frintN impl fmt env (if dyn then env.mode else rm) exact n a.toBits).map F32.ofBits

end F32

namespace F64
open IEEEFloat.F64 (lift)

def frintWith (rm : RoundingMode) (exact : Bool) (a : F64) : F64 × Flags :=
  lift (Spec.frint fmt Env.default rm exact a.toBits)
def frintEnv (env : Env) (rm : RoundingMode) (dyn exact : Bool) (a : F64) (impl : TrapImpl := {}) :
    Outcome F64 :=
  (EnvOps.frint impl fmt env (if dyn then env.mode else rm) exact a.toBits).map F64.ofBits
def frintNWith (rm : RoundingMode) (exact : Bool) (n : Nat) (a : F64) : F64 × Flags :=
  lift (Spec.frintN fmt Env.default rm exact n a.toBits)
def frintNEnv (env : Env) (rm : RoundingMode) (dyn exact : Bool) (n : Nat) (a : F64)
    (impl : TrapImpl := {}) : Outcome F64 :=
  (EnvOps.frintN impl fmt env (if dyn then env.mode else rm) exact n a.toBits).map F64.ofBits

end F64


/-! ## Hooks -/

section
open IEEEFloat.Fast

@[csimp] theorem F16.frintWith_eq_fast : @F16.frintWith = @Fast.F16.frintWith := by
  funext rm exact a
  exact congrArg _ (roundIntegralN_eq _ (f := Format.binary16) (by decide) (by decide) _ _ _).symm
@[csimp] theorem F16.frintEnv_eq_fast : @F16.frintEnv = @Fast.F16.frintEnv := by
  funext env rm dyn exact a impl
  have h := roundIntegralN_eq (aarch64Policy env) (f := F16.fmt) (by decide) (by decide)
  simp only [F16.frintEnv, Fast.F16.frintEnv, EnvOps.frint, Spec.frint]
  exact congrArg (fun r => Outcome.map _ (finish impl env false r)) (h _ _ _).symm
@[csimp] theorem F32.frintWith_eq_fast : @F32.frintWith = @Fast.F32.frintWith := by
  funext rm exact a
  exact congrArg _ (roundIntegralN_eq _ (f := Format.binary32) (by decide) (by decide) _ _ _).symm
@[csimp] theorem F32.frintEnv_eq_fast : @F32.frintEnv = @Fast.F32.frintEnv := by
  funext env rm dyn exact a impl
  have h := roundIntegralN_eq (aarch64Policy env) (f := F32.fmt) (by decide) (by decide)
  simp only [F32.frintEnv, Fast.F32.frintEnv, EnvOps.frint, Spec.frint]
  exact congrArg (fun r => Outcome.map _ (finish impl env false r)) (h _ _ _).symm
@[csimp] theorem F64.frintWith_eq_fast : @F64.frintWith = @Fast.F64.frintWith := by
  funext rm exact a
  exact congrArg _ (roundIntegralN_eq _ (f := Format.binary64) (by decide) (by decide) _ _ _).symm
@[csimp] theorem F64.frintEnv_eq_fast : @F64.frintEnv = @Fast.F64.frintEnv := by
  funext env rm dyn exact a impl
  have h := roundIntegralN_eq (aarch64Policy env) (f := F64.fmt) (by decide) (by decide)
  simp only [F64.frintEnv, Fast.F64.frintEnv, EnvOps.frint, Spec.frint]
  exact congrArg (fun r => Outcome.map _ (finish impl env false r)) (h _ _ _).symm

private theorem minBits32 (n : Nat) (h : n = 32 ∨ n = 64) : Spec.minIntBits Format.binary32 n = Fast.F32.minBits n := by
  rcases h with rfl | rfl
  · exact Fast.minIntBits_32_32
  · exact Fast.minIntBits_32_64
private theorem minBits64 (n : Nat) (h : n = 32 ∨ n = 64) : Spec.minIntBits Format.binary64 n = Fast.F64.minBits n := by
  rcases h with rfl | rfl
  · exact Fast.minIntBits_64_32
  · exact Fast.minIntBits_64_64

@[csimp] theorem F32.frintNWith_eq_fast : @F32.frintNWith = @Fast.F32.frintNWith := by
  funext rm exact n a
  unfold Fast.F32.frintNWith
  split
  · rename_i h
    have hn : 1 ≤ n ∧ n ≤ 64 := by rcases h with rfl | rfl <;> decide
    exact congrArg _ (Fast.frintNN_eq Env.default good_binary32 rfl (by decide) (by decide) rm exact n hn.1 hn.2
      (minBits32 n h) a.toBits).symm
  · rfl
@[csimp] theorem F32.frintNEnv_eq_fast : @F32.frintNEnv = @Fast.F32.frintNEnv := by
  funext env rm dyn exact n a impl
  unfold Fast.F32.frintNEnv
  split
  · rename_i h
    have hn : 1 ≤ n ∧ n ≤ 64 := by rcases h with rfl | rfl <;> decide
    have h2 := Fast.frintNN_eq (f := F32.fmt) env good_binary32 rfl (by decide) (by decide) (if dyn then env.mode else rm)
      exact n hn.1 hn.2 (minBits32 n h)
    simp only [F32.frintNEnv, EnvOps.frintN]
    exact congrArg (fun r => Outcome.map _ (finish impl env false r)) (h2 _).symm
  · rfl
@[csimp] theorem F64.frintNWith_eq_fast : @F64.frintNWith = @Fast.F64.frintNWith := by
  funext rm exact n a
  unfold Fast.F64.frintNWith
  split
  · rename_i h
    have hn : 1 ≤ n ∧ n ≤ 64 := by rcases h with rfl | rfl <;> decide
    exact congrArg _ (Fast.frintNN_eq Env.default good_binary64 rfl (by decide) (by decide) rm exact n hn.1 hn.2
      (minBits64 n h) a.toBits).symm
  · rfl
@[csimp] theorem F64.frintNEnv_eq_fast : @F64.frintNEnv = @Fast.F64.frintNEnv := by
  funext env rm dyn exact n a impl
  unfold Fast.F64.frintNEnv
  split
  · rename_i h
    have hn : 1 ≤ n ∧ n ≤ 64 := by rcases h with rfl | rfl <;> decide
    have h2 := Fast.frintNN_eq (f := F64.fmt) env good_binary64 rfl (by decide) (by decide) (if dyn then env.mode else rm)
      exact n hn.1 hn.2 (minBits64 n h)
    simp only [F64.frintNEnv, EnvOps.frintN]
    exact congrArg (fun r => Outcome.map _ (finish impl env false r)) (h2 _).symm
  · rfl

end


/-! ## The instruction forms

After the hooks, so that their compiled code runs the integer
implementation; the `…With` forms are `@[inline]`, so that a caller's
compiled code calls the hooked base form directly. -/

namespace F16

/-- `frintn` (ties to even). -/
@[inline] def frintnWith (a : F16) : F16 × Flags := frintWith .nearestEven false a
@[inherit_doc frintnWith] def frintn (a : F16) : F16 := (frintnWith a).1
@[inherit_doc frintnWith] def frintnEnv (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  frintEnv env .nearestEven false false a impl
/-- `frinta` (ties away from zero). -/
@[inline] def frintaWith (a : F16) : F16 × Flags := frintWith .nearestAway false a
@[inherit_doc frintaWith] def frinta (a : F16) : F16 := (frintaWith a).1
@[inherit_doc frintaWith] def frintaEnv (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  frintEnv env .nearestAway false false a impl
/-- `frintp` (toward +∞). -/
@[inline] def frintpWith (a : F16) : F16 × Flags := frintWith .up false a
@[inherit_doc frintpWith] def frintp (a : F16) : F16 := (frintpWith a).1
@[inherit_doc frintpWith] def frintpEnv (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  frintEnv env .up false false a impl
/-- `frintm` (toward −∞). -/
@[inline] def frintmWith (a : F16) : F16 × Flags := frintWith .down false a
@[inherit_doc frintmWith] def frintm (a : F16) : F16 := (frintmWith a).1
@[inherit_doc frintmWith] def frintmEnv (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  frintEnv env .down false false a impl
/-- `frintz` (toward zero). -/
@[inline] def frintzWith (a : F16) : F16 × Flags := frintWith .towardZero false a
@[inherit_doc frintzWith] def frintz (a : F16) : F16 := (frintzWith a).1
@[inherit_doc frintzWith] def frintzEnv (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  frintEnv env .towardZero false false a impl
/-- `frinti` (`FPCR.RMode`, here `rm`; no IXC). -/
@[inline] def frintiWith (rm : RoundingMode) (a : F16) : F16 × Flags := frintWith rm false a
@[inherit_doc frintiWith] def frinti (a : F16) : F16 := (frintiWith .nearestEven a).1
@[inherit_doc frintiWith] def frintiEnv (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  frintEnv env .nearestEven true false a impl
/-- `frintx` (`FPCR.RMode`, here `rm`; IXC when inexact). -/
@[inline] def frintxWith (rm : RoundingMode) (a : F16) : F16 × Flags := frintWith rm true a
@[inherit_doc frintxWith] def frintx (a : F16) : F16 := (frintxWith .nearestEven a).1
@[inherit_doc frintxWith] def frintxEnv (env : Env) (a : F16) (impl : TrapImpl := {}) : Outcome F16 :=
  frintEnv env .nearestEven true true a impl

end F16

namespace F32

@[inline] def frintnWith (a : F32) : F32 × Flags := frintWith .nearestEven false a
def frintn (a : F32) : F32 := (frintnWith a).1
def frintnEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 := frintEnv env .nearestEven false false a impl
@[inline] def frintaWith (a : F32) : F32 × Flags := frintWith .nearestAway false a
def frinta (a : F32) : F32 := (frintaWith a).1
def frintaEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 := frintEnv env .nearestAway false false a impl
@[inline] def frintpWith (a : F32) : F32 × Flags := frintWith .up false a
def frintp (a : F32) : F32 := (frintpWith a).1
def frintpEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 := frintEnv env .up false false a impl
@[inline] def frintmWith (a : F32) : F32 × Flags := frintWith .down false a
def frintm (a : F32) : F32 := (frintmWith a).1
def frintmEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 := frintEnv env .down false false a impl
@[inline] def frintzWith (a : F32) : F32 × Flags := frintWith .towardZero false a
def frintz (a : F32) : F32 := (frintzWith a).1
def frintzEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 := frintEnv env .towardZero false false a impl
@[inline] def frintiWith (rm : RoundingMode) (a : F32) : F32 × Flags := frintWith rm false a
def frinti (a : F32) : F32 := (frintiWith .nearestEven a).1
def frintiEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 := frintEnv env .nearestEven true false a impl
@[inline] def frintxWith (rm : RoundingMode) (a : F32) : F32 × Flags := frintWith rm true a
def frintx (a : F32) : F32 := (frintxWith .nearestEven a).1
def frintxEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 := frintEnv env .nearestEven true true a impl
/-- `frint32z`. -/
@[inline] def frint32zWith (a : F32) : F32 × Flags := frintNWith .towardZero true 32 a
def frint32z (a : F32) : F32 := (frint32zWith a).1
def frint32zEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  frintNEnv env .towardZero false true 32 a impl
/-- `frint32x`. -/
@[inline] def frint32xWith (rm : RoundingMode) (a : F32) : F32 × Flags := frintNWith rm true 32 a
def frint32x (a : F32) : F32 := (frint32xWith .nearestEven a).1
def frint32xEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  frintNEnv env .nearestEven true true 32 a impl
/-- `frint64z`. -/
@[inline] def frint64zWith (a : F32) : F32 × Flags := frintNWith .towardZero true 64 a
def frint64z (a : F32) : F32 := (frint64zWith a).1
def frint64zEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  frintNEnv env .towardZero false true 64 a impl
/-- `frint64x`. -/
@[inline] def frint64xWith (rm : RoundingMode) (a : F32) : F32 × Flags := frintNWith rm true 64 a
def frint64x (a : F32) : F32 := (frint64xWith .nearestEven a).1
def frint64xEnv (env : Env) (a : F32) (impl : TrapImpl := {}) : Outcome F32 :=
  frintNEnv env .nearestEven true true 64 a impl

end F32

namespace F64

@[inline] def frintnWith (a : F64) : F64 × Flags := frintWith .nearestEven false a
def frintn (a : F64) : F64 := (frintnWith a).1
def frintnEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 := frintEnv env .nearestEven false false a impl
@[inline] def frintaWith (a : F64) : F64 × Flags := frintWith .nearestAway false a
def frinta (a : F64) : F64 := (frintaWith a).1
def frintaEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 := frintEnv env .nearestAway false false a impl
@[inline] def frintpWith (a : F64) : F64 × Flags := frintWith .up false a
def frintp (a : F64) : F64 := (frintpWith a).1
def frintpEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 := frintEnv env .up false false a impl
@[inline] def frintmWith (a : F64) : F64 × Flags := frintWith .down false a
def frintm (a : F64) : F64 := (frintmWith a).1
def frintmEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 := frintEnv env .down false false a impl
@[inline] def frintzWith (a : F64) : F64 × Flags := frintWith .towardZero false a
def frintz (a : F64) : F64 := (frintzWith a).1
def frintzEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 := frintEnv env .towardZero false false a impl
@[inline] def frintiWith (rm : RoundingMode) (a : F64) : F64 × Flags := frintWith rm false a
def frinti (a : F64) : F64 := (frintiWith .nearestEven a).1
def frintiEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 := frintEnv env .nearestEven true false a impl
@[inline] def frintxWith (rm : RoundingMode) (a : F64) : F64 × Flags := frintWith rm true a
def frintx (a : F64) : F64 := (frintxWith .nearestEven a).1
def frintxEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 := frintEnv env .nearestEven true true a impl
@[inline] def frint32zWith (a : F64) : F64 × Flags := frintNWith .towardZero true 32 a
def frint32z (a : F64) : F64 := (frint32zWith a).1
def frint32zEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  frintNEnv env .towardZero false true 32 a impl
@[inline] def frint32xWith (rm : RoundingMode) (a : F64) : F64 × Flags := frintNWith rm true 32 a
def frint32x (a : F64) : F64 := (frint32xWith .nearestEven a).1
def frint32xEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  frintNEnv env .nearestEven true true 32 a impl
@[inline] def frint64zWith (a : F64) : F64 × Flags := frintNWith .towardZero true 64 a
def frint64z (a : F64) : F64 := (frint64zWith a).1
def frint64zEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  frintNEnv env .towardZero false true 64 a impl
@[inline] def frint64xWith (rm : RoundingMode) (a : F64) : F64 × Flags := frintNWith rm true 64 a
def frint64x (a : F64) : F64 := (frint64xWith .nearestEven a).1
def frint64xEnv (env : Env) (a : F64) (impl : TrapImpl := {}) : Outcome F64 :=
  frintNEnv env .nearestEven true true 64 a impl

end F64

end AArch64Float
