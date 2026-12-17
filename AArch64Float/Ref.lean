/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.EnvOps
public import AArch64Float.Theory
public import IEEEFloat.Ref.Generic
public import IEEEFloat.Ref.BasicCorrect
public import AArch64Float.RefAHP

@[expose] public section

/-!
# The A64 reference implementation

`AArch64Float.Ref.fadd f env a b` and the rest: every A64 instruction of
`AArch64Float.Spec`, with every finite computation in exact `Nat`/`Int`
arithmetic instead of over `Rat`.  The arithmetic instructions and the
conversions are the core's policy-generic reference operations
(`IEEEFloat.Ref.add`, …, `IEEEFloat.Ref.toInt`) at `aarch64Policy env`
(`fcvtPolicy env` for `fcvt`): decode, the same unpacking (flushing), NaN
processing and special-value case split as the specification, the exact
result as `±n/d · 2^k`, rounded in integer arithmetic under the policy's
tininess rule (before rounding), exact-tiny underflow and output flushing,
then encode.  `fmin`/`fmax`/`fminnm`/`fmaxnm` compare with the integer
`IEEEFloat.Ref.cmp` and round the selected finite value with
`IEEEFloat.Ref.roundBitsP`; `fcmp`/`fcmpe` use `IEEEFloat.Ref.cmp`.
`fneg`/`fabs` are the specification's bit operations.

The alternative half-precision conversion hook (`AArch64Float.ahpHook`,
`FPCR.AHP = 1` only) is taken from the policy, as in the specification;
in compiled code it is the integer `AArch64Float.Ref.ahpHookInt`
(`AArch64Float/RefAHP.lean`, proved equal, installed by `@[csimp]` on
`ahpHook`, `aarch64Policy` and `fcvtPolicy`), so no conversion runs over
`Rat`.

`Ref.fadd_eq_spec` … `Ref.fcvtpu_eq_spec` prove each instruction equal to
the specification for every format and FPCR, and `Ref.EnvOps.fadd_eq` …
the same for the trapped-exception outcomes.  The fast implementation
(`AArch64Float/Fast/Basic.lean`), which the public API runs, falls back to
this one for the operands and formats its kernels do not cover.
-/

namespace AArch64Float

open IEEEFloat

namespace Ref
open IEEEFloat.Ref

variable (f : Format) (env : Env)

/-! ## Arithmetic -/

/-- `fadd` (as `Spec.fadd`). -/
def fadd (a b : Bits f) : Bits f × Flags := IEEEFloat.Ref.add (aarch64Policy env) f env.mode a b
/-- `fsub` (as `Spec.fsub`). -/
def fsub (a b : Bits f) : Bits f × Flags := IEEEFloat.Ref.sub (aarch64Policy env) f env.mode a b
/-- `fmul` (as `Spec.fmul`). -/
def fmul (a b : Bits f) : Bits f × Flags := IEEEFloat.Ref.mul (aarch64Policy env) f env.mode a b
/-- `fdiv` (as `Spec.fdiv`). -/
def fdiv (a b : Bits f) : Bits f × Flags := IEEEFloat.Ref.div (aarch64Policy env) f env.mode a b
/-- `fsqrt` (as `Spec.fsqrt`). -/
def fsqrt (a : Bits f) : Bits f × Flags := IEEEFloat.Ref.sqrt (aarch64Policy env) f env.mode a

/-- `fneg`: the sign bit only (the specification's bit operation). -/
def fneg (a : Bits f) : Bits f := Spec.fneg f a
/-- `fabs`: the sign bit only (the specification's bit operation). -/
def fabs (a : Bits f) : Bits f := Spec.fabs f a

/-- `fnmul`: the product rounded, then negated. -/
def fnmul (a b : Bits f) : Bits f × Flags :=
  let r := fmul f env a b
  (fneg f r.1, r.2)

/-- `fmadd n m a` = `Va + Vn · Vm` (as `Spec.fmadd`). -/
def fmadd (n m a : Bits f) : Bits f × Flags :=
  IEEEFloat.Ref.fma (aarch64Policy env) f env.mode n m a
/-- `fmsub`: `Vn` negated first. -/
def fmsub (n m a : Bits f) : Bits f × Flags := fmadd f env (fneg f n) m a
/-- `fnmadd`: `Va` and `Vn` negated first. -/
def fnmadd (n m a : Bits f) : Bits f × Flags := fmadd f env (fneg f n) m (fneg f a)
/-- `fnmsub`: `Va` negated first. -/
def fnmsub (n m a : Bits f) : Bits f × Flags := fmadd f env n m (fneg f a)

/-! ## min and max -/

/-- `Spec.minMaxCore` with the integer comparison and the integer rounding
of the selected finite nonzero value `± sig · 2^qexp`. -/
def minMaxCore (max : Bool) (a b : Bits f) : Bits f × Flags :=
  let P := aarch64Policy env
  let c := IEEEFloat.Ref.cmp f a b
  let r := if (bif max then c == .gt else c == .lt) then a else b
  let x := decode r
  if x.isInf then (r, {})
  else if x.isZero then
    (IEEEFloat.Spec.zero f (bif max then a.sign && b.sign else a.sign || b.sign), {})
  else if x.sig = 0 then (encode (Value.zero x.sign : Value f), {})
  else IEEEFloat.Ref.roundBitsP P f env.mode x.sign x.sig 1 x.qexp

/-- `FPMin`/`FPMax`: unpack, NaN processing, `minMaxCore`. -/
def minMax (max : Bool) (a b : Bits f) : Bits f × Flags :=
  let P := aarch64Policy env
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none => minMaxCore f env max a b

def fmin (a b : Bits f) : Bits f × Flags := minMax f env false a b
def fmax (a b : Bits f) : Bits f × Flags := minMax f env true a b

/-- `FPMinNum`/`FPMaxNum`: a lone quiet NaN becomes `+∞` (min) or `−∞`
(max), then `FPMin`/`FPMax`. -/
def minMaxNum (max : Bool) (a b : Bits f) : Bits f × Flags :=
  let a' := if a.isQNaN && !b.isQNaN then IEEEFloat.Spec.inf f max else a
  let b' := if !a.isQNaN && b.isQNaN then IEEEFloat.Spec.inf f max else b
  minMax f env max a' b'

def fminnm (a b : Bits f) : Bits f × Flags := minMaxNum f env false a b
def fmaxnm (a b : Bits f) : Bits f × Flags := minMaxNum f env true a b

/-! ## Comparisons -/

/-- `FPCompare`: unpack, the integer comparison, the IEEE invalid rule. -/
def compare (signalNaNs : Bool) (a b : Bits f) : BitVec 4 × Flags :=
  let r := (aarch64Policy env).unpack2 a b fun a b =>
    (IEEEFloat.Ref.cmp f a b, IEEEFloat.Spec.cmpFlags (aarch64Policy env) f signalNaNs a b)
  (Spec.nzcv r.1, r.2)

def fcmp (a b : Bits f) : BitVec 4 × Flags := compare f env false a b
def fcmpe (a b : Bits f) : BitVec 4 × Flags := compare f env true a b

/-- The IEEE predicates, read from `fcmp` (quiet) and `fcmpe` (signalling). -/
def eq (a b : Bits f) : Bool × Flags := let r := fcmp f env a b; (r.1 == 0b0110, r.2)
def lt (a b : Bits f) : Bool × Flags := let r := fcmpe f env a b; (r.1 == 0b1000, r.2)
def le (a b : Bits f) : Bool × Flags :=
  let r := fcmpe f env a b; (r.1 == 0b1000 || r.1 == 0b0110, r.2)
def unordered (a b : Bits f) : Bool × Flags := let r := fcmp f env a b; (r.1 == 0b0011, r.2)

/-! ## Conversions -/

/-- `fcvt` (as `Spec.fcvt`, at `fcvtPolicy env`). -/
def fcvt (src dst : Format) (a : Bits src) : Bits dst × Flags :=
  IEEEFloat.Ref.convert (fcvtPolicy env) env.mode src dst a

/-- `bfcvt` (as `Spec.bfcvt`). -/
def bfcvt (a : Bits Format.binary32) : Bits Format.bfloat16 × Flags :=
  IEEEFloat.Ref.convert (aarch64Policy env) env.mode Format.binary32 Format.bfloat16 a

/-- `scvtf` from a `w`-bit register. -/
def scvtf {w : Nat} (x : BitVec w) : Bits f × Flags :=
  IEEEFloat.Ref.ofInt (aarch64Policy env) f env.mode x.toInt
/-- `ucvtf` from a `w`-bit register. -/
def ucvtf {w : Nat} (x : BitVec w) : Bits f × Flags :=
  IEEEFloat.Ref.ofInt (aarch64Policy env) f env.mode (x.toNat : Int)

/-- `FPToFixed` to a `w`-bit integer in mode `rm` (as `Spec.toFixed`). -/
def toFixed (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) : BitVec w × Flags :=
  IEEEFloat.Ref.toInt (aarch64Policy env) f rm signed w a

def fcvtzs (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .towardZero true w a
def fcvtzu (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .towardZero false w a
def fcvtns (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .nearestEven true w a
def fcvtnu (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .nearestEven false w a
def fcvtas (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .nearestAway true w a
def fcvtau (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .nearestAway false w a
def fcvtms (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .down true w a
def fcvtmu (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .down false w a
def fcvtps (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .up true w a
def fcvtpu (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .up false w a

/-! ## Equal to the specification -/

theorem fadd_eq_spec (a b : Bits f) : fadd f env a b = Spec.fadd f env a b :=
  (fadd_eq_ref env a b).symm
theorem fsub_eq_spec (a b : Bits f) : fsub f env a b = Spec.fsub f env a b :=
  (fsub_eq_ref env a b).symm
theorem fmul_eq_spec (a b : Bits f) : fmul f env a b = Spec.fmul f env a b :=
  (fmul_eq_ref env a b).symm
theorem fdiv_eq_spec (a b : Bits f) : fdiv f env a b = Spec.fdiv f env a b :=
  (fdiv_eq_ref env a b).symm
theorem fsqrt_eq_spec (a : Bits f) : fsqrt f env a = Spec.fsqrt f env a :=
  (fsqrt_eq_ref env a).symm
theorem fneg_eq_spec (a : Bits f) : fneg f a = Spec.fneg f a := rfl
theorem fabs_eq_spec (a : Bits f) : fabs f a = Spec.fabs f a := rfl
theorem fnmul_eq_spec (a b : Bits f) : fnmul f env a b = Spec.fnmul f env a b := by
  simp only [fnmul, Spec.fnmul, fmul_eq_spec, fneg_eq_spec]
theorem fmadd_eq_spec (n m a : Bits f) : fmadd f env n m a = Spec.fmadd f env n m a :=
  (fmadd_eq_ref env n m a).symm
theorem fmsub_eq_spec (n m a : Bits f) : fmsub f env n m a = Spec.fmsub f env n m a := by
  simp only [fmsub, Spec.fmsub, fmadd_eq_spec, fneg_eq_spec]
theorem fnmadd_eq_spec (n m a : Bits f) : fnmadd f env n m a = Spec.fnmadd f env n m a := by
  simp only [fnmadd, Spec.fnmadd, fmadd_eq_spec, fneg_eq_spec]
theorem fnmsub_eq_spec (n m a : Bits f) : fnmsub f env n m a = Spec.fnmsub f env n m a := by
  simp only [fnmsub, Spec.fnmsub, fmadd_eq_spec, fneg_eq_spec]

theorem minMaxCore_eq_spec (max : Bool) (a b : Bits f) :
    minMaxCore f env max a b = Spec.minMaxCore f env max a b := by
  unfold minMaxCore Spec.minMaxCore
  simp only [IEEEFloat.Ref.cmp_eq]
  rw [IEEEFloat.Ref.roundBitsP_or_zero_eq, ← IEEEFloat.Ref.rat_eq]

theorem minMax_eq_spec (max : Bool) (a b : Bits f) :
    minMax f env max a b = Spec.minMax f env max a b := by
  simp only [minMax, Spec.minMax, minMaxCore_eq_spec]
  congr 1

theorem fmin_eq_spec (a b : Bits f) : fmin f env a b = Spec.fmin f env a b :=
  minMax_eq_spec f env false a b
theorem fmax_eq_spec (a b : Bits f) : fmax f env a b = Spec.fmax f env a b :=
  minMax_eq_spec f env true a b
theorem fminnm_eq_spec (a b : Bits f) : fminnm f env a b = Spec.fminnm f env a b :=
  minMax_eq_spec f env false _ _
theorem fmaxnm_eq_spec (a b : Bits f) : fmaxnm f env a b = Spec.fmaxnm f env a b :=
  minMax_eq_spec f env true _ _

theorem compare_eq_spec (signalNaNs : Bool) (a b : Bits f) :
    compare f env signalNaNs a b = Spec.compare f env signalNaNs a b := by
  unfold compare Spec.compare IEEEFloat.Spec.compare
  simp only [IEEEFloat.Ref.cmp_eq]

theorem fcmp_eq_spec (a b : Bits f) : fcmp f env a b = Spec.fcmp f env a b :=
  compare_eq_spec f env false a b
theorem fcmpe_eq_spec (a b : Bits f) : fcmpe f env a b = Spec.fcmpe f env a b :=
  compare_eq_spec f env true a b

theorem eq_eq_spec (a b : Bits f) : eq f env a b = Spec.eq f env a b := by
  rw [eq_fcmp, eq, fcmp_eq_spec]
theorem lt_eq_spec (a b : Bits f) : lt f env a b = Spec.lt f env a b := by
  rw [lt_fcmpe, lt, fcmpe_eq_spec]
theorem le_eq_spec (a b : Bits f) : le f env a b = Spec.le f env a b := by
  rw [le_fcmpe, le, fcmpe_eq_spec]
theorem unordered_eq_spec (a b : Bits f) : unordered f env a b = Spec.unordered f env a b := by
  rw [unordered_fcmp, unordered, fcmp_eq_spec]

theorem fcvt_eq_spec (src dst : Format) (a : Bits src) :
    fcvt env src dst a = Spec.fcvt env src dst a := (fcvt_eq_ref env src dst a).symm
theorem bfcvt_eq_spec (a : Bits Format.binary32) : bfcvt env a = Spec.bfcvt env a :=
  IEEEFloat.Ref.convert_eq _ _ _ _ a
theorem scvtf_eq_spec {w : Nat} (x : BitVec w) : scvtf f env x = Spec.scvtf f env x :=
  (scvtf_eq_ref env x).symm
theorem ucvtf_eq_spec {w : Nat} (x : BitVec w) : ucvtf f env x = Spec.ucvtf f env x :=
  IEEEFloat.Ref.ofInt_eq _ _ _ _
theorem toFixed_eq_spec (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    toFixed f env rm signed w a = Spec.toFixed f env rm signed w a :=
  (toFixed_eq_ref env rm signed w a).symm

theorem fcvtzs_eq_spec (w : Nat) (a : Bits f) : fcvtzs f env w a = Spec.fcvtzs f env w a :=
  toFixed_eq_spec f env _ _ w a
theorem fcvtzu_eq_spec (w : Nat) (a : Bits f) : fcvtzu f env w a = Spec.fcvtzu f env w a :=
  toFixed_eq_spec f env _ _ w a
theorem fcvtns_eq_spec (w : Nat) (a : Bits f) : fcvtns f env w a = Spec.fcvtns f env w a :=
  toFixed_eq_spec f env _ _ w a
theorem fcvtnu_eq_spec (w : Nat) (a : Bits f) : fcvtnu f env w a = Spec.fcvtnu f env w a :=
  toFixed_eq_spec f env _ _ w a
theorem fcvtas_eq_spec (w : Nat) (a : Bits f) : fcvtas f env w a = Spec.fcvtas f env w a :=
  toFixed_eq_spec f env _ _ w a
theorem fcvtau_eq_spec (w : Nat) (a : Bits f) : fcvtau f env w a = Spec.fcvtau f env w a :=
  toFixed_eq_spec f env _ _ w a
theorem fcvtms_eq_spec (w : Nat) (a : Bits f) : fcvtms f env w a = Spec.fcvtms f env w a :=
  toFixed_eq_spec f env _ _ w a
theorem fcvtmu_eq_spec (w : Nat) (a : Bits f) : fcvtmu f env w a = Spec.fcvtmu f env w a :=
  toFixed_eq_spec f env _ _ w a
theorem fcvtps_eq_spec (w : Nat) (a : Bits f) : fcvtps f env w a = Spec.fcvtps f env w a :=
  toFixed_eq_spec f env _ _ w a
theorem fcvtpu_eq_spec (w : Nat) (a : Bits f) : fcvtpu f env w a = Spec.fcvtpu f env w a :=
  toFixed_eq_spec f env _ _ w a


/-! ## As functions (for rewriting, `AArch64Float/Csimp.lean`) -/

theorem fadd_fn : @fadd = @Spec.fadd := by funext; exact fadd_eq_spec ..
theorem fsub_fn : @fsub = @Spec.fsub := by funext; exact fsub_eq_spec ..
theorem fmul_fn : @fmul = @Spec.fmul := by funext; exact fmul_eq_spec ..
theorem fdiv_fn : @fdiv = @Spec.fdiv := by funext; exact fdiv_eq_spec ..
theorem fsqrt_fn : @fsqrt = @Spec.fsqrt := by funext; exact fsqrt_eq_spec ..
theorem fneg_fn : @fneg = @Spec.fneg := by funext; exact fneg_eq_spec ..
theorem fabs_fn : @fabs = @Spec.fabs := by funext; exact fabs_eq_spec ..
theorem fnmul_fn : @fnmul = @Spec.fnmul := by funext; exact fnmul_eq_spec ..
theorem fmadd_fn : @fmadd = @Spec.fmadd := by funext; exact fmadd_eq_spec ..
theorem fmsub_fn : @fmsub = @Spec.fmsub := by funext; exact fmsub_eq_spec ..
theorem fnmadd_fn : @fnmadd = @Spec.fnmadd := by funext; exact fnmadd_eq_spec ..
theorem fnmsub_fn : @fnmsub = @Spec.fnmsub := by funext; exact fnmsub_eq_spec ..
theorem fmin_fn : @fmin = @Spec.fmin := by funext; exact fmin_eq_spec ..
theorem fmax_fn : @fmax = @Spec.fmax := by funext; exact fmax_eq_spec ..
theorem fminnm_fn : @fminnm = @Spec.fminnm := by funext; exact fminnm_eq_spec ..
theorem fmaxnm_fn : @fmaxnm = @Spec.fmaxnm := by funext; exact fmaxnm_eq_spec ..
theorem fcmp_fn : @fcmp = @Spec.fcmp := by funext; exact fcmp_eq_spec ..
theorem fcmpe_fn : @fcmpe = @Spec.fcmpe := by funext; exact fcmpe_eq_spec ..
theorem eq_fn : @eq = @Spec.eq := by funext; exact eq_eq_spec ..
theorem lt_fn : @lt = @Spec.lt := by funext; exact lt_eq_spec ..
theorem le_fn : @le = @Spec.le := by funext; exact le_eq_spec ..
theorem unordered_fn : @unordered = @Spec.unordered := by funext; exact unordered_eq_spec ..
theorem fcvt_fn : @fcvt = @Spec.fcvt := by funext; exact fcvt_eq_spec ..
theorem bfcvt_fn : @bfcvt = @Spec.bfcvt := by funext; exact bfcvt_eq_spec ..
theorem scvtf_fn : @scvtf = @Spec.scvtf := by funext; exact scvtf_eq_spec ..
theorem ucvtf_fn : @ucvtf = @Spec.ucvtf := by funext; exact ucvtf_eq_spec ..
theorem toFixed_fn : @toFixed = @Spec.toFixed := by funext; exact toFixed_eq_spec ..

end Ref

/-! ## Trapped exceptions -/

namespace Ref.EnvOps

open AArch64Float.EnvOps (flushes)

variable (impl : TrapImpl) (f : Format) (env : Env)

def fadd (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fadd f env a b)
def fsub (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fsub f env a b)
def fmul (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fmul f env a b)
def fdiv (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fdiv f env a b)
def fsqrt (a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fsqrt f env a)
def fnmul (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fnmul f env a b)
def fmadd (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fmadd f env n m a)
def fmsub (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fmsub f env n m a)
def fnmadd (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fnmadd f env n m a)
def fnmsub (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fnmsub f env n m a)
def fmin (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fmin f env a b)
def fmax (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fmax f env a b)
def fminnm (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fminnm f env a b)
def fmaxnm (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Ref.fmaxnm f env a b)
def fneg (a : Bits f) : Outcome (Bits f) := .ok (Ref.fneg f a) {}
def fabs (a : Bits f) : Outcome (Bits f) := .ok (Ref.fabs f a) {}
def fcmp (a b : Bits f) : Outcome (BitVec 4) := finish impl env false (Ref.fcmp f env a b)
def fcmpe (a b : Bits f) : Outcome (BitVec 4) := finish impl env false (Ref.fcmpe f env a b)
def fcvt (src dst : Format) (a : Bits src) : Outcome (Bits dst) :=
  finish impl env (flushes (fcvtPolicy env) dst) (Ref.fcvt env src dst a)
def bfcvt (a : Bits Format.binary32) : Outcome (Bits Format.bfloat16) :=
  finish impl env (flushes (aarch64Policy env) Format.bfloat16) (Ref.bfcvt env a)
def scvtf {w : Nat} (x : BitVec w) : Outcome (Bits f) := finish impl env false (Ref.scvtf f env x)
def ucvtf {w : Nat} (x : BitVec w) : Outcome (Bits f) := finish impl env false (Ref.ucvtf f env x)
def toFixed (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) : Outcome (BitVec w) :=
  finish impl env false (Ref.toFixed f env rm signed w a)

theorem fadd_eq (a b : Bits f) : fadd impl f env a b = AArch64Float.EnvOps.fadd impl f env a b := by
  simp only [fadd, AArch64Float.EnvOps.fadd, fadd_eq_spec]
theorem fsub_eq (a b : Bits f) : fsub impl f env a b = AArch64Float.EnvOps.fsub impl f env a b := by
  simp only [fsub, AArch64Float.EnvOps.fsub, fsub_eq_spec]
theorem fmul_eq (a b : Bits f) : fmul impl f env a b = AArch64Float.EnvOps.fmul impl f env a b := by
  simp only [fmul, AArch64Float.EnvOps.fmul, fmul_eq_spec]
theorem fdiv_eq (a b : Bits f) : fdiv impl f env a b = AArch64Float.EnvOps.fdiv impl f env a b := by
  simp only [fdiv, AArch64Float.EnvOps.fdiv, fdiv_eq_spec]
theorem fsqrt_eq (a : Bits f) : fsqrt impl f env a = AArch64Float.EnvOps.fsqrt impl f env a := by
  simp only [fsqrt, AArch64Float.EnvOps.fsqrt, fsqrt_eq_spec]
theorem fnmul_eq (a b : Bits f) : fnmul impl f env a b = AArch64Float.EnvOps.fnmul impl f env a b := by
  simp only [fnmul, AArch64Float.EnvOps.fnmul, fnmul_eq_spec]
theorem fmadd_eq (n m a : Bits f) :
    fmadd impl f env n m a = AArch64Float.EnvOps.fmadd impl f env n m a := by
  simp only [fmadd, AArch64Float.EnvOps.fmadd, fmadd_eq_spec]
theorem fmsub_eq (n m a : Bits f) :
    fmsub impl f env n m a = AArch64Float.EnvOps.fmsub impl f env n m a := by
  simp only [fmsub, AArch64Float.EnvOps.fmsub, fmsub_eq_spec]
theorem fnmadd_eq (n m a : Bits f) :
    fnmadd impl f env n m a = AArch64Float.EnvOps.fnmadd impl f env n m a := by
  simp only [fnmadd, AArch64Float.EnvOps.fnmadd, fnmadd_eq_spec]
theorem fnmsub_eq (n m a : Bits f) :
    fnmsub impl f env n m a = AArch64Float.EnvOps.fnmsub impl f env n m a := by
  simp only [fnmsub, AArch64Float.EnvOps.fnmsub, fnmsub_eq_spec]
theorem fmin_eq (a b : Bits f) : fmin impl f env a b = AArch64Float.EnvOps.fmin impl f env a b := by
  simp only [fmin, AArch64Float.EnvOps.fmin, fmin_eq_spec]
theorem fmax_eq (a b : Bits f) : fmax impl f env a b = AArch64Float.EnvOps.fmax impl f env a b := by
  simp only [fmax, AArch64Float.EnvOps.fmax, fmax_eq_spec]
theorem fminnm_eq (a b : Bits f) :
    fminnm impl f env a b = AArch64Float.EnvOps.fminnm impl f env a b := by
  simp only [fminnm, AArch64Float.EnvOps.fminnm, fminnm_eq_spec]
theorem fmaxnm_eq (a b : Bits f) :
    fmaxnm impl f env a b = AArch64Float.EnvOps.fmaxnm impl f env a b := by
  simp only [fmaxnm, AArch64Float.EnvOps.fmaxnm, fmaxnm_eq_spec]
theorem fneg_eq (a : Bits f) : fneg f a = AArch64Float.EnvOps.fneg f a := rfl
theorem fabs_eq (a : Bits f) : fabs f a = AArch64Float.EnvOps.fabs f a := rfl
theorem fcmp_eq (a b : Bits f) : fcmp impl f env a b = AArch64Float.EnvOps.fcmp impl f env a b := by
  simp only [fcmp, AArch64Float.EnvOps.fcmp, fcmp_eq_spec]
theorem fcmpe_eq (a b : Bits f) :
    fcmpe impl f env a b = AArch64Float.EnvOps.fcmpe impl f env a b := by
  simp only [fcmpe, AArch64Float.EnvOps.fcmpe, fcmpe_eq_spec]
theorem fcvt_eq (src dst : Format) (a : Bits src) :
    fcvt impl env src dst a = AArch64Float.EnvOps.fcvt impl env src dst a := by
  simp only [fcvt, AArch64Float.EnvOps.fcvt, fcvt_eq_spec]
theorem bfcvt_eq (a : Bits Format.binary32) :
    bfcvt impl env a = AArch64Float.EnvOps.bfcvt impl env a := by
  simp only [bfcvt, AArch64Float.EnvOps.bfcvt, bfcvt_eq_spec]
theorem scvtf_eq {w : Nat} (x : BitVec w) :
    scvtf impl f env x = AArch64Float.EnvOps.scvtf impl f env x := by
  simp only [scvtf, AArch64Float.EnvOps.scvtf, scvtf_eq_spec]
theorem ucvtf_eq {w : Nat} (x : BitVec w) :
    ucvtf impl f env x = AArch64Float.EnvOps.ucvtf impl f env x := by
  simp only [ucvtf, AArch64Float.EnvOps.ucvtf, ucvtf_eq_spec]
theorem toFixed_eq (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    toFixed impl f env rm signed w a = AArch64Float.EnvOps.toFixed impl f env rm signed w a := by
  simp only [toFixed, AArch64Float.EnvOps.toFixed, toFixed_eq_spec]


/-! ## As functions -/

theorem fadd_fn : @fadd = @AArch64Float.EnvOps.fadd := by funext; exact fadd_eq ..
theorem fsub_fn : @fsub = @AArch64Float.EnvOps.fsub := by funext; exact fsub_eq ..
theorem fmul_fn : @fmul = @AArch64Float.EnvOps.fmul := by funext; exact fmul_eq ..
theorem fdiv_fn : @fdiv = @AArch64Float.EnvOps.fdiv := by funext; exact fdiv_eq ..
theorem fsqrt_fn : @fsqrt = @AArch64Float.EnvOps.fsqrt := by funext; exact fsqrt_eq ..
theorem fnmul_fn : @fnmul = @AArch64Float.EnvOps.fnmul := by funext; exact fnmul_eq ..
theorem fmadd_fn : @fmadd = @AArch64Float.EnvOps.fmadd := by funext; exact fmadd_eq ..
theorem fmsub_fn : @fmsub = @AArch64Float.EnvOps.fmsub := by funext; exact fmsub_eq ..
theorem fnmadd_fn : @fnmadd = @AArch64Float.EnvOps.fnmadd := by funext; exact fnmadd_eq ..
theorem fnmsub_fn : @fnmsub = @AArch64Float.EnvOps.fnmsub := by funext; exact fnmsub_eq ..
theorem fmin_fn : @fmin = @AArch64Float.EnvOps.fmin := by funext; exact fmin_eq ..
theorem fmax_fn : @fmax = @AArch64Float.EnvOps.fmax := by funext; exact fmax_eq ..
theorem fminnm_fn : @fminnm = @AArch64Float.EnvOps.fminnm := by funext; exact fminnm_eq ..
theorem fmaxnm_fn : @fmaxnm = @AArch64Float.EnvOps.fmaxnm := by funext; exact fmaxnm_eq ..
theorem fneg_fn : @fneg = @AArch64Float.EnvOps.fneg := by funext; exact fneg_eq ..
theorem fabs_fn : @fabs = @AArch64Float.EnvOps.fabs := by funext; exact fabs_eq ..
theorem fcmp_fn : @fcmp = @AArch64Float.EnvOps.fcmp := by funext; exact fcmp_eq ..
theorem fcmpe_fn : @fcmpe = @AArch64Float.EnvOps.fcmpe := by funext; exact fcmpe_eq ..
theorem fcvt_fn : @fcvt = @AArch64Float.EnvOps.fcvt := by funext; exact fcvt_eq ..
theorem bfcvt_fn : @bfcvt = @AArch64Float.EnvOps.bfcvt := by funext; exact bfcvt_eq ..
theorem scvtf_fn : @scvtf = @AArch64Float.EnvOps.scvtf := by funext; exact scvtf_eq ..
theorem ucvtf_fn : @ucvtf = @AArch64Float.EnvOps.ucvtf := by funext; exact ucvtf_eq ..
theorem toFixed_fn : @toFixed = @AArch64Float.EnvOps.toFixed := by funext; exact toFixed_eq ..

end Ref.EnvOps

end AArch64Float
