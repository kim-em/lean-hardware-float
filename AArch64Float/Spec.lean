/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Policy

@[expose] public section

/-!
# Specification of the A64 scalar floating-point instructions

Each instruction is specified generically in the format `f` (H, S and D
are `binary16`, `binary32` and `binary64`) under the modelled FPCR `env`,
returning the result bits and the FPSR cumulative flags it raises
(`IOC DZC OFC UFC IXC IDC`; `IDC` is `Flags.denormal`), with every trap
enable ignored (`AArch64Float.EnvOps` adds trapped exceptions).  The
arithmetic instructions are the core's generic operations at
`aarch64Policy env`, in the FPCR rounding mode:

* `fadd fsub fmul fdiv fsqrt`: `FPAdd`, `FPSub`, `FPMul`, `FPDiv`, `FPSqrt`;
* `fnmul`: `FPNeg (FPMul a b)`, the product rounded, then negated (so a NaN
  result has its sign flipped after NaN processing, even under `DN`);
* `fmadd n m a` is `Va + Vn · Vm` (`FPMulAdd`, NaN order `Va, Vn, Vm`), and
  the sign changes come first, before NaN selection: `fmsub` negates `Vn`,
  `fnmadd` negates `Va` and `Vn`, `fnmsub` negates `Va`;
* `fneg fabs`: the sign bit only, no flags, for every operand (NaNs too,
  under `DN` too);
* `fmin fmax` (`FPMin`, `FPMax`): unpack (flush), NaN processing; otherwise
  the smaller (larger) value, with `−0 < +0`, through rounding (so an exact
  tiny result raises underflow under `UFE`); `fminnm fmaxnm`
  (`FPMinNum`, `FPMaxNum`): a lone quiet NaN is replaced by `+∞` (`−∞`),
  then `fmin` (`fmax`);
* `fcmp fcmpe` (`FPCompare`): the `NZCV` flags of the unpacked (flushed)
  operands, less `1000`, equal `0110`, greater `0010`, unordered `0011`;
  `fcmp` raises invalid only for a signalling NaN, `fcmpe` for any NaN;
* `fcvt` (`FPConvert`) at `fcvtPolicy env` (`FZ16` ignored), with `AHP`
  through the policy's conversion hook; `bfcvt` (`FPConvertBF`) is the
  conversion from single to bfloat16 at `aarch64Policy env`;
* `scvtf ucvtf` (`FixedToFP`): the integer rounded once in the FPCR mode;
* `fcvtzs …` (`FPToFixed`): unpack (flush: `FZ` with `IDC` for non-half,
  `FZ16` without for half), round to an integer in the *instruction's*
  mode, range-check the rounded integer, saturate (a NaN gives 0), invalid
  when saturated, otherwise inexact when the rounding changed the value.
-/

namespace AArch64Float

open IEEEFloat

namespace Spec
open IEEEFloat.Spec

variable (f : Format) (env : Env)

/-! ## Arithmetic -/

/-- `fadd`: `a + b`. -/
def fadd (a b : Bits f) : Bits f × Flags := IEEEFloat.Spec.add (aarch64Policy env) f env.mode a b
/-- `fsub`: `a - b`. -/
def fsub (a b : Bits f) : Bits f × Flags := IEEEFloat.Spec.sub (aarch64Policy env) f env.mode a b
/-- `fmul`: `a * b`. -/
def fmul (a b : Bits f) : Bits f × Flags := IEEEFloat.Spec.mul (aarch64Policy env) f env.mode a b
/-- `fdiv`: `a / b`. -/
def fdiv (a b : Bits f) : Bits f × Flags := IEEEFloat.Spec.div (aarch64Policy env) f env.mode a b
/-- `fsqrt`. -/
def fsqrt (a : Bits f) : Bits f × Flags := IEEEFloat.Spec.sqrt (aarch64Policy env) f env.mode a

/-- `fneg`: flip the sign bit (`FPNeg` with `AH = 0`); no flags. -/
def fneg (a : Bits f) : Bits f := IEEEFloat.Spec.neg f a
/-- `fabs`: clear the sign bit (`FPAbs` with `AH = 0`); no flags. -/
def fabs (a : Bits f) : Bits f := IEEEFloat.Spec.abs f a

/-- `fnmul`: `-(a * b)`, rounded, then negated. -/
def fnmul (a b : Bits f) : Bits f × Flags :=
  let r := fmul f env a b
  (fneg f r.1, r.2)

/-- `fmadd`: `Va + Vn · Vm` with a single rounding (operands `n m a` are
`Vn Vm Va`). -/
def fmadd (n m a : Bits f) : Bits f × Flags := IEEEFloat.Spec.fma (aarch64Policy env) f env.mode n m a
/-- `fmsub`: `Va - Vn · Vm` (`Vn` negated first). -/
def fmsub (n m a : Bits f) : Bits f × Flags := fmadd f env (fneg f n) m a
/-- `fnmadd`: `-Va - Vn · Vm` (`Va` and `Vn` negated first). -/
def fnmadd (n m a : Bits f) : Bits f × Flags := fmadd f env (fneg f n) m (fneg f a)
/-- `fnmsub`: `-Va + Vn · Vm` (`Va` negated first). -/
def fnmsub (n m a : Bits f) : Bits f × Flags := fmadd f env n m (fneg f a)

/-! ## min and max -/

/-- `FPMin` (`max = false`) and `FPMax` (`max = true`) after unpacking and
NaN processing, of non-NaN operands: the smaller (larger) value, with
`−0 < +0` (a zero result has sign `s₁ ∨ s₂` for min, `s₁ ∧ s₂` for max), an
infinity as is, any other value through rounding. -/
def minMaxCore (max : Bool) (a b : Bits f) : Bits f × Flags :=
  let P := aarch64Policy env
  let c := IEEEFloat.Spec.cmp f a b
  let r := if (bif max then c == .gt else c == .lt) then a else b
  let x := decode r
  if x.isInf then (r, {})
  else if x.isZero then
    (IEEEFloat.Spec.zero f (bif max then a.sign && b.sign else a.sign || b.sign), {})
  else P.finite f env.mode x.rat x.sign

/-- `FPMin`/`FPMax`: unpack, NaN processing, `minMaxCore`. -/
def minMax (max : Bool) (a b : Bits f) : Bits f × Flags :=
  let P := aarch64Policy env
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none => minMaxCore f env max a b

/-- `fmin`. -/
def fmin (a b : Bits f) : Bits f × Flags := minMax f env false a b
/-- `fmax`. -/
def fmax (a b : Bits f) : Bits f × Flags := minMax f env true a b

/-- `FPMinNum`/`FPMaxNum`: a lone quiet NaN (the other operand is not a quiet
NaN) becomes `+∞` for min, `−∞` for max; then `FPMin`/`FPMax`. -/
def minMaxNum (max : Bool) (a b : Bits f) : Bits f × Flags :=
  let a' := if a.isQNaN && !b.isQNaN then IEEEFloat.Spec.inf f max else a
  let b' := if !a.isQNaN && b.isQNaN then IEEEFloat.Spec.inf f max else b
  minMax f env max a' b'

/-- `fminnm`. -/
def fminnm (a b : Bits f) : Bits f × Flags := minMaxNum f env false a b
/-- `fmaxnm`. -/
def fmaxnm (a b : Bits f) : Bits f × Flags := minMaxNum f env true a b

/-! ## Comparisons -/

/-- The `NZCV` flags of a comparison result (`N = 8, Z = 4, C = 2, V = 1`). -/
def nzcv : IEEEFloat.Spec.Cmp → BitVec 4
  | .lt => 0b1000
  | .eq => 0b0110
  | .gt => 0b0010
  | .unordered => 0b0011

/-- `FPCompare` with `signalNaNs`: the core comparison under the A64 policy
(`IEEEFloat.Spec.compare`: operands unpacked with `FZ`/`FZ16`, invalid for a
signalling NaN or, if `signalNaNs`, any NaN; A64 has no denormal-operand
flag), as NZCV. -/
def compare (signalNaNs : Bool) (a b : Bits f) : BitVec 4 × Flags :=
  let r := IEEEFloat.Spec.compare (aarch64Policy env) f signalNaNs a b
  (nzcv r.1, r.2)

/-- `fcmp`: invalid only for a signalling NaN. -/
def fcmp (a b : Bits f) : BitVec 4 × Flags := compare f env false a b
/-- `fcmpe`: invalid for any NaN. -/
def fcmpe (a b : Bits f) : BitVec 4 × Flags := compare f env true a b

/-- IEEE `compareQuietEqual` (the core `eq`; flags as `fcmp`). -/
def eq (a b : Bits f) : Bool × Flags := IEEEFloat.Spec.eq (aarch64Policy env) f a b
/-- IEEE `compareSignalingLess` (the core `lt`; flags as `fcmpe`). -/
def lt (a b : Bits f) : Bool × Flags := IEEEFloat.Spec.lt (aarch64Policy env) f a b
/-- IEEE `compareSignalingLessEqual` (the core `le`; flags as `fcmpe`). -/
def le (a b : Bits f) : Bool × Flags := IEEEFloat.Spec.le (aarch64Policy env) f a b
/-- IEEE `compareQuietUnordered` (the core `unordered`; flags as `fcmp`). -/
def unordered (a b : Bits f) : Bool × Flags := IEEEFloat.Spec.unordered (aarch64Policy env) f a b

/-! ## Conversions -/

/-- `fcvt` from `src` to `dst` (`FPConvert`): `FZ16` is ignored on both
sides; `FZ` flushes a single or double source (`IDC`) and result (`UFC`);
NaNs by the NaN rules (`DN`), `AHP` by the conversion hook. -/
def fcvt (src dst : Format) (a : Bits src) : Bits dst × Flags :=
  IEEEFloat.Spec.convert (fcvtPolicy env) env.mode src dst a

/-- `bfcvt` (`FPConvertBF`): single to bfloat16, rounded in the FPCR mode,
with `FZ` for input and output flushing and `DN` for NaNs. -/
def bfcvt (a : Bits Format.binary32) : Bits Format.bfloat16 × Flags :=
  IEEEFloat.Spec.convert (aarch64Policy env) env.mode Format.binary32 Format.bfloat16 a

/-- `scvtf` from a `w`-bit register (`W`: 32, `X`: 64): the signed integer
rounded to `f`. -/
def scvtf {w : Nat} (x : BitVec w) : Bits f × Flags :=
  IEEEFloat.Spec.ofInt (aarch64Policy env) f env.mode x.toInt

/-- `ucvtf` from a `w`-bit register: the unsigned integer rounded to `f`. -/
def ucvtf {w : Nat} (x : BitVec w) : Bits f × Flags :=
  IEEEFloat.Spec.ofInt (aarch64Policy env) f env.mode (x.toNat : Int)

/-- `FPToFixed` (zero fraction bits) to a `w`-bit integer, `signed` or not,
rounding in mode `rm`. -/
def toFixed (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) : BitVec w × Flags :=
  IEEEFloat.Spec.toInt (aarch64Policy env) f rm signed w a

/-- `fcvtzs`: toward zero, signed. -/
def fcvtzs (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .towardZero true w a
/-- `fcvtzu`: toward zero, unsigned. -/
def fcvtzu (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .towardZero false w a
/-- `fcvtns`: to nearest, ties to even, signed. -/
def fcvtns (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .nearestEven true w a
/-- `fcvtnu`: to nearest, ties to even, unsigned. -/
def fcvtnu (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .nearestEven false w a
/-- `fcvtas`: to nearest, ties away from zero, signed. -/
def fcvtas (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .nearestAway true w a
/-- `fcvtau`: to nearest, ties away from zero, unsigned. -/
def fcvtau (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .nearestAway false w a
/-- `fcvtms`: toward minus infinity, signed. -/
def fcvtms (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .down true w a
/-- `fcvtmu`: toward minus infinity, unsigned. -/
def fcvtmu (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .down false w a
/-- `fcvtps`: toward plus infinity, signed. -/
def fcvtps (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .up true w a
/-- `fcvtpu`: toward plus infinity, unsigned. -/
def fcvtpu (w : Nat) (a : Bits f) : BitVec w × Flags := toFixed f env .up false w a

end Spec

end AArch64Float
