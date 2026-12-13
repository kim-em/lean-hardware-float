/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Generic
public import AArch64Float.Env

@[expose] public section

/-!
# The AArch64 policy

`aarch64Policy env` is the `IEEEFloat.Policy` of the A64 scalar
floating-point instructions under the modelled FPCR `env` (`AH = FIZ = NEP
= 0`), following the Arm ARM (DDI 0487) pseudocode:

* **NaN rules** (`FPProcessNaNs`, `FPProcessNaNs3`, `FPProcessNaN`): a
  signalling NaN operand first, in operand order, then a quiet one; the
  chosen NaN is quieted (sign and payload kept), or replaced by the default
  NaN under `DN`.  Invalid iff the chosen NaN, and so some operand, is
  signalling.  The fused order is `Va, Vn, Vm`: the generic `fma x y z`
  computes `x * y + z` = `Vn * Vm + Va`, so `nan3 x y z` searches `[z, x, y]`;
* **the default NaN** (`FPDefaultNaN`): sign 0, quiet bit set, payload 0;
* **`0 × ∞ + qNaN`** (`FPMulAdd`): the default NaN with invalid
  (`fmaZeroInfQNaN = true`);
* **tininess before rounding**, and no denormal-operand flag (A64 `IDC` is
  raised by input flushing only);
* **input flushing** (`FPUnpackBase`): under `FZ` a single, double (or any
  non-half) subnormal operand becomes a zero of its sign, raising `IDC` (the
  denormal flag); under `FZ16` a half subnormal does, raising nothing;
* **output flushing** (`FPRoundBase`): under `FZ` (`FZ16` for half) a
  nonzero result that is tiny before rounding becomes a zero of its sign,
  raising `UFC` only;
* **exact tiny underflow** when `UFE` is set (`FPRoundBase` signals underflow
  when tiny and inexact *or* `UFE = 1`);
* **AHP** through the conversion hook (`ahpHook`; `FPConvert`,
  `FPUnpackCV`, `FPRoundCV`);
* **float to integer** (`FPToFixed`): a NaN gives 0, any other input whose
  rounded integer is out of range saturates to the bound on its side; both
  raise invalid.

Half precision is recognised as the format `Format.binary16`; every other
format (single, double, bfloat16, the tiny test formats) follows `FZ`.
-/

namespace AArch64Float

open IEEEFloat

variable {f : Format}

/-- The A64 default NaN (`FPDefaultNaN`): sign 0, quiet bit, payload 0. -/
def defaultNaN (f : Format) : Bits f := encode (Value.nan false (Value.quietBit f))

/-- `FPProcessNaN` of a chosen NaN: quieted, or the default NaN under `DN`. -/
def processNaN (dn : Bool) (a : Bits f) : Bits f := bif dn then defaultNaN f else Bits.quiet a

/-- NaN selection (`FPProcessNaNs`): the first signalling NaN of `ops`, else
the first quiet NaN, processed; invalid iff it is signalling. -/
def selectNaN (dn : Bool) (ops : List (Bits f)) : Option (Bits f × Flags) :=
  match ops.find? Bits.isSNaN with
  | some n => some (processNaN dn n, { invalid := true })
  | none =>
    match ops.find? Bits.isNaN with
    | some n => some (processNaN dn n, {})
    | none => none

/-- `FPConvertNaN`, or the default NaN under `DN`: the sign is kept, the
fraction is shifted to the destination width (widening appends zeros,
narrowing drops the low bits) and the quiet bit is set.  Invalid iff the
source is signalling (also under `DN`). -/
def convertNaN (dn : Bool) (src dst : Format) (a : Bits src) : Bits dst × Flags :=
  let m := a.frac
  let m' := if src.fracBits ≤ dst.fracBits then m * 2 ^ (dst.fracBits - src.fracBits)
    else m / 2 ^ (src.fracBits - dst.fracBits)
  (bif dn then defaultNaN dst else encode (.nan a.sign (m' ||| Value.quietBit dst)),
    { invalid := a.isSNaN })

/-- The A64 NaN rules under default-NaN mode `dn`. -/
def nanRules (dn : Bool) : NaNRules where
  nan1 a := selectNaN dn [a]
  nan2 a b := selectNaN dn [a, b]
  nan3 x y z := selectNaN dn [z, x, y]
  defaultNaN := defaultNaN
  convert := convertNaN dn

/-- Input flushing (`FPUnpackBase`): `FZ16` for half (no flag), `FZ` for
every other format (`IDC`). -/
def flushInput (env : Env) (f : Format) : Option Flags :=
  if f = Format.binary16 then (bif env.fz16 then some {} else none)
  else bif env.fz then some { denormal := true } else none

/-- Output flushing (`FPRoundBase`): `FZ16` for half, `FZ` otherwise; the
flush raises `UFC` only. -/
def flushOutput (env : Env) (f : Format) : Option Flags :=
  if f = Format.binary16 then (bif env.fz16 then some { underflow := true } else none)
  else bif env.fz then some { underflow := true } else none

/-- The saturated `w`-bit result of `FPToFixed` for a NaN (0) or an input
whose rounded integer is out of range (the bound on its side), with invalid. -/
def saturate (signed : Bool) (w : Nat) (a : Bits f) : BitVec w × Flags :=
  let r : BitVec w :=
    if a.isNaN then 0
    else if a.sign then (bif signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
    else (bif signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w)
  (r, { invalid := true })

/-- The AArch64 policy without its conversion hook. -/
def basePolicy (env : Env) : Policy where
  nan := nanRules env.dn
  fmaZeroInfQNaN := true
  tininess := .beforeRounding
  denormalOperand := false
  flushInput := flushInput env
  flushOutput := flushOutput env
  exactTinyUnderflow := env.ufe
  convertHook := fun _ _ _ _ => none
  intInvalid := saturate

/-! ## Alternative half precision -/

/-- The format used to round to AHP in its normal range: precision 11 and a
6-bit exponent (bias 31), so that the AHP binade `[2^16, 2^17)` is normal
and no value of a source format other than binary64 overflows in it. -/
def ahpRoundFmt : Format := ⟨6, 11⟩

/-- `±(2^15 - 1)`, the AHP largest magnitude `sign : Ones(15)`. -/
def ahpMax (s : Bool) : Nat := (bif s then 0x8000 else 0) + 0x7FFF

/-- Conversion of a non-half value to AHP (`FPConvert` with `AHP = 1`,
`FPRoundCV`): the source is unpacked with `FZ` (raising `IDC`); a NaN, quiet
or signalling, gives the zero of its sign with invalid (also under `DN`);
an infinity gives `sign : Ones(15)` with invalid; a finite value is rounded
in mode `rm`, where a result of biased exponent 32 or more (`2^17` in
magnitude) gives `sign : Ones(15)` with invalid and no inexact, exponent
field 31 being an ordinary binade; tininess and underflow are as for IEEE
half, without `FZ16` flushing.  The result is returned as a `dst` pattern
(the caller has `dst = binary16`). -/
def toAHP (env : Env) (rm : RoundingMode) (src dst : Format) (a : Bits src) : Bits dst × Flags :=
  let P := basePolicy { env with fz16 := false }
  let out (n : Nat) : Bits dst := BitVec.ofNat dst.width n
  P.unpack1 a fun a =>
  match decode a with
  | .nan s _ => (out (bif s then 0x8000 else 0), { invalid := true })
  | .inf s => (out (ahpMax s), { invalid := true })
  | x =>
    if x.isZero then (out (bif x.sign then 0x8000 else 0), {})
    else
      let q := x.rat
      if (if q < 0 then -q else q) < (2 : Rat) ^ Format.binary16.emin then
        let r := P.finite Format.binary16 rm q x.sign
        (out r.1.toNat, r.2)
      else
        match roundWith .beforeRounding ahpRoundFmt rm q with
        | (.finite s be m, fl) =>
          if 48 ≤ be then (out (ahpMax s), { invalid := true })
          else (out (Bits.ofFields (f := Format.binary16) s (be - 16) m).toNat, fl)
        | (v, _) => (out (ahpMax v.sign), { invalid := true })

/-- Conversion of an AHP half `a` whose exponent field is 31, with sign `s` and fraction `m` (a finite
`±2^16 · (1 + m/2^10)` under AHP) to `dst`: exact. -/
def fromAHPTop (env : Env) (rm : RoundingMode) (dst : Format) (s : Bool) (m : Nat) :
    Bits dst × Flags :=
  let q : Rat := Value.signRat s * (2 : Rat) ^ 16 * (1 + (m : Rat) / 2 ^ 10)
  (basePolicy { env with fz16 := false }).finite dst rm q s

/-- The AHP conversion hook: conversions to half use `toAHP`; a half source
with exponent field 31 is finite (`fromAHPTop`); every other conversion is
the generic one.  The rounding mode is the one the conversion is performed
in (the core's `convertHook rm`; `fcvt` passes the FPCR mode). -/
def ahpHook (env : Env) (rm : RoundingMode) (src dst : Format) (a : Bits src) :
    Option (Bits dst × Flags) :=
  if dst = Format.binary16 ∧ src ≠ Format.binary16 then some (toAHP env rm src dst a)
  else if src = Format.binary16 ∧ dst ≠ Format.binary16 ∧ a.bexp = 31 then
    some (fromAHPTop env rm dst a.sign a.frac)
  else none

/-- **The AArch64 policy** under FPCR `env`. -/
def aarch64Policy (env : Env) : Policy :=
  { basePolicy env with
    convertHook := fun rm src dst a => bif env.ahp then ahpHook env rm src dst a else none }

/-- The policy of `fcvt` (`FPUnpackCV`, `FPRoundCV`): `FZ16` is ignored. -/
def fcvtPolicy (env : Env) : Policy := aarch64Policy { env with fz16 := false }

end AArch64Float
