/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

/-!
# An independent oracle for A64 `bfcvt`

`bfcvt Hd, Sn` (`FEAT_BF16`) is `FPConvertBF(op, FPCR)` of the Arm ARM
(DDI 0487), with `FPCR.AH = 0`: `FPUnpack` of the single-precision operand,
then a NaN (`FPConvertNaN`, or `FPDefaultNaN` under `DN`; invalid for a
signalling NaN), an infinity or a zero of the operand's sign, or else
`FPRoundBF`, which is `FPRoundBase` with `isbfloat16 = TRUE` (`N = 32`,
`minimum_exp = -126`, `E = 8`, `F = 7`), and the top 16 bits of the
single-precision result.

This file restates that pseudocode on the bit patterns, step by step, in
plain natural-number arithmetic.  It imports nothing from the library (not
even `IEEEFloat`): it is the oracle that the exhaustive `bfcvt` tests
(`HardwareFloatTest.A64BFCvt`) compare the library against.  It reads the
FPCR fields `RMode` (bits 23:22), `FZ` (24), `DN` (25) and the trap
enables (`IOE` 8, `UFE` 11, `OFE` 10, `IXE` 12, `IDE` 15; `DZE` 9 is
never raised by `bfcvt`).  It reads neither `FZ16` (19) nor `AHP` (26):
`FPConvertBF` has `N = 32`, where neither applies.

The exceptions are recorded in the order the pseudocode raises them
(`FPProcessException`: input denormal in `FPUnpack`, invalid, then
underflow, overflow, inexact in `FPRoundBase`), with the underflow of an
output flush (`FPSR.UFC` set directly, never trapped) kept apart.
-/

namespace HardwareFloatTest.A64.BFOracle

/-- FPSR cumulative-flag bits. -/
def IOC : Nat := 0x01
def OFC : Nat := 0x04
def UFC : Nat := 0x08
def IXC : Nat := 0x10
def IDC : Nat := 0x80

/-- The trap-enable bit of an FPSR cumulative flag (`IOE` = `IOC` << 8, …). -/
def enableBit (flag : Nat) : Nat := flag * 0x100

/-- The outcome of one `bfcvt` under `FPCR` (traps taken as the library's
default implementation choices would: the first enabled exception in
pseudocode order is reported, the destination is unwritten, and the
untrapped flags raised are written). -/
inductive Out where
  /-- Completed: the bfloat16 result and the FPSR flags raised. -/
  | ok (r : Nat) (fpsr : Nat)
  /-- A trap reporting the exception `cause` (an FPSR flag bit), with the
  untrapped flags `fpsr` written. -/
  | trap (cause : Nat) (fpsr : Nat)
deriving DecidableEq, Repr, Inhabited

/-- The untrapped result, the exceptions raised in order, and the flags set
without an exception (an output flush's `UFC`). -/
structure Raw where
  r : Nat
  excs : List Nat
  direct : Nat

/-- The number of binary digits of `m > 0`. -/
def bitLen (m : Nat) : Nat := Nat.log2 m + 1

/-- `FPRoundBase(sign · m · 2^e0)` for bfloat16 in the single-precision
container, returning the top 16 bits; `m > 0`. -/
def roundBF (rmode : Nat) (fz ufe : Bool) (sign : Bool) (m : Nat) (e0 : Int) : Raw := Id.run do
  let minimumExp : Int := -126
  let E : Nat := 8
  let F : Nat := 7
  let s : Nat := if sign then 0x8000 else 0
  -- mantissa in [1, 2): value = (m / 2^(bitLen m - 1)) · 2^exponent
  let exponent : Int := e0 + ((bitLen m : Int) - 1)
  -- flush to zero before rounding (FPCR.FZ, N = 32)
  if fz && exponent < minimumExp then
    return { r := s, excs := [], direct := UFC }
  let biasedExp0 : Int := max ((exponent - minimumExp) + 1) 0
  -- the unit of the last place: 2^(exponent - F) normally, 2^(minimum_exp - F)
  -- when biased_exp = 0 (the mantissa is denormalised)
  let ulpExp : Int := if biasedExp0 == 0 then minimumExp - F else exponent - F
  -- int_mant = RoundDown(value / ulp), error = value / ulp - int_mant, as
  -- the remainder `rem` over the denominator `den` (value / ulp = m · 2^sh)
  let sh : Int := e0 - ulpExp
  let (intMant, rem, den) : Nat × Nat × Nat :=
    if sh ≥ 0 then (m * 2 ^ sh.toNat, 0, 1)
    else (m / 2 ^ (-sh).toNat, m % 2 ^ (-sh).toNat, 2 ^ (-sh).toNat)
  let mut excs : List Nat := []
  if biasedExp0 == 0 && (rem != 0 || ufe) then excs := excs ++ [UFC]
  let (roundUp, overflowToInf) : Bool × Bool :=
    match rmode with
    | 0 => (2 * rem > den || (2 * rem == den && intMant % 2 == 1), true)
    | 1 => (rem != 0 && !sign, !sign)
    | 2 => (rem != 0 && sign, sign)
    | _ => (false, false)
  let mut intMant := intMant
  let mut biasedExp := biasedExp0.toNat
  if roundUp then
    intMant := intMant + 1
    if intMant == 2 ^ F then biasedExp := 1
    if intMant == 2 ^ (F + 1) then
      biasedExp := biasedExp + 1
      intMant := intMant / 2
  let mut inexact := rem != 0
  let mut r := 0
  if biasedExp ≥ 2 ^ E - 1 then
    -- FPInfinity / FPMaxNormal of single precision, top 16 bits
    r := s + (if overflowToInf then 0x7F80 else 0x7F7F)
    excs := excs ++ [OFC]
    inexact := true
  else
    r := s + biasedExp * 2 ^ F + intMant % 2 ^ F
  if inexact then excs := excs ++ [IXC]
  return { r, excs, direct := 0 }

/-- `FPConvertBF(op, FPCR)` without the trap logic. -/
def raw (fpcr : Nat) (op : Nat) : Raw :=
  let rmode := fpcr / 0x400000 % 4
  let fz := fpcr / 0x1000000 % 2 == 1
  let dn := fpcr / 0x2000000 % 2 == 1
  let ufe := fpcr / 0x800 % 2 == 1
  let op : Nat := op % 2 ^ 32
  let sign : Bool := op / 2 ^ 31 == 1
  let exp8 : Nat := op / 2 ^ 23 % 2 ^ 8
  let frac : Nat := op % 2 ^ 23
  let s : Nat := if sign then 0x8000 else 0
  -- FPUnpack (N = 32)
  if exp8 == 0 then
    if frac == 0 then { r := s, excs := [], direct := 0 }
    else if fz then { r := s, excs := [IDC], direct := 0 }   -- flushed: FPZero, IDC
    else roundBF rmode fz ufe sign frac (-149)
  else if exp8 == 255 then
    if frac == 0 then { r := s + 0x7F80, excs := [], direct := 0 }
    else
      let snan := frac / 2 ^ 22 == 0
      -- FPConvertNaN(op, 32) = sign : Ones(8) : '1' : frac<21:0>; top 16 bits
      let r := if dn then 0x7FC0 else op / 2 ^ 16 ||| 0x0040
      { r, excs := if snan then [IOC] else [], direct := 0 }
  else roundBF rmode fz ufe sign (frac + 2 ^ 23) (Int.ofNat exp8 - 150)

/-- The outcome under `FPCR` (the trap enables included). -/
def eval (fpcr : Nat) (op : Nat) : Out :=
  let x := raw fpcr op
  let raised := x.excs.foldl (· ||| ·) 0
  let enabled := x.excs.filter fun e => fpcr / enableBit e % 2 == 1
  match enabled with
  | [] => .ok x.r (raised ||| x.direct)
  | cause :: _ =>
    let trapped := enabled.foldl (· ||| ·) 0
    .trap cause ((raised - (raised &&& trapped)) ||| x.direct)

end HardwareFloatTest.A64.BFOracle
