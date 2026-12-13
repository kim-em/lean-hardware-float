/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Basic

@[expose] public section

/-!
# The FPCR and FPSR model

The A64 floating-point control register FPCR (Arm ARM, DDI 0487, the FPCR
register description) as modelled here:

| field | bits | meaning |
|---|---|---|
| `IOE DZE OFE UFE IXE` | 8–12 | trap enables: invalid, divide by zero, overflow, underflow, inexact |
| `IDE` | 15 | trap enable: input denormal |
| `FZ16` | 19 | flush half-precision subnormals to zero (inputs and outputs, no `IDC`) |
| `RMode` | 23:22 | rounding mode: `00` RN, `01` RP, `10` RM, `11` RZ |
| `FZ` | 24 | flush single and double subnormals to zero (`IDC` on inputs, `UFC` on outputs) |
| `DN` | 25 | default NaN: a NaN chosen by NaN processing becomes the default NaN |
| `AHP` | 26 | alternative half precision, in `fcvt` only |

`AH`, `FIZ` and `NEP` (bits 1, 0 and 2) are fixed at 0 and not represented;
`ofFPCR` ignores every bit outside `modelledMask`, and `ofFPCR?` rejects a
value that sets one.

The cumulative flags in FPSR are the six `IEEEFloat.Flags`, with the
denormal flag standing for `IDC`: `IOC` bit 0 (`invalid`), `DZC` 1
(`divByZero`), `OFC` 2 (`overflow`), `UFC` 3 (`underflow`), `IXC` 4
(`precision`), `IDC` 7 (`denormal`).  `fpsrOfFlags` and `flagsOfFPSR` give
that layout.
-/

namespace AArch64Float

open IEEEFloat

/-- `FPCR.RMode`. -/
inductive RMode where
  /-- Round to nearest, ties to even (`00`). -/
  | rn
  /-- Round toward plus infinity (`01`). -/
  | rp
  /-- Round toward minus infinity (`10`). -/
  | rm
  /-- Round toward zero (`11`). -/
  | rz
deriving DecidableEq, Repr, Inhabited

namespace RMode

/-- The IEEE rounding-direction attribute of an `RMode` setting. -/
def toMode : RMode → RoundingMode
  | rn => .nearestEven
  | rp => .up
  | rm => .down
  | rz => .towardZero

/-- The two-bit field value. -/
def toNat : RMode → Nat
  | rn => 0
  | rp => 1
  | rm => 2
  | rz => 3

/-- The setting of a two-bit field value (only the low two bits are read). -/
def ofBits (n : Nat) : RMode :=
  match n % 4 with
  | 0 => rn
  | 1 => rp
  | 2 => rm
  | _ => rz

theorem ofBits_toNat (r : RMode) : ofBits r.toNat = r := by cases r <;> rfl

end RMode

/-- The modelled FPCR: the A64 floating-point environment (`AH = FIZ = NEP =
0`).  Every field defaults to 0. -/
structure Env where
  rmode : RMode := .rn
  /-- Flush-to-zero for single and double precision. -/
  fz : Bool := false
  /-- Flush-to-zero for half precision. -/
  fz16 : Bool := false
  /-- Default-NaN mode. -/
  dn : Bool := false
  /-- Alternative half precision (conversions only). -/
  ahp : Bool := false
  /-- Trap enables. -/
  ioe : Bool := false
  dze : Bool := false
  ofe : Bool := false
  ufe : Bool := false
  ixe : Bool := false
  ide : Bool := false
deriving DecidableEq, Repr, Inhabited

namespace Env

/-- The default environment: FPCR = 0 (round to nearest even, no flushing,
NaN propagation, IEEE half precision, no traps). -/
def default : Env := {}

/-- The rounding mode selected by `RMode`. -/
def mode (env : Env) : RoundingMode := env.rmode.toMode

/-- The trap enables, as a set of flags (`IDE` is the denormal flag). -/
def traps (env : Env) : Flags :=
  { invalid := env.ioe, denormal := env.ide, divByZero := env.dze, overflow := env.ofe,
    underflow := env.ufe, precision := env.ixe }

/-- The FPCR bits this model represents. -/
def modelledMask : BitVec 64 := 0x07C89F00

/-- Read the modelled fields of an FPCR value; every other bit is ignored. -/
def ofFPCR (x : BitVec 64) : Env where
  rmode := RMode.ofBits (x.toNat / 2 ^ 22)
  fz := x.getLsbD 24
  fz16 := x.getLsbD 19
  dn := x.getLsbD 25
  ahp := x.getLsbD 26
  ioe := x.getLsbD 8
  dze := x.getLsbD 9
  ofe := x.getLsbD 10
  ufe := x.getLsbD 11
  ixe := x.getLsbD 12
  ide := x.getLsbD 15

/-- Read an FPCR value; `none` if it sets a bit the model does not represent
(in particular `AH`, `FIZ` or `NEP`). -/
def ofFPCR? (x : BitVec 64) : Option Env :=
  if x &&& ~~~modelledMask = 0 then some (ofFPCR x) else none

/-- The bit of a flag at position `k`. -/
def bit (b : Bool) (k : Nat) : Nat := if b then 2 ^ k else 0

/-- The FPCR value of an environment (all other bits 0). -/
def toFPCR (env : Env) : BitVec 64 :=
  BitVec.ofNat 64 (env.rmode.toNat * 2 ^ 22 + bit env.fz 24 + bit env.fz16 19 + bit env.dn 25 +
    bit env.ahp 26 + bit env.ioe 8 + bit env.dze 9 + bit env.ofe 10 + bit env.ufe 11 +
    bit env.ixe 12 + bit env.ide 15)

end Env

/-! ## FPSR -/

/-- The FPSR cumulative-flag bits of a set of flags. -/
def fpsrOfFlags (fl : Flags) : BitVec 64 :=
  BitVec.ofNat 64 (Env.bit fl.invalid 0 + Env.bit fl.divByZero 1 + Env.bit fl.overflow 2 +
    Env.bit fl.underflow 3 + Env.bit fl.precision 4 + Env.bit fl.denormal 7)

/-- The cumulative flags of an FPSR value (other bits, such as `QC` and
`NZCV`, are ignored). -/
def flagsOfFPSR (x : BitVec 64) : Flags :=
  { invalid := x.getLsbD 0, divByZero := x.getLsbD 1, overflow := x.getLsbD 2,
    underflow := x.getLsbD 3, precision := x.getLsbD 4, denormal := x.getLsbD 7 }

/-- `IOC DZC OFC UFC IXC IDC` as FPSR bits. -/
def IOC : Nat := 0x01
def DZC : Nat := 0x02
def OFC : Nat := 0x04
def UFC : Nat := 0x08
def IXC : Nat := 0x10
def IDC : Nat := 0x80

end AArch64Float
