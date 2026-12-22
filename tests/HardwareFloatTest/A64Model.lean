/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float

open IEEEFloat

/-!
# The A64 specification as a model of the hardware driver's commands

`A64.model op fpcr a b c fpsrIn` gives what `tests/hw/a64` (`a64float-hw`)
should reply to the command `<op> <fpcr> <a> <b> <c> <fpsr_in>`, according
to `AArch64Float.EnvOps` (with the default `TrapImpl`): the whole 64-bit
destination (an `H` or `S` result zero-extended, a `W` result
zero-extended, `NZCV` as a 4-bit value) and the whole FPSR afterwards, or a
trap.  Op names are the driver's (`tests/hw/a64/README.md`, *Op names*).
-/

namespace HardwareFloatTest.A64

open IEEEFloat AArch64Float

/-- A modelled reply. -/
inductive Reply where
  /-- `R <result> <fpsr>` -/
  | ok (result : Nat) (fpsr : Nat)
  /-- A trapped exception, reporting `reported`, with the whole FPSR
  `fpsr` afterwards (`fpsr_in` and the flags the outcome writes); the
  destination is unchanged. -/
  | trap (reported : Flags) (fpsr : Nat)
deriving BEq, Inhabited

def Reply.render : Reply → String
  | .ok r s => s!"R {String.ofList (Nat.toDigits 16 r)} {String.ofList (Nat.toDigits 16 s)}"
  | .trap fl s => s!"F (reported {String.ofList (Nat.toDigits 16 (fpsrOfFlags fl).toNat)}) \
      {String.ofList (Nat.toDigits 16 s)}"

def fmtOf? : String → Option Format
  | "h" => some Format.binary16
  | "s" => some Format.binary32
  | "d" => some Format.binary64
  | _ => none

def ofOutcome {α : Type} (toNat : α → Nat) (fpsrIn : Nat) : Outcome α → Reply
  | .ok r fl => .ok (toNat r) (fpsrIn ||| (fpsrOfFlags fl).toNat)
  | .trap rep fl => .trap rep (fpsrIn ||| (fpsrOfFlags fl).toNat)

def bv (f : Format) (n : Nat) : Bits f := BitVec.ofNat f.width n

/-- A rounding-to-integral mnemonic (Arm ARM C7.2, FRINT*): its rounding
direction (`none`: FPCR.RMode), whether it raises IXC, and the integer width
of `frint32*`/`frint64*` (`none`: no range limit). -/
def frintKind? : String → Option (Option RoundingMode × Bool × Option Nat)
  | "frintn" => some (some .nearestEven, false, none)
  | "frinta" => some (some .nearestAway, false, none)
  | "frintp" => some (some .up, false, none)
  | "frintm" => some (some .down, false, none)
  | "frintz" => some (some .towardZero, false, none)
  | "frinti" => some (none, false, none)
  | "frintx" => some (none, true, none)
  | "frint32z" => some (some .towardZero, false, some 32)
  | "frint32x" => some (none, true, some 32)
  | "frint64z" => some (some .towardZero, false, some 64)
  | "frint64x" => some (none, true, some 64)
  | _ => none

/-- The model; `none` for an op name it does not know.  `impl`: the
trapped-exception implementation choices (default: the `TrapImpl` default). -/
def model (op : String) (fpcr a b c fpsrIn : Nat) (impl : TrapImpl := {}) : Option Reply := do
  let env := Env.ofFPCR (BitVec.ofNat 64 fpcr)
  match op.splitOn "_" with
  | [mn, p] =>
    if mn == "fcvt" then
      -- fcvt_<src>2<dst>
      match p.toList with
      | [s, '2', d] =>
        let src ← fmtOf? s.toString
        let dst ← fmtOf? d.toString
        return ofOutcome BitVec.toNat fpsrIn (EnvOps.fcvt impl env src dst (bv src a))
      | _ => none
    else if mn == "scvtf" || mn == "ucvtf" then
      match p.toList with
      | [r, '2', d] =>
        let dst ← fmtOf? d.toString
        let w ← if r == 'w' then some 32 else if r == 'x' then some 64 else none
        let x := BitVec.ofNat w a
        return ofOutcome BitVec.toNat fpsrIn
          (if mn == "scvtf" then EnvOps.scvtf impl dst env x else EnvOps.ucvtf impl dst env x)
      | _ => none
    else if mn.startsWith "fcvt" && mn.length == 6 then
      -- fcvt<k><s|u>_<h|s|d>2<w|x>
      match p.toList with
      | [s, '2', r] =>
        let src ← fmtOf? s.toString
        let w ← if r == 'w' then some 32 else if r == 'x' then some 64 else none
        let rm ← match mn.toList[4]? with
          | some 'z' => some RoundingMode.towardZero | some 'n' => some .nearestEven
          | some 'a' => some .nearestAway | some 'm' => some .down | some 'p' => some .up
          | _ => none
        let signed ← match mn.toList[5]? with
          | some 's' => some true | some 'u' => some false | _ => none
        return ofOutcome BitVec.toNat fpsrIn (EnvOps.toFixed impl src env rm signed w (bv src a))
      | _ => none
    else if mn == "fcmp" || mn == "fcmpe" then
      let f ← fmtOf? p
      return ofOutcome BitVec.toNat fpsrIn
        (if mn == "fcmp" then EnvOps.fcmp impl f env (bv f a) (bv f b)
         else EnvOps.fcmpe impl f env (bv f a) (bv f b))
    else if let some (rm, exact, n) := frintKind? mn then
      let f ← fmtOf? p
      let rm := rm.getD env.mode
      return ofOutcome BitVec.toNat fpsrIn <| match n with
        | none => EnvOps.frint impl f env rm exact (bv f a)
        | some n => EnvOps.frintN impl f env rm exact n (bv f a)
    else
      let f ← fmtOf? p
      let x := bv f a
      let y := bv f b
      let z := bv f c
      let o : Outcome (Bits f) ← match mn with
        | "fadd" => some (EnvOps.fadd impl f env x y)
        | "fsub" => some (EnvOps.fsub impl f env x y)
        | "fmul" => some (EnvOps.fmul impl f env x y)
        | "fdiv" => some (EnvOps.fdiv impl f env x y)
        | "fnmul" => some (EnvOps.fnmul impl f env x y)
        | "fsqrt" => some (EnvOps.fsqrt impl f env x)
        | "fmadd" => some (EnvOps.fmadd impl f env x y z)
        | "fmsub" => some (EnvOps.fmsub impl f env x y z)
        | "fnmadd" => some (EnvOps.fnmadd impl f env x y z)
        | "fnmsub" => some (EnvOps.fnmsub impl f env x y z)
        | "fneg" => some (EnvOps.fneg f x)
        | "fabs" => some (EnvOps.fabs f x)
        | "fmin" => some (EnvOps.fmin impl f env x y)
        | "fmax" => some (EnvOps.fmax impl f env x y)
        | "fminnm" => some (EnvOps.fminnm impl f env x y)
        | "fmaxnm" => some (EnvOps.fmaxnm impl f env x y)
        | _ => none
      return ofOutcome BitVec.toNat fpsrIn o
  | ["bfcvt"] => return ofOutcome BitVec.toNat fpsrIn (EnvOps.bfcvt impl env (bv _ a))
  | _ => none

end HardwareFloatTest.A64
