/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE (in the repository root).

Oracle driver around kaznak/softfloat-lean-code (`softfloat-core-operators`,
Apache-2.0, Copyright (c) 2026 Kazutaka Nakamura), used only as a test
oracle.  This file contains no code from that project: it only calls its
public API (`SoftFloat.softfloat`, `SoftFloat.Specialization`).

Protocol (see tests/ORACLES.md): each input line is

    <op> <rm> <a> [<b> [<c>]]

with operands as hex bit patterns and `rm` one of `rne rdn rup rtz` (and
`rna`, ties away, for `cvti`).  An op prefixed `a64.` is evaluated with the
AArch64 specialization (`a64ish`) instead of the x86 one.  Each
output line is `<result-hex> <flags-hex>`, or `unsupported`.  The flags use
the MXCSR bit layout: IE 0x01, ZE 0x04, OE 0x08, UE 0x10, PE 0x20 (this
library has no denormal-operand flag, so DE 0x02 is never reported).
-/
import SoftFloat.Core.Operators

open SoftFloat

/-- A specialization with the x86 SSE choices that affect the compared
outcomes: tininess after rounding, and no invalid for `0 × ∞ + qNaN`
(Intel SDM Vol. 1 §14.5.2, Table 14-17: invalid only for a signalling
addend).  NaN results and
out-of-range integer results are not used by the cross-check, so their
choices here are arbitrary (default NaN, integer indefinite). -/
def x86ish : Specialization where
  propagateNaN _ dst _ := dst.pack false dst.expMax (2 ^ (dst.fracBits - 1))
  setPayloadSign _ _ _ := false
  fusedMultiplyAddZeroInfinityQuietNaNInvalid := false
  tininess := .afterRounding
  intOutOfRange _ _ _ _ w _ := 2 ^ (w - 1)
  totalOrderNaN _ _ _ := false
  admissiblePayload _ _ _ := true
  minNumMaxNumOfEqual _ _ x _ := x
  scaleBOfNaNExponent fmt _ _ _ := (fmt.pack false fmt.expMax (2 ^ (fmt.fracBits - 1)), {})

def ops : Ops := softfloat x86ish

/-- A specialization with the AArch64 choices (`FPCR.AH = 0`) that affect
the compared outcomes: tininess before rounding, and invalid for
`0 × ∞ + qNaN` (Arm ARM `FPMulAdd`: invalid for `0 × ∞` whatever the
addend).  NaN and out-of-range integer results are not compared, so the
other choices are those of `x86ish`. -/
def a64ish : Specialization :=
  { x86ish with
    fusedMultiplyAddZeroInfinityQuietNaNInvalid := true
    tininess := .beforeRounding }

def opsA64 : Ops := softfloat a64ish

def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def ofHex? (s : String) : Option Nat :=
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  if s.isEmpty then none else
  s.foldl (fun acc c => acc.bind fun a => (hexVal? c).map (a * 16 + ·)) (some 0)

def toHex (n : Nat) : String :=
  if n == 0 then "0" else String.ofList (Nat.toDigits 16 n)

def flagBits (f : StatusFlags) : Nat :=
  (if f.invalidOperation then 0x01 else 0) + (if f.divideByZero then 0x04 else 0) +
  (if f.overflow then 0x08 else 0) + (if f.underflow then 0x10 else 0) +
  (if f.inexact then 0x20 else 0)

def rm? : String → Option RoundingDirection
  | "rne" => some .roundTiesToEven
  | "rdn" => some .roundTowardNegative
  | "rup" => some .roundTowardPositive
  | "rtz" => some .roundTowardZero
  | "rna" => some .roundTiesToAway
  | _ => none

def fmt? : String → Option Format
  | "f16" => some .binary16
  | "f32" => some .binary32
  | "f64" => some .binary64
  | _ => none

/-- Two's-complement integer of width `w`. -/
def sint (w a : Nat) : Int := if a % 2 ^ w ≥ 2 ^ (w - 1) then (a % 2 ^ w : Int) - 2 ^ w else a % 2 ^ w

def eval (ops : Ops) (op : String) (rm : RoundingDirection) (x : Array Nat) :
    Option (Nat × StatusFlags) :=
  let a := x.getD 0 0
  let b := x.getD 1 0
  let c := x.getD 2 0
  match op.splitOn "." with
  | [f, "add"] => (fmt? f).map fun f => ops.addition f f f rm a b
  | [f, "sub"] => (fmt? f).map fun f => ops.subtraction f f f rm a b
  | [f, "mul"] => (fmt? f).map fun f => ops.multiplication f f f rm a b
  | [f, "div"] => (fmt? f).map fun f => ops.division f f f rm a b
  | [f, "sqrt"] => (fmt? f).map fun f => ops.squareRoot f f rm a
  | [f, "fma"] => (fmt? f).map fun f => ops.fusedMultiplyAdd f f f f rm a b c
  | ["cvt", s, d] =>
    match s, fmt? s, fmt? d with
    | _, some s, some d => some (ops.convertFormat s d rm a)
    | "i32", none, some d => some (ops.convertFromInt d rm (sint 32 a))
    | "i64", none, some d => some (ops.convertFromInt d rm (sint 64 a))
    | "u32", none, some d => some (ops.convertFromInt d rm ((a % 2 ^ 32 : Nat) : Int))
    | "u64", none, some d => some (ops.convertFromInt d rm ((a % 2 ^ 64 : Nat) : Int))
    | _, _, _ => none
  -- Truncating conversion to a signed integer; `exact := true` so that the
  -- inexact flag is reported, as `cvtts*2si` does.
  | ["cvtt", s, "i32"] => (fmt? s).map fun f => ops.convertToInteger f .roundTowardZero true true 32 a
  | ["cvtt", s, "i64"] => (fmt? s).map fun f => ops.convertToInteger f .roundTowardZero true true 64 a
  -- Conversion to a signed (`i`) or unsigned (`u`) integer in the rounding
  -- direction `rm`, inexact reported.
  | ["cvti", s, d] =>
    let w? : Option (Bool × Nat) := match d with
      | "i32" => some (true, 32) | "i64" => some (true, 64)
      | "u32" => some (false, 32) | "u64" => some (false, 64) | _ => none
    match fmt? s, w? with
    | some f, some (sg, w) => some (ops.convertToInteger f rm true sg w a)
    | _, _ => none
  | _ => none

def handle (line : String) : String :=
  match line.trimAscii.toString.splitOn " " |>.filter (· ≠ "") with
  | op :: rm :: args =>
    match rm? rm, args.mapM ofHex? with
    | some rm, some xs =>
      let (o, op) := if op.startsWith "a64." then (opsA64, (op.drop 4).toString) else (ops, op)
      match eval o op rm xs.toArray with
      | some (r, f) => s!"{toHex r} {toHex (flagBits f)}"
      | none => "unsupported"
    | _, _ => "unsupported"
  | _ => "unsupported"

partial def loop (i : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let line ← i.getLine
  if line.isEmpty then return
  if line.trimAscii.isEmpty then loop i o else
  o.putStrLn (handle line)
  loop i o

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
