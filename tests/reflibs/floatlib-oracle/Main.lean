/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE (in the repository root).

Oracle driver around lean-dojo/FloatLib (MIT, Copyright (c) 2026 FloatLib),
used only as a test oracle.  This file contains no code from that project:
it only calls its public binary-interchange arithmetic
(`FloatLib.Floats.Formats.BinaryInterchange.Model.add` and friends, with
`(status := true)`).

Protocol: as tests/reflibs/softfloat-oracle/Main.lean (see tests/ORACLES.md).
Only the six arithmetic operations (of `f16`, `f32`, `f64`) are supported;
every other op answers `unsupported`.  The `a64.` prefix is accepted and
ignored: this library has a single behaviour (tininess after rounding,
invalid for `0 × ∞ + qNaN`), so the A64 cross-check does not compare its
underflow flag.
-/
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime

open FloatLib.Floats.Formats.BinaryInterchange

def F16 : FloatFormat := FloatFormat.ieee 5 10
def F32 : FloatFormat := FloatFormat.ieee 8 23
def F64 : FloatFormat := FloatFormat.ieee 11 52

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

def flagBits (f : FloatLib.Numerics.IEEEStatus) : Nat :=
  (if f.invalid then 0x01 else 0) + (if f.divideByZero then 0x04 else 0) +
  (if f.overflow then 0x08 else 0) + (if f.underflow then 0x10 else 0) +
  (if f.inexact then 0x20 else 0)

def rm? : String → Option Model.IEEERoundingMode
  | "rne" => some .nearest
  | "rdn" => some .down
  | "rup" => some .up
  | "rtz" => some .towardZero
  | _ => none

def out {fmt : FloatFormat} (o : Model.IEEEOutcome fmt) : Nat × Nat :=
  (o.value.toNatBits, flagBits o.status)

def evalF (fmt : FloatFormat) (op : String) (m : Model.IEEERoundingMode) (a b c : Nat) :
    Option (Nat × Nat) :=
  let x : Model fmt := Model.ofNatBits a
  let y : Model fmt := Model.ofNatBits b
  let z : Model fmt := Model.ofNatBits c
  match op with
  | "add" => some (out (Model.add x y (mode := m) (status := true)))
  | "sub" => some (out (Model.sub x y (mode := m) (status := true)))
  | "mul" => some (out (Model.mul x y (mode := m) (status := true)))
  | "div" => some (out (Model.div x y (mode := m) (status := true)))
  | "sqrt" => some (out (Model.sqrt x (mode := m) (status := true)))
  | "fma" => some (out (Model.fma x y z (mode := m) (status := true)))
  | _ => none

def eval (op : String) (m : Model.IEEERoundingMode) (x : Array Nat) : Option (Nat × Nat) :=
  let (a, b, c) := (x.getD 0 0, x.getD 1 0, x.getD 2 0)
  let op := if op.startsWith "a64." then (op.drop 4).toString else op
  match op.splitOn "." with
  | ["f16", o] => evalF F16 o m a b c
  | ["f32", o] => evalF F32 o m a b c
  | ["f64", o] => evalF F64 o m a b c
  | _ => none

def handle (line : String) : String :=
  match line.trimAscii.toString.splitOn " " |>.filter (· ≠ "") with
  | op :: rm :: args =>
    match rm? rm, args.mapM ofHex? with
    | some rm, some xs =>
      match eval op rm xs.toArray with
      | some (r, f) => s!"{toHex r} {toHex f}"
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
