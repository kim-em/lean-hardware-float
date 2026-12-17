/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.Spike58

/-!
# Spike: nanoseconds per call, `BitVec 64` API against a `UInt64` structure

The method of `bench nativens`: inputs built before timing, an odd number of
passes, a checksum.  Three callers per operation: the current `BitVec 64`
API (`bv`), the structure prototype (`d`), and a caller holding `UInt64`
that uses a native `UInt64` subset where one exists and otherwise converts
to `BitVec 64` (`a`).
-/

open IEEEFloat X86Float

namespace Spike58Bench

def gen (neg : Bool) (n : Nat) : Array (UInt64 × UInt64 × UInt64) := Id.run do
  let mut s : UInt64 := 0x9E3779B97F4A7C15
  let mut out : Array UInt64 := #[]
  for _ in [0:3 * n] do
    s := s * 6364136223846793005 + 1442695040888963407
    let x : UInt64 :=
      (((if neg then 1 else 0) : UInt64) <<< 63) ||| (((1011 : UInt64) + ((s >>> 58) % 24)) <<< 52) |||
        ((s >>> 6) &&& 0xFFFFFFFFFFFFF)
    out := out.push x
  return (Array.range n).map fun i => (out[3 * i]!, out[3 * i + 1]!, out[3 * i + 2]!)

@[specialize] def loop {α : Type} (reps : Nat) (inputs : Array (α × α × α))
    (op : α → α → α → UInt64) : IO (Float × UInt64) := do
  let t0 ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for _ in [0:reps] do
    for (a, b, c) in inputs do
      acc := acc ^^^ op a b c
  let t1 ← IO.monoNanosNow
  return ((t1 - t0).toFloat / (reps * inputs.size).toFloat, acc)

@[inline] def rd (r : BitVec 64) : UInt64 :=
  if System.Platform.numBits = 64 then (USize.ofNat r.toNat).toUInt64 else r.toNat.toUInt64
@[inline] def rd32 (r : BitVec 32) : UInt64 := r.toNat.toUInt64
@[inline] def fl (f : Flags) : UInt64 := (Flags.toNat f).toUInt64 <<< 40
@[inline] def cm (c : Spec.Cmp × Flags) : UInt64 := (X86Float.Spec.Cmp.rflags c.1).toUInt64 ^^^ fl c.2
@[inline] def oi (o : Option Int64) : UInt64 := match o with | some x => x.toUInt64 | none => 0x55

/-- `UInt64.toBitVec`, kept out of line so that the `BitVec` is built. -/
@[noinline] def mk (a : UInt64) : BitVec 64 := a.toBitVec
@[noinline] def floorBV (a _ _ : BitVec 64) : BitVec 64 := a
@[noinline] def floorD (a _ _ : Spike58.F64) : Spike58.F64 := a
@[noinline] def floorU (a _ _ : UInt64) : UInt64 := a

@[specialize] def row {α : Type} (reps : Nat) (name : String) (inputs : Array (α × α × α))
    (op : α → α → α → UInt64) : IO Unit := do
  let (t, ck) ← loop reps inputs op
  IO.println s!"{name}|{t}|{ck}"

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 2000000
  let reps := (n / 4096) ||| 1
  let rm := RoundingMode.nearestEven
  for neg in [false, true] do
    let sg := if neg then "neg" else "pos"
    let iu := gen neg 4096
    let ib := iu.map fun (a, b, c) => (a.toBitVec, b.toBitVec, c.toBitVec)
    let id := iu.map fun (a, b, c) => ((⟨a⟩ : Spike58.F64), (⟨b⟩ : Spike58.F64), (⟨c⟩ : Spike58.F64))
    row reps s!"floor bv {sg}" ib fun a b c => rd (floorBV a b c)
    row reps s!"floor d {sg}" id fun a b c => (floorD a b c).bits
    row reps s!"floor a {sg}" iu fun a b c => floorU a b c
    row reps s!"read toNat.toUInt64 {sg}" ib fun a b _ => a.toNat.toUInt64 ^^^ b.toNat.toUInt64
    row reps s!"read toU64 {sg}" ib fun a b _ => IEEEFloat.Fast.toU64 a ^^^ IEEEFloat.Fast.toU64 b
    row reps s!"make toBitVec {sg}" iu fun a b _ => rd (mk a) ^^^ rd (mk b)
    row reps s!"add bv {sg}" ib fun a b _ => rd (F64.add a b)
    row reps s!"add d {sg}" id fun a b _ => (Spike58.F64.add a b).bits
    row reps s!"add a {sg}" iu fun a b _ => Spike58.U.add a b
    row reps s!"addWith bv {sg}" ib fun a b _ => let r := F64.addWith rm a b; rd r.1 ^^^ fl r.2
    row reps s!"addWith d {sg}" id fun a b _ => let r := Spike58.F64.addWith rm a b; r.1.bits ^^^ fl r.2
    row reps s!"addWith a {sg}" iu fun a b _ =>
      let r := F64.addWith rm a.toBitVec b.toBitVec; UInt64.ofBitVec r.1 ^^^ fl r.2
    row reps s!"ucomi bv {sg}" ib fun a b _ => cm (F64.ucomi a b)
    row reps s!"ucomi d {sg}" id fun a b _ => cm (Spike58.F64.ucomi a b)
    row reps s!"ucomi a {sg}" iu fun a b _ => cm (F64.ucomi a.toBitVec b.toBitVec)
    row reps s!"cvtt32With bv {sg}" ib fun a _ _ => let r := F64.cvtt32With a; rd32 r.1 ^^^ fl r.2
    row reps s!"cvtt32With d {sg}" id fun a _ _ => let r := Spike58.F64.cvtt32With a; rd32 r.1 ^^^ fl r.2
    row reps s!"cvtt32With a {sg}" iu fun a _ _ => let r := F64.cvtt32With a.toBitVec; rd32 r.1 ^^^ fl r.2
    row reps s!"cvtt64With bv {sg}" ib fun a _ _ => let r := F64.cvtt64With a; rd r.1 ^^^ fl r.2
    row reps s!"cvtt64With d {sg}" id fun a _ _ => let r := Spike58.F64.cvtt64With a; r.1 ^^^ fl r.2
    row reps s!"cvtt64With a {sg}" iu fun a _ _ =>
      let r := F64.cvtt64With a.toBitVec; UInt64.ofBitVec r.1 ^^^ fl r.2
    row reps s!"toInt64? bv {sg}" ib fun a _ _ => oi (F64.toInt64? a)
    row reps s!"toInt64? d {sg}" id fun a _ _ => oi (Spike58.F64.toInt64? a)
    row reps s!"toInt64? a {sg}" iu fun a _ _ => oi (F64.toInt64? a.toBitVec)

end Spike58Bench

def main (args : List String) : IO Unit := Spike58Bench.main args
