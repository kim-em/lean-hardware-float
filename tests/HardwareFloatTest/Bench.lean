import X86Float
import HardwareFloatTest.Rng
import HardwareFloatTest.SpecModel
import HardwareFloatTest.Gen

open IEEEFloat

/-! Throughput benchmark of the implementations (ops per second). -/
namespace HardwareFloatTest
open X86Float

def benchOp (name : String) (n : Nat) (inputs : Array (UInt64 × UInt64 × UInt64))
    (op : UInt64 → UInt64 → UInt64 → UInt64) : IO Float := do
  let t0 ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for i in [0:n] do
    let (a, b, c) := inputs[i % inputs.size]!
    acc := acc ^^^ op a b c
  let t1 ← IO.monoNanosNow
  let secs := (t1 - t0).toFloat / 1e9
  let rate := n.toFloat / secs
  IO.println s!"{name}: {rate.round} ops/s (checksum {acc})"
  return rate

def randInputs (k : Kind) (n : Nat) (seed : UInt64) : Array (UInt64 × UInt64 × UInt64) := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:n] do
    let (a, g1) := randOperand k g
    let (b, g2) := randOperand k g1
    let (c, g3) := randOperand k g2
    g := g3
    out := out.push (a, b, c)
  return out

end HardwareFloatTest
