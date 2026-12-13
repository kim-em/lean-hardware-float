/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import X86FloatTest.ModuleRuntime

/-!
# Runtime dispatch of a downstream module's API calls

Each wrapper of `X86FloatTest.ModuleRuntime` (a `module` importing only
`X86Float`) is checked against the reference implementation on random
inputs, and timed: `fastCalls` wrapper calls must run at least `minRatio`
times as fast as the reference implementation of the same operation,
timed in the same run on the same inputs.  The fast implementation is about
15 to 20 times as fast as the reference implementation, which is itself
2 to 3 times as fast as the specification, so a wrapper that fell back to
either fails.  (A wrapper whose `@[csimp]` target were not available to
compiled code would already fail to compile.)
-/

namespace X86FloatTest.RuntimeCheck

open X86Float X86FloatTest.ModuleRuntime

def fastCalls : Nat := 100000
def refCalls : Nat := 10000
def minRatio : Float := 5

/-- Random bit patterns (a 64-bit LCG, high bits). -/
def inputs (n : Nat) (seed : UInt64) : Array (UInt64 × UInt64 × UInt64) := Id.run do
  let mut s := seed
  let mut out := #[]
  for _ in [0:n] do
    let mut v : Array UInt64 := #[]
    for _ in [0:3] do
      s := s * 6364136223846793005 + 1442695040888963407
      let hi := s
      s := s * 6364136223846793005 + 1442695040888963407
      v := v.push ((hi &&& (0xFFFFFFFF00000000 : UInt64)) ||| (s >>> (32 : UInt64)))
    out := out.push (v[0]!, v[1]!, v[2]!)
  return out

/-- Calls per second of `op` over `n` calls, cycling through `xs`. -/
def rate (n : Nat) (xs : Array (UInt64 × UInt64 × UInt64))
    (op : UInt64 → UInt64 → UInt64 → UInt64) : IO Float := do
  let t0 ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for i in [0:n] do
    let (a, b, c) := xs[i % xs.size]!
    acc := acc ^^^ op a b c
  let t1 ← IO.monoNanosNow
  -- keep `acc` live
  if acc == 0x0123456789ABCDEF then IO.println ""
  return n.toFloat / ((t1 - t0).toFloat / 1e9)

structure Case where
  name : String
  wrapper : UInt64 → UInt64 → UInt64 → UInt64
  ref : UInt64 → UInt64 → UInt64 → UInt64

def b64 (x : UInt64) : BitVec 64 := x.toBitVec
def b32 (x : UInt64) : BitVec 32 := x.toUInt32.toBitVec
def u64 (r : BitVec 64) : UInt64 := UInt64.ofBitVec r
def u32 (r : BitVec 32) : UInt64 := (UInt32.ofBitVec r).toUInt64

def outcomeBits : Outcome (BitVec 64) → UInt64
  | .ok r fl => u64 r ^^^ (fl.toNat.toUInt64 <<< 1)
  | .fault fl => fl.toNat.toUInt64

def cases : List Case := [
  ⟨"F64.add", fun a b _ => u64 (add64 (b64 a) (b64 b)),
    fun a b _ => u64 (Ref.add Format.binary64 .nearestEven (b64 a) (b64 b)).1⟩,
  ⟨"F64.addEnv Env.default", fun a b _ => outcomeBits (addEnv64 (b64 a) (b64 b)),
    fun a b _ => let r := Ref.add Format.binary64 .nearestEven (b64 a) (b64 b)
                 outcomeBits (.ok r.1 r.2)⟩,
  ⟨"F64.fma", fun a b c => u64 (fma64 (b64 a) (b64 b) (b64 c)),
    fun a b c => u64 (Ref.fma Format.binary64 .nearestEven (b64 a) (b64 b) (b64 c)).1⟩,
  ⟨"F32.sqrt", fun a _ _ => u32 (sqrt32 (b32 a)),
    fun a _ _ => u32 (Ref.sqrt Format.binary32 .nearestEven (b32 a)).1⟩,
  ⟨"C.Double.add", fun a b _ => u64 (cAdd64 (b64 a) (b64 b)),
    fun a b _ => u64 (Ref.add Format.binary64 .nearestEven (b64 a) (b64 b)).1⟩,
  ⟨"C.Double.fmin", fun a b _ => u64 (cFmin64 (b64 a) (b64 b)),
    -- `fmin` of two non-NaN operands is `min` (the result check skips NaNs)
    fun a b _ => u64 (Ref.min Format.binary64 (b64 a) (b64 b)).1⟩
]

/-- Returns (checks, failures). -/
def check : IO (Nat × Nat) := do
  let xs := inputs 4096 0x5EED
  let mut checked := 0
  let mut failures := 0
  IO.println "compiled calls from a downstream module"
  for c in cases do
    -- results agree with Ref (for `fmin`, on non-NaN operands only)
    let mut bad := 0
    for (a, b, d) in xs do
      let nan := F64.isNaN (b64 a) || F64.isNaN (b64 b)
      if c.name == "C.Double.fmin" && nan then continue
      if c.wrapper a b d != c.ref a b d then bad := bad + 1
    checked := checked + 1
    if bad != 0 then
      failures := failures + 1
      IO.println s!"FAIL {c.name}: {bad} results differ from Ref"
    -- speed: warm up, then time
    let _ ← rate 1000 xs c.wrapper
    let _ ← rate 100 xs c.ref
    let fast ← rate fastCalls xs c.wrapper
    let ref ← rate refCalls xs c.ref
    let ratio := fast / ref
    checked := checked + 1
    let ok := ratio ≥ minRatio
    if !ok then failures := failures + 1
    IO.println s!"  {if ok then "ok  " else "FAIL"} {c.name}: {fast.toUInt64} calls/s, Ref {ref.toUInt64} calls/s, ratio {(ratio * 10).round.toUInt64 / 10} (need {minRatio.toUInt64})"
  return (checked, failures)

end X86FloatTest.RuntimeCheck
