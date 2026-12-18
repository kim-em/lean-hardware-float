/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import HardwareFloatTest.ModuleRuntime
import HardwareFloatTest.ModuleRuntimeCore
import HardwareFloatTest.ModuleRuntimeBounded

open IEEEFloat

/-!
# Runtime dispatch of a downstream module's API calls

Each wrapper of `HardwareFloatTest.ModuleRuntime` (a `module` importing only
`X86Float`) is checked against the reference implementation on random
inputs, and timed: `fastCalls` wrapper calls must run at least `minRatio`
times as fast as the reference implementation of the same operation,
timed in the same run on the same inputs.  The fast implementation is about
15 to 20 times as fast as the reference implementation, which is itself
2 to 3 times as fast as the specification, so a wrapper that fell back to
either fails.  (A wrapper whose `@[csimp]` target were not available to
compiled code would already fail to compile.)

Literal conversion (`checkLiterals`) is checked on written exponents far
outside every format's range, through `HardwareFloatTest.ModuleRuntimeCore` (a
`module` importing only `IEEEFloat`) and `HardwareFloatTest.ModuleRuntime`: each
call must return infinity or zero with the right flags in under
`litLimitNs`.  The unbounded specification builds `10^|e|` (about 9 ms for
`1e1000000`, and it grows faster than linearly), the bounded path a few
microseconds.  The `@[csimp]` routing of `ofDecimal` and `CLiteral.toBits`
through the Clinger fast path is checked by `HardwareFloatTest/LiteralCsimpCheck.lean`.
A 300000-digit significand goes through `Literal.parseToBits` from
`ModuleRuntimeCore` and from `HardwareFloatTest.ModuleRuntimeBounded` (a
`module` importing only `IEEEFloat.Literal.Bounded`), each under
`longLimitNs`.
-/

namespace HardwareFloatTest.RuntimeCheck

open X86Float HardwareFloatTest.ModuleRuntime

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
def v64 (x : UInt64) : F64 := ⟨x⟩
def v32 (x : UInt64) : F32 := ⟨x.toUInt32⟩

def outcomeBits : Outcome (BitVec 64) → UInt64
  | .ok r fl => u64 r ^^^ ((IEEEFloat.Flags.toNat fl).toUInt64 <<< 1)
  | .fault fl => (IEEEFloat.Flags.toNat fl).toUInt64

def outcomeBitsF : Outcome F64 → UInt64
  | .ok r fl => r.bits ^^^ ((IEEEFloat.Flags.toNat fl).toUInt64 <<< 1)
  | .fault fl => (IEEEFloat.Flags.toNat fl).toUInt64

def cases : List Case := [
  ⟨"F64.add", fun a b _ => (add64 (v64 a) (v64 b)).bits,
    fun a b _ => u64 (Ref.add x86Policy Format.binary64 .nearestEven (b64 a) (b64 b)).1⟩,
  ⟨"F64.addEnv Env.default", fun a b _ => outcomeBitsF (addEnv64 (v64 a) (v64 b)),
    fun a b _ => let r := Ref.add x86Policy Format.binary64 .nearestEven (b64 a) (b64 b)
                 outcomeBits (.ok r.1 r.2)⟩,
  ⟨"F64.fma", fun a b c => (fma64 (v64 a) (v64 b) (v64 c)).bits,
    fun a b c => u64 (Ref.fma x86Policy Format.binary64 .nearestEven (b64 a) (b64 b) (b64 c)).1⟩,
  ⟨"F32.sqrt", fun a _ _ => (sqrt32 (v32 a)).bits.toUInt64,
    fun a _ _ => u32 (Ref.sqrt x86Policy Format.binary32 .nearestEven (b32 a)).1⟩,
  ⟨"C.Double.add", fun a b _ => (cAdd64 (v64 a) (v64 b)).bits,
    fun a b _ => u64 (Ref.add x86Policy Format.binary64 .nearestEven (b64 a) (b64 b)).1⟩,
  ⟨"C.Double.fmin", fun a b _ => (cFmin64 (v64 a) (v64 b)).bits,
    -- `fmin` of two non-NaN operands is `min` (the result check skips NaNs)
    fun a b _ => u64 (SSE.min Format.binary64 (b64 a) (b64 b)).1⟩
]

def litLimitNs : Nat := 2000000
/-- The limit for the 300000-digit significand (linear in the length). -/
def longLimitNs : Nat := 50000000

/-- Best-of-five time, in nanoseconds, of `run salt`, and its result.  `salt`
is 1, read from the clock inside the timed region so that the call can
neither be hoisted out of it nor shared between iterations. -/
def timeBest {α} (run : Nat → α) : IO (Nat × α) := do
  let mut best := 0
  let mut r := run 1
  for i in [0:5] do
    let t0 ← IO.monoNanosNow
    let salt := t0 % 1 + 1
    r := run salt
    let t1 ← IO.monoNanosNow
    if i == 0 || t1 - t0 < best then best := t1 - t0
  return (best, r)

/-- Literal conversion with huge written exponents: (checks, failures). -/
def checkLiterals : IO (Nat × Nat) := do
  let inf : Bits Format.binary64 × Flags :=
    (0x7FF0000000000000#64, { overflow := true, precision := true })
  let zero : Bits Format.binary64 × Flags :=
    (0#64, { underflow := true, precision := true })
  let dec (e : Int) : IEEEFloat.CLiteral := ⟨.decimal, 1, e, .double⟩
  let hex (e : Int) : IEEEFloat.CLiteral := ⟨.hex, 1, e, .double⟩
  let cases : List (String × (Nat → Bits Format.binary64 × Flags) × (Bits Format.binary64 × Flags)) := [
    ("core CLiteral.toBits 1e10000000", fun salt => ModuleRuntimeCore.toBits64 (dec (10000000 * salt)), inf),
    ("core CLiteral.toBits 1e-10000000", fun salt => ModuleRuntimeCore.toBits64 (dec (-10000000 * salt)), zero),
    ("core CLiteral.toBits 0x1p100000000", fun salt => ModuleRuntimeCore.toBits64 (hex (100000000 * salt)), inf),
    ("core CLiteral.toBits 0x1p-100000000", fun salt => ModuleRuntimeCore.toBits64 (hex (-100000000 * salt)), zero),
    ("core ofDecimal 1e10000000", fun salt => ModuleRuntimeCore.ofDecimal64 1 (10000000 * salt), inf),
    ("core ofDecimal 1e-10000000", fun salt => ModuleRuntimeCore.ofDecimal64 1 (-10000000 * salt), zero),
    ("core ofHex 0x1p100000000", fun salt => ModuleRuntimeCore.ofHex64 1 (100000000 * salt), inf),
    ("X86Float CLiteral.toBits 1e10000000", fun salt => ModuleRuntime.toBits64 (dec (10000000 * salt)), inf),
    ("X86Float CLiteral.toBits 1e-10000000", fun salt => ModuleRuntime.toBits64 (dec (-10000000 * salt)), zero),
    ("X86Float CLiteral.toBits 0x1p100000000", fun salt => ModuleRuntime.toBits64 (hex (100000000 * salt)), inf),
    ("X86Float ofDecimal 1e10000000", fun salt => ModuleRuntime.ofDecimal64 1 (10000000 * salt), inf),
    ("X86Float ofDecimal 1e-10000000", fun salt => ModuleRuntime.ofDecimal64 1 (-10000000 * salt), zero)]
  let mut checked := 0
  let mut failures := 0
  IO.println "literal conversion with huge exponents, from downstream modules"
  for (name, run, want) in cases do
    let (ns, r) ← timeBest run
    let ok := r == want && ns < litLimitNs
    checked := checked + 1
    if !ok then failures := failures + 1
    IO.println s!"  {if ok then "ok  " else "FAIL"} {name}: {ns} ns (limit {litLimitNs}){if r == want then "" else ", wrong result"}"
  -- A huge significand through the core string-to-bits path: 300000 digits of
  -- `0.111…`.  The exact parser reads them into one integer (about 270 ms,
  -- growing quadratically); the bounded scan keeps a few hundred (about 6 ms).
  let long := "0." ++ String.ofList (List.replicate 300000 '1')
  let short := "0." ++ String.ofList (List.replicate 40 '1')
  let want := ModuleRuntimeCore.parseToBits64 short
  let (ns, r) ← timeBest fun salt => ModuleRuntimeCore.parseToBits64 (if salt == 1 then long else short)
  let ok := (match r, want with | .ok a, .ok b => a == b | _, _ => false) && ns < longLimitNs
  checked := checked + 1
  if !ok then failures := failures + 1
  IO.println s!"  {if ok then "ok  " else "FAIL"} core Literal.parseToBits, 300000-digit significand: {ns} ns (limit {longLimitNs})"
  -- the same under the narrow `import IEEEFloat.Literal.Bounded` (no Clinger
  -- fast path): the bounded `parseToBitsImpl`
  let (ns, r) ← timeBest fun salt => ModuleRuntimeBounded.parseToBits64 (if salt == 1 then long else short)
  let ok := (match r, want with | .ok a, .ok b => a == b | _, _ => false) && ns < longLimitNs
  checked := checked + 1
  if !ok then failures := failures + 1
  IO.println s!"  {if ok then "ok  " else "FAIL"} Literal.parseToBits under import IEEEFloat.Literal.Bounded, 300000-digit significand: {ns} ns (limit {longLimitNs})"
  return (checked, failures)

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
      let nan := (v64 a).isNaN || (v64 b).isNaN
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
  let (c, f) ← checkLiterals
  return (checked + c, failures + f)

end HardwareFloatTest.RuntimeCheck
