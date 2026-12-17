import X86FloatTest.SpecModel
import X86FloatTest.Fault

open IEEEFloat

/-!
# Exhaustive sweeps against hardware

`sweep` runs a unary instruction on every operand in a range, using the
driver's binary `sweep` command, and compares each result and its flags with
a model.  PLAN.md requires all 2^32 inputs of `sqrtss`, `cvtss2sd`,
`cvttss2si` (32 and 64 bits) and `cvtsi2ss` (32 bits), run nightly, sharded
across jobs.
-/
namespace X86FloatTest
open X86Float

/-- A unary model: operand bits ↦ (result bits, MXCSR flag bits). -/
abbrev UnaryModel := UInt64 → UInt64 × UInt8

def unaryModel (I : Impl) (rm : RoundingMode) : String → Option UnaryModel
  | "sqrtss" => some fun a => let r := I.sqrt B32 rm (b32 a); (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "sqrtsd" => some fun a => let r := I.sqrt B64 rm (b64 a); (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvtss2sd" => some fun a => let r := I.convert B32 B64 rm (b32 a); (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvtsd2ss" => some fun a => let r := I.convert B64 B32 rm (b64 a); (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvttss2si32" => some fun a => let r := I.cvtt B32 32 (b32 a); (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvttss2si64" => some fun a => let r := I.cvtt B32 64 (b32 a); (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvttsd2si32" => some fun a => let r := I.cvtt B64 32 (b64 a); (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvttsd2si64" => some fun a => let r := I.cvtt B64 64 (b64 a); (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvtsi2ss32" => some fun a => let r := I.ofInt B32 rm (int32Of a); (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvtsi2sd32" => some fun a => let r := I.ofInt B64 rm (int32Of a); (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | _ => none

/-- A unary model through the compiled public API (`F32.sqrtWith`,
`F32.toF64With`, `F32.cvtt32With`, `F32.ofInt32With`, ...), which the
`@[csimp]` hooks of `X86Float/Fast/Csimp.lean` replace by the fast
implementations.  In round to nearest the result bits are taken from the
default-rounding projections (`F32.sqrt`, ...), whose hooks are separate,
and the flags from the `With` form, so both are checked. -/
def apiUnaryModel (rm : RoundingMode) : String → Option UnaryModel
  | "sqrtss" => some fun a =>
    let r := F32.sqrtWith rm (.ofNat _ a.toNat)
    (if rm == .nearestEven then (F32.sqrt (.ofNat _ a.toNat)).toNat.toUInt64 else r.1.toNat.toUInt64,
      (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "sqrtsd" => some fun a =>
    let r := F64.sqrtWith rm (.ofNat _ a.toNat)
    (if rm == .nearestEven then (F64.sqrt (.ofNat _ a.toNat)).toNat.toUInt64 else r.1.toNat.toUInt64,
      (IEEEFloat.Flags.toNat r.2).toUInt8)
  -- exact: no rounding mode
  | "cvtss2sd" => some fun a =>
    let r := F32.toF64With (.ofNat _ a.toNat)
    ((F32.toF64 (.ofNat _ a.toNat)).toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvtsd2ss" => some fun a =>
    let r := F64.toF32With rm (.ofNat _ a.toNat)
    (if rm == .nearestEven then (F64.toF32 (.ofNat _ a.toNat)).toNat.toUInt64 else r.1.toNat.toUInt64,
      (IEEEFloat.Flags.toNat r.2).toUInt8)
  -- truncating: no rounding mode
  | "cvttss2si32" => some fun a =>
    let r := F32.cvtt32With (.ofNat _ a.toNat)
    ((F32.cvtt32 (.ofNat _ a.toNat)).toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvttss2si64" => some fun a =>
    let r := F32.cvtt64With (.ofNat _ a.toNat)
    ((F32.cvtt64 (.ofNat _ a.toNat)).toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvttsd2si32" => some fun a =>
    let r := F64.cvtt32With (.ofNat _ a.toNat)
    ((F64.cvtt32 (.ofNat _ a.toNat)).toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvttsd2si64" => some fun a =>
    let r := F64.cvtt64With (.ofNat _ a.toNat)
    ((F64.cvtt64 (.ofNat _ a.toNat)).toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvtsi2ss32" => some fun a =>
    let r := F32.ofInt32With rm (.ofNat _ a.toNat)
    (if rm == .nearestEven then (F32.ofInt32 (.ofNat _ a.toNat)).toNat.toUInt64 else r.1.toNat.toUInt64,
      (IEEEFloat.Flags.toNat r.2).toUInt8)
  | "cvtsi2sd32" => some fun a =>
    let r := F64.ofInt32With rm (.ofNat _ a.toNat)
    (if rm == .nearestEven then (F64.ofInt32 (.ofNat _ a.toNat)).toNat.toUInt64 else r.1.toNat.toUInt64,
      (IEEEFloat.Flags.toNat r.2).toUInt8)
  | _ => none

/-- The sweep models: `api` (the compiled public API, `apiUnaryModel`),
`fast` (the low-level `X86Float.Fast` functions), `ref` and `spec`. -/
def sweepModel? (model : String) (rm : RoundingMode) (op : String) : Option (Option UnaryModel) :=
  match model with
  | "api" => some (apiUnaryModel rm op)
  | "fast" => some (unaryModel fastImpl rm op)
  | "ref" => some (unaryModel refImpl rm op)
  | "spec" => some (unaryModel specImpl rm op)
  | _ => none

/-- Apply a fault variant (`X86FloatTest.FaultKind`, the same variants as
for `hwdiff`) to a unary model, by viewing it as a driver-command model.
`swap` does not apply to unary operations and leaves the model unchanged. -/
def faultUnary (k : FaultKind) (op : OpInfo) (mx : UInt32) (m : UnaryModel) : UnaryModel :=
  let asModel : Model := fun _ c =>
    let (r, fl) := m c.a
    some { result := some r, flags := some fl }
  let fm := k.apply asModel
  fun a =>
    match fm op { op := op.name, mxcsr := mx, a := a, b := 0, c := 0 } with
    | some { result := some r, flags := some fl, .. } => (r, fl)
    | _ => m a

def readU64 (b : ByteArray) (i : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for j in [0:8] do
    x := x ||| ((b.get! (i + j)).toUInt64 <<< (8 * j).toUInt64)
  return x

def readU32 (b : ByteArray) (i : Nat) : UInt32 := Id.run do
  let mut x : UInt32 := 0
  for j in [0:4] do
    x := x ||| ((b.get! (i + j)).toUInt32 <<< (8 * j).toUInt32)
  return x

structure SweepResult where
  checked : Nat := 0
  failures : Nat := 0
  log : Array String := #[]

/-- Sweep `[start, start + count)` with one driver process. -/
def sweepRange (driver : System.FilePath) (op : OpInfo) (mx : UInt32) (model : UnaryModel)
    (start count : Nat) (maxReport : Nat) : IO SweepResult := do
  let child ← IO.Process.spawn { cmd := driver.toString, stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  let prior := 0x5555555555555555 &&& widthMask op.dst
  stdin.putStr s!"sweep {op.name} {toHex mx.toNat} {toHex start} {toHex count} {toHex prior.toNat}\n"
  stdin.flush
  let _ := stdin  -- closed when dropped
  let m := widthMask op.dst
  let mut res : SweepResult := {}
  let mut i := 0
  let mut pending := ByteArray.empty
  while i < count do
    let chunk ← child.stdout.read (16 * 65536)
    if chunk.isEmpty then break
    let buf := pending ++ chunk
    let nrec := buf.size / 16
    for k in [0:nrec] do
      let r := readU64 buf (16 * k)
      let out := readU32 buf (16 * k + 8)
      let status := readU32 buf (16 * k + 12)
      let a := (start + i).toUInt64
      let (er, efl) := model a
      if status != 0 || (er &&& m) != (r &&& m) || efl.toUInt32 != (out &&& 0x3F) then
        res := { res with failures := res.failures + 1 }
        if res.log.size < maxReport then
          res := { res with log := res.log.push s!"MISMATCH [{op.name} {toHex mx.toNat} {toHex a.toNat} {toHex prior.toNat} 0]: \
            hardware {if status != 0 then "FAULT " else ""}{toHex r.toNat} flags={toHex (out &&& 0x3F).toNat}, \
            model {toHex er.toNat} flags={toHex efl.toNat}" }
      i := i + 1
    res := { res with checked := res.checked + nrec }
    pending := buf.extract (16 * nrec) buf.size
  let code ← child.wait
  -- short output is an infrastructure error (the caller sees checked < count),
  -- not a mismatch
  if i < count || code != 0 then
    res := { res with log := res.log.push s!"ERROR: driver exited {code} after {i} of {count} records" }
    if code != 0 && i ≥ count then res := { res with checked := 0 }
  return res

end X86FloatTest
