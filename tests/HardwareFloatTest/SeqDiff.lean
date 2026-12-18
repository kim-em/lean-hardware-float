import X86Float
import HardwareFloatTest.HwDiff
import HardwareFloatTest.SpecModel

open IEEEFloat

/-!
# Consumer sequences against hardware

Each consumer sequence of `X86Float/Consumer` is run as real instructions (the
`seq_*` stubs of `tests/hw/seq.S`, in the same driver as the single
instructions) and compared, in the four masked rounding-control settings,
with

* the Lean model of the sequence (the `Consumer` definition): result bits and
  all six flags (for `fmin`/`fmax`, `fminSeqFlags`/`fmaxSeqFlags`: the union of the
  `Spec.unordered` and `SSE.min`/`SSE.max` flags of the instructions);
* the specification the sequence is proved equal to (`F64.ofUInt64With`,
  `toUInt64?`, `C.Double.fmin`, ...), as far as that determines the result;
* for `fmin`/`fmax`, the hardware flags against the C exception contract
  `C.MinMaxFlagsOK` (invalid only for a signalling NaN argument; no ZE, OE,
  UE or PE), independently of the sequence model.

The second comparison re-checks, at run time, a theorem; the first is the
real test of the instruction models in composition and of the assembly.
-/
namespace HardwareFloatTest
open X86Float X86Float.Consumer

structure SeqOp where
  name : String
  src : Kind
  dst : Kind
  binary : Bool := false
  /-- The Lean model of the sequence. -/
  seq : RoundingMode → UInt64 → UInt64 → Expect
  /-- What the specification says, where it determines it. -/
  spec : RoundingMode → UInt64 → UInt64 → Option Expect
  /-- A contract the hardware flags (MXCSR bits 0–5) must meet, independently of the model:
  for `fmin`/`fmax`, the C exception contract `C.MinMaxFlagsOK`. -/
  contract : UInt64 → UInt64 → UInt32 → Bool := fun _ _ _ => true

def bv64 (x : UInt64) : BitVec 64 := BitVec.ofNat 64 x.toNat
def bv32 (x : UInt64) : BitVec 32 := BitVec.ofNat 32 x.toNat

def o64 (r : F64 × Flags) : Expect := outBV (r.1.toBits, r.2)
def o32 (r : F32 × Flags) : Expect := outBV (r.1.toBits, r.2)

def resOnly (r : Nat) : Expect := { result := some r.toUInt64, flags := none }

/-- Hardware MXCSR flag bits as `Flags`. -/
def flagsOfMxcsr (mx : UInt32) : Flags :=
  { invalid := mx &&& 1 != 0, denormal := mx &&& 2 != 0, divByZero := mx &&& 4 != 0,
    overflow := mx &&& 8 != 0, underflow := mx &&& 16 != 0, precision := mx &&& 32 != 0 }

def mmContract64 (a b : UInt64) (mx : UInt32) : Bool :=
  C.MinMaxFlagsOK (f := B64) (bv64 a) (bv64 b) (flagsOfMxcsr mx)
def mmContract32 (a b : UInt64) (mx : UInt32) : Bool :=
  C.MinMaxFlagsOK (f := B32) (bv32 a) (bv32 b) (flagsOfMxcsr mx)

def seqOps : List SeqOp := [
  { name := "seq_u64tosd", src := .i64, dst := .f64
    seq := fun rm a _ => o64 (u64ToF64With rm a)
    spec := fun rm a _ => some (o64 (F64.ofUInt64With rm a)) },
  { name := "seq_u64toss", src := .i64, dst := .f32
    seq := fun rm a _ => o32 (u64ToF32With rm a)
    spec := fun rm a _ => some (o32 (F32.ofUInt64With rm a)) },
  { name := "seq_u32tosd", src := .i32, dst := .f64
    seq := fun rm a _ => o64 (u32ToF64With rm a.toUInt32)
    spec := fun _ a _ => some (o64 (F64.ofUInt32With a.toUInt32)) },
  { name := "seq_u32toss", src := .i32, dst := .f32
    seq := fun rm a _ => o32 (u32ToF32With rm a.toUInt32)
    spec := fun rm a _ => some (o32 (F32.ofUInt32With rm a.toUInt32)) },
  { name := "seq_sd2u64", src := .f64, dst := .i64
    seq := fun rm a _ => (let r := f64ToU64With rm (v64 a); outBV (r.1.toBitVec, r.2))
    spec := fun _ a _ => (F64.toUInt64? (v64 a)).map (resOnly ·.toNat) },
  { name := "seq_ss2u64", src := .f32, dst := .i64
    seq := fun rm a _ => (let r := f32ToU64With rm (v32 a); outBV (r.1.toBitVec, r.2))
    spec := fun _ a _ => (F32.toUInt64? (v32 a)).map (resOnly ·.toNat) },
  { name := "seq_ss2si32viasd", src := .f32, dst := .i32
    seq := fun _ a _ => (let r := f32ToI32ViaF64 (v32 a); outBV (r.1.toBitVec, r.2))
    spec := fun _ a _ =>
      let r := F32.cvtt32With (v32 a)
      some (outBV (r.1.toBitVec, r.2 ||| { denormal := (v32 a).isSubnormal })) },
  { name := "seq_ss2si64viasd", src := .f32, dst := .i64
    seq := fun _ a _ => (let r := f32ToI64ViaF64 (v32 a); outBV (r.1.toBitVec, r.2))
    spec := fun _ a _ =>
      let r := F32.cvtt64With (v32 a)
      some (outBV (r.1.toBitVec, r.2 ||| { denormal := (v32 a).isSubnormal })) },
  { name := "seq_fabssd", src := .f64, dst := .f64
    seq := fun _ a _ => outBV ((fabsF64 (v64 a)).toBits, {})
    spec := fun _ a _ => some (resOnly (v64 a).abs.bits.toNat) },
  { name := "seq_fnegsd", src := .f64, dst := .f64
    seq := fun _ a _ => outBV ((fnegF64 (v64 a)).toBits, {})
    spec := fun _ a _ => some (resOnly (v64 a).neg.bits.toNat) },
  { name := "seq_fabsss", src := .f32, dst := .f32
    seq := fun _ a _ => outBV ((fabsF32 (v32 a)).toBits, {})
    spec := fun _ a _ => some (resOnly (v32 a).abs.bits.toNat) },
  { name := "seq_fnegss", src := .f32, dst := .f32
    seq := fun _ a _ => outBV ((fnegF32 (v32 a)).toBits, {})
    spec := fun _ a _ => some (resOnly (v32 a).neg.bits.toNat) },
  { name := "seq_fminsd", src := .f64, dst := .f64, binary := true
    seq := fun _ a b => outBV ((fminF64 (v64 a) (v64 b)).toBits, fminSeqFlags B64 (bv64 a) (bv64 b))
    spec := fun _ a b => some (resOnly (C.Double.fmin (v64 a) (v64 b)).bits.toNat)
    contract := mmContract64 },
  { name := "seq_fmaxsd", src := .f64, dst := .f64, binary := true
    seq := fun _ a b => outBV ((fmaxF64 (v64 a) (v64 b)).toBits, fmaxSeqFlags B64 (bv64 a) (bv64 b))
    spec := fun _ a b => some (resOnly (C.Double.fmax (v64 a) (v64 b)).bits.toNat)
    contract := mmContract64 },
  { name := "seq_fminss", src := .f32, dst := .f32, binary := true
    seq := fun _ a b => outBV ((fminF32 (v32 a) (v32 b)).toBits, fminSeqFlags B32 (bv32 a) (bv32 b))
    spec := fun _ a b => some (resOnly (C.Single.fmin (v32 a) (v32 b)).bits.toNat)
    contract := mmContract32 },
  { name := "seq_fmaxss", src := .f32, dst := .f32, binary := true
    seq := fun _ a b => outBV ((fmaxF32 (v32 a) (v32 b)).toBits, fmaxSeqFlags B32 (bv32 a) (bv32 b))
    spec := fun _ a b => some (resOnly (C.Single.fmax (v32 a) (v32 b)).bits.toNat)
    contract := mmContract32 }]

/-- Does an outcome (`ok` only: every environment here is masked) match? -/
def seqAgrees (dst : Kind) (e : Expect) (o : HwOut) : Bool :=
  let m := widthMask dst
  match o with
  | .ok r mx => (e.result.all fun x => (x &&& m) == (r &&& m)) &&
      (e.flags.all fun f => f.toUInt32 == (mx &&& 0x3F))
  | _ => false

def seqEnvs : List (String × UInt32) :=
  [("default", 0x1F80), ("down", 0x3F80), ("up", 0x5F80), ("zero", 0x7F80)]

/-- Inputs for one op: the edge corpus (all pairs, for binary ops), then random
inputs; for binary ops the second operand is often `a`, `-a` or a neighbour. -/
def seqInputs (op : SeqOp) (n : Nat) (seed : UInt64) : Array (UInt64 × UInt64) := Id.run do
  let cs := corpus op.src
  let mut xs : Array (UInt64 × UInt64) := #[]
  if op.binary then
    for a in cs do
      for b in cs do xs := xs.push (a, b)
  else
    for a in cs do xs := xs.push (a, 0)
  let mut g := Rng.ofSeed (Rng.deriveSeed seed op.name)
  let sign : UInt64 := if op.src.width = 64 then 0x8000000000000000 else 0x80000000
  for _ in [0:n] do
    let (a, g1) := randOperand op.src g
    let (b, g2) := randOperand op.src g1
    let (sel, g3) := g2.below 4
    g := g3
    let b := match sel with
      | 0 => a
      | 1 => a ^^^ sign
      | 2 => a + 1
      | _ => b
    xs := xs.push (a, b)
  return xs

/-- The sequence model's prediction with a fault variant applied (fault
injection, `--fault`): `swap` exchanges the operands of the binary
sequences, the other variants alter the predicted outcome
(`FaultKind.applyExpect`).  Generic over the sequences of `seqOps`. -/
def faultySeq (fault : FaultKind) (op : SeqOp) (rm : RoundingMode) (a b : UInt64) : Expect :=
  match fault with
  | .swap => if op.binary then op.seq rm b a else op.seq rm a b
  -- `native` perturbs only the native path's prediction (`nativeSeq`)
  | .native => op.seq rm a b
  | k => k.applyExpect op.src op.dst (if op.binary then [a, b] else [a]) (op.seq rm a b)

/-- The native path on the unsigned conversions: in the default
environment, the hardware result of each `seq_u*to*` sequence must be the
result bits of the default-rounding API function, which compiles to core's
`UInt64.toFloat` and the like.  This covers the whole domain, the half with
the top bit set included, which `hwdiff` cannot reach with the signed
`cvtsi2sd`. -/
def nativeSeq (name : String) (a : UInt64) : Option Nat :=
  match name with
  | "seq_u64tosd" => some (F64.ofUInt64 a).bits.toNat
  | "seq_u64toss" => some (F32.ofUInt64 a).bits.toNat
  | "seq_u32tosd" => some (F64.ofUInt32 a.toUInt32).bits.toNat
  | "seq_u32toss" => some (F32.ofUInt32 a.toUInt32).bits.toNat
  | _ => none

def runSeqDiff (driver : System.FilePath) (n : Nat) (seed : UInt64) (maxReport : Nat := 10)
    (quiet : Bool := false) (fault : FaultKind := .none) : IO UInt32 := do
  IO.println s!"cpu: {← cpuInfo driver}"
  IO.println s!"consumer sequences: seed={seed} n={n} fault={fault.name}"
  let mut totalChecked := 0
  let mut totalBad := 0
  let mut totalErrors := 0
  let mut nNative := 0
  for op in seqOps do
    let xs := seqInputs op n seed
    for (envName, mx) in seqEnvs do
      let some rm := rmOfMxcsr? mx | continue
      let cmds := xs.map fun (a, b) => ({ op := op.name, mxcsr := mx, a, b, c := 0 } : HwCmd)
      let outs ← runBatch driver cmds
      let mut bad := 0
      let mut reported := 0
      for i in [0:xs.size] do
        let (a, b) := xs[i]!
        if let .err msg := outs[i]! then
          -- a driver error reply is an infrastructure error, not a mismatch
          totalErrors := totalErrors + 1
          if totalErrors ≤ maxReport then
            IO.println s!"DRIVER ERROR [{cmds[i]!.render}] env={envName}: {msg}"
          continue
        let e := faultySeq fault op rm a b
        let contractOk := match outs[i]! with
          | .ok _ mx => op.contract a b (mx &&& 0x3F)
          | _ => true
        -- the native path, in the default environment (`--fault native` flips its lowest bit)
        let nativeOk := envName != "default" || (nativeSeq op.name a).all fun r =>
          let r := if fault == .native then r ^^^ 1 else r
          match outs[i]! with
          | .ok hw _ => (hw &&& widthMask op.dst) == (r.toUInt64 &&& widthMask op.dst)
          | _ => false
        if envName == "default" && (nativeSeq op.name a).isSome then nNative := nNative + 1
        let hwOk := seqAgrees op.dst e outs[i]! && contractOk && nativeOk
        let specOk := (op.spec rm a b).all fun s =>
          seqAgrees op.dst s (.ok (e.result.getD 0) (e.flags.getD 0).toUInt32) ||
            (s.flags.isNone && s.result.all fun r => (r &&& widthMask op.dst) == (e.result.getD 0 &&& widthMask op.dst))
        if !hwOk || !specOk then
          bad := bad + 1
          if reported < maxReport then
            reported := reported + 1
            IO.println s!"MISMATCH [{cmds[i]!.render}] env={envName}: hardware {outs[i]!}, \
              sequence model {e}, spec {op.spec rm a b}{if specOk then "" else " (sequence ≠ spec)"}{if contractOk then "" else " (hardware flags break the C contract)"}{if nativeOk then "" else s!" (native path {nativeSeq op.name a})"}"
      if !quiet || bad > 0 then
        IO.println s!"{op.name} {envName}: checked={xs.size} failures={bad}"
      totalChecked := totalChecked + xs.size
      totalBad := totalBad + bad
  IO.println s!"native path (unsigned conversions, default environment): {nNative} results compared"
  IO.println s!"TOTAL checked={totalChecked} failures={totalBad} errors={totalErrors}"
  -- 0 pass, 1 mismatches only, 3 driver errors, 4 nothing checked
  if totalErrors > 0 then return 3
  return if totalChecked == 0 then 4 else if totalBad == 0 then 0 else 1

end HardwareFloatTest
