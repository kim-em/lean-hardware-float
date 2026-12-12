import X86Float
import X86FloatTest.HwDiff
import X86FloatTest.SpecModel

/-!
# Consumer sequences against hardware

Each consumer sequence of `X86Float/Consumer` is run as real instructions (the
`seq_*` stubs of `tests/hw/seq.S`, in the same driver as the single
instructions) and compared, in the four masked rounding-control settings,
with

* the Lean model of the sequence (the `Consumer` definition): result bits and
  all six flags (for `fmin`/`fmax`, the flags are the union of the
  `Spec.unordered` and `Spec.min`/`Spec.max` flags of the instructions); and
* the specification the sequence is proved equal to (`F64.ofUInt64With`,
  `toUInt64?`, `C.Double.fmin`, ...), as far as that determines the result.

The second comparison re-checks, at run time, a theorem; the first is the
real test of the instruction models in composition and of the assembly.
-/
namespace X86FloatTest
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

def bv64 (x : UInt64) : BitVec 64 := BitVec.ofNat 64 x.toNat
def bv32 (x : UInt64) : BitVec 32 := BitVec.ofNat 32 x.toNat

def resOnly (r : Nat) : Expect := { result := some r.toUInt64, flags := none }

def mmFlags64 (mm : Bits B64 → Bits B64 → Bits B64 × Flags) (a b : Bits B64) : Flags :=
  let (y, x) := minmaxOperands B64 a b
  (Spec.unordered B64 a a).2 ||| (Spec.unordered B64 b b).2 ||| (mm y x).2 ||| (mm x y).2

def mmFlags32 (mm : Bits B32 → Bits B32 → Bits B32 × Flags) (a b : Bits B32) : Flags :=
  let (y, x) := minmaxOperands B32 a b
  (Spec.unordered B32 a a).2 ||| (Spec.unordered B32 b b).2 ||| (mm y x).2 ||| (mm x y).2

def seqOps : List SeqOp := [
  { name := "seq_u64tosd", src := .i64, dst := .f64
    seq := fun rm a _ => outBV (u64ToF64With rm (bv64 a))
    spec := fun rm a _ => some (outBV (F64.ofUInt64With rm (bv64 a))) },
  { name := "seq_u64toss", src := .i64, dst := .f32
    seq := fun rm a _ => outBV (u64ToF32With rm (bv64 a))
    spec := fun rm a _ => some (outBV (F32.ofUInt64With rm (bv64 a))) },
  { name := "seq_u32tosd", src := .i32, dst := .f64
    seq := fun rm a _ => outBV (u32ToF64With rm (bv32 a))
    spec := fun rm a _ => some (outBV (F64.ofUInt32With rm (bv32 a))) },
  { name := "seq_u32toss", src := .i32, dst := .f32
    seq := fun rm a _ => outBV (u32ToF32With rm (bv32 a))
    spec := fun rm a _ => some (outBV (F32.ofUInt32With rm (bv32 a))) },
  { name := "seq_sd2u64", src := .f64, dst := .i64
    seq := fun rm a _ => outBV (f64ToU64With rm (bv64 a))
    spec := fun _ a _ => (F64.toUInt64? (bv64 a)).map (resOnly ·.toNat) },
  { name := "seq_ss2u64", src := .f32, dst := .i64
    seq := fun rm a _ => outBV (f32ToU64With rm (bv32 a))
    spec := fun _ a _ => (F32.toUInt64? (bv32 a)).map (resOnly ·.toNat) },
  { name := "seq_ss2si32viasd", src := .f32, dst := .i32
    seq := fun _ a _ => outBV (f32ToI32ViaF64 (bv32 a))
    spec := fun _ a _ =>
      let r := F32.cvtt32With (bv32 a)
      some (outBV (r.1, r.2 ||| { denormal := F32.isSubnormal (bv32 a) })) },
  { name := "seq_ss2si64viasd", src := .f32, dst := .i64
    seq := fun _ a _ => outBV (f32ToI64ViaF64 (bv32 a))
    spec := fun _ a _ =>
      let r := F32.cvtt64With (bv32 a)
      some (outBV (r.1, r.2 ||| { denormal := F32.isSubnormal (bv32 a) })) },
  { name := "seq_fabssd", src := .f64, dst := .f64
    seq := fun _ a _ => outBV (fabsF64 (bv64 a), {})
    spec := fun _ a _ => some (resOnly (F64.abs (bv64 a)).toNat) },
  { name := "seq_fnegsd", src := .f64, dst := .f64
    seq := fun _ a _ => outBV (fnegF64 (bv64 a), {})
    spec := fun _ a _ => some (resOnly (F64.neg (bv64 a)).toNat) },
  { name := "seq_fabsss", src := .f32, dst := .f32
    seq := fun _ a _ => outBV (fabsF32 (bv32 a), {})
    spec := fun _ a _ => some (resOnly (F32.abs (bv32 a)).toNat) },
  { name := "seq_fnegss", src := .f32, dst := .f32
    seq := fun _ a _ => outBV (fnegF32 (bv32 a), {})
    spec := fun _ a _ => some (resOnly (F32.neg (bv32 a)).toNat) },
  { name := "seq_fminsd", src := .f64, dst := .f64, binary := true
    seq := fun _ a b => outBV (fminF64 (bv64 a) (bv64 b), mmFlags64 (Spec.min B64) (bv64 a) (bv64 b))
    spec := fun _ a b => some (resOnly (C.Double.fmin (bv64 a) (bv64 b)).toNat) },
  { name := "seq_fmaxsd", src := .f64, dst := .f64, binary := true
    seq := fun _ a b => outBV (fmaxF64 (bv64 a) (bv64 b), mmFlags64 (Spec.max B64) (bv64 a) (bv64 b))
    spec := fun _ a b => some (resOnly (C.Double.fmax (bv64 a) (bv64 b)).toNat) },
  { name := "seq_fminss", src := .f32, dst := .f32, binary := true
    seq := fun _ a b => outBV (fminF32 (bv32 a) (bv32 b), mmFlags32 (Spec.min B32) (bv32 a) (bv32 b))
    spec := fun _ a b => some (resOnly (C.Single.fmin (bv32 a) (bv32 b)).toNat) },
  { name := "seq_fmaxss", src := .f32, dst := .f32, binary := true
    seq := fun _ a b => outBV (fmaxF32 (bv32 a) (bv32 b), mmFlags32 (Spec.max B32) (bv32 a) (bv32 b))
    spec := fun _ a b => some (resOnly (C.Single.fmax (bv32 a) (bv32 b)).toNat) }]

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

def runSeqDiff (driver : System.FilePath) (n : Nat) (seed : UInt64) (maxReport : Nat := 10)
    (quiet : Bool := false) : IO UInt32 := do
  IO.println s!"cpu: {← cpuInfo driver}"
  IO.println s!"consumer sequences: seed={seed} n={n}"
  let mut totalChecked := 0
  let mut totalBad := 0
  let mut totalErrors := 0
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
        let e := op.seq rm a b
        let hwOk := seqAgrees op.dst e outs[i]!
        let specOk := (op.spec rm a b).all fun s =>
          seqAgrees op.dst s (.ok (e.result.getD 0) (e.flags.getD 0).toUInt32) ||
            (s.flags.isNone && s.result.all fun r => (r &&& widthMask op.dst) == (e.result.getD 0 &&& widthMask op.dst))
        if !hwOk || !specOk then
          bad := bad + 1
          if reported < maxReport then
            reported := reported + 1
            IO.println s!"MISMATCH [{cmds[i]!.render}] env={envName}: hardware {outs[i]!}, \
              sequence model {e}, spec {op.spec rm a b}{if specOk then "" else " (sequence ≠ spec)"}"
      if !quiet || bad > 0 then
        IO.println s!"{op.name} {envName}: checked={xs.size} failures={bad}"
      totalChecked := totalChecked + xs.size
      totalBad := totalBad + bad
  IO.println s!"TOTAL checked={totalChecked} failures={totalBad} errors={totalErrors}"
  -- 0 pass, 1 mismatches only, 3 driver errors, 4 nothing checked
  if totalErrors > 0 then return 3
  return if totalChecked == 0 then 4 else if totalBad == 0 then 0 else 1

end X86FloatTest
