import X86FloatTest.Bench
import X86FloatTest.X87ArithHw
import AArch64Float
import AArch64Float.F128
import X86FloatTest.F128DivSqrt
import IEEEFloat.Types

open IEEEFloat
open X86FloatTest X86Float

/-- The benchmark results of this run, `(name, ops/s)`. -/
initialize results : IO.Ref (Array (String × Float)) ← IO.mkRef #[]

def benchR (name : String) (n : Nat) (inputs : Array (UInt64 × UInt64 × UInt64))
    (op : UInt64 → UInt64 → UInt64 → UInt64) : IO Unit := do
  let r ← benchOp name n inputs op
  results.modify (·.push (name, r))

/-- `--check <baseline>`: each line of the baseline file is
`<name>|<target ops/s>|<recorded ops/s>`.  A result below its target fails
the run (PLAN.md's hard targets); a result below half its recorded
baseline prints a warning (runner variance is large). -/
def checkBaseline (path : System.FilePath) : IO UInt32 := do
  let txt ← IO.FS.readFile path
  let rs ← results.get
  let mut bad := 0
  for line in txt.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn "|" with
    | [nm, tgt, rec] =>
      let some t := tgt.trimAscii.toString.toNat? | IO.eprintln s!"bad baseline line {line}"; return 3
      let some r0 := rec.trimAscii.toString.toNat? | IO.eprintln s!"bad baseline line {line}"; return 3
      let nm := nm.trimAscii.toString
      match rs.find? (·.1 == nm) with
      | none => IO.println s!"MISSING {nm}: not measured"; bad := bad + 1
      | some (_, r) =>
        if r < t.toFloat then
          IO.println s!"BELOW TARGET {nm}: {r.round} ops/s < {t}"; bad := bad + 1
        else if r < r0.toFloat / 2 then
          IO.println s!"::warning::{nm}: {r.round} ops/s, under half the recorded baseline {r0}"
        else IO.println s!"ok {nm}: {r.round} ops/s (target {t}, baseline {r0})"
    | _ => IO.eprintln s!"bad baseline line {line}"; return 3
  IO.println s!"bench check: {bad} failures"
  return if bad == 0 then 0 else 1

/-- Benchmark encodings of non-`UInt64` results. -/
def ob (b : Bool) : UInt64 := if b then 1 else 0
def clsN : FpClass → UInt64
  | .zero => 0 | .subnormal => 1 | .normal => 2 | .infinite => 3 | .qnan => 4 | .snan => 5
def catN : C.FpCategory → UInt64
  | .nan => 0 | .infinite => 1 | .zero => 2 | .subnormal => 3 | .normal => 4
/-- A result word, for the checksums. -/
class BenchWord (α : Type) where
  word : α → UInt64
instance {w : Nat} : BenchWord (BitVec w) := ⟨fun r => r.toNat.toUInt64⟩
instance : BenchWord F64 := ⟨(·.bits)⟩
instance : BenchWord F32 := ⟨(·.bits.toUInt64)⟩
instance : BenchWord F16 := ⟨(·.bits.toUInt64)⟩
instance : BenchWord BF16 := ⟨(·.bits.toUInt64)⟩
instance : BenchWord UInt64 := ⟨id⟩
instance : BenchWord UInt32 := ⟨(·.toUInt64)⟩
instance : BenchWord Int64 := ⟨(·.toUInt64)⟩
instance : BenchWord Int32 := ⟨(·.toUInt32.toUInt64)⟩
/-- An x86 value from a benchmark word. -/
def fv64 (x : UInt64) : F64 := ⟨x⟩
def fv32 (x : UInt64) : F32 := ⟨x.toUInt32⟩
def outN {α : Type} [BenchWord α] : Outcome α → UInt64
  | .ok r fl => BenchWord.word r ^^^ ((IEEEFloat.Flags.toNat fl).toUInt64 <<< 1)
  | .fault fl => (IEEEFloat.Flags.toNat fl).toUInt64 ||| 0x8000
def optN {α : Type} (g : α → UInt64) : Option α → UInt64
  | some x => g x
  | none => 0x55

/-- Random operand triples of the format `f` (as `randInputs`). -/
def randInputsF (f : RawFmt) (n : Nat) (seed : UInt64) : Array (UInt64 × UInt64 × UInt64) := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:n] do
    let (a, g1) := randFloat f g
    let (b, g2) := randFloat f g1
    let (c, g3) := randFloat f g2
    g := g3
    out := out.push (a, b, c)
  return out

/-- Benchmark encoding of an A64 C `fpclassify` result. -/
def catN' : AArch64Float.C.FpCategory → UInt64
  | .nan => 0 | .infinite => 1 | .zero => 2 | .subnormal => 3 | .normal => 4

/-- The AArch64 public API (`AArch64Float.F16`/`F32`/`F64`, compiled via its
`@[csimp]` hooks) under FPCR = 0, and with `FZ` (and `FZ16`) set. -/
def benchA64 (n : Nat) (normalOnly : Bool) : IO Unit := do
  let fin (e fb : Nat) (x : UInt64) : Bool :=
    let be := (x >>> fb.toUInt64) &&& ((1 <<< e.toUInt64) - 1)
    be != 0 && be != (1 <<< e.toUInt64) - 1
  let filt (e fb : Nat) (xs : Array (UInt64 × UInt64 × UInt64)) :=
    if normalOnly then xs.filter (fun (a, b, c) => fin e fb a && fin e fb b && fin e fb c) else xs
  let i64 := filt 11 52 (randInputs .f64 4096 7)
  let i32 := filt 8 23 (randInputs .f32 4096 7)
  let i16 := filt 5 10 ((randInputsF ⟨5, 11⟩ 4096 7).map fun (a, b, c) =>
    (a &&& 0xFFFF, b &&& 0xFFFF, c &&& 0xFFFF))
  let e := AArch64Float.Env.default
  let ez : AArch64Float.Env := { fz := true, fz16 := true }
  let rm := RoundingMode.nearestEven
  let v64 (x : UInt64) : F64 := ⟨x⟩
  let v32 (x : UInt64) : F32 := ⟨x.toUInt32⟩
  let v16 (x : UInt64) : F16 := ⟨x.toUInt16⟩
  let o {α : Type} [BenchWord α] (r : α × IEEEFloat.Flags) : UInt64 := BenchWord.word r.1
  benchR "a64 f64 add" n i64 fun a b _ => o (AArch64Float.F64.addWith rm (v64 a) (v64 b))
  benchR "a64 f64 mul" n i64 fun a b _ => o (AArch64Float.F64.mulWith rm (v64 a) (v64 b))
  benchR "a64 f64 div" n i64 fun a b _ => o (AArch64Float.F64.divWith rm (v64 a) (v64 b))
  benchR "a64 f64 sqrt" n i64 fun a _ _ => o (AArch64Float.F64.sqrtWith rm (v64 a))
  benchR "a64 f64 fma" n i64 fun a b c => o (AArch64Float.F64.maddWith rm (v64 a) (v64 b) (v64 c))
  benchR "a64 f32 add" n i32 fun a b _ => o (AArch64Float.F32.addWith rm (v32 a) (v32 b))
  benchR "a64 f32 mul" n i32 fun a b _ => o (AArch64Float.F32.mulWith rm (v32 a) (v32 b))
  benchR "a64 f32 div" n i32 fun a b _ => o (AArch64Float.F32.divWith rm (v32 a) (v32 b))
  benchR "a64 f32 sqrt" n i32 fun a _ _ => o (AArch64Float.F32.sqrtWith rm (v32 a))
  benchR "a64 f32 fma" n i32 fun a b c => o (AArch64Float.F32.maddWith rm (v32 a) (v32 b) (v32 c))
  benchR "a64 f16 add" n i16 fun a b _ => o (AArch64Float.F16.addWith rm (v16 a) (v16 b))
  benchR "a64 f16 mul" n i16 fun a b _ => o (AArch64Float.F16.mulWith rm (v16 a) (v16 b))
  benchR "a64 f16 div" n i16 fun a b _ => o (AArch64Float.F16.divWith rm (v16 a) (v16 b))
  benchR "a64 f16 sqrt" n i16 fun a _ _ => o (AArch64Float.F16.sqrtWith rm (v16 a))
  benchR "a64 f16 fma" n i16 fun a b c => o (AArch64Float.F16.maddWith rm (v16 a) (v16 b) (v16 c))
  let oN {α : Type} [BenchWord α] : AArch64Float.Outcome α → UInt64
    | .ok r fl => BenchWord.word r ^^^ ((IEEEFloat.Flags.toNat fl).toUInt64 <<< 1)
    | .trap fl g => (IEEEFloat.Flags.toNat fl).toUInt64 ||| ((IEEEFloat.Flags.toNat g).toUInt64 <<< 8) ||| 0x8000
  -- flushing, the projections and the trapped-exception form
  benchR "a64 f64 add fz" n i64 fun a b _ => oN (AArch64Float.F64.addEnv ez (v64 a) (v64 b))
  benchR "a64 f32 mul fz" n i32 fun a b _ => oN (AArch64Float.F32.mulEnv ez (v32 a) (v32 b))
  benchR "a64 f16 fma fz16" n i16 fun a b c => oN (AArch64Float.F16.maddEnv ez (v16 a) (v16 b) (v16 c))
  benchR "a64 f64 add (proj)" n i64 fun a b _ => (AArch64Float.F64.add (v64 a) (v64 b)).bits
  benchR "a64 f64 addEnv default" n i64 fun a b _ => oN (AArch64Float.F64.addEnv e (v64 a) (v64 b))
  -- the conversion `…Env` forms, with flushing and with alternative half precision
  let ea : AArch64Float.Env := { ahp := true }
  benchR "a64 f64->f16 Env" n i64 fun a _ _ => oN (AArch64Float.F64.toF16Env e (v64 a))
  benchR "a64 f64->f16 Env ahp" n i64 fun a _ _ => oN (AArch64Float.F64.toF16Env ea (v64 a))
  benchR "a64 f32->f16 Env fz" n i32 fun a _ _ => oN (AArch64Float.F32.toF16Env ez (v32 a))
  benchR "a64 f32->bf16 Env fz" n i32 fun a _ _ => oN (AArch64Float.F32.toBF16Env ez (v32 a))
  benchR "a64 f64 cvtzs64Env fz" n i64 fun a _ _ => oN (AArch64Float.F64.cvtzs64Env ez (v64 a))
  benchR "a64 f64 cvtas64Env" n i64 fun a _ _ => oN (AArch64Float.F64.cvtas64Env e (v64 a))
  -- comparisons, min/max and conversions
  benchR "a64 f64 cmp" n i64 fun a b _ => o (AArch64Float.F64.cmpWith (v64 a) (v64 b))
  benchR "a64 f64 min" n i64 fun a b _ => o (AArch64Float.F64.minWith (v64 a) (v64 b))
  benchR "a64 f16 min" n i16 fun a b _ => o (AArch64Float.F16.minWith (v16 a) (v16 b))
  benchR "a64 f16 cmp" n i16 fun a b _ => o (AArch64Float.F16.cmpWith (v16 a) (v16 b))
  let preds : Array IEEEFloat.CmpPred :=
    #[.eq, .ne, .lt, .le, .gt, .ge, .ult, .ule, .ugt, .uge, .unordered, .ordered]
  let ob (x : Bool) : UInt64 := if x then 1 else 0
  benchR "a64 f64 cmpPred" n i64 fun a b c => ob (AArch64Float.F64.cmpPred preds[(c % 12).toNat]! (v64 a) (v64 b))
  benchR "a64 f16 cmpPred" n i16 fun a b c => ob (AArch64Float.F16.cmpPred preds[(c % 12).toNat]! (v16 a) (v16 b))
  benchR "a64 f64->f32" n i64 fun a _ _ => o (AArch64Float.F64.toF32With rm (v64 a))
  benchR "a64 f32->f16" n i32 fun a _ _ => o (AArch64Float.F32.toF16With rm (v32 a))
  benchR "a64 f64 cvtzs64" n i64 fun a _ _ => o (AArch64Float.F64.cvtzs64With (v64 a))
  benchR "a64 f32 cvtzu32" n i32 fun a _ _ => o (AArch64Float.F32.cvtzu32With (v32 a))
  benchR "a64 f64 ofInt64" n i64 fun a _ _ => o (AArch64Float.F64.ofInt64With rm a.toInt64)
  -- the C view: ordinary-C float to integer, classification and the sign operations
  let ob (b : Bool) : UInt64 := if b then 1 else 0
  let optN {α : Type} (g : α → UInt64) : Option α → UInt64 := fun | some x => g x | none => 0x55
  benchR "a64 C double toInt32?" n i64 fun a _ _ => optN (·.toUInt32.toUInt64) (AArch64Float.C.Double.toInt32? (v64 a))
  benchR "a64 C double toInt64?" n i64 fun a _ _ => optN (·.toUInt64) (AArch64Float.C.Double.toInt64? (v64 a))
  benchR "a64 C double toUInt32?" n i64 fun a _ _ => optN (·.toUInt64) (AArch64Float.C.Double.toUInt32? (v64 a))
  benchR "a64 C double toUInt64?" n i64 fun a _ _ => optN id (AArch64Float.C.Double.toUInt64? (v64 a))
  benchR "a64 C float toInt32?" n i32 fun a _ _ => optN (·.toUInt32.toUInt64) (AArch64Float.C.Single.toInt32? (v32 a))
  benchR "a64 C float toInt64?" n i32 fun a _ _ => optN (·.toUInt64) (AArch64Float.C.Single.toInt64? (v32 a))
  benchR "a64 C float toUInt32?" n i32 fun a _ _ => optN (·.toUInt64) (AArch64Float.C.Single.toUInt32? (v32 a))
  benchR "a64 C float toUInt64?" n i32 fun a _ _ => optN id (AArch64Float.C.Single.toUInt64? (v32 a))
  benchR "a64 C double neg" n i64 fun a _ _ => BenchWord.word (AArch64Float.C.Double.neg (v64 a))
  benchR "a64 C double fabs" n i64 fun a _ _ => BenchWord.word (AArch64Float.C.Double.fabs (v64 a))
  benchR "a64 C double signbit" n i64 fun a _ _ => ob (AArch64Float.C.Double.signbit (v64 a))
  benchR "a64 C double isnan" n i64 fun a _ _ => ob (AArch64Float.C.Double.isnan (v64 a))
  benchR "a64 C double isinf" n i64 fun a _ _ => ob (AArch64Float.C.Double.isinf (v64 a))
  benchR "a64 C double isfinite" n i64 fun a _ _ => ob (AArch64Float.C.Double.isfinite (v64 a))
  benchR "a64 C double isnormal" n i64 fun a _ _ => ob (AArch64Float.C.Double.isnormal (v64 a))
  benchR "a64 C double fpclassify" n i64 fun a _ _ => catN' (AArch64Float.C.Double.fpclassify (v64 a))
  benchR "a64 C float neg" n i32 fun a _ _ => BenchWord.word (AArch64Float.C.Single.neg (v32 a))
  benchR "a64 C float isnan" n i32 fun a _ _ => ob (AArch64Float.C.Single.isnan (v32 a))
  benchR "a64 C float fpclassify" n i32 fun a _ _ => catN' (AArch64Float.C.Single.fpclassify (v32 a))

/-- Benchmark an operation on an array of inputs of any type (as `benchR`). -/
def benchX {α : Type} [Inhabited α] (name : String) (n : Nat) (inputs : Array α)
    (op : α → UInt64) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for i in [0:n] do
    acc := acc ^^^ op inputs[i % inputs.size]!
  let t1 ← IO.monoNanosNow
  let secs := (t1 - t0).toFloat / 1e9
  let rate := n.toFloat / secs
  let us := if (name.splitOn "mix").length > 1 then s!", {(1e6 / rate * 100).round / 100} us/op" else ""
  IO.println s!"{name}: {rate.round} ops/s{us} (checksum {acc})"
  results.modify (·.push (name, rate))

/-- Random x87 encodings: sign random, biased exponent `base + [0, span)`,
`J` set. -/
def randX87 (n : Nat) (seed : UInt64) (base span : Nat) : Array X87.Ext := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:n] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    g := g2
    let se := (if b &&& 1 == 1 then 0x8000 else 0) + base + (b.toNat / 2) % span
    out := out.push ⟨a ||| 0x8000000000000000, se.toUInt16⟩
  return out

def stN (s : X87.Status) : UInt64 := (IEEEFloat.Flags.toNat s.flags).toUInt64 ^^^ (if s.c1 then 0x100 else 0)
def fxN : X87.FxamClass → UInt64
  | .unsupported => 0 | .nan => 1 | .normal => 2 | .infinity => 3 | .zero => 4 | .empty => 5
  | .denormal => 6

/-- The x87 operations on `X87.Ext`, compiled through their `@[csimp]`
hooks. -/
def benchX87 (n : Nat) (i64 i32 : Array (UInt64 × UInt64 × UInt64)) : IO Unit := do
  let wide := randX87 4096 87 0x3F00 0x200
  let ints := randX87 4096 88 0x3FF0 0x4F
  -- magnitudes 2^-15 .. 2^128: in and out of the 128-bit ranges
  let ints128 := randX87 4096 89 0x3FF0 0x90
  let b128 (v : Option (BitVec 128)) : UInt64 := match v with
    | some b => (b.toNat % 2 ^ 64).toUInt64 ^^^ (b.toNat >>> 64).toUInt64
    | none => 0xFFFF
  let b64 : Array IEEEFloat.F64 := i64.map (⟨·.1⟩)
  let b32 : Array IEEEFloat.F32 := i32.map (⟨·.1.toUInt32⟩)
  -- the checksum reads the significand word
  let u80 (x : X87.Ext) : UInt64 := x.sig
  let rm := RoundingMode.nearestEven
  benchX "x87 fld32" n b32 fun a => let r := X87.Ext.ofF32With a; u80 r.1 ^^^ stN r.2
  benchX "x87 fld64" n b64 fun a => let r := X87.Ext.ofF64With a; u80 r.1 ^^^ stN r.2
  benchX "x87 fst32 rn" n wide fun x => let r := X87.Ext.toF32With rm x; r.1.bits.toUInt64 ^^^ stN r.2
  benchX "x87 fst64 rn" n wide fun x => let r := X87.Ext.toF64With rm x; r.1.bits ^^^ stN r.2
  benchX "x87 fst64 up" n wide fun x => let r := X87.Ext.toF64With .up x; r.1.bits ^^^ stN r.2
  benchX "x87 fild 64" n b64 fun a => u80 (X87.Ext.ofInt64 a.bits.toInt64)
  benchX "x87 fild 32" n b32 fun a => u80 (X87.Ext.ofInt32 a.bits.toInt32)
  benchX "x87 ofInt64" n b64 fun a => u80 (X87.Ext.ofInt64 a.bits.toInt64)
  benchX "x87 ofUInt64" n b64 fun a => u80 (X87.Ext.ofUInt64 a.bits)
  benchX "x87 fist 64 rn" n ints fun x => let r := X87.Ext.cvt64With rm x; r.1.toUInt64 ^^^ stN r.2
  benchX "x87 fist 32 rn" n ints fun x => let r := X87.Ext.cvt32With rm x; r.1.toUInt32.toUInt64 ^^^ stN r.2
  benchX "x87 fist 16 down" n ints fun x =>
    let r := X87.Ext.cvt16With .down x; r.1.toUInt16.toUInt64 ^^^ stN r.2
  benchX "x87 fisttp 64" n ints fun x => let r := X87.Ext.cvtt64With x; r.1.toUInt64 ^^^ stN r.2
  benchX "x87 toInt64?" n ints fun x => optN (·.toUInt64) x.toInt64?
  benchX "x87 toUInt64?" n ints fun x => optN id x.toUInt64?
  benchX "x87 toInt32?" n ints fun x => optN (·.toUInt32.toUInt64) x.toInt32?
  benchX "x87 toUInt16?" n ints fun x => optN (·.toUInt64) x.toUInt16?
  benchX "x87 toInt128?" n ints128 fun x => b128 x.toInt128?
  benchX "x87 toUInt128?" n ints128 fun x => b128 x.toUInt128?
  benchX "x87 fxam" n wide fun x => let r := x.fxam; fxN r.1 ^^^ (if r.2 then 8 else 0)
  benchX "x87 fchs" n wide fun x => u80 x.neg
  benchX "x87 fabs" n wide fun x => u80 x.abs
  -- the arithmetic on normal registers
  let w2 := randX87 4096 90 0x3F00 0x200
  let w3 := randX87 4096 91 0x3F00 0x200
  let pairs := (wide.zip w2)
  let triples := (pairs.zip w3)
  let pos := wide.map X87.Ext.abs
  benchX "x87 fadd rn" n pairs fun (x, y) => let r := X87.Ext.arithWith .add rm x y; u80 r.1 ^^^ stN r.2
  benchX "x87 fsub rn" n pairs fun (x, y) => let r := X87.Ext.arithWith .sub rm x y; u80 r.1 ^^^ stN r.2
  benchX "x87 fmul rn" n pairs fun (x, y) => let r := X87.Ext.arithWith .mul rm x y; u80 r.1 ^^^ stN r.2
  benchX "x87 fdiv rn" n pairs fun (x, y) => let r := X87.Ext.arithWith .div rm x y; u80 r.1 ^^^ stN r.2
  benchX "x87 fsqrt rn" n pos fun x => let r := X87.Ext.sqrtWith rm x; u80 r.1 ^^^ stN r.2
  -- normal binary64 operands: the stores of the second operands
  let n64 : Array IEEEFloat.F64 := w2.map fun x => (X87.Ext.toF64With rm x).1
  benchX "x87 fadd m64 rn" n (wide.zip n64) fun (x, m) =>
    let r := X87.Ext.arithF64With .add rm x m; u80 r.1 ^^^ stN r.2
  benchX "x87 fma rn" n triples fun ((x, y), z) => let r := X87.Ext.fmaWith rm x y z; u80 r.1 ^^^ stN r.2
  -- the environment forms (default control word) and the C view
  let env := X87.Env.default
  let eN (r : Option (X87.Ext × X87.Env)) : UInt64 := match r with
    | some (v, e) => u80 v ^^^ (IEEEFloat.Flags.toNat e.sw.flags).toUInt64
    | none => 0
  benchX "x87 env fadd" n pairs fun (x, y) => eN (X87.Ext.arithEnv env .add x y)
  benchX "x87 env fmul" n pairs fun (x, y) => eN (X87.Ext.arithEnv env .mul x y)
  benchX "x87 env fdiv" n pairs fun (x, y) => eN (X87.Ext.arithEnv env .div x y)
  benchX "x87 env fsqrt" n pos fun x => eN (X87.Ext.sqrtEnv env x)
  benchX "x87 env fma" n triples fun ((x, y), z) => eN (X87.Ext.fmaEnv env x y z)
  -- precision control: single (24 bits) and double (53 bits), the fast
  -- implementation that the `…Exec` forms run
  benchX "x87 fadd pc53" n pairs fun (x, y) =>
    let r := X87.Fast.arithRegPC .add .double rm x y; u80 r.1 ^^^ stN r.2
  benchX "x87 fmul pc24" n pairs fun (x, y) =>
    let r := X87.Fast.arithRegPC .mul .single rm x y; u80 r.1 ^^^ stN r.2
  benchX "x87 fdiv pc53" n pairs fun (x, y) =>
    let r := X87.Fast.arithRegPC .div .double rm x y; u80 r.1 ^^^ stN r.2
  benchX "x87 fsqrt pc24" n pos fun x => let r := X87.Fast.fsqrtPC .single rm x; u80 r.1 ^^^ stN r.2
  -- the instruction under the full control word at PC double: every exception
  -- masked (`0x027F`), and the precision exception unmasked (`0x025F`)
  let sN (r : Option (X87.Step X87.Ext)) : UInt64 := match r with
    | some s => (match s.dest with | some v => u80 v | none => 0) ^^^ (s.sw.toBits.toNat.toUInt64)
    | none => 0
  let envM : X87.Env := { cw := 0x027F }
  let envP : X87.Env := { cw := 0x025F }
  benchX "x87 exec fadd unmasked-none" n pairs fun (x, y) => sN (X87.Ext.arithExec envM .add x y)
  benchX "x87 exec fadd PE-unmasked" n pairs fun (x, y) => sN (X87.Ext.arithExec envP .add x y)
  benchX "C long double add" n pairs fun (x, y) => u80 (C.LongDouble.add x y)
  benchX "C long double mul" n pairs fun (x, y) => u80 (C.LongDouble.mul x y)
  benchX "C long double div" n pairs fun (x, y) => u80 (C.LongDouble.div x y)
  benchX "C long double sqrt" n pos fun x => u80 (C.LongDouble.sqrt x)
  benchX "C long double fma" n triples fun ((x, y), z) => u80 (C.LongDouble.fma x y z)
  benchX "C long double toUInt64AnnexF" n ints fun x =>
    let r := C.LongDouble.toUInt64AnnexF x; r.1 ^^^ (IEEEFloat.Flags.toNat r.2).toUInt64
  benchX "C long double fmin" n pairs fun (x, y) => u80 (C.LongDouble.fmin x y)
  -- the hardware diff's random operands (every class, exponents near each
  -- other and near the ends of the range): add, sub, mul, div and sqrt in
  -- turn, and glibc `fmal`'s triples
  let e80 (a : Nat) : X87.Ext := X87.Ext.ofBits (X87Arith.f80 a)
  let mixGen : X87Hw.Gen (Array (Nat × X87.Ext × X87.Ext)) := do
    let mut out := #[]
    for i in [0:4096] do
      let k := i % 5
      if k == 4 then out := out.push (k, e80 (← X87Arith.randSqrt), default)
      else let (a, b) ← X87Arith.randPair80; out := out.push (k, e80 a, e80 b)
    return out
  let mix := (mixGen.run (Rng.ofSeed 92)).1
  let fmaGen : X87Hw.Gen (Array (X87.Ext × X87.Ext × X87.Ext)) := do
    let mut out := #[]
    for _ in [0:4096] do
      let v ← match X87Arith.libOps.head? with | some op => X87Arith.randArgs' op | none => pure #[]
      out := out.push (e80 v[0]!, e80 v[1]!, e80 v[2]!)
    return out
  let fmaMix := (fmaGen.run (Rng.ofSeed 93)).1
  benchX "x87 arith mix rn" (n / 4) mix fun (k, x, y) =>
    let r := match k with
      | 0 => X87.Ext.arithWith .add rm x y
      | 1 => X87.Ext.arithWith .sub rm x y
      | 2 => X87.Ext.arithWith .mul rm x y
      | 3 => X87.Ext.arithWith .div rm x y
      | _ => X87.Ext.sqrtWith rm x
    u80 r.1 ^^^ stN r.2
  benchX "x87 fma mix rn" (n / 4) fmaMix fun (x, y, z) =>
    let r := X87.Ext.fmaWith rm x y z; u80 r.1 ^^^ stN r.2
  benchX "x87 fcom" n pairs fun (x, y) =>
    let r := X87.Ext.fcom x y; (if r.codes == some (false, false, true) then 1 else 0) ^^^ stN r.status
  -- the reference on the same inputs, for comparison
  benchX "x87 ref fst64 rn" (n / 20) wide fun x =>
    let r := X87.Ref.fst64 rm x.toBits; r.1.toNat.toUInt64 ^^^ stN r.2
  benchX "x87 ref fist 64 rn" (n / 20) ints fun x =>
    let r := X87.Ref.fist rm 64 x.toBits; r.1.toNat.toUInt64 ^^^ stN r.2
  benchX "x87 ref toInt128?" (n / 20) ints128 fun x => b128 (X87.Ref.toInt128? x.toBits)
  benchX "x87 ref fld64" (n / 20) b64 fun a =>
    let r := X87.Ref.fld64 a.toBits; u80 (X87.Ext.ofBits r.1) ^^^ stN r.2

/-- Random binary128 operand triples: sign and a 112-bit fraction random, the
biased exponent mostly within `0x3FFF ± 0x60` (so sums and products overlap),
with one operand in eight drawn from a special class (zero, subnormal,
infinity, NaN, or a random exponent). -/
def randF128 (n : Nat) (seed : UInt64) : Array (BitVec 128 × BitVec 128 × BitVec 128) := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  let one (g : Rng) : BitVec 128 × Rng :=
    let (hi, g) := g.next
    let (lo, g) := g.next
    let (sel, g) := g.below 16
    let (eb, g) := g.below 0xC0
    let (e2, g) := g.below 0x7FFF
    let s := hi.toNat >>> 63
    let frac := (hi.toNat % 2 ^ 48) * 2 ^ 64 + lo.toNat
    let be := match sel with
      | 0 => 0 | 1 => 0x7FFF | 2 => e2 | _ => 0x3FFF - 0x60 + eb
    let frac := if sel == 0 && hi &&& 0x100 == 0 then 0 else frac
    let frac := if sel == 1 && hi &&& 0x100 == 0 then 0 else frac
    (BitVec.ofNat 128 (s * 2 ^ 127 + be * 2 ^ 112 + frac), g)
  for _ in [0:n] do
    let (a, g1) := one g
    let (b, g2) := one g1
    let (c, g3) := one g2
    g := g3
    out := out.push (a, b, c)
  return out

/-- The binary128 API (`AArch64Float.F128`, compiled through its `@[csimp]`
hooks) under the default environment. -/
def benchF128 (n : Nat) : IO Unit := do
  let xs := randF128 4096 128
  let e := AArch64Float.Env.default
  let u (x : BitVec 128) : UInt64 := (x.toNat % 2 ^ 64).toUInt64 ^^^ (x.toNat >>> 64).toUInt64
  let fl (r : BitVec 128 × IEEEFloat.Flags) : UInt64 := u r.1
  let ob' (r : Bool × IEEEFloat.Flags) : UInt64 := if r.1 then 1 else 0
  let i64 : Array (BitVec 64 × BitVec 64 × BitVec 64) := (randInputs .f64 4096 7).map
    fun (a, b, c) => (a.toBitVec, b.toBitVec, c.toBitVec)
  benchX "f128 add" n xs fun (a, b, _) => fl (AArch64Float.F128.addWith e a b)
  benchX "f128 sub" n xs fun (a, b, _) => fl (AArch64Float.F128.subWith e a b)
  benchX "f128 mul" n xs fun (a, b, _) => fl (AArch64Float.F128.mulWith e a b)
  benchX "f128 div" n xs fun (a, b, _) => fl (AArch64Float.F128.divWith e a b)
  benchX "f128 sqrt" n xs fun (a, _, _) => fl (AArch64Float.F128.sqrtWith e a)
  benchX "f128 fma" n xs fun (a, b, c) => fl (AArch64Float.F128.fmaWith e a b c)
  benchX "f128 toF64" n xs fun (a, _, _) => (AArch64Float.F128.toF64With e a).1.toNat.toUInt64
  benchX "f128 ofF64" n i64 fun (a, _, _) => fl (AArch64Float.F128.ofF64With e a)
  benchX "f128 truncInt64" n xs fun (a, _, _) => (AArch64Float.F128.truncInt64 a).1.toNat.toUInt64
  benchX "f128 ofInt64" n i64 fun (a, _, _) => fl (AArch64Float.F128.ofInt64With e a)
  benchX "f128 lt" n xs fun (a, b, _) => ob' (AArch64Float.F128.ltWith a b)
  benchX "f128 eq" n xs fun (a, b, _) => ob' (AArch64Float.F128.eqWith a b)

/-- The x87 operations with a hard throughput target (PLAN.md): the fast
path on normal registers, directly, through the environment wrappers,
through the C view, and under precision control and the full control word. -/
def x87Floor : List String :=
  ["x87 fadd rn", "x87 fmul rn", "x87 fdiv rn", "x87 fsqrt rn", "x87 fma rn",
   "x87 env fadd", "x87 env fmul", "x87 env fdiv", "x87 env fsqrt", "x87 env fma",
   "C long double add", "C long double mul", "C long double div", "C long double sqrt",
   "C long double fma", "C long double toUInt64AnnexF", "C long double fmin",
   "x87 fadd pc53", "x87 fmul pc24", "x87 fdiv pc53", "x87 fsqrt pc24",
   "x87 exec fadd unmasked-none", "x87 exec fadd PE-unmasked"]

/-- `--floor <ops/s>`: each of `x87Floor` must reach `floor` ops/s. -/
def checkFloor (floor : Nat) : IO UInt32 := do
  let rs ← results.get
  let mut bad := 0
  for nm in x87Floor do
    match rs.find? (·.1 == nm) with
    | none => IO.println s!"MISSING {nm}: not measured"; bad := bad + 1
    | some (_, r) =>
      if r < floor.toFloat then
        IO.println s!"BELOW FLOOR {nm}: {r.round} ops/s < {floor}"; bad := bad + 1
      else IO.println s!"ok {nm}: {r.round} ops/s (floor {floor})"
  IO.println s!"x87 floor check: {bad} failures"
  return if bad == 0 then 0 else 1

/-- Operand triples of finite binary64 (`w = 64`) or binary32 (`w = 32`)
values with exponents near the bias and the sign bit `neg`, as `BitVec`
values built before timing (issue #54: a `BitVec 64` at or above `2 ^ 63`,
such as a negative double, is a big `Nat`). -/
def nsInputs (w : Nat) (neg : Bool) (n : Nat) : Array (BitVec w × BitVec w × BitVec w) := Id.run do
  let mut s : UInt64 := 0x9E3779B97F4A7C15
  let mut out := #[]
  for _ in [0:3 * n] do
    s := s * 6364136223846793005 + 1442695040888963407
    -- exponent within 24 of the bias, random fraction
    let x : Nat :=
      if w == 64 then
        ((if neg then 1 else 0) <<< 63) ||| ((1011 + ((s >>> 58) % 24).toNat) <<< 52) |||
          ((s >>> 6) &&& 0xFFFFFFFFFFFFF).toNat
      else
        ((if neg then 1 else 0) <<< 31) ||| ((115 + ((s >>> 58) % 24).toNat) <<< 23) |||
          ((s >>> 6) &&& 0x7FFFFF).toNat
    out := out.push (BitVec.ofNat w x)
  return (Array.range n).map fun i => (out[3 * i]!, out[3 * i + 1]!, out[3 * i + 2]!)

/-- Nanoseconds per call of `op` over `inputs` (`reps` passes). -/
@[specialize] def nsLoop {w : Nat} (reps : Nat) (inputs : Array (BitVec w × BitVec w × BitVec w))
    (op : BitVec w → BitVec w → BitVec w → UInt64) : IO (Float × UInt64) := do
  let t0 ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for _ in [0:reps] do
    for (a, b, c) in inputs do
      acc := acc ^^^ op a b c
  let t1 ← IO.monoNanosNow
  return ((t1 - t0).toFloat / (reps * inputs.size).toFloat, acc)

/-- A result read in test code, all 64 bits of it.  On a 64-bit host this
is one load: `USize.ofNat` reads the low word of a big `Nat` without the
temporaries of `UInt64.ofNat`. -/
@[inline] def nsRead {w : Nat} (r : BitVec w) : UInt64 :=
  if System.Platform.numBits = 64 then (USize.ofNat r.toNat).toUInt64 else r.toNat.toUInt64

/-- The loop and the result read alone: an entry point returning its first operand. -/
@[noinline] def nsFloor {w : Nat} (a _b _c : BitVec w) : BitVec w := a

/-- One `nativens` line. -/
@[specialize] def nsRow {w : Nat} (reps : Nat) (sg name : String)
    (inputs : Array (BitVec w × BitVec w × BitVec w))
    (op : BitVec w → BitVec w → BitVec w → UInt64) : IO Unit := do
  let (t, ck) ← nsLoop reps inputs op
  results.modify (·.push (s!"ns {name} {sg}", 1e9 / t))
  IO.println s!"ns {name} {sg}: {t} ns/call (checksum {ck})"

/-- Nanoseconds per call of `op` over `inputs` (`reps` passes), any operand type. -/
@[specialize] def nsLoopV {α : Type} (reps : Nat) (inputs : Array α) (op : α → UInt64) :
    IO (Float × UInt64) := do
  let t0 ← IO.monoNanosNow
  let mut acc : UInt64 := 0
  for _ in [0:reps] do
    for a in inputs do
      acc := acc ^^^ op a
  let t1 ← IO.monoNanosNow
  return ((t1 - t0).toFloat / (reps * inputs.size).toFloat, acc)

/-- One `nativens` line on value-type operands. -/
@[specialize] def nsRowV {α : Type} (reps : Nat) (sg name : String) (inputs : Array (α × α × α))
    (op : α → α → α → UInt64) : IO Unit := do
  let (t, ck) ← nsLoopV reps inputs fun (a, b, c) => op a b c
  results.modify (·.push (s!"ns {name} {sg}", 1e9 / t))
  IO.println s!"ns {name} {sg}: {t} ns/call (checksum {ck})"

/-- The loop alone on value-type operands. -/
@[noinline] def nsFloorV {α : Type} (a _b _c : α) : α := a

/-- `nativens`: nanoseconds per call of the native entry points of both
APIs, on positive and on negative operands (issue #54).  Negative operands
of `mul` and `div` give positive results; `sqrt` of a negative operand is
invalid and takes the integer fallback. -/
def benchNativeNs (n : Nat) : IO Unit := do
  -- an odd number of passes, so that the checksum does not cancel
  let reps := (n / 4096) ||| 1
  for neg in [false, true] do
    let sg := if neg then "neg" else "pos"
    let i64 := nsInputs 64 neg 4096
    let i32 := nsInputs 32 neg 4096
    let row {w : Nat} := nsRow (w := w) reps sg
    let f64 := i64.map fun (a, b, c) => (F64.ofBits a, F64.ofBits b, F64.ofBits c)
    let f32 := i32.map fun (a, b, c) => (F32.ofBits a, F32.ofBits b, F32.ofBits c)
    row "floor f64" i64 fun a b c => nsRead (nsFloor a b c)
    nsRowV reps sg "floor F64" f64 fun a b c => (nsFloorV a b c : F64).bits
    nsRowV reps sg "x86 f64 add" f64 fun a b _ => (F64.add a b).bits
    nsRowV reps sg "x86 f64 sub" f64 fun a b _ => (F64.sub a b).bits
    nsRowV reps sg "x86 f64 mul" f64 fun a b _ => (F64.mul a b).bits
    nsRowV reps sg "x86 f64 div" f64 fun a b _ => (F64.div a b).bits
    nsRowV reps sg "x86 f64 sqrt" f64 fun a _ _ => (F64.sqrt a).bits
    nsRowV reps sg "x86 f64 fma" f64 fun a b c => (F64.fma a b c).bits
    nsRowV reps sg "a64 f64 add" f64 fun a b _ => BenchWord.word (AArch64Float.F64.add a b)
    nsRowV reps sg "a64 f64 sub" f64 fun a b _ => BenchWord.word (AArch64Float.F64.sub a b)
    nsRowV reps sg "a64 f64 mul" f64 fun a b _ => BenchWord.word (AArch64Float.F64.mul a b)
    nsRowV reps sg "a64 f64 div" f64 fun a b _ => BenchWord.word (AArch64Float.F64.div a b)
    nsRowV reps sg "a64 f64 sqrt" f64 fun a _ _ => BenchWord.word (AArch64Float.F64.sqrt a)
    nsRowV reps sg "a64 f64 fma" f64 fun a b c => BenchWord.word (AArch64Float.F64.madd a b c)
    row "floor f32" i32 fun a b c => nsRead (nsFloor a b c)
    nsRowV reps sg "floor F32" f32 fun a b c => (nsFloorV a b c : F32).bits.toUInt64
    nsRowV reps sg "x86 f32 add" f32 fun a b _ => (F32.add a b).bits.toUInt64
    nsRowV reps sg "x86 f32 sub" f32 fun a b _ => (F32.sub a b).bits.toUInt64
    nsRowV reps sg "x86 f32 mul" f32 fun a b _ => (F32.mul a b).bits.toUInt64
    nsRowV reps sg "x86 f32 div" f32 fun a b _ => (F32.div a b).bits.toUInt64
    nsRowV reps sg "x86 f32 sqrt" f32 fun a _ _ => (F32.sqrt a).bits.toUInt64
    nsRowV reps sg "x86 f32 fma" f32 fun a b c => (F32.fma a b c).bits.toUInt64
    nsRowV reps sg "a64 f32 add" f32 fun a b _ => BenchWord.word (AArch64Float.F32.add a b)
    nsRowV reps sg "a64 f32 sub" f32 fun a b _ => BenchWord.word (AArch64Float.F32.sub a b)
    nsRowV reps sg "a64 f32 mul" f32 fun a b _ => BenchWord.word (AArch64Float.F32.mul a b)
    nsRowV reps sg "a64 f32 div" f32 fun a b _ => BenchWord.word (AArch64Float.F32.div a b)
    nsRowV reps sg "a64 f32 sqrt" f32 fun a _ _ => BenchWord.word (AArch64Float.F32.sqrt a)
    nsRowV reps sg "a64 f32 fma" f32 fun a b c => BenchWord.word (AArch64Float.F32.madd a b c)
    nsRowV reps sg "x86 f64 ofUInt64" f64 fun a _ _ => (F64.ofUInt64 a.bits).bits
    nsRowV reps sg "x86 f64 ofInt64" f64 fun a _ _ => (F64.ofInt64 a.bits.toInt64).bits
    nsRowV reps sg "a64 f64 cvtzs64" f64 fun a _ _ => BenchWord.word (AArch64Float.F64.cvtzs64 a)
    nsRowV reps sg "a64 f64 cvtzu64" f64 fun a _ _ => BenchWord.word (AArch64Float.F64.cvtzu64 a)
    let fl (f : Flags) : UInt64 := (IEEEFloat.Flags.toNat f).toUInt64
    let cm (c : Spec.Cmp) : UInt64 := (X86Float.SSE.rflags c).toUInt64
    let oi (r : Option Int64) : UInt64 := match r with | some v => v.toUInt64 | none => 0x55
    let rm := RoundingMode.nearestEven
    nsRowV reps sg "x86 f64 addWith" f64 fun a b _ => let r := F64.addWith rm a b; r.1.bits ^^^ fl r.2
    nsRowV reps sg "x86 f64 mulWith" f64 fun a b _ => let r := F64.mulWith rm a b; r.1.bits ^^^ fl r.2
    nsRowV reps sg "x86 f64 divWith" f64 fun a b _ => let r := F64.divWith rm a b; r.1.bits ^^^ fl r.2
    nsRowV reps sg "x86 f64 fmaWith" f64 fun a b c => let r := F64.fmaWith rm a b c; r.1.bits ^^^ fl r.2
    nsRowV reps sg "x86 f64 cmp" f64 fun a b _ => cm (F64.cmp a b)
    nsRowV reps sg "x86 f64 ucomi" f64 fun a b _ => let r := F64.ucomi a b; cm r.1 ^^^ fl r.2
    nsRowV reps sg "x86 f64 lt" f64 fun a b _ => if F64.lt a b then 1 else 0
    nsRowV reps sg "x86 f64 cvtt32" f64 fun a _ _ => (F64.cvtt32 a).toUInt32.toUInt64
    nsRowV reps sg "x86 f64 cvtt64" f64 fun a _ _ => (F64.cvtt64 a).toUInt64
    nsRowV reps sg "x86 f64 cvtt64With" f64 fun a _ _ => let r := F64.cvtt64With a; r.1.toUInt64 ^^^ fl r.2
    nsRowV reps sg "x86 f64 toInt64?" f64 fun a _ _ => oi (F64.toInt64? a)
    nsRowV reps sg "x86 f32 addWith" f32 fun a b _ => let r := F32.addWith rm a b; r.1.bits.toUInt64 ^^^ fl r.2
    nsRowV reps sg "x86 f32 ucomi" f32 fun a b _ => let r := F32.ucomi a b; cm r.1 ^^^ fl r.2
    nsRowV reps sg "x86 f32 cvtt32" f32 fun a _ _ => (F32.cvtt32 a).toUInt32.toUInt64
    nsRowV reps sg "x86 f32 cvtt64" f32 fun a _ _ => (F32.cvtt64 a).toUInt64
    nsRowV reps sg "x86 consumer fminF64" f64 fun a b _ => (Consumer.fminF64 a b).bits
    nsRowV reps sg "x86 consumer fmaxF64" f64 fun a b _ => (Consumer.fmaxF64 a b).bits
    nsRowV reps sg "x86 consumer fabsF64" f64 fun a _ _ => (Consumer.fabsF64 a).bits
    nsRowV reps sg "x86 consumer fnegF64" f64 fun a _ _ => (Consumer.fnegF64 a).bits
    nsRowV reps sg "x86 consumer fminF32" f32 fun a b _ => (Consumer.fminF32 a b).bits.toUInt64
    nsRowV reps sg "x86 consumer u64ToF64With" f64 fun a _ _ =>
      let r := Consumer.u64ToF64With rm a.bits; r.1.bits ^^^ fl r.2
    nsRowV reps sg "x86 consumer u64ToF32With" f64 fun a _ _ =>
      let r := Consumer.u64ToF32With rm a.bits; r.1.bits.toUInt64 ^^^ fl r.2
    nsRowV reps sg "x86 C double fmin" f64 fun a b _ => (C.Double.fmin a b).bits

/-- `valuens`: nanoseconds per call of the architecture-neutral functions of
the value types (`IEEEFloat.F64`/`F32`, compiled through their word-level
`@[csimp]` hooks) on positive and negative finite operands, and the generic
decoder (`Bits.isNaN`) for scale. -/
def benchValueNs (n : Nat) : IO Unit := do
  let reps := (n / 4096) ||| 1
  let ob (b : Bool) : UInt64 := if b then 1 else 0
  let optN (r : Option Rat) : UInt64 := match r with | some q => q.den.toUInt64 | none => 0x55
  for neg in [false, true] do
    let sg := if neg then "neg" else "pos"
    let b64 := (nsInputs 64 neg 4096).map (·.1)
    let b32 := (nsInputs 32 neg 4096).map (·.1)
    let v64 := b64.map IEEEFloat.F64.ofBits
    let v32 := b32.map IEEEFloat.F32.ofBits
    let row {α : Type} (name : String) (xs : Array α) (op : α → UInt64) : IO Unit := do
      let (t, ck) ← nsLoopV reps xs op
      results.modify (·.push (s!"ns {name} {sg}", 1e9 / t))
      IO.println s!"ns {name} {sg}: {t} ns/call (checksum {ck})"
    -- the generic decoder, which the value types ran before their hooks
    row "decoder f64 isNaN" b64 fun a => ob (IEEEFloat.Bits.isNaN (f := Format.binary64) a)
    row "value f64 isNaN" v64 fun a => ob a.isNaN
    row "value f64 cls" v64 fun a => clsN a.cls
    row "value f64 isFinite" v64 fun a => ob a.isFinite
    row "value f64 neg" v64 fun a => a.neg.bits
    row "value f64 abs" v64 fun a => a.abs.bits
    row "value f64 toRat?" v64 fun a => optN a.toRat?
    row "value f32 isNaN" v32 fun a => ob a.isNaN
    row "value f32 neg" v32 fun a => a.neg.bits.toUInt64

/-- The x86 binary16 and bfloat16 API (`X86Float.F16`/`BF16`), which runs the
specification at the 16-bit formats: random operands of each format. -/
def benchHalf (n : Nat) (normalOnly : Bool) : IO Unit := do
  -- with `normal`, only triples of normal operands of the row's source format
  let fin (e fb : Nat) (x : UInt64) : Bool :=
    let be := (x >>> fb.toUInt64) &&& ((1 <<< e.toUInt64) - 1)
    be != 0 && be != (1 <<< e.toUInt64) - 1
  let filt (e fb : Nat) (xs : Array (UInt64 × UInt64 × UInt64)) :=
    if normalOnly then xs.filter (fun (a, b, c) => fin e fb a && fin e fb b && fin e fb c) else xs
  let h16 := filt 5 10 ((randInputsF ⟨5, 11⟩ 4096 7).map fun (a, b, c) =>
    (a &&& 0xFFFF, b &&& 0xFFFF, c &&& 0xFFFF))
  let hb16 := filt 8 7 ((randInputsF ⟨8, 8⟩ 4096 7).map fun (a, b, c) =>
    (a &&& 0xFFFF, b &&& 0xFFFF, c &&& 0xFFFF))
  let i32 := filt 8 23 (randInputs .f32 4096 7)
  let i64 := filt 11 52 (randInputs .f64 4096 7)
  -- signed integers of magnitude below 2^17, about half of them past the
  -- binary16 overflow threshold 65520
  let ints : Array (UInt64 × UInt64 × UInt64) := Id.run do
    let mut g := Rng.ofSeed 11
    let mut out := #[]
    for _ in [0:4096] do
      let (r, g') := g.next
      g := g'
      let m := (r >>> 8) % 131072
      out := out.push (if r &&& 1 == 1 then 0 - m else m, (0 : UInt64), (0 : UInt64))
    return out
  let rm := RoundingMode.nearestEven
  let h (x : UInt64) : IEEEFloat.F16 := ⟨x.toUInt16⟩
  let hb (x : UInt64) : IEEEFloat.BF16 := ⟨x.toUInt16⟩
  let o16 {α : Type} (g : α → UInt16) (r : α × IEEEFloat.Flags) : UInt64 := (g r.1).toUInt64
  let o {α : Type} [BenchWord α] (r : α × IEEEFloat.Flags) : UInt64 := BenchWord.word r.1
  benchR "x86 f16 add" n h16 fun a b _ => o16 (·.bits) (X86Float.F16.addWith rm (h a) (h b))
  benchR "x86 f16 mul" n h16 fun a b _ => o16 (·.bits) (X86Float.F16.mulWith rm (h a) (h b))
  benchR "x86 f16 div" n h16 fun a b _ => o16 (·.bits) (X86Float.F16.divWith rm (h a) (h b))
  benchR "x86 f16 sqrt" n h16 fun a _ _ => o16 (·.bits) (X86Float.F16.sqrtWith rm (h a))
  benchR "x86 f16 fma" n h16 fun a b c => o16 (·.bits) (X86Float.F16.fmaWith rm (h a) (h b) (h c))
  benchR "x86 f16 add (proj)" n h16 fun a b _ => (X86Float.F16.add (h a) (h b)).bits.toUInt64
  benchR "x86 f16 min" n h16 fun a b _ => o16 (·.bits) (X86Float.F16.minWith (h a) (h b))
  benchR "x86 f16 cmpRflags" n h16 fun a b _ => X86Float.F16.cmpRflags (h a) (h b)
  benchR "x86 f16 lt" n h16 fun a b _ => ob (X86Float.F16.lt (h a) (h b))
  benchR "x86 f16 isNaN" n h16 fun a _ _ => ob (h a).isNaN
  benchR "x86 f16 neg" n h16 fun a _ _ => (h a).neg.bits.toUInt64
  benchR "x86 f16 ofInt32" n ints fun a _ _ => (X86Float.F16.ofInt32 a.toUInt32.toInt32).bits.toUInt64
  benchR "x86 f16 toInt32?" n h16 fun a _ _ => optN (·.toUInt32.toUInt64) (X86Float.F16.toInt32? (h a))
  benchR "x86 f16->f32" n h16 fun a _ _ => o (X86Float.F16.toF32With (h a))
  benchR "x86 f16->f64" n h16 fun a _ _ => o (X86Float.F16.toF64With (h a))
  benchR "x86 f32->f16" n i32 fun a _ _ => o16 (·.bits) (X86Float.F16.ofF32With rm (fv32 a))
  benchR "x86 f64->f16" n i64 fun a _ _ => o16 (·.bits) (X86Float.F16.ofF64With rm (fv64 a))
  benchR "x86 bf16 add" n hb16 fun a b _ => o16 (·.bits) (X86Float.BF16.addWith rm (hb a) (hb b))
  benchR "x86 bf16 mul" n hb16 fun a b _ => o16 (·.bits) (X86Float.BF16.mulWith rm (hb a) (hb b))
  benchR "x86 bf16 fma" n hb16 fun a b c => o16 (·.bits) (X86Float.BF16.fmaWith rm (hb a) (hb b) (hb c))
  benchR "x86 bf16->f32" n hb16 fun a _ _ => o (X86Float.BF16.toF32With (hb a))
  benchR "x86 f32->bf16" n i32 fun a _ _ => o16 (·.bits) (X86Float.BF16.ofF32With rm (fv32 a))

def main (args0 : List String) : IO UInt32 := do
  let (check, floor, args) := match args0 with
    | "--check" :: p :: rest => (some p, none, rest)
    | "--floor" :: f :: rest => (none, some f, rest)
    | a => (none, none, a)
  let n := (args.head? >>= String.toNat?).getD 200000
  let finite (w : Nat) (x : UInt64) : Bool :=
    let e := if w == 64 then (x >>> 52) &&& 0x7FF else (x >>> 23) &&& 0xFF
    e != 0 && e != (if w == 64 then 0x7FF else 0xFF)
  let normalOnly := args.contains "normal"
  let filt (w : Nat) (xs : Array (UInt64 × UInt64 × UInt64)) :=
    if normalOnly then xs.filter (fun (a, b, c) => finite w a && finite w b && finite w c) else xs
  let i64 := filt 64 (randInputs .f64 4096 7)
  let i32 := filt 32 (randInputs .f32 4096 7)
  let rm := RoundingMode.nearestEven
  let only := (args.drop 1).filter (· != "normal")
  let impls := [("spec", specImpl), ("ref", refImpl), ("fast", fastImpl)].filter
    fun (nm, _) => only.isEmpty || only.contains nm
  for (nm, I) in impls do
    benchR s!"{nm} f64 add" n i64 fun a b _ => (I.add B64 rm (b64 a) (b64 b)).1.toNat.toUInt64
    benchR s!"{nm} f64 mul" n i64 fun a b _ => (I.mul B64 rm (b64 a) (b64 b)).1.toNat.toUInt64
    benchR s!"{nm} f64 div" n i64 fun a b _ => (I.div B64 rm (b64 a) (b64 b)).1.toNat.toUInt64
    benchR s!"{nm} f64 sqrt" n i64 fun a _ _ => (I.sqrt B64 rm (b64 a)).1.toNat.toUInt64
    benchR s!"{nm} f64 fma" n i64 fun a b c => (I.fma B64 rm (b64 a) (b64 b) (b64 c)).1.toNat.toUInt64
    benchR s!"{nm} f64 sub" n i64 fun a b _ => (I.sub B64 rm (b64 a) (b64 b)).1.toNat.toUInt64
    benchR s!"{nm} f32 add" n i32 fun a b _ => (I.add B32 rm (b32 a) (b32 b)).1.toNat.toUInt64
    benchR s!"{nm} f32 mul" n i32 fun a b _ => (I.mul B32 rm (b32 a) (b32 b)).1.toNat.toUInt64
    benchR s!"{nm} f32 div" n i32 fun a b _ => (I.div B32 rm (b32 a) (b32 b)).1.toNat.toUInt64
    benchR s!"{nm} f32 sqrt" n i32 fun a _ _ => (I.sqrt B32 rm (b32 a)).1.toNat.toUInt64
    benchR s!"{nm} f32 fma" n i32 fun a b c => (I.fma B32 rm (b32 a) (b32 b) (b32 c)).1.toNat.toUInt64
    benchR s!"{nm} f64->f32" n i64 fun a _ _ => (I.convert B64 B32 rm (b64 a)).1.toNat.toUInt64
    benchR s!"{nm} f32->f64" n i32 fun a _ _ => (I.convert B32 B64 rm (b32 a)).1.toNat.toUInt64
    benchR s!"{nm} f64 ofInt64" n i64 fun a _ _ => (I.ofInt B64 rm (int64Of a)).1.toNat.toUInt64
    benchR s!"{nm} f64 cvtt64" n i64 fun a _ _ => (I.cvtt B64 64 (b64 a)).1.toNat.toUInt64
    benchR s!"{nm} f64 ucomi" n i64 fun a b _ => (X86Float.SSE.rflags (I.ucomi B64 (b64 a) (b64 b)).1).toUInt64
    benchR s!"{nm} f64 min" n i64 fun a b _ => (I.min B64 (b64 a) (b64 b)).1.toNat.toUInt64
  if only.isEmpty || only.contains "api" then
    -- the public `F32`/`F64` API (`Spec`-defined, compiled via the `@[csimp]` hooks)
    benchR "api f64 add" n i64 fun a b _ => (F64.addWith rm (fv64 a) (fv64 b)).1.bits
    benchR "api f64 sub" n i64 fun a b _ => (F64.subWith rm (fv64 a) (fv64 b)).1.bits
    benchR "api f64 mul" n i64 fun a b _ => (F64.mulWith rm (fv64 a) (fv64 b)).1.bits
    benchR "api f64 div" n i64 fun a b _ => (F64.divWith rm (fv64 a) (fv64 b)).1.bits
    benchR "api f64 sqrt" n i64 fun a _ _ => (F64.sqrtWith rm (fv64 a)).1.bits
    benchR "api f64 fma" n i64 fun a b c => (F64.fmaWith rm (fv64 a) (fv64 b) (fv64 c)).1.bits
    benchR "api f32 add" n i32 fun a b _ => (F32.addWith rm (fv32 a) (fv32 b)).1.bits.toUInt64
    benchR "api f32 mul" n i32 fun a b _ => (F32.mulWith rm (fv32 a) (fv32 b)).1.bits.toUInt64
    benchR "api f32 div" n i32 fun a b _ => (F32.divWith rm (fv32 a) (fv32 b)).1.bits.toUInt64
    benchR "api f32 sqrt" n i32 fun a _ _ => (F32.sqrtWith rm (fv32 a)).1.bits.toUInt64
    benchR "api f32 fma" n i32 fun a b c => (F32.fmaWith rm (fv32 a) (fv32 b) (fv32 c)).1.bits.toUInt64
    benchR "api f64->f32" n i64 fun a _ _ => (F64.toF32With rm (fv64 a)).1.bits.toUInt64
    benchR "api f32->f64" n i32 fun a _ _ => (F32.toF64With (fv32 a)).1.bits
    benchR "api f64 ucomi" n i64 fun a b _ => (X86Float.SSE.rflags (F64.ucomi (fv64 a) (fv64 b)).1).toUInt64
    benchR "api f64 min" n i64 fun a b _ => (F64.minWith (fv64 a) (fv64 b)).1.bits
    benchR "api f64 cvtt64" n i64 fun a _ _ => (F64.cvtt64With (fv64 a)).1.toUInt64
    benchR "api f64 ofInt64" n i64 fun a _ _ => (F64.ofInt64With rm a.toInt64).1.bits
    -- the cost of the `BitVec` boundary alone (an `f64` with the sign bit set is a big `Nat`)
    benchR "api f64 BitVec round trip" n i64 fun a _ _ => a.toBitVec.toNat.toUInt64
    benchR "api f32 BitVec round trip" n i32 fun a _ _ => a.toUInt32.toBitVec.toNat.toUInt64
    -- the default-rounding projections, the bit operations and classification
    benchR "api f64 add (proj)" n i64 fun a b _ => (F64.add (fv64 a) (fv64 b)).bits
    benchR "api f32 add (proj)" n i32 fun a b _ => (F32.add (fv32 a) (fv32 b)).bits.toUInt64
    benchR "api f64 neg" n i64 fun a _ _ => (F64.neg (fv64 a)).bits
    benchR "api f64 abs" n i64 fun a _ _ => (F64.abs (fv64 a)).bits
    benchR "api f32 neg" n i32 fun a _ _ => (F32.neg (fv32 a)).bits.toUInt64
    benchR "api f32 abs" n i32 fun a _ _ => (F32.abs (fv32 a)).bits.toUInt64
    benchR "api f64 defaultNaN" n i64 fun a _ _ => a ^^^ F64.defaultNaN.bits
    benchR "api f32 defaultNaN" n i32 fun a _ _ => a ^^^ F32.defaultNaN.bits.toUInt64
    benchR "api f64 cls" n i64 fun a _ _ => clsN (F64.cls (fv64 a))
    benchR "api f64 isNaN" n i64 fun a _ _ => ob (F64.isNaN (fv64 a))
    benchR "api f64 isSNaN" n i64 fun a _ _ => ob (F64.isSNaN (fv64 a))
    benchR "api f64 isInf" n i64 fun a _ _ => ob (F64.isInf (fv64 a))
    benchR "api f64 isZero" n i64 fun a _ _ => ob (F64.isZero (fv64 a))
    benchR "api f64 isFinite" n i64 fun a _ _ => ob (F64.isFinite (fv64 a))
    benchR "api f64 isSubnormal" n i64 fun a _ _ => ob (F64.isSubnormal (fv64 a))
    benchR "api f32 cls" n i32 fun a _ _ => clsN (F32.cls (fv32 a))
    benchR "api f32 isNaN" n i32 fun a _ _ => ob (F32.isNaN (fv32 a))
    benchR "api f32 isSNaN" n i32 fun a _ _ => ob (F32.isSNaN (fv32 a))
    benchR "api f32 isInf" n i32 fun a _ _ => ob (F32.isInf (fv32 a))
    benchR "api f32 isZero" n i32 fun a _ _ => ob (F32.isZero (fv32 a))
    benchR "api f32 isFinite" n i32 fun a _ _ => ob (F32.isFinite (fv32 a))
    benchR "api f32 isSubnormal" n i32 fun a _ _ => ob (F32.isSubnormal (fv32 a))
    benchR "api f64 toRat?" n i64 fun a _ _ =>
      optN (fun q => q.num.toInt64.toUInt64 ^^^ q.den.toUInt64) (F64.toRat? (fv64 a))
    benchR "api f32 toRat?" n i32 fun a _ _ =>
      optN (fun q => q.num.toInt64.toUInt64 ^^^ q.den.toUInt64) (F32.toRat? (fv32 a))
    benchR "api f64 cmpRflags" n i64 fun a b _ => (F64.cmpRflags (fv64 a) (fv64 b))
    -- the comparison with a predicate argument, cycling through the predicates
    let preds : Array IEEEFloat.CmpPred :=
      #[.eq, .ne, .lt, .le, .gt, .ge, .ult, .ule, .ugt, .uge, .unordered, .ordered]
    benchR "api f64 cmpPred" n i64 fun a b c => ob (F64.cmpPred preds[(c % 12).toNat]! (fv64 a) (fv64 b))
    benchR "api f32 cmpPred" n i32 fun a b c =>
      ob (F32.cmpPred preds[(c % 12).toNat]! (fv32 a) (fv32 b))
    -- float to integer, ordinary-C form
    benchR "api f64 toInt32?" n i64 fun a _ _ => optN (·.toUInt32.toUInt64) (F64.toInt32? (fv64 a))
    benchR "api f64 toInt64?" n i64 fun a _ _ => optN (·.toUInt64) (F64.toInt64? (fv64 a))
    benchR "api f64 toUInt32?" n i64 fun a _ _ => optN (·.toUInt64) (F64.toUInt32? (fv64 a))
    benchR "api f64 toUInt64?" n i64 fun a _ _ => optN id (F64.toUInt64? (fv64 a))
    benchR "api f32 toInt32?" n i32 fun a _ _ => optN (·.toUInt32.toUInt64) (F32.toInt32? (fv32 a))
    benchR "api f32 toInt64?" n i32 fun a _ _ => optN (·.toUInt64) (F32.toInt64? (fv32 a))
    benchR "api f32 toUInt32?" n i32 fun a _ _ => optN (·.toUInt64) (F32.toUInt32? (fv32 a))
    benchR "api f32 toUInt64?" n i32 fun a _ _ => optN id (F32.toUInt64? (fv32 a))
    -- the C view (X86Float/C/Basic.lean)
    benchR "api C double add" n i64 fun a b _ => (C.Double.add (fv64 a) (fv64 b)).bits
    benchR "api C double lt" n i64 fun a b _ => ob (C.Double.lt (fv64 a) (fv64 b))
    benchR "api C double fmin" n i64 fun a b _ => (C.Double.fmin (fv64 a) (fv64 b)).bits
    benchR "api C double fmax" n i64 fun a b _ => (C.Double.fmax (fv64 a) (fv64 b)).bits
    benchR "api C double copysign" n i64 fun a b _ => (C.Double.copysign (fv64 a) (fv64 b)).bits
    benchR "api C double neg" n i64 fun a _ _ => (C.Double.neg (fv64 a)).bits
    benchR "api C double signbit" n i64 fun a _ _ => ob (C.Double.signbit (fv64 a))
    benchR "api C double isnan" n i64 fun a _ _ => ob (C.Double.isnan (fv64 a))
    benchR "api C double fpclassify" n i64 fun a _ _ => catN (C.Double.fpclassify (fv64 a))
    benchR "api C double toInt32?" n i64 fun a _ _ => optN (·.toUInt32.toUInt64) (C.Double.toInt32? (fv64 a))
    -- the Annex F unsigned conversions (integer kernel `IEEEFloat.Fast.toUIntAnnexFU`)
    benchR "api C double toUInt64AnnexF" n i64 fun a _ _ =>
      let r := C.Double.toUInt64AnnexF (fv64 a); r.1 ^^^ (IEEEFloat.Flags.toNat r.2).toUInt64
    benchR "api C float toUInt64AnnexF" n i32 fun a _ _ =>
      let r := C.Single.toUInt64AnnexF (fv32 a); r.1 ^^^ (IEEEFloat.Flags.toNat r.2).toUInt64
    -- in-range operands with fractional parts (truncation and the precision flag):
    -- positive, unbiased exponent in [-1, 51] (binary64) or [-1, 22] (binary32)
    let inU64 := i64.map fun (a, b, c) =>
      (((1022 + a % 53) <<< 52) ||| (b &&& 0xFFFFFFFFFFFFF), b, c)
    let inU32 := i32.map fun (a, b, c) =>
      (((126 + a % 24) <<< 23) ||| (b &&& 0x7FFFFF), b, c)
    benchR "api C double toUInt64AnnexF in range" n inU64 fun a _ _ =>
      let r := C.Double.toUInt64AnnexF (fv64 a); r.1 ^^^ (IEEEFloat.Flags.toNat r.2).toUInt64
    benchR "api C float toUInt64AnnexF in range" n inU32 fun a _ _ =>
      let r := C.Single.toUInt64AnnexF (fv32 a); r.1 ^^^ (IEEEFloat.Flags.toNat r.2).toUInt64
    benchR "api C float fmin" n i32 fun a b _ => (C.Single.fmin (fv32 a) (fv32 b)).bits.toUInt64
    benchR "api C float fpclassify" n i32 fun a _ _ => catN (C.Single.fpclassify (fv32 a))
    -- the MXCSR environment (X86Float/APIEnv.lean)
    let envD := Env.default
    let envFtz : Env := { ftz := true, daz := true }
    let envUn : Env := { masks := { Env.default.masks with underflow := false } }
    benchR "api f64 addEnv default" n i64 fun a b _ => outN (F64.addEnv envD (fv64 a) (fv64 b))
    benchR "api f64 addEnv ftz+daz" n i64 fun a b _ => outN (F64.addEnv envFtz (fv64 a) (fv64 b))
    benchR "api f64 addEnv unmasked-UE" n i64 fun a b _ => outN (F64.addEnv envUn (fv64 a) (fv64 b))
    benchR "api f64 mulEnv default" n i64 fun a b _ => outN (F64.mulEnv envD (fv64 a) (fv64 b))
    benchR "api f64 divEnv default" n i64 fun a b _ => outN (F64.divEnv envD (fv64 a) (fv64 b))
    benchR "api f64 sqrtEnv default" n i64 fun a _ _ => outN (F64.sqrtEnv envD (fv64 a))
    benchR "api f64 fmaEnv default" n i64 fun a b c => outN (F64.fmaEnv envD (fv64 a) (fv64 b) (fv64 c))
    benchR "api f64 minEnv default" n i64 fun a b _ => outN (F64.minEnv envD (fv64 a) (fv64 b))
    benchR "api f64 cvtt64Env default" n i64 fun a _ _ => outN (F64.cvtt64Env envD (fv64 a))
    benchR "api f64 ofInt64Env default" n i64 fun a _ _ => outN (F64.ofInt64Env envD a.toInt64)
    benchR "api f64 toF32Env default" n i64 fun a _ _ => outN (F64.toF32Env envD (fv64 a))
    benchR "api f32 addEnv default" n i32 fun a b _ => outN (F32.addEnv envD (fv32 a) (fv32 b))
    benchR "api f32 addEnv ftz+daz" n i32 fun a b _ => outN (F32.addEnv envFtz (fv32 a) (fv32 b))
    benchR "api f32 fmaEnv default" n i32 fun a b c =>
      outN (F32.fmaEnv envD (fv32 a) (fv32 b) (fv32 c))
    benchR "api f32 toF64Env default" n i32 fun a _ _ => outN (F32.toF64Env envD (fv32 a))
  if only.isEmpty || only.contains "a64" then
    benchA64 n normalOnly
  if only.isEmpty || only.contains "x87" then
    benchX87 n i64 i32
  if only.isEmpty || only.contains "f128" then
    benchF128 n
  if only.isEmpty || only.contains "f128-kernels" then
    -- the wide division and square-root kernels (IEEEFloat/Fast/NatDiv.lean, NatSqrt.lean)
    let rs ← F128DivSqrt.bench (n / 4)
    results.modify (· ++ rs)
  if only.isEmpty || only.contains "native" then
    -- the native path: the default-environment API, compiled to
    -- core's Float/Float32 operations, against the integer implementation (the
    -- `…With` forms in round to nearest even), on the same inputs
    let v64 (x : UInt64) : BitVec 64 := x.toBitVec
    let u {α : Type} [BenchWord α] (r : α) : UInt64 := BenchWord.word r
    benchR "native x86 f64 add" n i64 fun a b _ => u (F64.add (fv64 a) (fv64 b))
    benchR "integer x86 f64 add" n i64 fun a b _ => u (F64.addWith rm (fv64 a) (fv64 b)).1
    benchR "native x86 f64 mul" n i64 fun a b _ => u (F64.mul (fv64 a) (fv64 b))
    benchR "integer x86 f64 mul" n i64 fun a b _ => u (F64.mulWith rm (fv64 a) (fv64 b)).1
    benchR "native x86 f64 div" n i64 fun a b _ => u (F64.div (fv64 a) (fv64 b))
    benchR "integer x86 f64 div" n i64 fun a b _ => u (F64.divWith rm (fv64 a) (fv64 b)).1
    benchR "native x86 f64 sqrt" n i64 fun a _ _ => u (F64.sqrt (fv64 a))
    benchR "integer x86 f64 sqrt" n i64 fun a _ _ => u (F64.sqrtWith rm (fv64 a)).1
    benchR "native x86 f64 fma" n i64 fun a b c => u (F64.fma (fv64 a) (fv64 b) (fv64 c))
    benchR "integer x86 f64 fma" n i64 fun a b c => u (F64.fmaWith rm (fv64 a) (fv64 b) (fv64 c)).1
    benchR "native x86 f32 add" n i32 fun a b _ => u (F32.add (fv32 a) (fv32 b))
    benchR "integer x86 f32 add" n i32 fun a b _ => u (F32.addWith rm (fv32 a) (fv32 b)).1
    benchR "native x86 f32 mul" n i32 fun a b _ => u (F32.mul (fv32 a) (fv32 b))
    benchR "integer x86 f32 mul" n i32 fun a b _ => u (F32.mulWith rm (fv32 a) (fv32 b)).1
    benchR "native x86 f32 div" n i32 fun a b _ => u (F32.div (fv32 a) (fv32 b))
    benchR "integer x86 f32 div" n i32 fun a b _ => u (F32.divWith rm (fv32 a) (fv32 b)).1
    benchR "native x86 f32 sqrt" n i32 fun a _ _ => u (F32.sqrt (fv32 a))
    benchR "integer x86 f32 sqrt" n i32 fun a _ _ => u (F32.sqrtWith rm (fv32 a)).1
    benchR "native x86 f32 fma" n i32 fun a b c => u (F32.fma (fv32 a) (fv32 b) (fv32 c))
    benchR "integer x86 f32 fma" n i32 fun a b c => u (F32.fmaWith rm (fv32 a) (fv32 b) (fv32 c)).1
    benchR "native a64 f64 add" n i64 fun a b _ => u (AArch64Float.F64.add (fv64 a) (fv64 b))
    benchR "integer a64 f64 add" n i64 fun a b _ => u (AArch64Float.F64.addWith rm (fv64 a) (fv64 b)).1
    benchR "native a64 f64 mul" n i64 fun a b _ => u (AArch64Float.F64.mul (fv64 a) (fv64 b))
    benchR "integer a64 f64 mul" n i64 fun a b _ => u (AArch64Float.F64.mulWith rm (fv64 a) (fv64 b)).1
    benchR "native a64 f64 div" n i64 fun a b _ => u (AArch64Float.F64.div (fv64 a) (fv64 b))
    benchR "integer a64 f64 div" n i64 fun a b _ => u (AArch64Float.F64.divWith rm (fv64 a) (fv64 b)).1
    benchR "native a64 f64 sqrt" n i64 fun a _ _ => u (AArch64Float.F64.sqrt (fv64 a))
    benchR "integer a64 f64 sqrt" n i64 fun a _ _ => u (AArch64Float.F64.sqrtWith rm (fv64 a)).1
    benchR "native a64 f64 fma" n i64 fun a b c => u (AArch64Float.F64.madd (fv64 a) (fv64 b) (fv64 c))
    benchR "integer a64 f64 fma" n i64 fun a b c => u (AArch64Float.F64.maddWith rm (fv64 a) (fv64 b) (fv64 c)).1
    benchR "native a64 f32 add" n i32 fun a b _ => u (AArch64Float.F32.add (fv32 a) (fv32 b))
    benchR "integer a64 f32 add" n i32 fun a b _ => u (AArch64Float.F32.addWith rm (fv32 a) (fv32 b)).1
    benchR "native a64 f32 fma" n i32 fun a b c => u (AArch64Float.F32.madd (fv32 a) (fv32 b) (fv32 c))
    benchR "integer a64 f32 fma" n i32 fun a b c => u (AArch64Float.F32.maddWith rm (fv32 a) (fv32 b) (fv32 c)).1
    -- the comparisons and classification stay on the integer path: the integer
    -- code against core's operation on the host (test code only)
    let hf (x : UInt64) : Float := Float.ofBits (v64 x).toNat.toUInt64
    benchR "integer x86 f64 lt" n i64 fun a b _ => ob (F64.lt (fv64 a) (fv64 b))
    benchR "host f64 lt" n i64 fun a b _ => ob ((hf a).lt (hf b))
    benchR "integer x86 f64 isNaN" n i64 fun a _ _ => ob (fv64 a).isNaN
    benchR "host f64 isNaN" n i64 fun a _ _ => ob (hf a).isNaN
    benchR "native x86 f64 ofUInt64" n i64 fun a _ _ => u (F64.ofUInt64 a)
    benchR "integer x86 f64 ofUInt64" n i64 fun a _ _ => u (Fast.F64.ofUInt64 a)
    benchR "native x86 f32 ofUInt32" n i32 fun a _ _ => u (F32.ofUInt32 a.toUInt32)
    benchR "integer x86 f32 ofUInt32" n i32 fun a _ _ => u (Fast.F32.ofUInt32 a.toUInt32)
    -- the A64 conversions to integers (which saturate like core's) and the
    -- signed conversions from integers; for the conversions the integer line is
    -- the fast implementation of the default-environment function
    benchR "native a64 f64 cvtzs32" n i64 fun a _ _ => u (AArch64Float.F64.cvtzs32 (fv64 a))
    benchR "integer a64 f64 cvtzs32" n i64 fun a _ _ => u (AArch64Float.Fast.F64.cvtzs32 (fv64 a))
    benchR "native a64 f64 cvtzu64" n i64 fun a _ _ => u (AArch64Float.F64.cvtzu64 (fv64 a))
    benchR "integer a64 f64 cvtzu64" n i64 fun a _ _ => u (AArch64Float.Fast.F64.cvtzu64 (fv64 a))
    benchR "native a64 f32 cvtzs32" n i32 fun a _ _ => u (AArch64Float.F32.cvtzs32 (fv32 a))
    benchR "integer a64 f32 cvtzs32" n i32 fun a _ _ => u (AArch64Float.Fast.F32.cvtzs32 (fv32 a))
    benchR "native a64 f32 cvtzu32" n i32 fun a _ _ => u (AArch64Float.F32.cvtzu32 (fv32 a))
    benchR "integer a64 f32 cvtzu32" n i32 fun a _ _ => u (AArch64Float.Fast.F32.cvtzu32 (fv32 a))
    benchR "native x86 f64 ofInt64" n i64 fun a _ _ => u (F64.ofInt64 a.toInt64)
    benchR "integer x86 f64 ofInt64" n i64 fun a _ _ => u (Fast.F64.ofInt64 a.toInt64)
    benchR "native x86 f32 ofInt32" n i32 fun a _ _ => u (F32.ofInt32 a.toUInt32.toInt32)
    benchR "integer x86 f32 ofInt32" n i32 fun a _ _ => u (Fast.F32.ofInt32 a.toUInt32.toInt32)
  if only.isEmpty || only.contains "nativens" then
    benchNativeNs n
  if only.isEmpty || only.contains "valuens" then
    benchValueNs n
  if only.isEmpty || only.contains "half" then
    -- the specification is slow: a tenth of the count, at least one call
    benchHalf (max 1 (n / 10)) normalOnly
  if only.isEmpty || only.contains "direct" then
    benchR "direct U f64 add" n i64 fun a b _ => (Fast.addS B64 Fast.C64 rm a b).1
    benchR "direct F64 f64 add" n i64 fun a b _ => (Fast.F64.addWith rm (fv64 a) (fv64 b)).1.bits
    benchR "direct U f64 div" n i64 fun a b _ => (Fast.divS B64 Fast.C64 rm a b).1
    benchR "direct U f64 sqrt" n i64 fun a _ _ => (Fast.sqrtS B64 Fast.C64 rm a).1
    benchR "direct U f32 add" n i32 fun a b _ => (Fast.addS B32 Fast.C32 rm a b).1
    benchR "direct U null" n i64 fun a b c => a ^^^ b ^^^ c
    benchR "direct BV null" n i64 fun a b c =>
      a.toBitVec.toNat.toUInt64 ^^^ b.toBitVec.toNat.toUInt64 ^^^ c.toBitVec.toNat.toUInt64
    benchR "direct U f64 add 0+b" n i64 fun _ b _ => (Fast.addS B64 Fast.C64 rm 0 b).1
    benchR "direct U f64 mul 0*b" n i64 fun _ b _ => (Fast.mulS B64 Fast.C64 rm 0 b).1
    benchR "direct U f64 div 0/b" n i64 fun _ b _ => (Fast.divS B64 Fast.C64 rm 0 b).1
    benchR "direct U f64 add inf+b" n i64 fun _ b _ => (Fast.addS B64 Fast.C64 rm 0x7FF0000000000000 b).1
    benchR "direct U f64 fma 0*b+c" n i64 fun _ b c => (Fast.fmaU B64 Fast.C64 rm 0 b c).1
    benchR "direct U f64 fma a*b+0" n i64 fun a b _ => (Fast.fmaU B64 Fast.C64 rm a b 0).1
    benchR "direct U f64 sqrt 0" n i64 fun _ _ _ => (Fast.sqrtS B64 Fast.C64 rm 0).1
    benchR "direct U f64 cmp" n i64 fun a b _ => (X86Float.SSE.rflags (Fast.cmpU Fast.C64 a b)).toUInt64
    benchR "direct F64 f64 min" n i64 fun a b _ =>
      (Fast.F64.minWith (fv64 a) (fv64 b)).1.bits
    benchR "direct U f64 mul" n i64 fun a b _ => (Fast.mulS B64 Fast.C64 rm a b).1
    benchR "direct U f64 fma" n i64 fun a b c => (Fast.fmaU B64 Fast.C64 rm a b c).1
    benchR "direct F64 f64 fma" n i64 fun a b c =>
      (Fast.F64.fmaWith rm (fv64 a) (fv64 b) (fv64 c)).1.bits
  match check, floor with
  | some p, _ => checkBaseline p
  | none, some f =>
    match f.toNat? with
    | some f => checkFloor f
    | none => IO.eprintln s!"bad floor {f}"; return 3
  | none, none => return 0
