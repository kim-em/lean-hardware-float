import X86FloatTest.SpecModel
import X86Float.APIHalf
import X86FloatTest.Fault
import X86FloatTest.Rng

open IEEEFloat

/-!
# binary16 and bfloat16 against independent oracles

PLAN.md, Testing 4: every unary input and every operand pair of the
16-bit formats, against the specification.  The oracle is
`tests/half/half_oracle.c` (built by `make -C tests/half`), which has two
independent parts: an integer-arithmetic oracle ("A") that the Lean side
compares against, and a hardware-instruction oracle ("B", F16C, SSE and
AVX512-BF16) that the C program compares with A itself (`selfcheck`).

The model under test is `Ref` at `x86Policy` (proved equal to `Spec` by
`IEEEFloat.Ref.add_eq_spec` and the rest), which is fast enough to sweep
all 2^32 pairs; `Spec` itself is compared with the oracle on a seeded
sample, and with `Ref` on another.  The IEEE predicates `eq lt le
unordered` have no `Ref` form: under `Ref` they are read off the
comparison `Ref.cmp` with the `ucomi`/`comi` flags (as `Spec.eq` etc. are
defined from `Spec.cmp`), and the `Spec` sample runs `Spec.eq` etc.
themselves.  Classification, `neg` and
`abs` are the `Spec` (bit-level) definitions under both.  The third model
is the compiled public API (`X86Float.F16`/`BF16` on the value types,
which runs the fast implementation through its `@[csimp]` hooks).

Contract (tests/ORACLES.md): result bits including NaN payloads and zero
signs, and all six flags, in all six rounding modes.
-/

namespace X86FloatTest.Half
open X86Float

inductive HOp where
  | add | sub | mul | div | sqrt
  /-- To binary32 / binary64. -/
  | cvt32 | cvt64
  /-- From binary32 / binary64. -/
  | from32 | from64
  /-- SSE `min`/`max`. -/
  | min | max
  /-- `ucomi`/`comi`: the result is the RFLAGS bits (`SSE.rflags`). -/
  | ucomi | comi
  /-- IEEE predicates: the result is `1` or `0`. -/
  | eq | lt | le | unord
  /-- Classification: the result is the class index (`clsIndex`). -/
  | cls
  /-- Sign-bit operations. -/
  | neg | abs
deriving DecidableEq, Repr, Inhabited

def HOp.all : List HOp :=
  [.add, .sub, .mul, .div, .sqrt, .cvt32, .cvt64, .from32, .from64,
   .min, .max, .ucomi, .comi, .eq, .lt, .le, .unord, .cls, .neg, .abs]

def HOp.name : HOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .sqrt => "sqrt"
  | .cvt32 => "cvt.f32" | .cvt64 => "cvt.f64" | .from32 => "from.f32" | .from64 => "from.f64"
  | .min => "min" | .max => "max" | .ucomi => "ucomi" | .comi => "comi"
  | .eq => "eq" | .lt => "lt" | .le => "le" | .unord => "unordered"
  | .cls => "cls" | .neg => "neg" | .abs => "abs"

def HOp.ofString? (s : String) : Option HOp := HOp.all.find? (·.name == s)

def HOp.binary : HOp → Bool
  | .add | .sub | .mul | .div | .min | .max | .ucomi | .comi | .eq | .lt | .le | .unord => true
  | _ => false

/-- The operation ignores the rounding mode (checked in one mode only). -/
def HOp.rmFree : HOp → Bool
  | .min | .max | .ucomi | .comi | .eq | .lt | .le | .unord | .cls | .neg | .abs => true
  | _ => false

/-- The result is a floating-point value (not a comparison or a class), so
the value faults (`ulp`, `nan`, `zerosign`) apply. -/
def HOp.floatResult (op : HOp) : Bool :=
  !(op matches .ucomi | .comi | .eq | .lt | .le | .unord | .cls)

/-- A 16-bit format under test. -/
structure HFmt where
  name : String
  f : Format

def f16 : HFmt := ⟨"f16", Format.binary16⟩
def bf16 : HFmt := ⟨"bf16", Format.bfloat16⟩
def HFmt.all : List HFmt := [f16, bf16]
def HFmt.ofString? (s : String) : Option HFmt := HFmt.all.find? (·.name == s)

def HOp.src (h : HFmt) : HOp → Format
  | .from32 => Format.binary32 | .from64 => Format.binary64 | _ => h.f
def HOp.dst (h : HFmt) : HOp → Format
  | .cvt32 => Format.binary32 | .cvt64 => Format.binary64 | _ => h.f

def modes : List RoundingMode := [.nearestEven, .down, .up, .towardZero, .nearestAway, .odd]

def rmName : RoundingMode → String
  | .nearestEven => "rne" | .down => "rdn" | .up => "rup" | .towardZero => "rtz"
  | .nearestAway => "rna" | .odd => "rod"

def rmOfName? (s : String) : Option RoundingMode := modes.find? (rmName · == s)

/-! ## The model -/

/-- The operations under test: an `Impl` and the predicates, which have no
`Impl` field. -/
structure HImpl where
  base : Impl
  eq : (f : Format) → Bits f → Bits f → Bool × Flags
  lt : (f : Format) → Bits f → Bits f → Bool × Flags
  le : (f : Format) → Bits f → Bits f → Bool × Flags
  unord : (f : Format) → Bits f → Bits f → Bool × Flags

def specH : HImpl :=
  ⟨specImpl, Spec.eq x86Policy, Spec.lt x86Policy, Spec.le x86Policy, Spec.unordered x86Policy⟩

/-- The predicates from the reference `ucomi` (quiet) and `comi` (signalling). -/
def refH : HImpl where
  base := refImpl
  eq f a b := let r := refImpl.ucomi f a b; (r.1 == .eq, r.2)
  lt f a b := let r := refImpl.comi f a b; (r.1 == .lt, r.2)
  le f a b := let r := refImpl.comi f a b; (r.1 == .lt || r.1 == .eq, r.2)
  unord f a b := let r := refImpl.ucomi f a b; (r.1 == .unordered, r.2)

/-- The class index of the oracle: zero, subnormal, normal, infinity, quiet
NaN, signalling NaN. -/
def clsIndex : FpClass → UInt64
  | .zero => 0 | .subnormal => 1 | .normal => 2 | .infinite => 3 | .qnan => 4 | .snan => 5

@[inline] def outR {g : Format} (r : Bits g × Flags) : UInt64 × UInt8 :=
  (r.1.toNat.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
@[inline] def outC (r : Spec.Cmp × Flags) : UInt64 × UInt8 :=
  ((X86Float.SSE.rflags r.1).toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
@[inline] def outB (r : Bool × Flags) : UInt64 × UInt8 :=
  (if r.1 then 1 else 0, (IEEEFloat.Flags.toNat r.2).toUInt8)

/-- The operands of an index: `a = x >>> 16`, `b = x &&& 0xFFFF` for binary
ops, otherwise `x` is the source bits. -/
@[inline] def eval (H : HImpl) (h : HFmt) (op : HOp) (rm : RoundingMode) (x : UInt64) :
    UInt64 × UInt8 :=
  let I := H.base
  let f := h.f
  let a : Bits f := BitVec.ofNat _ (if op.binary then (x >>> 16) &&& 0xFFFF else x).toNat
  let b : Bits f := BitVec.ofNat _ (x &&& 0xFFFF).toNat
  match op with
  | .add => outR (I.add f rm a b)
  | .sub => outR (I.sub f rm a b)
  | .mul => outR (I.mul f rm a b)
  | .div => outR (I.div f rm a b)
  | .sqrt => outR (I.sqrt f rm a)
  | .cvt32 => outR (I.convert f Format.binary32 rm a)
  | .cvt64 => outR (I.convert f Format.binary64 rm a)
  | .from32 => outR (I.convert Format.binary32 f rm (BitVec.ofNat _ x.toNat))
  | .from64 => outR (I.convert Format.binary64 f rm (BitVec.ofNat _ x.toNat))
  | .min => outR (I.min f a b)
  | .max => outR (I.max f a b)
  | .ucomi => outC (I.ucomi f a b)
  | .comi => outC (I.comi f a b)
  | .eq => outB (H.eq f a b)
  | .lt => outB (H.lt f a b)
  | .le => outB (H.le f a b)
  | .unord => outB (H.unord f a b)
  | .cls => (clsIndex (Bits.cls a), 0)
  | .neg => (Spec.neg f a |>.toNat.toUInt64, 0)
  | .abs => (Spec.abs f a |>.toNat.toUInt64, 0)

/-! ## The public API

`X86Float.F16`/`BF16` on the value types, as compiled through their
`@[csimp]` hooks (`X86Float/Fast/CsimpHalf.lean`): the fast
implementation.  The IEEE predicates return a `Bool`; their flags are those
of the API's `ucomi` (`eq`, `unordered`) or `comi` (`lt`, `le`), as
`Spec.eq` etc. define them.  Classification, `neg` and `abs` are the value
types' own. -/

@[inline] def outV16 (r : F16 × Flags) : UInt64 × UInt8 :=
  (r.1.bits.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
@[inline] def outVB16 (r : BF16 × Flags) : UInt64 × UInt8 :=
  (r.1.bits.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
@[inline] def outV32 (r : F32 × Flags) : UInt64 × UInt8 :=
  (r.1.bits.toUInt64, (IEEEFloat.Flags.toNat r.2).toUInt8)
@[inline] def outV64 (r : F64 × Flags) : UInt64 × UInt8 :=
  (r.1.bits, (IEEEFloat.Flags.toNat r.2).toUInt8)
@[inline] def outP (b : Bool) (r : Spec.Cmp × Flags) : UInt64 × UInt8 :=
  (if b then 1 else 0, (IEEEFloat.Flags.toNat r.2).toUInt8)

/-- The binary16 API on an index, as `eval`. -/
def evalApiF16 (op : HOp) (rm : RoundingMode) (x : UInt64) : UInt64 × UInt8 :=
  let a : F16 := ⟨(if op.binary then (x >>> 16) &&& 0xFFFF else x).toUInt16⟩
  let b : F16 := ⟨(x &&& 0xFFFF).toUInt16⟩
  match op with
  | .add => outV16 (F16.addWith rm a b)
  | .sub => outV16 (F16.subWith rm a b)
  | .mul => outV16 (F16.mulWith rm a b)
  | .div => outV16 (F16.divWith rm a b)
  | .sqrt => outV16 (F16.sqrtWith rm a)
  | .cvt32 => outV32 (F16.toF32With a)
  | .cvt64 => outV64 (F16.toF64With a)
  | .from32 => outV16 (F16.ofF32With rm ⟨x.toUInt32⟩)
  | .from64 => outV16 (F16.ofF64With rm ⟨x⟩)
  | .min => outV16 (F16.minWith a b)
  | .max => outV16 (F16.maxWith a b)
  | .ucomi => outC (F16.ucomi a b)
  | .comi => outC (F16.comi a b)
  | .eq => outP (F16.eq a b) (F16.ucomi a b)
  | .lt => outP (F16.lt a b) (F16.comi a b)
  | .le => outP (F16.le a b) (F16.comi a b)
  | .unord => outP (F16.unordered a b) (F16.ucomi a b)
  | .cls => (clsIndex a.cls, 0)
  | .neg => (a.neg.bits.toUInt64, 0)
  | .abs => (a.abs.bits.toUInt64, 0)

/-- The bfloat16 API on an index, as `eval`. -/
def evalApiBF16 (op : HOp) (rm : RoundingMode) (x : UInt64) : UInt64 × UInt8 :=
  let a : BF16 := ⟨(if op.binary then (x >>> 16) &&& 0xFFFF else x).toUInt16⟩
  let b : BF16 := ⟨(x &&& 0xFFFF).toUInt16⟩
  match op with
  | .add => outVB16 (BF16.addWith rm a b)
  | .sub => outVB16 (BF16.subWith rm a b)
  | .mul => outVB16 (BF16.mulWith rm a b)
  | .div => outVB16 (BF16.divWith rm a b)
  | .sqrt => outVB16 (BF16.sqrtWith rm a)
  | .cvt32 => outV32 (BF16.toF32With a)
  | .cvt64 => outV64 (BF16.toF64With a)
  | .from32 => outVB16 (BF16.ofF32With rm ⟨x.toUInt32⟩)
  | .from64 => outVB16 (BF16.ofF64With rm ⟨x⟩)
  | .min => outVB16 (BF16.minWith a b)
  | .max => outVB16 (BF16.maxWith a b)
  | .ucomi => outC (BF16.ucomi a b)
  | .comi => outC (BF16.comi a b)
  | .eq => outP (BF16.eq a b) (BF16.ucomi a b)
  | .lt => outP (BF16.lt a b) (BF16.comi a b)
  | .le => outP (BF16.le a b) (BF16.comi a b)
  | .unord => outP (BF16.unordered a b) (BF16.ucomi a b)
  | .cls => (clsIndex a.cls, 0)
  | .neg => (a.neg.bits.toUInt64, 0)
  | .abs => (a.abs.bits.toUInt64, 0)

/-- The models: an `HImpl` evaluated by `eval`, or the public API. -/
inductive HModel where
  | impl (I : HImpl)
  | api

/-- The model's result on an index. -/
@[inline] def HModel.eval (M : HModel) (h : HFmt) (op : HOp) (rm : RoundingMode) (x : UInt64) :
    UInt64 × UInt8 :=
  match M with
  | .impl I => X86FloatTest.Half.eval I h op rm x
  | .api => if h.f == Format.bfloat16 then evalApiBF16 op rm x else evalApiF16 op rm x

/-! ## Raw classification (for fault injection) -/

def rawFB (g : Format) : Nat := g.p - 1
def rawSign (g : Format) : UInt64 := (1 : UInt64) <<< (g.e + g.p - 1).toUInt64
def rawQuiet (g : Format) : UInt64 := (1 : UInt64) <<< (g.p - 2).toUInt64
def rawExp (g : Format) (r : UInt64) : Nat := (r.toNat >>> rawFB g) % 2 ^ g.e
def rawFrac (g : Format) (r : UInt64) : Nat := r.toNat % 2 ^ rawFB g
def rawIsNaN (g : Format) (r : UInt64) : Bool := rawExp g r == 2 ^ g.e - 1 && rawFrac g r != 0
def rawIsZero (g : Format) (r : UInt64) : Bool := rawExp g r == 0 && rawFrac g r == 0
def rawIsFiniteNonzero (g : Format) (r : UInt64) : Bool :=
  rawExp g r != 2 ^ g.e - 1 && !rawIsZero g r

/-- The model with a fault variant applied (`X86FloatTest.FaultKind`). -/
def faulty (k : FaultKind) (I : HModel) (h : HFmt) (op : HOp) (rm : RoundingMode) (x : UInt64) :
    UInt64 × UInt8 :=
  let eval := I.eval
  let base := eval h op rm x
  let d := op.dst h
  match k with
  | .none => base
  | .swap =>
    if op.binary then eval h op rm (((x &&& 0xFFFF) <<< 16) ||| ((x >>> 16) &&& 0xFFFF)) else base
  | .flag => (base.1, base.2 ^^^ 0x20)
  -- a comparison or a class: only `swap` and `flag` apply
  | _ => if !op.floatResult then base else
  match k with
  | .ulp => if rawIsFiniteNonzero d base.1 then (base.1 + 1, base.2) else base
  | .nanPayload =>
    if !rawIsNaN d base.1 then base else
    let s := op.src h
    let ops := if op.binary then [(x >>> 16) &&& 0xFFFF, x &&& 0xFFFF] else [x]
    let alt := if s == d then
        (ops.find? fun y => rawIsNaN s y && (y ||| rawQuiet s) != base.1).map (· ||| rawQuiet s)
      else none
    (alt.getD (base.1 ^^^ 1), base.2)
  | .zeroSign => if rawIsZero d base.1 then (base.1 ^^^ rawSign d, base.2) else base
  | _ => base

/-! ## Talking to the oracle -/

def defaultOracle : System.FilePath := ".lake/half/half-oracle"

structure Stats where
  checked : Nat := 0
  failures : Nat := 0
  /-- Oracle failures (nonzero exit, truncated output): infrastructure
  errors, never counted as mismatches. -/
  errors : Nat := 0
  log : Array String := #[]

def Stats.merge (s t : Stats) (maxReport : Nat) : Stats :=
  { checked := s.checked + t.checked, failures := s.failures + t.failures,
    errors := s.errors + t.errors,
    log := s.log ++ t.log.extract 0 (maxReport - s.log.size) }

def opsDescr (h : HFmt) (op : HOp) (x : UInt64) : String :=
  if op.binary then s!"{toHex ((x >>> 16) &&& 0xFFFF).toNat 4} {toHex (x &&& 0xFFFF).toNat 4}"
  else s!"{toHex x.toNat ((((op.src h).width) + 3) / 4)}"

def mismatch (oracle : System.FilePath) (h : HFmt) (op : HOp) (rm : RoundingMode) (x : UInt64)
    (er : UInt64) (efl : UInt64) (got : UInt64 × UInt8) : String :=
  let w := ((op.dst h).width + 3) / 4
  s!"MISMATCH [{oracle} eval {h.name} {op.name} {rmName rm} {opsDescr h op x}]: \
    oracle {toHex er.toNat w} flags={toHex efl.toNat 2}, \
    model {toHex got.1.toNat w} flags={toHex got.2.toNat 2}"

def readU32 (b : ByteArray) (i : Nat) : UInt32 :=
  b[i]!.toUInt32 ||| (b[i+1]!.toUInt32 <<< 8) ||| (b[i+2]!.toUInt32 <<< 16) ||| (b[i+3]!.toUInt32 <<< 24)

def readU64 (b : ByteArray) (i : Nat) : UInt64 :=
  (readU32 b i).toUInt64 ||| ((readU32 b (i + 4)).toUInt64 <<< 32)

/-- Run the oracle with `args` and fold over its fixed-size binary records. -/
def withRecords (oracle : System.FilePath) (args : Array String) (recSize : Nat)
    (k : Stats → ByteArray → Nat → Stats) : IO (Stats × Nat) := do
  let child ← IO.Process.spawn
    { cmd := oracle.toString, args, stdin := .null, stdout := .piped, stderr := .inherit }
  let mut st : Stats := {}
  let mut nrecs := 0
  let mut pending := ByteArray.empty
  repeat
    let chunk ← child.stdout.read (recSize * 65536).toUSize
    if chunk.isEmpty then break
    let buf := pending ++ chunk
    let n := buf.size / recSize
    for i in [0:n] do
      st := k st buf (recSize * i)
    nrecs := nrecs + n
    pending := buf.extract (recSize * n) buf.size
  let code ← child.wait
  if code != 0 || !pending.isEmpty then
    st := { st with errors := st.errors + 1,
                    log := st.log.push s!"ERROR: oracle {args} exited with {code}" }
  return (st, nrecs)

/-- Exhaustive range `[start, start + count)` of indices (ops with a 16-bit
result): the oracle's `stream` command. -/
def sweepRange (oracle : System.FilePath) (model : UInt64 → UInt64 × UInt8) (h : HFmt) (op : HOp)
    (rm : RoundingMode) (start count maxReport : Nat) : IO Stats := do
  let args := #["stream", h.name, op.name, rmName rm, toHex start, toHex count]
  let (st, n) ← withRecords oracle args 4 fun st buf i =>
    let v := readU32 buf i
    let x := (start + st.checked).toUInt64
    let er := (v &&& 0xFFFF).toUInt64
    let efl := ((v >>> 16) &&& 0xFF).toUInt64
    let got := model x
    let st := { st with checked := st.checked + 1 }
    if got.1 == er && got.2.toUInt64 == efl then st else
    { st with failures := st.failures + 1,
              log := if st.log.size < maxReport then st.log.push (mismatch oracle h op rm x er efl got)
                     else st.log }
  if n != count then
    return { st with errors := st.errors + 1,
                     log := st.log.push s!"ERROR: oracle returned {n} of {count} records" }
  return st

/-- The oracle's `list` command (24-byte records: operand, result, flags). -/
def listCheck (oracle : System.FilePath) (model : UInt64 → UInt64 × UInt8) (h : HFmt) (op : HOp)
    (rm : RoundingMode) (gen : Array String) (expected : Nat) (maxReport : Nat) : IO Stats := do
  let args := #["list", h.name, op.name, rmName rm] ++ gen
  let (st, n) ← withRecords oracle args 24 fun st buf i =>
    let x := readU64 buf i
    let er := readU64 buf (i + 8)
    let efl := readU64 buf (i + 16)
    let got := model x
    let st := { st with checked := st.checked + 1 }
    if got.1 == er && got.2.toUInt64 == efl then st else
    { st with failures := st.failures + 1,
              log := if st.log.size < maxReport then st.log.push (mismatch oracle h op rm x er efl got)
                     else st.log }
  if n != expected then
    return { st with errors := st.errors + 1,
                     log := st.log.push s!"ERROR: oracle {args} returned {n} of {expected} records" }
  return st

/-- The number of records of the oracle's `list edge` (64 special values,
`tests/half/half_oracle.c`, `edge_values`): every pair for binary ops. -/
def edgeCount (op : HOp) : Nat := if op.binary then 64 * 64 else 64

/-- A random operand index for `op` from the Lean generator (for the
`Spec = Ref` sample, which needs no oracle). -/
def randOperand (op : HOp) (g : Rng) : UInt64 × Rng :=
  let (r, g) := g.next
  match op with
  | .from32 => (r &&& 0xFFFFFFFF, g)
  | .sqrt | .cvt32 | .cvt64 | .cls | .neg | .abs => (r &&& 0xFFFF, g)
  | .add | .sub | .mul | .div | .min | .max | .ucomi | .comi | .eq | .lt | .le | .unord =>
    (r &&& 0xFFFFFFFF, g)
  | .from64 =>
    -- exponent near the 16-bit formats' range half of the time
    let (r2, g) := g.next
    if r2 % 2 == 0 then (r, g) else
    let be : UInt64 := (863 : UInt64) + (r2 >>> 8) % 300
    ((r &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| (be <<< 52), g)

end X86FloatTest.Half
