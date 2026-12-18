/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import AArch64Float.F128
import HardwareFloatTest.Rng
import HardwareFloatTest.Fault

/-!
# The compiled binary128 API against the specification (block `f128-fast`)

The public `AArch64Float.F128` functions are compiled through their
`@[csimp]` hooks (`AArch64Float/F128/Fast/Csimp.lean`) to the integer kernels of
`AArch64Float/F128/Fast/Basic.lean`.  This block runs them against the
specification (`IEEEFloat.Spec` under `f128Policy`, which has no hook), and
the operations of the C view `C.LongDouble` with their own implementations
(`AArch64Float/C/LongDouble/Fast.lean`) against the generic C definitions, on:

* an edge corpus: signed zeros, the smallest and largest subnormals, the
  smallest normal, the largest finite, infinities, quiet and signalling NaNs
  of both signs with distinct payloads, values next to 1, halfway and
  near-halfway addends, the binary16, binary32 and binary64 range limits with
  halfway fractions, and the integer boundaries `±2^31`, `2^32`, `±2^63`,
  `2^64`, `±2^127`, `2^128` with their neighbours;
* seeded random operands;

in all four rounding modes, every pair of corpus values for the two-operand
operations (so each special value meets every other in each position), and
a subset of triples for `fma`.  It also checks the generic kernels
(`addG`, `mulG`, `divG`, `sqrtG` (on the formats where its range
condition holds), `fmaG`, `convG`, `ofIntG`, `truncG`, `toIntQ`, `cmpG` and
the class predicates) exhaustively on tiny formats against the
specification.

`--fault <k>` perturbs the outputs of the compiled side only (`swap` swaps
its first two operands); the block must report mismatches for each.
-/

namespace HardwareFloatTest
namespace F128Fast

open IEEEFloat AArch64Float AArch64Float.F128

/-- The corpus is kept as bit patterns, the specification's operands. -/
abbrev T := BitVec 128

/-- A bit pattern as an operand of the API. -/
def Q (a : T) : IEEEFloat.F128 := .ofBits a

/-- An API result as the bit pattern and flags the specification returns. -/
def bp (r : IEEEFloat.F128 × Flags) : T × Flags := (r.1.toBits, r.2)
def bpH (r : IEEEFloat.F16 × Flags) : BitVec 16 × Flags := (r.1.toBits, r.2)
def bpS (r : IEEEFloat.F32 × Flags) : BitVec 32 × Flags := (r.1.toBits, r.2)
def bpD (r : IEEEFloat.F64 × Flags) : BitVec 64 × Flags := (r.1.toBits, r.2)

def modes : List RMode := [.rn, .rp, .rm, .rz]

def env (m : RMode) : Env := { rmode := m }

/-- The encoding with sign `s`, biased exponent `be` and fraction `m`. -/
def enc (s : Bool) (be m : Nat) : T := BitVec.ofNat 128 ((if s then 2 ^ 127 else 0) + be * 2 ^ 112 + m)

def fmask : Nat := 2 ^ 112 - 1

/-- The exact binary128 encoding of a positive integer below `2^113`
(`m * 2^e`, normal range). -/
def ofNatExact (s : Bool) (m : Nat) (e : Int := 0) : T :=
  let L := Nat.log2 m
  enc s (Int.toNat (16383 + L + e)) ((m - 2 ^ L) * 2 ^ (112 - L))

def hex (x : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 x)

/-- The edge corpus (positive and negative). -/
def edges : Array T := Id.run do
  let pos : List T :=
    [enc false 0 0, enc false 0 1, enc false 0 2, enc false 0 fmask, enc false 0 (2 ^ 111),
     enc false 1 0, enc false 1 1, enc false 0x7FFE fmask, enc false 0x7FFE 0, enc false 0x7FFD fmask,
     enc false 0x7FFF 0,
     -- quiet NaNs with distinct payloads, signalling NaNs with distinct payloads
     enc false 0x7FFF (2 ^ 111), enc false 0x7FFF (2 ^ 111 + 0x1234), enc false 0x7FFF fmask,
     enc false 0x7FFF 1, enc false 0x7FFF 0x5678, enc false 0x7FFF (2 ^ 111 - 1),
     -- around 1 and 2
     enc false 0x3FFF 0, enc false 0x3FFF 1, enc false 0x3FFE fmask, enc false 0x3FFF fmask,
     enc false 0x4000 0, enc false 0x3FFF (2 ^ 111), enc false 0x3FFE (2 ^ 111),
     -- half an ulp of 1 and its neighbours, a quarter ulp
     enc false (0x3FFF - 113) 0, enc false (0x3FFF - 113) 1, enc false (0x3FFF - 114) fmask,
     enc false (0x3FFF - 114) 0, enc false (0x3FFF - 112) 0,
     -- far below 1 (all sticky)
     enc false (0x3FFF - 200) 0x9999,
     -- binary64 limits: 2^-1075 (half the smallest), 2^-1074, 2^-1022, 2^1023, 2^1024,
     -- with halfway (bit 59) and near-halfway fractions
     enc false (16383 - 1075) 0, enc false (16383 - 1074) 0, enc false (16383 - 1022) 0,
     enc false (16383 - 1023) fmask, enc false (16383 + 1023) fmask, enc false (16383 + 1024) 0,
     enc false (16383 + 1023) (2 ^ 59), enc false 0x3FFF (2 ^ 59), enc false 0x3FFF (2 ^ 59 + 1),
     enc false 0x3FFF (3 * 2 ^ 59), enc false 0x3FFF (2 ^ 59 - 1),
     -- binary32 limits and halfway (bit 88)
     enc false (16383 - 150) 0, enc false (16383 - 149) 0, enc false (16383 - 126) 0,
     enc false (16383 + 127) fmask, enc false (16383 + 128) 0, enc false 0x3FFF (2 ^ 88),
     enc false 0x3FFF (2 ^ 88 + 2 ^ 89),
     -- binary16 limits and halfway (bit 101)
     enc false (16383 - 25) 0, enc false (16383 - 24) 0, enc false (16383 - 14) 0,
     enc false (16383 + 15) fmask, enc false (16383 + 16) 0, enc false 0x3FFF (2 ^ 101),
     -- 0.5, 1.5, 2.5 and near them
     enc false 0x3FFE 0, enc false 0x3FFE 1, enc false 0x3FFD fmask, enc false 0x4000 (2 ^ 110),
     enc false 0x4000 (2 ^ 111 - 1)]
  let mut ints : List T := []
  for k in [31, 32, 63, 64, 127, 128] do
    -- 2^k, the encodings next to it, and 2^k - 1/2
    ints := ints ++ [enc false (16383 + k) 0, enc false (16383 + k) 1, enc false (16383 + k - 1) fmask,
      enc false (16383 + k - 1) (fmask - 1), enc false (16383 + k) 2]
    if k ≤ 112 then
      ints := ints ++ [ofNatExact false (2 ^ k - 1), ofNatExact false (2 ^ k + 1),
        ofNatExact false (2 ^ (k + 1) - 1) (-1)]
  let all := pos ++ ints
  return (all ++ all.map (· ^^^ BitVec.ofNat 128 (2 ^ 127))).toArray

/-- A smaller corpus for the triples of `fma`. -/
def fmaEdges : Array T :=
  #[enc false 0 0, enc true 0 0, enc false 0 1, enc true 0 fmask, enc false 1 0, enc false 0x7FFE fmask,
    enc true 0x7FFE fmask, enc false 0x7FFF 0, enc true 0x7FFF 0, enc false 0x7FFF (2 ^ 111 + 7),
    enc true 0x7FFF (2 ^ 111 + 9), enc false 0x7FFF 3, enc true 0x7FFF 5, enc false 0x3FFF 0,
    enc true 0x3FFF 1, enc false 0x3FFE fmask, enc false (0x3FFF - 113) 0, enc true (0x3FFF - 113) 1,
    enc false 0x3FFF (2 ^ 111), enc false (16383 - 8000) 0x1234, enc false (16383 + 8000) 0x4321]

/-- Random binary128 operands: sign and fraction random, the biased exponent
near a random corpus exponent or uniform, and now and then a short fraction. -/
def randoms (n : Nat) (seed : UInt64) : Array T := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  let es := edges.map fun x => (x.toNat / 2 ^ 112) % 2 ^ 15
  for _ in [0:n] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (c, g3) := g2.next
    g := g3
    let base := es[(c.toNat / 8) % es.size]!
    let be := if c % 4 == 0 then b.toNat % 0x8000 else ((base + 0x8000 + b.toNat % 240) - 120) % 0x8000
    let m := ((b.toNat >>> 20) % 2 ^ 48) * 2 ^ 64 + a.toNat
    let m := if c &&& 0x100 != 0 then m / 2 ^ 60 * 2 ^ 60 else m
    out := out.push (enc (c &&& 0x200 != 0) be m)
  return out

/-! ## Fault injection on the compiled side -/

def perturb (f : Format) (k : FaultKind) (r : BitVec f.width × Flags) : BitVec f.width × Flags :=
  let x : Bits f := r.1
  let fl := r.2
  match k with
  | .ulp => if x.isFinite && !x.isZero then (x + 1, fl) else r
  | .nanPayload => if x.isNaN then (x ^^^ 1, fl) else r
  | .flag => (x, { fl with precision := !fl.precision })
  | .zeroSign => if x.isZero then (x ^^^ BitVec.ofNat f.width (2 ^ (f.width - 1)), fl) else r
  | _ => r

def perturbI {w : Nat} (k : FaultKind) (r : BitVec w × Flags) : BitVec w × Flags :=
  match k with
  | .ulp => if r.2.invalid then r else (r.1 + 1, r.2)
  | .flag => (r.1, { r.2 with precision := !r.2.precision })
  | _ => r

def perturbB (k : FaultKind) (r : Bool × Flags) : Bool × Flags :=
  match k with
  | .flag => (r.1, { r.2 with precision := !r.2.precision })
  | .ulp => (!r.1, r.2)
  | _ => r

def perturbO (k : FaultKind) (r : Option Int) : Option Int :=
  if k == .ulp then r.map (· + 1) else r

/-! ## The checker -/

structure St where
  checked : Nat := 0
  fails : Nat := 0

abbrev M := StateT St IO

def chk {α : Type} [BEq α] (maxReport : Nat) (name : Unit → String) (got exp : α) : M Unit := do
  let s ← get
  if got == exp then set { s with checked := s.checked + 1 }
  else
    if s.fails < maxReport then IO.println s!"FAIL f128-fast {name ()}"
    set { s with checked := s.checked + 1, fails := s.fails + 1 }

/-- The specification forms of the operations (no hooks). -/
def sAdd (m : RMode) (a b : T) := Spec.add f128Policy fmt (env m).mode a b
def sSub (m : RMode) (a b : T) := Spec.sub f128Policy fmt (env m).mode a b
def sMul (m : RMode) (a b : T) := Spec.mul f128Policy fmt (env m).mode a b
def sDiv (m : RMode) (a b : T) := Spec.div f128Policy fmt (env m).mode a b
def sSqrt (m : RMode) (a : T) := Spec.sqrt f128SqrtPolicy fmt (env m).mode a
def sFma (m : RMode) (a b c : T) := Spec.fma f128Policy fmt (env m).mode a b c

def unary (k : FaultKind) (mr : Nat) (a : T) : M Unit := do
  let h := hex a.toNat
  let p := perturb fmt k
  for m in modes do
    let e := env m
    let ms := repr m
    chk mr (fun _ => s!"sqrt {ms} {h}") (p (bp (sqrtWith e.mode (Q a)))) (sSqrt m a)
    chk mr (fun _ => s!"toF16 {ms} {h}") (perturb .binary16 k (bpH (toF16With e.mode (Q a)))) (Spec.convert f128Policy e.mode fmt Format.binary16 a)
    chk mr (fun _ => s!"toF32 {ms} {h}") (perturb .binary32 k (bpS (toF32With e.mode (Q a)))) (Spec.convert f128Policy e.mode fmt Format.binary32 a)
    chk mr (fun _ => s!"toF64 {ms} {h}") (perturb .binary64 k (bpD (toF64With e.mode (Q a)))) (Spec.convert f128Policy e.mode fmt Format.binary64 a)
  chk mr (fun _ => s!"sqrt (proj) {h}") (sqrt (Q a)).toBits (sSqrt .rn a).1
  chk mr (fun _ => s!"toF64 (proj) {h}") (toF64 (Q a)).toBits (Spec.convert f128Policy .nearestEven fmt Format.binary64 a).1
  chk mr (fun _ => s!"toF32 (proj) {h}") (toF32 (Q a)).toBits (Spec.convert f128Policy .nearestEven fmt Format.binary32 a).1
  chk mr (fun _ => s!"toF16 (proj) {h}") (toF16 (Q a)).toBits (Spec.convert f128Policy .nearestEven fmt Format.binary16 a).1
  let pi {w : Nat} := perturbI (w := w) k
  chk mr (fun _ => s!"truncInt32 {h}") (pi (let r := truncInt32With (Q a); (r.1.toBitVec, r.2))) (Spec.toInt f128Policy fmt .towardZero true 32 a)
  chk mr (fun _ => s!"truncInt64 {h}") (pi (let r := truncInt64With (Q a); (r.1.toBitVec, r.2))) (Spec.toInt f128Policy fmt .towardZero true 64 a)
  chk mr (fun _ => s!"truncInt128 {h}") (pi (truncInt128With (Q a))) (Spec.toInt f128Policy fmt .towardZero true 128 a)
  chk mr (fun _ => s!"truncUInt32 {h}") (pi (let r := truncUInt32With (Q a); (r.1.toBitVec, r.2))) (Spec.toInt f128Policy fmt .towardZero false 32 a)
  chk mr (fun _ => s!"truncUInt64 {h}") (pi (let r := truncUInt64With (Q a); (r.1.toBitVec, r.2))) (Spec.toInt f128Policy fmt .towardZero false 64 a)
  chk mr (fun _ => s!"truncUInt128 {h}") (pi (truncUInt128With (Q a))) (Spec.toInt f128Policy fmt .towardZero false 128 a)
  let po := perturbO k
  chk mr (fun _ => s!"toInt32? {h}") (po ((toInt32? (Q a)).map (·.toInt))) (Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a)
  chk mr (fun _ => s!"toInt64? {h}") (po ((toInt64? (Q a)).map (·.toInt))) (Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a)
  chk mr (fun _ => s!"toInt128? {h}") (po ((toInt128? (Q a)).map (·.toInt))) (Spec.toInt? fmt (-(2 ^ 127)) (2 ^ 127 - 1) a)
  chk mr (fun _ => s!"toUInt32? {h}") (po ((toUInt32? (Q a)).map (Int.ofNat ·.toNat))) (Spec.toInt? fmt 0 (2 ^ 32 - 1) a)
  chk mr (fun _ => s!"toUInt64? {h}") (po ((toUInt64? (Q a)).map (Int.ofNat ·.toNat))) (Spec.toInt? fmt 0 (2 ^ 64 - 1) a)
  chk mr (fun _ => s!"toUInt128? {h}") (po ((toUInt128? (Q a)).map (Int.ofNat ·.toNat))) (Spec.toInt? fmt 0 (2 ^ 128 - 1) a)
  let fb (b : Bool) : Bool := if k == .ulp then !b else b
  chk mr (fun _ => s!"isNaN {h}") (fb (Q a).isNaN) (Bits.isNaN (f := fmt) a)
  chk mr (fun _ => s!"isSNaN {h}") (fb (Q a).isSNaN) (Bits.isSNaN (f := fmt) a)
  chk mr (fun _ => s!"isInf {h}") (fb (Q a).isInf) (Bits.isInf (f := fmt) a)
  chk mr (fun _ => s!"isFinite {h}") (fb (Q a).isFinite) (Bits.isFinite (f := fmt) a)
  chk mr (fun _ => s!"isZero {h}") (fb (Q a).isZero) (Bits.isZero (f := fmt) a)
  chk mr (fun _ => s!"isSubnormal {h}") (fb (Q a).isSubnormal) (Bits.isSubnormal (f := fmt) a)
  chk mr (fun _ => s!"sign {h}") (fb (Q a).sign) (Bits.sign (f := fmt) a)
  chk mr (fun _ => s!"C isnan {h}") (fb (C.LongDouble.isnan (Q a))) (Bits.isNaN (f := fmt) a)
  chk mr (fun _ => s!"C isinf {h}") (fb (C.LongDouble.isinf (Q a))) (Bits.isInf (f := fmt) a)
  chk mr (fun _ => s!"C isfinite {h}") (fb (C.LongDouble.isfinite (Q a))) (Bits.isFinite (f := fmt) a)
  chk mr (fun _ => s!"C isnormal {h}") (fb (C.LongDouble.isnormal (Q a))) (Bits.cls (f := fmt) a == .normal)
  chk mr (fun _ => s!"C signbit {h}") (fb (C.LongDouble.signbit (Q a))) (Bits.sign (f := fmt) a)
  let fc (c : C.FpCategory) : C.FpCategory := if k == .ulp then (if c == .nan then .zero else .nan) else c
  chk mr (fun _ => s!"C fpclassify {h}") (fc (C.LongDouble.fpclassify (Q a)))
    (C.FpCategory.ofClass (Bits.cls (f := fmt) a))
  let fx (x : T) : T := if k == .ulp then x + 1 else x
  chk mr (fun _ => s!"neg {h}") (fx (Q a).neg.toBits) (Spec.neg fmt a)
  chk mr (fun _ => s!"abs {h}") (fx (Q a).abs.toBits) (Spec.abs fmt a)

def binary (k : FaultKind) (mr : Nat) (a0 b0 : T) : M Unit := do
  let h := s!"{hex a0.toNat} {hex b0.toNat}"
  let (a, b) := if k == .swap then (b0, a0) else (a0, b0)
  let p := perturb fmt k
  for m in modes do
    let e := env m
    let ms := repr m
    chk mr (fun _ => s!"add {ms} {h}") (p (bp (addWith e.mode (Q a) (Q b)))) (sAdd m a0 b0)
    chk mr (fun _ => s!"sub {ms} {h}") (p (bp (subWith e.mode (Q a) (Q b)))) (sSub m a0 b0)
    chk mr (fun _ => s!"mul {ms} {h}") (p (bp (mulWith e.mode (Q a) (Q b)))) (sMul m a0 b0)
    chk mr (fun _ => s!"div {ms} {h}") (p (bp (divWith e.mode (Q a) (Q b)))) (sDiv m a0 b0)
  let fx (x : T) : T := if k == .ulp && Bits.isFinite (f := fmt) x && !Bits.isZero (f := fmt) x then x + 1 else x
  chk mr (fun _ => s!"add (proj) {h}") (fx (add (Q a) (Q b)).toBits) (sAdd .rn a0 b0).1
  chk mr (fun _ => s!"sub (proj) {h}") (fx (sub (Q a) (Q b)).toBits) (sSub .rn a0 b0).1
  chk mr (fun _ => s!"mul (proj) {h}") (fx (mul (Q a) (Q b)).toBits) (sMul .rn a0 b0).1
  chk mr (fun _ => s!"div (proj) {h}") (fx (div (Q a) (Q b)).toBits) (sDiv .rn a0 b0).1
  let pb := perturbB k
  for sg in [false, true] do
    let r := compareWith sg (Q a) (Q b)
    let r := if k == .flag then (r.1, { r.2 with precision := !r.2.precision }) else r
    chk mr (fun _ => s!"compare {sg} {h}") r (Spec.compare f128Policy fmt sg a0 b0)
  chk mr (fun _ => s!"cmp {h}") (cmp (Q a) (Q b)) (Spec.compare f128Policy fmt false a0 b0).1
  chk mr (fun _ => s!"eq {h}") (pb (eqWith (Q a) (Q b))) (Spec.eq f128Policy fmt a0 b0)
  chk mr (fun _ => s!"lt {h}") (pb (ltWith (Q a) (Q b))) (Spec.lt f128Policy fmt a0 b0)
  chk mr (fun _ => s!"le {h}") (pb (leWith (Q a) (Q b))) (Spec.le f128Policy fmt a0 b0)
  chk mr (fun _ => s!"unordered {h}") (pb (unorderedWith (Q a) (Q b))) (Spec.unordered f128Policy fmt a0 b0)
  let bb (x : Bool) : Bool := if k == .ulp then !x else x
  -- the C view's own implementations (`AArch64Float/C/LongDouble/Fast.lean`)
  let fy (x : T) : T := if k == .ulp then x + 1 else x
  chk mr (fun _ => s!"C fmin {h}") (fy (C.LongDouble.fmin (Q a) (Q b)).toBits) (IEEEFloat.C.fmin (f := fmt) a0 b0)
  chk mr (fun _ => s!"C fmax {h}") (fy (C.LongDouble.fmax (Q a) (Q b)).toBits) (IEEEFloat.C.fmax (f := fmt) a0 b0)
  chk mr (fun _ => s!"C copysign {h}") (fy (C.LongDouble.copysign (Q a) (Q b)).toBits) (IEEEFloat.C.copysign (f := fmt) a0 b0)
  chk mr (fun _ => s!"C ne {h}") (bb (C.LongDouble.ne (Q a) (Q b))) !(Spec.eq f128Policy fmt a0 b0).1
  chk mr (fun _ => s!"C gt {h}") (bb (C.LongDouble.gt (Q a) (Q b))) (Spec.lt f128Policy fmt b0 a0).1
  chk mr (fun _ => s!"C ge {h}") (bb (C.LongDouble.ge (Q a) (Q b))) (Spec.le f128Policy fmt b0 a0).1
  for pr in [CmpPred.eq, .ne, .lt, .le, .gt, .ge, .ult, .ule, .ugt, .uge, .unordered, .ordered] do
    chk mr (fun _ => s!"C cmpPred {repr pr} {h}") (bb (C.LongDouble.cmpPred pr (Q a) (Q b)))
      (pr.holds (Spec.compare f128Policy fmt false a0 b0).1)
  chk mr (fun _ => s!"eq (proj) {h}") (bb (eq (Q a) (Q b))) (Spec.eq f128Policy fmt a0 b0).1
  chk mr (fun _ => s!"lt (proj) {h}") (bb (lt (Q a) (Q b))) (Spec.lt f128Policy fmt a0 b0).1
  chk mr (fun _ => s!"le (proj) {h}") (bb (le (Q a) (Q b))) (Spec.le f128Policy fmt a0 b0).1
  chk mr (fun _ => s!"unordered (proj) {h}") (bb (unordered (Q a) (Q b))) (Spec.unordered f128Policy fmt a0 b0).1

def ternary (k : FaultKind) (mr : Nat) (x0 y0 z : T) (allModes : Bool) : M Unit := do
  let h := s!"{hex x0.toNat} {hex y0.toNat} {hex z.toNat}"
  let (x, y) := if k == .swap then (z, y0) else (x0, y0)
  let z' := if k == .swap then x0 else z
  for m in (if allModes then modes else [.rn]) do
    chk mr (fun _ => s!"fma {repr m} {h}") (perturb fmt k (bp (fmaWith (env m).mode (Q x) (Q y) (Q z')))) (sFma m x0 y0 z)
  let fx (r : T) : T := if k == .ulp && Bits.isFinite (f := fmt) r && !Bits.isZero (f := fmt) r then r + 1 else r
  chk mr (fun _ => s!"fma (proj) {h}") (fx (fma (Q x) (Q y) (Q z')).toBits) (sFma .rn x0 y0 z).1

/-- Conversions into binary128 from the narrower formats and the integers. -/
def into (k : FaultKind) (mr : Nat) : M Unit := do
  let p := perturb fmt k
  let f16 : List (BitVec 16) := [0, 0x8000, 1, 0x3FF, 0x400, 0x7BFF, 0x7C00, 0xFC00, 0x7E00, 0x7D01,
    0xFE55, 0xFD2A, 0x3C00, 0xBC01]
  let f32 : List (BitVec 32) := [0, 0x80000000, 1, 0x7FFFFF, 0x800000, 0x7F7FFFFF, 0x7F800000,
    0xFF800000, 0x7FC00000, 0x7FA00001, 0xFFC12345, 0xFF812345, 0x3F800000, 0xCF000000]
  let f64 : List (BitVec 64) := [0, 0x8000000000000000, 1, 0xFFFFFFFFFFFFF, 0x10000000000000,
    0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000,
    0x7FF4000000000001, 0xFFF8000000001234, 0xFFF0000000001234, 0x3FF0000000000000, 0xC3E0000000000000]
  let mut g := Rng.ofSeed 0x128F
  let mut r64 : List (BitVec 64) := []
  for _ in [0:300] do
    let (a, g1) := g.next
    g := g1
    r64 := a.toBitVec :: r64
  for m in modes do
    let e := env m
    for a in f16 ++ r64.map (·.truncate 16) do
      chk mr (fun _ => s!"ofF16 {repr m} {hex a.toNat}") (p (bp (ofF16With (.ofBits a))))
        (Spec.convert f128Policy e.mode Format.binary16 fmt a)
    for a in f32 ++ r64.map (·.truncate 32) do
      chk mr (fun _ => s!"ofF32 {repr m} {hex a.toNat}") (p (bp (ofF32With (.ofBits a))))
        (Spec.convert f128Policy e.mode Format.binary32 fmt a)
    for a in f64 ++ r64 do
      chk mr (fun _ => s!"ofF64 {repr m} {hex a.toNat}") (p (bp (ofF64With (.ofBits a))))
        (Spec.convert f128Policy e.mode Format.binary64 fmt a)
  let fx (x : T) : T := if k == .ulp && Bits.isFinite (f := fmt) x && !Bits.isZero (f := fmt) x then x + 1 else x
  for a in f16 do chk mr (fun _ => s!"ofF16 (proj) {hex a.toNat}") (fx (ofF16 (.ofBits a)).toBits) (ofF16With (.ofBits a)).1.toBits
  for a in f32 do chk mr (fun _ => s!"ofF32 (proj) {hex a.toNat}") (fx (ofF32 (.ofBits a)).toBits) (ofF32With (.ofBits a)).1.toBits
  for a in f64 do chk mr (fun _ => s!"ofF64 (proj) {hex a.toNat}") (fx (ofF64 (.ofBits a)).toBits) (ofF64With (.ofBits a)).1.toBits
  -- integers: the boundaries and their neighbours, and random magnitudes
  let mut ns : List Int := [0, 1, -1, 2, 3]
  for k in [31, 32, 63, 64, 112, 113, 114, 127, 128] do
    for d in [-2, -1, 0, 1, 2] do
      ns := ns ++ [2 ^ k + d, -(2 ^ k) + d]
  -- halfway cases of 128-bit integers: 2^113 + 1, 2^114 + 2, 2^127 + 2^14 (a tie), +/- 1
  ns := ns ++ [2 ^ 113 + 1, 2 ^ 113 + 3, 2 ^ 114 + 2, 2 ^ 114 + 6, 2 ^ 127 + 2 ^ 14, 2 ^ 127 + 2 ^ 14 + 1,
    2 ^ 127 + 2 ^ 14 - 1, 2 ^ 127 + 3 * 2 ^ 14, 2 ^ 128 - 1]
  for _ in [0:300] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    g := g2
    let n : Int := ((a.toNat * 2 ^ 64 + b.toNat) / 2 ^ (b.toNat % 128) : Nat)
    ns := (if a &&& 1 == 1 then -n else n) :: ns
  for n in ns do
    let b32 := BitVec.ofInt 32 n
    let b64 := BitVec.ofInt 64 n
    let b128 := BitVec.ofInt 128 n
    for m in modes do
      let e := env m
      let sp (v : Int) := Spec.ofInt f128Policy fmt e.mode v
      let ms := repr m
      chk mr (fun _ => s!"ofInt32 {ms} {n}") (p (bp (ofInt32With (Int32.ofBitVec b32)))) (sp b32.toInt)
      chk mr (fun _ => s!"ofInt64 {ms} {n}") (p (bp (ofInt64With (Int64.ofBitVec b64)))) (sp b64.toInt)
      chk mr (fun _ => s!"ofInt128 {ms} {n}") (p (bp (ofInt128With e.mode b128))) (sp b128.toInt)
      chk mr (fun _ => s!"ofUInt32 {ms} {n}") (p (bp (ofUInt32With (UInt32.ofBitVec b32)))) (sp b32.toNat)
      chk mr (fun _ => s!"ofUInt64 {ms} {n}") (p (bp (ofUInt64With (UInt64.ofBitVec b64)))) (sp b64.toNat)
      chk mr (fun _ => s!"ofUInt128 {ms} {n}") (p (bp (ofUInt128With e.mode b128))) (sp b128.toNat)
    let sp (v : Int) := (Spec.ofInt f128Policy fmt .nearestEven v).1
    chk mr (fun _ => s!"ofInt32 (proj) {n}") (fx (ofInt32 (Int32.ofBitVec b32)).toBits) (sp b32.toInt)
    chk mr (fun _ => s!"ofInt64 (proj) {n}") (fx (ofInt64 (Int64.ofBitVec b64)).toBits) (sp b64.toInt)
    chk mr (fun _ => s!"ofInt128 (proj) {n}") (fx (ofInt128 b128).toBits) (sp b128.toInt)
    chk mr (fun _ => s!"ofUInt32 (proj) {n}") (fx (ofUInt32 (UInt32.ofBitVec b32)).toBits) (sp b32.toNat)
    chk mr (fun _ => s!"ofUInt64 (proj) {n}") (fx (ofUInt64 (UInt64.ofBitVec b64)).toBits) (sp b64.toNat)
    chk mr (fun _ => s!"ofUInt128 (proj) {n}") (fx (ofUInt128 b128).toBits) (sp b128.toNat)

/-! ## The generic kernels on tiny formats, exhaustively -/

open AArch64Float.F128.Fast in
def tiny (k : FaultKind) (mr : Nat) (f : Format) (withFma : Bool) : M Unit := do
  let n := 2 ^ f.width
  let p := perturb f k
  let all : Array (Bits f) := (Array.range n).map (BitVec.ofNat f.width)
  let fs := s!"{f.e},{f.p}"
  for rm in [RoundingMode.nearestEven, .towardZero, .up, .down] do
    for a in all do
      for b0 in all do
        let (x, y) := if k == .swap then (b0, a) else (a, b0)
        let h := s!"{fs} {repr rm} {a.toNat} {b0.toNat}"
        chk mr (fun _ => s!"tiny add {h}") (p (addG f rm false x y)) (Spec.add f128Policy f rm a b0)
        chk mr (fun _ => s!"tiny sub {h}") (p (addG f rm true x y)) (Spec.sub f128Policy f rm a b0)
        chk mr (fun _ => s!"tiny mul {h}") (p (mulG f rm x y)) (Spec.mul f128Policy f rm a b0)
        chk mr (fun _ => s!"tiny div {h}") (p (divG f rm x y)) (Spec.div f128Policy f rm a b0)
        if withFma then
          for c in all do
            chk mr (fun _ => s!"tiny fma {h} {c.toNat}") (p (fmaG f rm x y c)) (Spec.fma f128Policy f rm a b0 c)
    -- the guard-free square root is exact where the subnormals reach far enough
    if (f.fracBits : Int) ≤ -f.emin then
      for a in all do
        chk mr (fun _ => s!"tiny sqrt {fs} {repr rm} {a.toNat}") (p (sqrtG f rm a))
          (Spec.sqrt f128SqrtPolicy f rm a)
    for i in [0:161] do
      let n : Int := i - 80
      chk mr (fun _ => s!"tiny ofInt {fs} {repr rm} {n}") (p (ofIntG f rm n)) (Spec.ofInt f128Policy f rm n)
  for a in all do
    for b0 in all do
      let (x, y) := if k == .swap then (b0, a) else (a, b0)
      let h := s!"{fs} {a.toNat} {b0.toNat}"
      for sg in [false, true] do
        let r := (cmpG f x y, cmpFlagsG f sg x y)
        let r := if k == .flag then (r.1, { r.2 with precision := !r.2.precision }) else r
        chk mr (fun _ => s!"tiny compare {sg} {h}") r (Spec.compare f128Policy f sg a b0)
      chk mr (fun _ => s!"tiny lt {h}") (perturbB k (ltG f x y)) (Spec.lt f128Policy f a b0)
      chk mr (fun _ => s!"tiny le {h}") (perturbB k (leG f x y)) (Spec.le f128Policy f a b0)
      chk mr (fun _ => s!"tiny eq {h}") (perturbB k (eqG f x y)) (Spec.eq f128Policy f a b0)
      chk mr (fun _ => s!"tiny unordered {h}") (perturbB k (unorderedG f x y)) (Spec.unordered f128Policy f a b0)
    let h := s!"{fs} {a.toNat}"
    for w in [1, 2, 3, 4, 6, 9] do
      for sg in [false, true] do
        chk mr (fun _ => s!"tiny trunc {sg} {w} {h}") (perturbI k (truncG f sg w a))
          (Spec.toInt f128Policy f .towardZero sg w a)
      let lo : Int := -(2 ^ (w - 1))
      let hi : Int := 2 ^ (w - 1) - 1
      chk mr (fun _ => s!"tiny toInt? {w} {h}") (perturbO k (toIntQ f w lo hi a)) (Spec.toInt? f lo hi a)
      chk mr (fun _ => s!"tiny toUInt? {w} {h}") (perturbO k (toIntQ f w 0 (2 ^ w - 1) a))
        (Spec.toInt? f 0 (2 ^ w - 1) a)
    let fb (b : Bool) : Bool := if k == .ulp then !b else b
    chk mr (fun _ => s!"tiny isNaN {h}") (fb (isNaNG f a)) a.isNaN
    chk mr (fun _ => s!"tiny isSNaN {h}") (fb (isSNaNG f a)) a.isSNaN
    chk mr (fun _ => s!"tiny isInf {h}") (fb (isInfG f a)) a.isInf
    chk mr (fun _ => s!"tiny isFinite {h}") (fb (isFiniteG f a)) a.isFinite
    chk mr (fun _ => s!"tiny isZero {h}") (fb (isZeroG f a)) a.isZero
    chk mr (fun _ => s!"tiny isSubnormal {h}") (fb (isSubnormalG f a)) a.isSubnormal
    chk mr (fun _ => s!"tiny signbit {h}") (fb (signbitG f a)) a.sign
    chk mr (fun _ => s!"tiny neg {h}") (fb (negG f a).isNaN) (Spec.neg f a).isNaN
    chk mr (fun _ => s!"tiny neg bits {h}") (negG f a) (Spec.neg f a)
    chk mr (fun _ => s!"tiny abs bits {h}") (absG f a) (Spec.abs f a)

open AArch64Float.F128.Fast in
/-- Every conversion between two tiny formats, exhaustively. -/
def tinyConv (k : FaultKind) (mr : Nat) (src dst : Format) : M Unit := do
  for rm in [RoundingMode.nearestEven, .towardZero, .up, .down] do
    for i in [0:2 ^ src.width] do
      let a : Bits src := BitVec.ofNat src.width i
      chk mr (fun _ => s!"tiny convert {src.e},{src.p} -> {dst.e},{dst.p} {repr rm} {i}")
        (perturb dst k (convG src dst rm a)) (Spec.convert f128Policy rm src dst a)

def tinyFormats : List Format := [⟨2, 3⟩, ⟨3, 3⟩, ⟨3, 4⟩, ⟨4, 3⟩, ⟨2, 4⟩]

/-- Block `f128-fast`: (checked, failures). -/
def check (k : FaultKind := .none) (maxReport : Nat := 20) : IO (Nat × Nat) := do
  let prog : M Unit := do
    let rs := randoms 1500 0xF128
    for a in edges ++ rs do unary k maxReport a
    for a in edges do
      for b in edges do binary k maxReport a b
    -- random pairs, and random against the corpus
    for i in [0:rs.size] do
      binary k maxReport rs[i]! rs[(i * 7 + 3) % rs.size]!
      binary k maxReport rs[i]! edges[i % edges.size]!
    for x in fmaEdges do
      for y in fmaEdges do
        for z in fmaEdges do ternary k maxReport x y z true
    for i in [0:rs.size] do
      let x := rs[i]!
      let y := rs[(i * 5 + 1) % rs.size]!
      -- a random addend, and an addend that nearly cancels the product
      ternary k maxReport x y rs[(i * 11 + 2) % rs.size]! true
      let pr := (mulWith .nearestEven (Q x) (Q y)).1.toBits
      ternary k maxReport x y (pr ^^^ BitVec.ofNat 128 (2 ^ 127)) true
      ternary k maxReport x y edges[i % edges.size]! false
    into k maxReport
    for f in tinyFormats do tiny k maxReport f (f == ⟨2, 3⟩)
    for s in tinyFormats do
      for d in tinyFormats do tinyConv k maxReport s d
  let ((), st) ← prog.run {}
  IO.println s!"f128-fast: {st.checked} checks, {st.fails} failures"
  return (st.checked, st.fails)

end F128Fast
end HardwareFloatTest
