import HardwareFloatTest.Model
import HardwareFloatTest.Rng
import HardwareFloatTest.Boundary

/-! # Test inputs: edge-case corpus and random generation -/
namespace HardwareFloatTest

/-- The edge-case corpus for a floating-point kind, both signs. -/
def floatCorpus (f : RawFmt) : List UInt64 :=
  let maxE := 2 ^ f.e - 1
  let bias := 2 ^ (f.e - 1) - 1
  let fm := 2 ^ (f.p - 1)
  let q := 2 ^ (f.p - 2)
  let pos : List (Nat × Nat) := [
    (0, 0), (0, 1), (0, 2), (0, 3), (0, fm / 2), (0, fm - 1),       -- zero, subnormals
    (1, 0), (1, 1), (2, 0),                                           -- smallest normals
    (bias, 0), (bias, 1), (bias, fm / 2), (bias, fm - 1),             -- 1, 1+ulp, 1.5, 2-ulp
    (bias + 1, 0), (bias + 1, fm / 2),                                -- 2, 3
    (bias - 1, 0), (bias - 2, fm / 3),                                -- 0.5, ~1/3
    (bias + f.p - 1, 0), (bias + f.p - 1, 1), (bias + f.p, 0),        -- 2^(p-1), 2^p
    (bias + 31, 0), (bias + 31, fm - 1), (bias + 32, 0),              -- around 2^31, 2^32
    (bias + 63, 0), (bias + 63, 1), (bias + 64, 0), (bias + 62, fm - 1),
    (maxE - 1, fm - 1), (maxE - 1, 0), (maxE - 2, fm - 1),            -- max finite
    (maxE, 0),                                                        -- infinity
    (maxE, q), (maxE, q + 1), (maxE, fm - 1), (maxE, q + 0x5a5),      -- quiet NaNs
    (maxE, 1), (maxE, q - 1), (maxE, 0x2a5 % q + 1)]                  -- signalling NaNs
  let pos := pos.filter (fun (e, _) => e ≤ maxE)
  (pos.map fun (e, m) => f.enc false e m) ++ (pos.map fun (e, m) => f.enc true e m)

def intCorpus (w : Nat) : List UInt64 :=
  let m := 2 ^ w
  let vals : List Int := [0, 1, -1, 2, -2, 3, 7, -7, 2^23, 2^24 - 1, 2^24, 2^24 + 1, 2^24 + 3,
    -(2^24 + 1), 2^31 - 1, -(2^31), -(2^31) + 1, 2^53 - 1, 2^53, 2^53 + 1, 2^53 + 3,
    -(2^53 + 1), 2^62, 2^63 - 1, -(2^63), -(2^63) + 1, 2^63 - 1024, 2^63 - 512, 2^63 - 513,
    0x12345678, 0x7FFFFF80, 0x7FFFFFC0, 0x7FFFFFBF]
  (vals.map fun v => (v % (m : Int)).toNat.toUInt64).eraseDups

def corpus : Kind → List UInt64
  | .f32 => floatCorpus ⟨8, 24⟩
  | .f64 => floatCorpus ⟨11, 53⟩
  | .i32 => intCorpus 32
  | .i64 => intCorpus 64
  | .rflags => []

/-- A random operand, biased towards interesting exponents. -/
def randFloat (f : RawFmt) (g : Rng) : UInt64 × Rng :=
  let (sel, g) := g.below 8
  let (bits, g) := g.next
  let (s, g) := g.below 2
  let (frac, g) := g.next
  let maxE := 2 ^ f.e - 1
  let bias := 2 ^ (f.e - 1) - 1
  let pick (es : List Nat) (g : Rng) : Nat × Rng :=
    let (i, g) := g.below es.length; (es.getD i 0, g)
  match sel with
  | 0 | 1 | 2 => (bits &&& widthMask (if f.width = 32 then .f32 else .f64), g)
  | 3 => let (e, g) := pick [0, 1, 2, maxE - 1, maxE - 2, maxE] g
         (f.enc (s == 1) e frac.toNat, g)
  | 4 => let (d, g) := g.below (2 ^ (f.e - 2))
         (f.enc (s == 1) (bias - 2 ^ (f.e - 3) + d % 2 ^ (f.e - 2)) frac.toNat, g)
  | 5 => -- few significant bits: exact results and halfway cases are common
         let (k, g) := g.below (f.p - 1)
         let (e, g) := g.below maxE
         (f.enc (s == 1) e ((frac.toNat % 2 ^ k) * 2 ^ (f.p - 1 - k)), g)
  | 6 => let (e, g) := g.below maxE
         (f.enc (s == 1) e (2 ^ (f.p - 1) - 1 - frac.toNat % 4), g)
  | _ => let (e, g) := g.below (maxE + 1)
         (f.enc (s == 1) e frac.toNat, g)

def randInt (w : Nat) (g : Rng) : UInt64 × Rng :=
  let (sel, g) := g.below 4
  let (bits, g) := g.next
  let (k, g) := g.below (w + 1)
  let v := match sel with
    | 0 | 1 => bits.toNat
    | 2 => bits.toNat % 2 ^ k
    | _ => 2 ^ w - bits.toNat % 2 ^ k
  ((v % 2 ^ w).toUInt64, g)

def randOperand (k : Kind) (g : Rng) : UInt64 × Rng :=
  match k with
  | .f32 => randFloat ⟨8, 24⟩ g
  | .f64 => randFloat ⟨11, 53⟩ g
  | .i32 => randInt 32 g
  | .i64 => randInt 64 g
  | .rflags => (0, g)

/-- Random operands for an op.  For binary ops the second operand is
sometimes derived from the first, so that cancellation and results near
rounding boundaries are common. -/
def randOperands (op : OpInfo) (g : Rng) : (UInt64 × UInt64 × UInt64) × Rng :=
  let (a, g) := randOperand op.src g
  let (b, g) := randOperand op.src g
  let (c, g) := randOperand op.src g
  let (sel, g) := g.below 4
  let (d, g) := g.below 8
  -- the sign bit of the source format (binary ops have float sources)
  let sign := match RawFmt.ofKind op.src with
    | some f => f.signBit
    | none => (1 : UInt64) <<< (op.src.width - 1).toUInt64
  let b := if op.priorDest then 0x5555555555555555 &&& widthMask op.dst
    else if sel == 0 then a ^^^ (d.toUInt64 ||| sign)  -- near -a: within 7 ulps of cancellation
    else if sel == 1 then a + d.toUInt64 - 4
    else b
  ((a, b, c), g)

/-- Three-operand NaN cases: each source position holds a number, a quiet
NaN or a signalling NaN, the NaNs with a payload (and sign) distinct for
each position, so that the selected NaN identifies the position it came
from.  Every combination of the three positions. -/
def fmaNaNCorpus (f : RawFmt) : List (UInt64 × UInt64 × UInt64) :=
  let maxE := 2 ^ (f.e) - 1
  let bias := 2 ^ (f.e - 1) - 1
  let q := 2 ^ (f.p - 2)
  -- per position: a finite number, a quiet NaN, a signalling NaN
  let choices (i : Nat) : List UInt64 :=
    [f.enc false (bias + i) (q / 2), f.enc (i == 1) maxE (q + 0x11 * (i + 1)),
     f.enc (i == 2) maxE (0x11 * (i + 1))]
  (choices 0).flatMap fun a => (choices 1).flatMap fun b => (choices 2).map fun c => (a, b, c)

/-- All corpus commands for an op in one MXCSR setting: every operand
combination up to arity two; for three operands a structured subset and
the NaN cases of `fmaNaNCorpus`; then the constructed rounding-boundary
cases (`boundaryCmds`). -/
def corpusCmds (op : OpInfo) (mx : UInt32) : Array HwCmd := Id.run do
  let cs := corpus op.src
  let prior := 0x5555555555555555 &&& widthMask op.dst
  let mut out := #[]
  match op.arity with
  | 1 => for a in cs do out := out.push ⟨op.name, mx, a, prior, 0⟩
  | 2 => for a in cs do for b in cs do out := out.push ⟨op.name, mx, a, b, 0⟩
  | _ =>
    let small := cs.filter (fun x => (cs.idxOf x) % 3 == 0)
    for a in small do for b in small do for c in small do
      out := out.push ⟨op.name, mx, a, b, c⟩
    if let some f := RawFmt.ofKind op.src then
      for (a, b, c) in fmaNaNCorpus f do out := out.push ⟨op.name, mx, a, b, c⟩
  return out ++ boundaryCmds op mx

end HardwareFloatTest
