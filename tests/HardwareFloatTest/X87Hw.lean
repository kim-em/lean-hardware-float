/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import Std.Data.HashSet
import HardwareFloatTest.Hex
import HardwareFloatTest.Rng
import HardwareFloatTest.Process

/-!
# x87 hardware harness: ops, model, inputs

The ops of the x87 driver `tests/hw/x87` (built to `tests/.lake/hw/x87-hw`), the
model of each one in `X86Float.X87`, the edge corpus and the random inputs,
and the fault variants.  Numbers are
`Nat`s holding the memory format of an operand or result: 32, 64 or 80
bits, or a 16, 32 or 64-bit integer.
-/
namespace HardwareFloatTest.X87Hw
open IEEEFloat X86Float

/-! ## Ops -/

/-- The memory formats of operands and results. -/
inductive Kind where
  | f32 | f64 | f80
  | int (w : Nat)
deriving DecidableEq, Repr, Inhabited

def Kind.width : Kind → Nat
  | .f32 => 32 | .f64 => 64 | .f80 => 80 | .int w => w

structure Op where
  name : String
  src : Kind
  dst : Kind
deriving Repr, Inhabited

def opTable : List Op := [
  ⟨"fld32", .f32, .f80⟩, ⟨"fld64", .f64, .f80⟩, ⟨"fld80", .f80, .f80⟩,
  ⟨"fild16", .int 16, .f80⟩, ⟨"fild32", .int 32, .f80⟩, ⟨"fild64", .int 64, .f80⟩,
  ⟨"fst32", .f80, .f32⟩, ⟨"fstp32", .f80, .f32⟩, ⟨"fst64", .f80, .f64⟩, ⟨"fstp64", .f80, .f64⟩,
  ⟨"fist16", .f80, .int 16⟩, ⟨"fist32", .f80, .int 32⟩,
  ⟨"fistp16", .f80, .int 16⟩, ⟨"fistp32", .f80, .int 32⟩, ⟨"fistp64", .f80, .int 64⟩,
  ⟨"fisttp16", .f80, .int 16⟩, ⟨"fisttp32", .f80, .int 32⟩, ⟨"fisttp64", .f80, .int 64⟩,
  ⟨"fchs", .f80, .f80⟩, ⟨"fabs", .f80, .f80⟩, ⟨"fxam", .f80, .f80⟩,
  -- the C compiler's `long double` to `__int128` conversions (not
  -- instructions): `toInt128?` and `toUInt128?`
  ⟨"cvts128", .f80, .int 128⟩, ⟨"cvtu128", .f80, .int 128⟩]

def findOp? (name : String) : Option Op := opTable.find? (·.name == name)

/-- The control words exercised: all exceptions masked, precision control
extended, each rounding control. -/
def cwTable : List (String × Nat) :=
  [("nearest", 0x037F), ("down", 0x077F), ("up", 0x0B7F), ("zero", 0x0F7F)]

/-! ## Expected outcomes -/

/-- What the model predicts: the result in its memory format, the six
sticky flags (status-word bits 0–5, `IE DE ZE OE UE PE`), `C1`, and for
`fxam` the condition codes `C3 C2 C0`. -/
structure Expect where
  result : Nat
  flags : Nat := 0
  c1 : Bool := false
  codes : Option (Bool × Bool × Bool) := none
  /-- For `cvts128`/`cvtu128` (C conversions): only the value and the
  absence of the invalid flag are checked, and only where the
  specification's conversion is defined; `undefined` when it is `none`
  (C11 6.3.1.4p1: out of range is undefined), when nothing is checked. -/
  cOnly : Bool := false
  undefined : Bool := false
deriving Repr, Inhabited, BEq

def Expect.render (e : Expect) : String :=
  let codes := match e.codes with
    | some (c3, c2, c0) => s!" C3C2C0={if c3 then 1 else 0}{if c2 then 1 else 0}{if c0 then 1 else 0}"
    | none => ""
  s!"{toHex e.result} flags={toHex e.flags} C1={if e.c1 then 1 else 0}{codes}"

/-- A hardware reply: `ok r sw` (result in its memory format, status word),
or `err msg` (the driver rejected the command or the reply was malformed:
an infrastructure error, never a mismatch). -/
inductive HwOut where
  | ok (r : Nat) (sw : Nat)
  | err (msg : String)
deriving Repr, Inhabited, BEq

def bit (n k : Nat) : Bool := n.testBit k

def HwOut.render : HwOut → String
  | .ok r sw =>
    s!"{toHex r} sw={toHex sw 4} (flags={toHex (sw % 64)} C1={if bit sw 9 then 1 else 0} \
      C3C2C0={if bit sw 14 then 1 else 0}{if bit sw 10 then 1 else 0}{if bit sw 8 then 1 else 0})"
  | .err m => s!"error {m}"

/-- Does the hardware outcome agree with the model?  The result bits, the
six flags and `C1` must match, and for `fxam` also `C3 C2 C0`.  The stack
fault flag `SF` (bit 6) and the exception summary `ES` (bit 7) must be clear
(there is no stack fault and every exception is masked).  `TOP` (bits
11–13), `B` and, outside `fxam`, `C0 C2 C3` are not part of the model. -/
def agrees (e : Expect) : HwOut → Bool
  | .ok r sw =>
    if e.cOnly then e.undefined || (r == e.result && !bit sw 0) else
    r == e.result && sw % 64 == e.flags && bit sw 9 == e.c1 && !bit sw 6 && !bit sw 7 &&
      match e.codes with
      | some (c3, c2, c0) => bit sw 14 == c3 && bit sw 10 == c2 && bit sw 8 == c0
      | none => true
  | .err _ => false

/-! ## The model: `X86Float.X87.Ext` -/

def ofStatus (r : Nat) (s : X87.Status) : Expect :=
  { result := r, flags := IEEEFloat.Flags.toNat s.flags, c1 := s.c1 }

/-- The expectation of a C conversion to a 128-bit integer. -/
def cOnly : Option (BitVec 128) → Expect
  | some v => { result := v.toNat, cOnly := true }
  | none => { result := 0, cOnly := true, undefined := true }

/-- The library's prediction for `op` under control word `cw` on the
operand `a`.  `none` for an unknown op. -/
def specExpect (op : String) (cw : Nat) (a : Nat) : Option Expect :=
  let rm := X87.rcMode (BitVec.ofNat 16 cw)
  let x : X87.Ext := X87.Ext.ofBits (BitVec.ofNat 80 a)
  let st (r : X87.Ext × X87.Status) := ofStatus r.1.toBits.toNat r.2
  let exact (r : X87.Ext) := ofStatus r.toBits.toNat {}
  match op with
  | "fld32" => some (st (X87.Ext.ofF32With (.ofBits (BitVec.ofNat 32 a))))
  | "fld64" => some (st (X87.Ext.ofF64With (.ofBits (BitVec.ofNat 64 a))))
  -- fld m80fp then fstp m80fp: the 80 bits unchanged, nothing raised by
  -- either (the stub reports the flags of both), C1 cleared
  | "fld80" => some { result := a % 2 ^ 80 }
  | "fild16" => some (exact (X87.Ext.ofInt16 (Int16.ofBitVec (BitVec.ofNat 16 a))))
  | "fild32" => some (exact (X87.Ext.ofInt32 (Int32.ofBitVec (BitVec.ofNat 32 a))))
  | "fild64" => some (exact (X87.Ext.ofInt64 (Int64.ofBitVec (BitVec.ofNat 64 a))))
  | "fst32" | "fstp32" => let r := X87.Ext.toF32With rm x; some (ofStatus r.1.toBits.toNat r.2)
  | "fst64" | "fstp64" => let r := X87.Ext.toF64With rm x; some (ofStatus r.1.toBits.toNat r.2)
  | "fist16" | "fistp16" => let r := X87.Ext.cvt16With rm x; some (ofStatus r.1.toUInt16.toNat r.2)
  | "fist32" | "fistp32" => let r := X87.Ext.cvt32With rm x; some (ofStatus r.1.toUInt32.toNat r.2)
  | "fistp64" => let r := X87.Ext.cvt64With rm x; some (ofStatus r.1.toUInt64.toNat r.2)
  | "fisttp16" => let r := X87.Ext.cvtt16With x; some (ofStatus r.1.toUInt16.toNat r.2)
  | "fisttp32" => let r := X87.Ext.cvtt32With x; some (ofStatus r.1.toUInt32.toNat r.2)
  | "fisttp64" => let r := X87.Ext.cvtt64With x; some (ofStatus r.1.toUInt64.toNat r.2)
  | "fchs" => some (exact x.neg)
  | "fabs" => some (exact x.abs)
  -- fxam leaves the register unchanged; the stub stores it afterwards
  | "fxam" => let (c, s) := x.fxam; some { result := a % 2 ^ 80, c1 := s, codes := some c.codes }
  | "cvts128" => some (cOnly x.toInt128?)
  | "cvtu128" => some (cOnly x.toUInt128?)
  | _ => none

/-! ## Encodings -/

/-- An 80-bit pattern from its fields: sign, biased exponent (15 bits),
integer bit `J`, fraction (63 bits). -/
def mk80 (s : Bool) (e : Nat) (j : Bool) (f : Nat) : Nat :=
  -- disjoint fields: `|||` is `+`, `&&& (2^k - 1)` is `% 2^k` (shifts and
  -- masks, not powers, for the harness's throughput)
  (if s then 1 <<< 79 else 0) ||| ((e &&& 0x7FFF) <<< 64) ||| (if j then 1 <<< 63 else 0) |||
    (f &&& 0x7FFFFFFFFFFFFFFF)

def exp80 (x : Nat) : Nat := (x >>> 64) &&& 0x7FFF
def jbit80 (x : Nat) : Bool := bit x 63
def frac80 (x : Nat) : Nat := x &&& 0x7FFFFFFFFFFFFFFF

/-- An IEEE binary pattern of `e` exponent bits and `p` significand bits. -/
def mkBin (e p : Nat) (s : Bool) (be f : Nat) : Nat :=
  (if s then 1 <<< (e + p - 1) else 0) ||| ((be &&& ((1 <<< e) - 1)) <<< (p - 1)) |||
    (f &&& ((1 <<< (p - 1)) - 1))

/-- The finite x87 value `±m · 2^q` (with `m < 2^64` after removing
trailing zeros), as a canonical normal; `none` if it is not representable
as one. -/
def ofScaled (s : Bool) (m : Nat) (q : Int) : Option Nat := Id.run do
  if m == 0 then return some (mk80 s 0 false 0)
  let mut m := m
  let mut q := q
  while m ≥ 2 ^ 64 && m % 2 == 0 do
    m := m / 2; q := q + 1
  if m ≥ 2 ^ 64 then return none
  while m < 2 ^ 63 do
    m := m * 2; q := q - 1
  -- value = m · 2^q = 1.f · 2^(q + 63)
  let be := q + 63 + 16383
  if be < 1 || be > 32766 then return none
  return some (mk80 s be.toNat true (m % 2 ^ 63))

/-- The exact x87 encoding of an integer of magnitude below `2^64`. -/
def ofIntExact (n : Int) : Option Nat := ofScaled (n < 0) n.natAbs 0

/-! ## Fault variants -/

inductive Fault where
  | none
  /-- A finite nonzero floating-point result, or an integer result, off by
  one in its last place (one added to the bit pattern). -/
  | ulp
  /-- A NaN result with the wrong payload (lowest payload bit flipped, or
  the next one if that would give an infinity). -/
  | nan
  /-- The precision flag flipped. -/
  | flag
  /-- The sign of a zero result flipped. -/
  | zeroSign
  /-- The model ignores the integer bit: the operand is read with `J` as
  the exponent implies, so a pseudo-denormal becomes a denormal, an
  unnormal a normal, a pseudo-infinity an infinity, a pseudo-NaN a NaN. -/
  | jbit
  /-- `C1` flipped. -/
  | c1
  /-- The integer indefinite of the wrong width (the 16-bit one for 32 and
  64-bit results, the 32-bit one, truncated, for 16-bit results). -/
  | indefw
  /-- Not a model variant: the driver's `_late` stubs, which read the
  status word after the result store. -/
  | late
deriving DecidableEq, Repr, Inhabited

def Fault.all : List Fault := [.ulp, .nan, .flag, .zeroSign, .jbit, .c1, .indefw, .late]

def Fault.name : Fault → String
  | .none => "none" | .ulp => "ulp" | .nan => "nan" | .flag => "flag" | .zeroSign => "zerosign"
  | .jbit => "jbit" | .c1 => "c1" | .indefw => "indefw" | .late => "late"

def Fault.ofString? (s : String) : Option Fault := (Fault.none :: Fault.all).find? (·.name == s)

/-- Is the pattern `r` of kind `k` a NaN, a zero, a finite nonzero value? -/
def isNaNOf : Kind → Nat → Bool
  | .f32, r => r / 2 ^ 23 % 256 == 255 && r % 2 ^ 23 != 0
  | .f64, r => r / 2 ^ 52 % 2048 == 2047 && r % 2 ^ 52 != 0
  | .f80, r => exp80 r == 32767 && frac80 r != 0
  | .int _, _ => false

def isZeroOf : Kind → Nat → Bool
  | .f32, r => r % 2 ^ 31 == 0
  | .f64, r => r % 2 ^ 63 == 0
  | .f80, r => r % 2 ^ 79 == 0
  | .int _, _ => false

def isFiniteNonzeroOf : Kind → Nat → Bool
  | .f32, r => r / 2 ^ 23 % 256 != 255 && !isZeroOf .f32 r
  | .f64, r => r / 2 ^ 52 % 2048 != 2047 && !isZeroOf .f64 r
  | .f80, r => exp80 r != 32767 && !isZeroOf .f80 r
  | .int _, _ => false

def signBitOf (k : Kind) : Nat := 2 ^ (k.width - 1)

/-- The operand with `J` as the exponent implies (for `Fault.jbit`). -/
def canonJ (a : Nat) : Nat := mk80 (bit a 79) (exp80 a) (exp80 a != 0) (frac80 a)

/-- The model under fault variant `k`. -/
def faultyExpect (k : Fault) (op : Op) (cw a : Nat) : Option Expect :=
  let a' := if k == .jbit && op.src == .f80 then canonJ a else a
  (specExpect op.name cw a').map fun e =>
    let w := op.dst.width
    match k with
    | .none | .late | .jbit => e
    | .ulp =>
      match op.dst with
      | .int w => { e with result := (e.result + 1) % 2 ^ w }
      | d => if isFiniteNonzeroOf d e.result then { e with result := (e.result + 1) % 2 ^ w } else e
    | .nan =>
      if isNaNOf op.dst e.result then
        let r := if isNaNOf op.dst (e.result ^^^ 1) then e.result ^^^ 1 else e.result ^^^ 2
        { e with result := r }
      else e
    | .flag => { e with flags := e.flags ^^^ 0x20 }
    | .zeroSign =>
      if isZeroOf op.dst e.result then { e with result := e.result ^^^ signBitOf op.dst } else e
    | .c1 => { e with c1 := !e.c1 }
    | .indefw =>
      match op.dst with
      | .int w =>
        if e.result == 2 ^ (w - 1) && e.flags % 2 == 1 then
          { e with result := (if w == 16 then 2 ^ 31 else 2 ^ 15) % 2 ^ w }
        else e
      | _ => e

/-! ## The edge corpus -/

/-- Bit-pattern neighbours of `x` within `w` bits. -/
def neighbours (w x : Nat) : List Nat :=
  [x, (x + 1) % 2 ^ w, (x + 2 ^ w - 1) % 2 ^ w]

def bothSigns80 (xs : List Nat) : List Nat := xs.flatMap fun x => [x % 2 ^ 79, x % 2 ^ 79 + 2 ^ 79]

/-- Every canonical class and every non-canonical class, with distinct
payloads, at both signs. -/
def classCorpus80 : List Nat :=
  let fm := 2 ^ 63
  let qb := 2 ^ 62
  let fracs := [0, 1, 2, 3, qb - 1, qb, qb + 1, fm - 1, 0x2AAAAAAAAAAAAAAA, 0x5555555555555555,
    0x123456789ABCDEF]
  let canon :=
    [mk80 false 0 false 0] ++                                          -- zero
    (fracs.filter (· != 0)).map (mk80 false 0 false) ++                -- denormals
    [1, 2, 16382, 16383, 16384, 32765, 32766].flatMap (fun e => fracs.map (mk80 false e true)) ++
    [mk80 false 32767 true 0] ++                                       -- infinity
    -- quiet NaNs (indefinite and payloads), signalling NaNs (payloads)
    (fracs.map fun f => mk80 false 32767 true (qb + f % qb)) ++
    ((fracs.map (· % qb)).filter (· != 0)).map (mk80 false 32767 true)
  let noncanon :=
    -- pseudo-denormals: exponent 0, J = 1, fraction zero and nonzero
    fracs.map (mk80 false 0 true) ++
    -- unnormals, including exponent 1 and 32766 and zero fraction (pseudo-zero)
    [1, 2, 63, 64, 16383, 16446, 32765, 32766].flatMap (fun e => fracs.map (mk80 false e false)) ++
    -- pseudo-infinity, pseudo-NaNs (quiet bit set and clear)
    fracs.map (mk80 false 32767 false)
  bothSigns80 (canon ++ noncanon)

/-- Significands (with `J`) halfway at every bit position below the top,
just below and just above, with both parities of the kept last bit;
also the extremes. -/
def halfwaySigs : List Nat :=
  let top := 2 ^ 63
  ((List.range 63).flatMap fun k =>
    [0, 1].flatMap fun c =>
      let h := top + (if k + 1 < 63 then c * 2 ^ (k + 1) else 0) + 2 ^ k
      [h - 1, h, h + 1]) ++ [top, top + 1, 2 ^ 64 - 1, 2 ^ 64 - 2]

/-- Values around the overflow threshold, the smallest normal, the
subnormal range and the halfway points of a narrower format with `e`
exponent bits and precision `p` (for `fst`): every halfway significand at
each x87 exponent from just above the overflow threshold to below half
the smallest subnormal. -/
def storeCorpus80 (e p : Nat) : List Nat :=
  let bias := 2 ^ (e - 1) - 1
  let emax : Int := bias
  let emin : Int := 1 - bias
  let exps : List Int :=
    (List.range 4).map (fun (i : Nat) => emax - 1 + (i : Int)) ++                    -- emax - 1 .. emax + 2
    (List.range (p + 4)).map (fun (i : Nat) => emin + 1 - (i : Int)) ++              -- emin + 1 .. emin - p - 2
    [0, -1, 1]
  bothSigns80 <| exps.flatMap fun x =>
    halfwaySigs.map fun sig => mk80 false (x + 16383).toNat true (sig % 2 ^ 63)

/-- Integer boundaries at width `w` (for `fist`, `fisttp`): the limits,
just inside and just outside, the minimum integer, and halfway and nearby
cases around them and around small integers. -/
def intCorpus80 (w : Nat) : List Nat :=
  let h : Int := 2 ^ (w - 1)
  let centres : List Int := [h, h - 1, h + 1, -h, -h - 1, -h + 1, 0, 1, -1, 2, -2, 3, -3, h / 2]
  -- c + o / 2^k for small o, at several scales k
  let offs : List (Int × Nat) := [(0, 0), (1, 1), (-1, 1), (1, 2), (-1, 2), (3, 2), (-3, 2),
    (1, 3), (-1, 3), (1, 30), (-1, 30), (1, 60), (-1, 60), (1, 62), (-1, 62)]
  let vals := centres.flatMap fun c => offs.filterMap fun (o, k) =>
    let num := c * 2 ^ k + o
    ofScaled (num < 0) num.natAbs (-(k : Int))
  -- the nearest representable values to each boundary, both sides
  vals.flatMap (neighbours 80) |>.filter fun x => exp80 x != 0 || frac80 x == 0

/-- The edge corpus of a binary format (`fld m32fp`, `fld m64fp`): every
class, the subnormal boundaries, NaN payloads, both signs. -/
def binCorpus (e p : Nat) : List Nat :=
  let maxE := 2 ^ e - 1
  let fm := 2 ^ (p - 1)
  let qb := 2 ^ (p - 2)
  let pos : List (Nat × Nat) :=
    [(0, 0), (0, 1), (0, 2), (0, 3), (0, fm / 2), (0, fm / 2 + 1), (0, fm - 1), (0, fm - 2),
     (1, 0), (1, 1), (2, 0), (2 ^ (e - 1) - 1, 0), (2 ^ (e - 1) - 1, 1), (2 ^ (e - 1), fm - 1),
     (maxE - 1, fm - 1), (maxE - 1, 0), (maxE, 0),
     (maxE, qb), (maxE, qb + 1), (maxE, fm - 1), (maxE, qb + 0x55), (maxE, 1), (maxE, 2),
     (maxE, qb - 1), (maxE, qb / 2), (maxE, 0x5)]
  pos.flatMap fun (be, f) => [mkBin e p false be f, mkBin e p true be f]

/-- Integer boundaries at width `w` for `fild`, as `w`-bit patterns. -/
def fildCorpus (w : Nat) : List Nat :=
  let h := 2 ^ (w - 1)
  let base := [0, 1, 2, 3, h - 1, h, h + 1, 2 ^ w - 1, 2 ^ w - 2, h - 2, h / 2] ++
    (List.range w).flatMap fun k => [2 ^ k, 2 ^ k - 1, 2 ^ k + 1, 2 ^ w - 2 ^ k]
  base.map (· % 2 ^ w)

def dedup (xs : List Nat) : List Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out.toList

/-- The 80-bit edge corpus, shared by every op with an 80-bit operand (so
the `fld`/`fstp m80fp` round trip runs on all of it). -/
def corpus80 : List Nat :=
  dedup (classCorpus80 ++ storeCorpus80 8 24 ++ storeCorpus80 11 53 ++
    intCorpus80 16 ++ intCorpus80 32 ++ intCorpus80 64 ++ intCorpus80 128)

def corpusFor (k : Kind) : List Nat :=
  match k with
  | .f32 => dedup (binCorpus 8 24)
  | .f64 => dedup (binCorpus 11 53)
  | .f80 => corpus80
  | .int w => dedup (fildCorpus w)

/-! ## Random inputs -/

abbrev Gen := StateM Rng

def rand64 : Gen Nat := modifyGet fun g => let (x, g) := g.next; (x.toNat, g)
def randBelow (n : Nat) : Gen Nat := modifyGet fun g => g.below n
def randBits (w : Nat) : Gen Nat := do
  let mut x := 0
  for _ in [0:(w + 63) / 64] do
    x := (x <<< 64) ||| (← rand64)
  return x &&& ((1 <<< w) - 1)
def randBool : Gen Bool := return (← randBelow 2) == 1
def pick {α} [Inhabited α] (xs : List α) : Gen α := do return xs[← randBelow xs.length]!

/-- A 64-bit significand pattern: uniform, or with a structured tail below
a random rounding position (halfway, just around it, all ones, sparse). -/
def rand64U : Gen UInt64 := modifyGet fun g => g.next

/-- `randSig` on `UInt64` (the same values: the masks are the powers of two
of its specification, below `2^64`). -/
def randSigU : Gen UInt64 := do
  let r ← rand64U
  match ← randBelow 4 with
  | 0 => return r
  | 1 =>
    let k ← randBelow 64
    -- 2^(k+1) - 1, all ones for k = 63
    let mask : UInt64 := if k == 63 then 0xFFFFFFFFFFFFFFFF else (1 <<< (k + 1).toUInt64) - 1
    let p : UInt64 := 1 <<< k.toUInt64
    let tail ← pick [0, 1, p - 1, p, p + 1, mask]
    return (r &&& ~~~mask) ||| (tail &&& mask)
  | 2 => return (if r &&& 1 == 1 then 0xFFFFFFFFFFFFFFFF else 0) ^^^
      ((1 : UInt64) <<< (← randBelow 64).toUInt64)
  | _ => return r &&& (← rand64U) &&& (← rand64U)

def randSig : Gen Nat := return (← randSigU).toNat

/-- The exponent windows of an op with an 80-bit operand: around the
rounding boundaries that matter to it (unbiased x87 exponents). -/
def windows (op : String) : List (Int × Int) :=
  if op.startsWith "fst" then
    let w := if op.endsWith "32" then (127, -126, 24) else (1023, -1022, 53)
    let (emax, emin, p) := w
    [(emax - 2, emax + 2), (emin - p - 3, emin + 2), (-3, 3)]
  else if op.startsWith "fist" then
    let w : Int := if op.endsWith "16" then 16 else if op.endsWith "32" then 32 else 64
    [(-3, 2), (w - 4, w + 1), (-70, -60)]
  else if op.startsWith "cvt" then [(-3, 2), (60, 66), (124, 129)]
  else [(-16382, 16383)]

/-- A random 80-bit operand for `op`: uniform bits, a special exponent (0 or
all ones) with random `J` and fraction, or a value in one of the op's
exponent windows, `J` mostly set. -/
def rand80 (op : String) : Gen Nat := do
  let s ← randBool
  match ← randBelow 8 with
  | 0 | 1 => randBits 80
  | 2 => return mk80 s (← pick [0, 32767]) (← randBool) (← randSig)
  | _ =>
    let (lo, hi) ← pick (windows op)
    let x := lo + ((← randBelow (hi - lo + 1).toNat) : Int)
    let be := max 0 (min 32767 (x + 16383))
    let j := (← randBelow 16) != 0
    return mk80 s be.toNat j (← randSig)

/-- A random binary operand: uniform, or a structured exponent and fraction. -/
def randBin (e p : Nat) : Gen Nat := do
  if ← randBool then randBits (e + p) else
  let maxE := 2 ^ e - 1
  let be ← pick [0, 1, 2, maxE - 1, maxE, ← randBelow (maxE + 1)]
  return mkBin e p (← randBool) be ((← randSig) % 2 ^ (p - 1))

/-- A random `w`-bit integer: uniform, or near a power of two (either sign). -/
def randInt (w : Nat) : Gen Nat := do
  if ← randBool then randBits w else
  let k ← randBelow w
  let d ← randBelow 5
  let v := (2 ^ k + d + 2 ^ w - 2) % 2 ^ w
  return if ← randBool then (2 ^ w - v) % 2 ^ w else v

def randOperand (op : Op) : Gen Nat :=
  match op.src with
  | .f32 => randBin 8 24
  | .f64 => randBin 11 53
  | .f80 => rand80 op.name
  | .int w => randInt w

/-! ## The driver -/

/-- Lower-case hex of a `UInt64`, no prefix, at least `width` digits. -/
def hex64 (x : UInt64) (width : Nat := 1) : String := Id.run do
  let mut ds : List Char := []
  let mut m := x
  let mut k := 0
  while m != 0 || k < width do
    ds := hexDigit (m % 16).toNat :: ds
    m := m / 16
    k := k + 1
  return String.ofList ds

/-- Lower-case hex of a number below `2^128` (`toHex`, without bignum
division per digit). -/
def hexN (n : Nat) : String :=
  if n < 2 ^ 64 then hex64 n.toUInt64
  else hex64 (n / 2 ^ 64).toUInt64 ++ hex64 (n % 2 ^ 64).toUInt64 16

/-- Parse lower or upper-case hex of at most 32 digits (`ofHex?`, in two
64-bit halves). -/
def parseHexN? (s : String) : Option Nat := Id.run do
  let cs := s.toList
  if cs.isEmpty || cs.length > 32 then return none
  let mut hi : UInt64 := 0
  let mut lo : UInt64 := 0
  for c in cs do
    let some v := hexVal? c | return none
    hi := (hi <<< 4) ||| (lo >>> 60)
    lo := (lo <<< 4) ||| v.toUInt64
  return some (hi.toNat * 2 ^ 64 + lo.toNat)

def defaultDriver : System.FilePath := "tests/.lake/hw/x87-hw"

def render (op : String) (cw a : Nat) : String := s!"{op} {hexN cw} {hexN a}"

def parseOut (line : String) : HwOut :=
  match line.trimAscii.toString.splitOn " " with
  | ["R", r, sw] => match parseHexN? r, parseHexN? sw with
    | some r, some sw => .ok r sw
    | _, _ => .err line
  | _ => .err line

/-- Run a batch of `op cw a` commands through the driver. -/
def runBatch (driver : System.FilePath) (cmds : Array String) : IO (Array HwOut) := do
  let input := String.intercalate "\n" cmds.toList ++ "\n"
  let out ← outputWithInput driver.toString input
  if out.exitCode != 0 then
    throw <| IO.userError s!"driver exited with {out.exitCode}: {out.stderr}"
  let lines := (out.stdout.splitOn "\n").filter (· ≠ "")
  if lines.length != cmds.size then
    throw <| IO.userError s!"driver returned {lines.length} lines for {cmds.size} commands"
  return (lines.map parseOut).toArray

/-- Run one driver query and return its single reply line, which must start
with `tag`. -/
def query (driver : System.FilePath) (cmd tag : String) : IO String := do
  let out ← IO.Process.output { cmd := driver.toString } (some (cmd ++ "\n"))
  if out.exitCode != 0 then
    throw <| IO.userError s!"driver exited with {out.exitCode} on `{cmd}`: {out.stderr}"
  let line := out.stdout.trimAscii.toString
  if !line.startsWith (tag ++ " ") then
    throw <| IO.userError s!"unexpected driver reply to `{cmd}`: {line}"
  return line

/-- The default number of harness tasks running at once (`--jobs`): the
host is shared, so the harnesses never start one task per job at once. -/
def defaultJobs : Nat := 16

/-- Run `jobs` as dedicated tasks, at most `cap` of them at a time, and fold
their results in order. -/
def boundedFold {α β : Type} (cap : Nat) (jobs : Array (IO α)) (init : β)
    (k : β → Except IO.Error α → IO β) : IO β := do
  let cap := max cap 1
  let mut tasks : Array (Task (Except IO.Error α)) := #[]
  let mut acc := init
  let mut done := 0
  for j in jobs do
    if tasks.size - done ≥ cap then
      acc ← k acc tasks[done]!.get
      done := done + 1
    tasks := tasks.push (← IO.asTask j (prio := .dedicated))
  while done < tasks.size do
    acc ← k acc tasks[done]!.get
    done := done + 1
  return acc

/-- `--jobs N`: a positive task cap. -/
def parseJobs (v : String) : Except String Nat :=
  match v.toNat? with
  | some n => if n > 0 then .ok n else .error "bad --jobs 0"
  | none => .error s!"bad --jobs {v}"

end HardwareFloatTest.X87Hw
