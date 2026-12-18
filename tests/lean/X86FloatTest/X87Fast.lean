/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import X86FloatTest.Rng

/-!
# The compiled x87 API against the x87 reference (block `x87-fast`)

The public `X86Float.X87` functions are compiled through their `@[csimp]`
hooks to the fast implementations (`X86Float/X87/Fast*.lean`); this block
runs them against the reference implementation `X86Float.X87.Ref` (exact
integer arithmetic, no hooks) on edge and random 80-bit encodings, every
class included (zeros, denormals, pseudo-denormals, normals, unnormals,
infinities, pseudo-infinities, quiet, signalling and pseudo-NaNs), in every
rounding mode, and on edge and random binary32, binary64 and integer
inputs for the loads; and the arithmetic and comparisons against the
specification (`checkArith`).
-/
namespace X86FloatTest
namespace X87Fast

open IEEEFloat X86Float X87

def x80 (se : Nat) (m : Nat) : F80 := BitVec.ofNat 80 (se * 2 ^ 64 + m)

def modes : List RoundingMode := [.nearestEven, .nearestAway, .towardZero, .up, .down, .odd]

/-- Biased exponents near every boundary the operations have. -/
def edgeExps : List Nat :=
  [0, 1, 2, 0x3FFE, 0x3FFF, 0x4000, 0x7FFE, 0x7FFF,
   -- binary32: 2^-149, 2^-126, 2^127, 2^128
   0x3F69, 0x3F6A, 0x3F6B, 0x3F80, 0x3F81, 0x407E, 0x407F,
   -- binary64: 2^-1074, 2^-1022, 2^1023, 2^1024
   0x3BCC, 0x3BCD, 0x3BCE, 0x3C00, 0x3C01, 0x43FE, 0x43FF,
   -- integers: 2^14 .. 2^16, 2^30 .. 2^32, 2^62 .. 2^64, and far below 1
   0x400C, 0x400D, 0x400E, 0x400F, 0x401D, 0x401E, 0x401F, 0x403D, 0x403E, 0x403F, 0x4040,
   0x3FFD, 0x3FBE, 0x3FBD, 0x3FBC, 0x3F00,
   -- 128-bit integers: 2^126 .. 2^128, the shift cap q = 128 (2^191), and 2^255
   0x407D, 0x407E, 0x407F, 0x4080, 0x40BD, 0x40BE, 0x40BF, 0x40FE]

def edgeSigs : List Nat :=
  [0, 1, 2, 0x4000000000000000, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0x8000000000000001,
   0xC000000000000000, 0xFFFFFFFFFFFFFFFF, 0x8000008000000000, 0x8000018000000000,
   0x8000000000000400, 0x8000000000000C00, 0xFFFFFF8000000000, 0xFFFFFFFFFFFFF800,
   0x8000000080000000, 0xBFFFFFFFFFFFFFFF, 0x3FFFFFFFFFFFFFFF, 0x0000000000000400]

def inputs80 : Array F80 := Id.run do
  let mut out := #[]
  for se in edgeExps do
    for m in edgeSigs do
      out := out.push (x80 se m)
      out := out.push (x80 (se + 0x8000) m)
  let mut g := Rng.ofSeed 0x8087
  for _ in [0:1500] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (c, g3) := g2.next
    g := g3
    -- a random exponent near a random edge, or uniform
    let base := edgeExps[(c.toNat / 4) % edgeExps.length]!
    let se := if c % 4 == 0 then b.toNat % 0x8000 else (base + b.toNat % 80) - 40
    let se := (se % 0x8000) + (if c &&& 0x100 != 0 then 0x8000 else 0)
    -- clear `J` now and then, and shorten the significand now and then
    let m := if c &&& 0x200 != 0 then a.toNat % 2 ^ 63 else a.toNat
    let m := if c &&& 0x400 != 0 then m / 2 ^ 40 * 2 ^ 40 else m
    out := out.push (x80 se m)
  return out

def inputs64 : Array (BitVec 64) := Id.run do
  let mut out : Array (BitVec 64) := #[0, 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x7FEFFFFFFFFFFFFF,
    0x7FF0000000000000, 0x7FF0000000000001, 0x7FF8000000000000, 0x7FFFFFFFFFFFFFFF,
    0x8000000000000000, 0x8000000000000001, 0xFFF0000000000000, 0x3FF0000000000000]
  let mut g := Rng.ofSeed 0x6464
  for _ in [0:1000] do
    let (a, g1) := g.next
    g := g1
    out := out.push a.toBitVec
  return out

def inputs32 : Array (BitVec 32) := Id.run do
  let mut out : Array (BitVec 32) := #[0, 1, 0x007FFFFF, 0x00800000, 0x7F7FFFFF, 0x7F800000,
    0x7F800001, 0x7FC00000, 0x80000000, 0x80000001, 0xFF800000, 0x3F800000]
  let mut g := Rng.ofSeed 0x3232
  for _ in [0:1000] do
    let (a, g1) := g.next
    g := g1
    out := out.push a.toUInt32.toBitVec
  return out

def ints : Array Int := Id.run do
  let mut out : Array Int := #[0, 1, -1, 2 ^ 63 - 1, -2 ^ 63, 2 ^ 63, 2 ^ 64 - 1, -(2 ^ 64 - 1),
    2 ^ 64, -2 ^ 64, 2 ^ 64 + 1, 2 ^ 65 - 1, 2 ^ 127 - 1, -2 ^ 127, 2 ^ 128 - 1]
  let mut g := Rng.ofSeed 0x1717
  for _ in [0:500] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    g := g2
    let sh := b.toNat % 80
    let n : Int := (a.toNat / 2 ^ (b.toNat % 64) : Nat) * 2 ^ (sh / 2)
    out := out.push (if b &&& 1 == 1 then -n else n)
  return out

/-! ### The arithmetic against the specification

The specification of each operation is spelled out here from its parts
(`arith2`, `Spec.sqrt`, `Spec.fma`, `Spec.compare`), which carry no hooks,
so these calls run the specification's own definitions. -/

def specArith (op : ArithOp) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  match op with
  | .add => arith2 (Spec.add x87Policy fmt rm) (· + ·) x y
  | .sub => arith2 (Spec.sub x87Policy fmt rm) (· - ·) x y
  | .subr => arith2 (Spec.sub x87Policy fmt rm) (· - ·) y x
  | .mul => arith2 (Spec.mul x87Policy fmt rm) (· * ·) x y
  | .div => arith2 (Spec.div x87Policy fmt rm) (· / ·) x y
  | .divr => arith2 (Spec.div x87Policy fmt rm) (· / ·) y x

def specSqrt (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match x with
  | some (a, d) =>
    let r := Spec.sqrt x87Policy fmt rm a
    let fl := markDE d [a] r.2
    let c1 := fl.precision && decide ((decode a).rat < (decode r.1).rat * (decode r.1).rat)
    (ofCanon r.1, { flags := fl, c1 := c1 })
  | none => unsupportedResult

def specFma (rm : RoundingMode) (x y z : F80) : F80 × Status :=
  match x.operand, y.operand, z.operand with
  | some (a, da), some (b, db), some (c, dc) =>
    let r := Spec.fma x87Policy fmt rm a b c
    let fl := markDE (da || db || dc) [a, b, c] r.2
    let c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat) (decode r.1) fl
    (ofCanon r.1, { flags := fl, c1 := c1 })
  | _, _, _ => unsupportedResult

def specCompare (signaling : Bool) (x y : Operand) : Spec.Cmp × Flags :=
  match x, y with
  | some (a, da), some (b, db) =>
    let r := Spec.compare x87Policy fmt signaling a b
    (r.1, markDE (da || db) [a, b] r.2)
  | _, _ => (.unordered, { invalid := true })

def ops : List ArithOp := [.add, .sub, .subr, .mul, .div, .divr]

/-- Operand pairs: random encodings of every class, and normals of nearby
exponents (cancellation, carries, quotients near 1). -/
def pairs80 : Array (F80 × F80) := Id.run do
  let mut out := #[]
  let mut g := Rng.ofSeed 0x2020
  for _ in [0:600] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    g := g2
    out := out.push (inputs80[a.toNat % inputs80.size]!, inputs80[b.toNat % inputs80.size]!)
  for _ in [0:600] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (c, g3) := g2.next
    g := g3
    let e := 0x3FC0 + c.toNat % 0x80
    let d := (c.toNat / 0x100) % 70
    let s1 := if c &&& 1 == 1 then 0x8000 else 0
    let s2 := if c &&& 2 == 2 then 0x8000 else 0
    -- the second significand near the first now and then
    let mb := if c &&& 4 == 4 then (a.toNat ^^^ (b.toNat % 2 ^ (c.toNat / 0x10000 % 64))) else b.toNat
    out := out.push (x80 (s1 + e) (a.toNat ||| 2 ^ 63), x80 (s2 + e - d % 3 + d / 3 % 2) (mb ||| 2 ^ 63))
  -- the exponent range edges: overflow and underflow
  for _ in [0:200] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (c, g3) := g2.next
    g := g3
    let e1 := if c &&& 1 == 1 then 0x7FFE - c.toNat / 4 % 8 else 1 + c.toNat / 4 % 8
    let e2 := if c &&& 2 == 2 then 0x3FFF + c.toNat / 64 % 4 else 0x3FFF - c.toNat / 64 % 4
    out := out.push (x80 e1 (a.toNat ||| 2 ^ 63), x80 e2 (b.toNat ||| 2 ^ 63))
  return out

/-- Triples for `fma`: random encodings, and normals whose addend lies at
every offset from the product, its negated product among them. -/
def triples80 : Array (F80 × F80 × F80) := Id.run do
  let mut out := #[]
  let mut g := Rng.ofSeed 0xF3A
  for _ in [0:300] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (c, g3) := g2.next
    g := g3
    out := out.push (inputs80[a.toNat % inputs80.size]!, inputs80[b.toNat % inputs80.size]!,
      inputs80[c.toNat % inputs80.size]!)
  for i in [0:900] do
    let (a, g1) := g.next
    let (b, g2) := g1.next
    let (c, g3) := g2.next
    let (d, g4) := g3.next
    g := g4
    let e1 := 0x3FF0 + c.toNat % 0x20
    let e2 := 0x3FF0 + (c.toNat / 0x20) % 0x20
    -- the addend's quantum is `t` above the product's: t from -140 to 140
    let t : Int := (i % 281 : Nat) - 140
    let e3 : Int := (e1 : Int) + e2 - 16383 + t - 63 + (if c &&& 0x8000 != 0 then 1 else 0)
    let s := fun (k : UInt64) => if c &&& k != 0 then 0x8000 else 0
    let x := x80 (s 1 + e1) (a.toNat ||| 2 ^ 63)
    let y := x80 (s 2 + e2) (b.toNat ||| 2 ^ 63)
    let z := if i % 7 == 0 then (X87.arithReg .mul .nearestEven x y).1 ^^^ 0x80000000000000000000
      else x80 (s 4 + e3.toNat) (d.toNat ||| 2 ^ 63)
    out := out.push (x, y, z)
  return out

def checkArith (maxReport : Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  let fail (name : String) (fails : Nat) : IO Unit := do
    if fails < maxReport then IO.println s!"FAIL x87-fast {name}"
  for (x, y) in pairs80 do
    let h := s!"{x.toNat} {y.toNat}"
    for rm in modes do
      for op in ops do
        checked := checked + 2
        if arithReg op rm x y != specArith op rm x.operand y.operand then
          fail s!"arithReg {repr op} {repr rm} {h}" fails; fails := fails + 1
        if arith op rm x.operand y.operand != specArith op rm x.operand y.operand then
          fail s!"arith {repr op} {repr rm} {h}" fails; fails := fails + 1
      checked := checked + 4
      if add rm x.operand y.operand != specArith .add rm x.operand y.operand then
        fail s!"add {repr rm} {h}" fails; fails := fails + 1
      if sub rm x.operand y.operand != specArith .sub rm x.operand y.operand then
        fail s!"sub {repr rm} {h}" fails; fails := fails + 1
      if mul rm x.operand y.operand != specArith .mul rm x.operand y.operand then
        fail s!"mul {repr rm} {h}" fails; fails := fails + 1
      if div rm x.operand y.operand != specArith .div rm x.operand y.operand then
        fail s!"div {repr rm} {h}" fails; fails := fails + 1
    for sig in [false, true] do
      checked := checked + 1
      if compare sig x.operand y.operand != specCompare sig x.operand y.operand then
        fail s!"compare {sig} {h}" fails; fails := fails + 1
    let ce := specCompare true x.operand y.operand
    let cq := specCompare false x.operand y.operand
    checked := checked + 4
    if fcom x y != cmpOutcome cmpCodes ce then fail s!"fcom {h}" fails; fails := fails + 1
    if fucom x y != cmpOutcome cmpCodes cq then fail s!"fucom {h}" fails; fails := fails + 1
    if fcomi x y != cmpOutcomeI cmpCodes ce then fail s!"fcomi {h}" fails; fails := fails + 1
    if fucomi x y != cmpOutcomeI cmpCodes cq then fail s!"fucomi {h}" fails; fails := fails + 1
    for p in [CmpPred.eq, .lt, .le, .gt, .unordered, .ne] do
      for sig in [false, true] do
        checked := checked + 1
        let r := specCompare (p.signals sig) x.operand y.operand
        if cmpPredWith sig p x y != (p.holds r.1, r.2) then
          fail s!"cmpPredWith {sig} {h}" fails; fails := fails + 1
  for x in inputs80 do
    for rm in modes do
      checked := checked + 2
      if fsqrt rm x != specSqrt rm x.operand then fail s!"fsqrt {repr rm} {x.toNat}" fails; fails := fails + 1
      if sqrt rm x.operand != specSqrt rm x.operand then fail s!"sqrt {repr rm} {x.toNat}" fails; fails := fails + 1
    checked := checked + 1
    if ftst x != cmpOutcome cmpCodes (specCompare true x.operand (some (Spec.zero fmt false, false))) then
      fail s!"ftst {x.toNat}" fails; fails := fails + 1
  for ((x, y), i) in pairs80.zipIdx do
    let m64 := inputs64[i % inputs64.size]!
    let m32 := inputs32[i % inputs32.size]!
    let n := ints[i % ints.size]!
    for rm in [RoundingMode.nearestEven, .down] do
      for op in ops do
        checked := checked + 4
        if arithM64 op rm x m64 != specArith op rm x.operand (mem64 m64) then
          fail s!"arithM64 {repr op} {repr rm} {x.toNat} {m64.toNat}" fails; fails := fails + 1
        if arithM32 op rm x m32 != specArith op rm x.operand (mem32 m32) then
          fail s!"arithM32 {repr op} {repr rm} {x.toNat} {m32.toNat}" fails; fails := fails + 1
        let n16 := BitVec.ofInt 16 n
        let n32 := BitVec.ofInt 32 n
        if arithInt op rm 16 x n16 != specArith op rm x.operand (memInt 16 n16) then
          fail s!"arithInt 16 {repr op} {repr rm} {x.toNat} {n}" fails; fails := fails + 1
        if arithInt op rm 32 x n32 != specArith op rm x.operand (memInt 32 n32) then
          fail s!"arithInt 32 {repr op} {repr rm} {x.toNat} {n}" fails; fails := fails + 1
    checked := checked + 2
    if fcomM64 x m64 != cmpOutcome cmpCodes (specCompare true x.operand (mem64 m64)) then
      fail s!"fcomM64 {x.toNat} {m64.toNat}" fails; fails := fails + 1
    if fcomM32 x m32 != cmpOutcome cmpCodes (specCompare true x.operand (mem32 m32)) then
      fail s!"fcomM32 {x.toNat} {m32.toNat}" fails; fails := fails + 1
    let _ := y
  for (x, y, z) in triples80 do
    for rm in modes do
      checked := checked + 1
      if fma rm x y z != specFma rm x y z then
        fail s!"fma {repr rm} {x.toNat} {y.toNat} {z.toNat}" fails; fails := fails + 1
  return (checked, fails)

/-- Block `x87-fast`: (checked, failures). -/
def check (maxReport : Nat := 20) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  let fail (name : String) (fails : Nat) : IO Unit := do
    if fails < maxReport then IO.println s!"FAIL x87-fast {name}"
  for x in inputs80 do
    let hx := s!"{x.toNat}"
    for rm in modes do
      checked := checked + 2
      if fst32 rm x != Ref.fst32 rm x then fail s!"fst32 {repr rm} {hx}" fails; fails := fails + 1
      if fst64 rm x != Ref.fst64 rm x then fail s!"fst64 {repr rm} {hx}" fails; fails := fails + 1
      for w in [16, 32, 64] do
        checked := checked + 1
        if fist rm w x != Ref.fist rm w x then fail s!"fist {repr rm} {w} {hx}" fails; fails := fails + 1
    for w in [16, 32, 64] do
      checked := checked + 1
      if fisttp w x != Ref.fisttp w x then fail s!"fisttp {w} {hx}" fails; fails := fails + 1
    checked := checked + 13
    if toInt16? x != Ref.toInt16? x then fail s!"toInt16? {hx}" fails; fails := fails + 1
    if toInt32? x != Ref.toInt32? x then fail s!"toInt32? {hx}" fails; fails := fails + 1
    if toInt64? x != Ref.toInt64? x then fail s!"toInt64? {hx}" fails; fails := fails + 1
    if toUInt16? x != Ref.toUInt16? x then fail s!"toUInt16? {hx}" fails; fails := fails + 1
    if toUInt32? x != Ref.toUInt32? x then fail s!"toUInt32? {hx}" fails; fails := fails + 1
    if toUInt64? x != Ref.toUInt64? x then fail s!"toUInt64? {hx}" fails; fails := fails + 1
    if toInt128? x != Ref.toInt128? x then fail s!"toInt128? {hx}" fails; fails := fails + 1
    if toUInt128? x != Ref.toUInt128? x then fail s!"toUInt128? {hx}" fails; fails := fails + 1
    if cls x != Ref.cls x then fail s!"cls {hx}" fails; fails := fails + 1
    if fxamClass x != Ref.fxamClass x then fail s!"fxamClass {hx}" fails; fails := fails + 1
    if fxam x != Ref.fxam x then fail s!"fxam {hx}" fails; fails := fails + 1
    if fchs x != Ref.fchs x then fail s!"fchs {hx}" fails; fails := fails + 1
    if fabs x != Ref.fabs x then fail s!"fabs {hx}" fails; fails := fails + 1
  for a in inputs64 do
    checked := checked + 2
    if fld64 a != Ref.fld64 a then fail s!"fld64 {a.toNat}" fails; fails := fails + 1
    if fild 64 a != Ref.fild 64 a then fail s!"fild 64 {a.toNat}" fails; fails := fails + 1
    let n64 : Int64 := ⟨⟨a⟩⟩
    let u64 : UInt64 := ⟨a⟩
    checked := checked + 2
    if ofInt64 n64 != Ref.ofInt64 n64 then fail s!"ofInt64 {a.toNat}" fails; fails := fails + 1
    if ofUInt64 u64 != Ref.ofUInt64 u64 then fail s!"ofUInt64 {a.toNat}" fails; fails := fails + 1
  for a in inputs32 do
    checked := checked + 3
    if fld32 a != Ref.fld32 a then fail s!"fld32 {a.toNat}" fails; fails := fails + 1
    if fild 32 a != Ref.fild 32 a then fail s!"fild 32 {a.toNat}" fails; fails := fails + 1
    let a16 : BitVec 16 := a.truncate 16
    if fild 16 a16 != Ref.fild 16 a16 then fail s!"fild 16 {a16.toNat}" fails; fails := fails + 1
  for n in ints do
    for rm in modes do
      checked := checked + 3
      if ofInt rm n != Ref.ofInt rm n then fail s!"ofInt {repr rm} {n}" fails; fails := fails + 1
      let b := BitVec.ofInt 128 n
      if ofInt128With rm b != Ref.ofInt128With rm b then fail s!"ofInt128With {repr rm} {n}" fails; fails := fails + 1
      if ofUInt128With rm b != Ref.ofUInt128With rm b then fail s!"ofUInt128With {repr rm} {n}" fails; fails := fails + 1
  let (c2, f2) ← checkArith (maxReport - min maxReport fails)
  checked := checked + c2
  fails := fails + f2
  IO.println s!"x87-fast: {checked} checks, {fails} failures"
  return (checked, fails)

end X87Fast
end X86FloatTest
