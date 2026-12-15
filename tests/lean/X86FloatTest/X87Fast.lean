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
inputs for the loads.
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
      if ofInt128 rm b != Ref.ofInt128 rm b then fail s!"ofInt128 {repr rm} {n}" fails; fails := fails + 1
      if ofUInt128 rm b != Ref.ofUInt128 rm b then fail s!"ofUInt128 {repr rm} {n}" fails; fails := fails + 1
  IO.println s!"x87-fast: {checked} checks, {fails} failures"
  return (checked, fails)

end X87Fast
end X86FloatTest
