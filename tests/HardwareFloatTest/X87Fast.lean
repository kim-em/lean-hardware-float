/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import HardwareFloatTest.Rng

/-!
# The compiled x87 API against the x87 reference (block `x87-fast`)

The public `X86Float.X87.Ext` functions are compiled through their
`@[csimp]` hooks to the fast implementations (`X86Float/X87/Fast/`);
this block runs them, and the fast operand forms `Fast.arithOp`,
`Fast.sqrtOp`, `Fast.compare` and `Fast.fild`, against the reference
implementation `X86Float.X87.Ref` (exact integer arithmetic, no hooks) on
edge and random 80-bit encodings, every
class included (zeros, denormals, pseudo-denormals, normals, unnormals,
infinities, pseudo-infinities, quiet, signalling and pseudo-NaNs), in every
rounding mode, and on edge and random binary32, binary64 and integer
inputs for the loads; the arithmetic and comparisons against the
specification (`checkArith`); and the named functions of the specification
`X86Float.X87` and the reference `X86Float.X87.Ref` against the compiled API
(`checkSpecRef`); and the round-to-nearest value functions, `Ext.cmpPred`
and the register forms `Ext.addEnv` … (`checkApi`); and the checked
conversions to integers `Ext.toInt16?` … against truncation of the value
(`checkToInt`).
-/
namespace HardwareFloatTest
namespace X87Fast

open IEEEFloat X86Float X87

def x80 (se : Nat) (m : Nat) : Ext := Ext.ofBits (BitVec.ofNat 80 (se * 2 ^ 64 + m))

/-- The operand that the specification reads from a register. -/
def opd (x : Ext) : Operand := x.toBits.operand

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

def inputs80 : Array Ext := Id.run do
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

def inputs64 : Array F64 := Id.run do
  let mut out : Array F64 := (#[0, 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x7FEFFFFFFFFFFFFF,
    0x7FF0000000000000, 0x7FF0000000000001, 0x7FF8000000000000, 0x7FFFFFFFFFFFFFFF,
    0x8000000000000000, 0x8000000000000001, 0xFFF0000000000000, 0x3FF0000000000000] :
      Array (BitVec 64)).map F64.ofBits
  let mut g := Rng.ofSeed 0x6464
  for _ in [0:1000] do
    let (a, g1) := g.next
    g := g1
    out := out.push (F64.ofBits a.toBitVec)
  return out

def inputs32 : Array F32 := Id.run do
  let mut out : Array F32 := (#[0, 1, 0x007FFFFF, 0x00800000, 0x7F7FFFFF, 0x7F800000,
    0x7F800001, 0x7FC00000, 0x80000000, 0x80000001, 0xFF800000, 0x3F800000] :
      Array (BitVec 32)).map F32.ofBits
  let mut g := Rng.ofSeed 0x3232
  for _ in [0:1000] do
    let (a, g1) := g.next
    g := g1
    out := out.push (F32.ofBits a.toUInt32.toBitVec)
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

def specArith (op : ArithOp) (rm : RoundingMode) (x y : Operand) : Ext × Status :=
  Ext.lift <|
  match op with
  | .add => arith2 (Spec.add x87Policy fmt rm) (· + ·) x y
  | .sub => arith2 (Spec.sub x87Policy fmt rm) (· - ·) x y
  | .subr => arith2 (Spec.sub x87Policy fmt rm) (· - ·) y x
  | .mul => arith2 (Spec.mul x87Policy fmt rm) (· * ·) x y
  | .div => arith2 (Spec.div x87Policy fmt rm) (· / ·) x y
  | .divr => arith2 (Spec.div x87Policy fmt rm) (· / ·) y x

def specSqrt (rm : RoundingMode) (x : Operand) : Ext × Status :=
  Ext.lift <| match x with
  | some (a, d) =>
    let r := Spec.sqrt x87Policy fmt rm a
    let fl := markDE d [a] r.2
    let c1 := fl.precision && decide ((decode a).rat < (decode r.1).rat * (decode r.1).rat)
    (ofCanon r.1, { flags := fl, c1 := c1 })
  | none => unsupportedResult

def specFma (rm : RoundingMode) (x y z : Ext) : Ext × Status :=
  Ext.lift <| match opd x, opd y, opd z with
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
def pairs80 : Array (Ext × Ext) := Id.run do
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
def triples80 : Array (Ext × Ext × Ext) := Id.run do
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
    let z := if i % 7 == 0 then (Ext.mulWith .nearestEven x y).1.neg
      else x80 (s 4 + e3.toNat) (d.toNat ||| 2 ^ 63)
    out := out.push (x, y, z)
  return out

def checkArith (maxReport : Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  let fail (name : String) (fails : Nat) : IO Unit := do
    if fails < maxReport then IO.println s!"FAIL x87-fast {name}"
  for (x, y) in pairs80 do
    let h := s!"{x.toBits.toNat} {y.toBits.toNat}"
    for rm in modes do
      for op in ops do
        checked := checked + 2
        if Ext.arithWith op rm x y != specArith op rm (opd x) (opd y) then
          fail s!"arithReg {repr op} {repr rm} {h}" fails; fails := fails + 1
        if X87.Fast.arithOp op rm (opd x) (opd y) != specArith op rm (opd x) (opd y) then
          fail s!"arith {repr op} {repr rm} {h}" fails; fails := fails + 1
      checked := checked + 4
      if Ext.addWith rm x y != specArith .add rm (opd x) (opd y) then
        fail s!"add {repr rm} {h}" fails; fails := fails + 1
      if Ext.subWith rm x y != specArith .sub rm (opd x) (opd y) then
        fail s!"sub {repr rm} {h}" fails; fails := fails + 1
      if Ext.mulWith rm x y != specArith .mul rm (opd x) (opd y) then
        fail s!"mul {repr rm} {h}" fails; fails := fails + 1
      if Ext.divWith rm x y != specArith .div rm (opd x) (opd y) then
        fail s!"div {repr rm} {h}" fails; fails := fails + 1
    for sig in [false, true] do
      checked := checked + 1
      if X87.Fast.compare sig (opd x) (opd y) != specCompare sig (opd x) (opd y) then
        fail s!"compare {sig} {h}" fails; fails := fails + 1
    let ce := specCompare true (opd x) (opd y)
    let cq := specCompare false (opd x) (opd y)
    checked := checked + 4
    if Ext.fcom x y != cmpOutcome cmpCodes ce then fail s!"fcom {h}" fails; fails := fails + 1
    if Ext.fucom x y != cmpOutcome cmpCodes cq then fail s!"fucom {h}" fails; fails := fails + 1
    if Ext.fcomi x y != cmpOutcomeI cmpCodes ce then fail s!"fcomi {h}" fails; fails := fails + 1
    if Ext.fucomi x y != cmpOutcomeI cmpCodes cq then fail s!"fucomi {h}" fails; fails := fails + 1
    for p in [CmpPred.eq, .lt, .le, .gt, .unordered, .ne] do
      for sig in [false, true] do
        checked := checked + 1
        let r := specCompare (p.signals sig) (opd x) (opd y)
        if Ext.cmpPredWith sig p x y != (p.holds r.1, r.2) then
          fail s!"cmpPredWith {sig} {h}" fails; fails := fails + 1
  for x in inputs80 do
    for rm in modes do
      checked := checked + 2
      if Ext.sqrtWith rm x != specSqrt rm (opd x) then fail s!"sqrtWith {repr rm} {x.toBits.toNat}" fails; fails := fails + 1
      if X87.Fast.sqrtOp rm (opd x) != specSqrt rm (opd x) then fail s!"sqrtOp {repr rm} {x.toBits.toNat}" fails; fails := fails + 1
    checked := checked + 1
    if Ext.ftst x != cmpOutcome cmpCodes (specCompare true (opd x) (some (Spec.zero fmt false, false))) then
      fail s!"ftst {x.toBits.toNat}" fails; fails := fails + 1
  for ((x, y), i) in pairs80.zipIdx do
    let m64 := inputs64[i % inputs64.size]!
    let m32 := inputs32[i % inputs32.size]!
    let n := ints[i % ints.size]!
    for rm in [RoundingMode.nearestEven, .down] do
      for op in ops do
        checked := checked + 4
        if Ext.arithF64With op rm x m64 != specArith op rm (opd x) (mem64 m64.toBits) then
          fail s!"arithF64With {repr op} {repr rm} {x.toBits.toNat} {m64.toBits.toNat}" fails; fails := fails + 1
        if Ext.arithF32With op rm x m32 != specArith op rm (opd x) (mem32 m32.toBits) then
          fail s!"arithF32With {repr op} {repr rm} {x.toBits.toNat} {m32.toBits.toNat}" fails; fails := fails + 1
        let n16 := Int16.ofInt n
        let n32 := Int32.ofInt n
        if Ext.arithInt16With op rm x n16 != specArith op rm (opd x) (memInt 16 n16.toBitVec) then
          fail s!"arithInt16With {repr op} {repr rm} {x.toBits.toNat} {n}" fails; fails := fails + 1
        if Ext.arithInt32With op rm x n32 != specArith op rm (opd x) (memInt 32 n32.toBitVec) then
          fail s!"arithInt32With {repr op} {repr rm} {x.toBits.toNat} {n}" fails; fails := fails + 1
    checked := checked + 2
    if Ext.fcomF64 x m64 != cmpOutcome cmpCodes (specCompare true (opd x) (mem64 m64.toBits)) then
      fail s!"fcomF64 {x.toBits.toNat} {m64.toBits.toNat}" fails; fails := fails + 1
    if Ext.fcomF32 x m32 != cmpOutcome cmpCodes (specCompare true (opd x) (mem32 m32.toBits)) then
      fail s!"fcomF32 {x.toBits.toNat} {m32.toBits.toNat}" fails; fails := fails + 1
    let _ := y
  for (x, y, z) in triples80 do
    for rm in modes do
      checked := checked + 1
      if Ext.fmaWith rm x y z != specFma rm x y z then
        fail s!"fmaWith {repr rm} {x.toBits.toNat} {y.toBits.toNat} {z.toBits.toNat}" fails; fails := fails + 1
  return (checked, fails)

/-! ### The named specification and reference functions

`X86Float.X87.Spec` and `X86Float.X87.Ref` carry no hooks, so these calls
run their own definitions; each is checked against the compiled API (the
fast code), on a subset of the inputs above, since the specification
works in `Rat`. -/

def specModes : List RoundingMode := [.nearestEven, .towardZero, .up]

def intBounds : List (Int × Int) :=
  [(-2 ^ 15, 2 ^ 15 - 1), (-2 ^ 31, 2 ^ 31 - 1), (-2 ^ 63, 2 ^ 63 - 1), (0, 2 ^ 16 - 1),
   (0, 2 ^ 32 - 1), (0, 2 ^ 64 - 1), (-2 ^ 127, 2 ^ 127 - 1), (0, 2 ^ 128 - 1)]

def checkSpecRef (maxReport : Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  let fail (name : String) (fails : Nat) : IO Unit := do
    if fails < maxReport then IO.println s!"FAIL x87-fast {name}"
  -- the derived instances
  let precs := [Precision.single, .double, .extended]
  for p in precs do
    for q in precs do
      checked := checked + 1
      if decide (p = q) != (precs.idxOf p == precs.idxOf q) then
        fail s!"Precision DecidableEq" fails; fails := fails + 1
  let reprs : List (String × String) :=
    [(toString (repr Precision.double), "X86Float.X87.Precision.double"),
     (toString (repr ({ codes := some (true, false, true), status := {}, writesC1 := false } :
        CmpOutcome)),
      "{ codes := some (true, false, true),\n  status := { flags := { invalid := false,\n" ++
      "                         denormal := false,\n                         divByZero := false,\n" ++
      "                         overflow := false,\n                         underflow := false,\n" ++
      "                         precision := false },\n              c1 := false },\n  writesC1 := false }")]
  for (got, want) in reprs do
    checked := checked + 1
    if got != want then fail s!"repr {got}" fails; fails := fails + 1
  checked := checked + 5
  if (default : Precision) != .single then fail "default Precision" fails; fails := fails + 1
  if (default : ArithOp) != .add then fail "default ArithOp" fails; fails := fails + 1
  if (default : FxamClass) != .unsupported then fail "default FxamClass" fails; fails := fails + 1
  if (default : Status) != {} then fail "default Status" fails; fails := fails + 1
  let dc : CmpOutcome := default
  if dc.codes != none || dc.status != {} || dc.writesC1 != true then
    fail s!"default CmpOutcome {repr dc}" fails; fails := fails + 1
  -- one-operand forms, every input
  for (x, i) in inputs80.zipIdx do
    let b := x.toBits
    let hx := s!"{b.toNat}"
    checked := checked + 13
    if X87.cls b != x.cls then fail s!"spec cls {hx}" fails; fails := fails + 1
    if X87.fxamClass b != x.fxamClass then fail s!"spec fxamClass {hx}" fails; fails := fails + 1
    if X87.fxam b != x.fxam then fail s!"spec fxam {hx}" fails; fails := fails + 1
    if Ext.lift (X87.fchs b) != (x.neg, {}) then fail s!"spec fchs {hx}" fails; fails := fails + 1
    if Ext.lift (X87.fabs b) != (x.abs, {}) then fail s!"spec fabs {hx}" fails; fails := fails + 1
    if X87.toInt16? b != x.toInt16? then fail s!"spec toInt16? {hx}" fails; fails := fails + 1
    if X87.toInt32? b != x.toInt32? then fail s!"spec toInt32? {hx}" fails; fails := fails + 1
    if X87.toInt64? b != x.toInt64? then fail s!"spec toInt64? {hx}" fails; fails := fails + 1
    if X87.toUInt16? b != x.toUInt16? then fail s!"spec toUInt16? {hx}" fails; fails := fails + 1
    if X87.toUInt32? b != x.toUInt32? then fail s!"spec toUInt32? {hx}" fails; fails := fails + 1
    if X87.toUInt64? b != x.toUInt64? then fail s!"spec toUInt64? {hx}" fails; fails := fails + 1
    if X87.toInt128? b != x.toInt128? then fail s!"spec toInt128? {hx}" fails; fails := fails + 1
    if X87.toUInt128? b != x.toUInt128? then fail s!"spec toUInt128? {hx}" fails; fails := fails + 1
    -- the rounding forms: every mode on a quarter of the inputs
    if i % 4 != 0 then continue
    for rm in modes do
      checked := checked + 8
      if Ext.lift (X87.fsqrt rm b) != Ext.sqrtWith rm x then fail s!"spec fsqrt {repr rm} {hx}" fails; fails := fails + 1
      if Ext.lift (X87.sqrt rm (opd x)) != Ext.sqrtWith rm x then fail s!"spec sqrt {repr rm} {hx}" fails; fails := fails + 1
      if Ext.lift (Ref.fsqrt rm b) != Ext.sqrtWith rm x then fail s!"ref fsqrt {repr rm} {hx}" fails; fails := fails + 1
      if Ext.lift (Ref.sqrt rm (opd x)) != Ext.sqrtWith rm x then fail s!"ref sqrt {repr rm} {hx}" fails; fails := fails + 1
      let (f32, s32) := X87.fst32 rm b
      if (F32.ofBits f32, s32) != Ext.toF32With rm x then fail s!"spec fst32 {repr rm} {hx}" fails; fails := fails + 1
      let (f64, s64) := X87.fst64 rm b
      if (F64.ofBits f64, s64) != Ext.toF64With rm x then fail s!"spec fst64 {repr rm} {hx}" fails; fails := fails + 1
      if X87.fstTo Format.binary64 rm b != (f64, s64) then fail s!"spec fstTo {repr rm} {hx}" fails; fails := fails + 1
      if X87.fstTo Format.binary32 rm b != (f32, s32) then fail s!"spec fstTo32 {repr rm} {hx}" fails; fails := fails + 1
      checked := checked + 3
      let (a, s) := Ext.cvt16With rm x
      if X87.fist rm 16 b != (a.toBitVec, s) then fail s!"spec fist 16 {repr rm} {hx}" fails; fails := fails + 1
      let (a, s) := Ext.cvt32With rm x
      if X87.fist rm 32 b != (a.toBitVec, s) then fail s!"spec fist 32 {repr rm} {hx}" fails; fails := fails + 1
      let (a, s) := Ext.cvt64With rm x
      if X87.fist rm 64 b != (a.toBitVec, s) then fail s!"spec fist 64 {repr rm} {hx}" fails; fails := fails + 1
      for (lo, hi) in intBounds do
        checked := checked + 1
        if Ref.toIntRound? rm lo hi b != X87.toIntRound? rm lo hi b then
          fail s!"ref toIntRound? {repr rm} {lo} {hi} {hx}" fails; fails := fails + 1
    checked := checked + 4
    let (a, s) := Ext.cvtt16With x
    if X87.fisttp 16 b != (a.toBitVec, s) then fail s!"spec fisttp 16 {hx}" fails; fails := fails + 1
    let (a, s) := Ext.cvtt32With x
    if X87.fisttp 32 b != (a.toBitVec, s) then fail s!"spec fisttp 32 {hx}" fails; fails := fails + 1
    let (a, s) := Ext.cvtt64With x
    if X87.fisttp 64 b != (a.toBitVec, s) then fail s!"spec fisttp 64 {hx}" fails; fails := fails + 1
    let zero := some (Spec.zero fmt false, false)
    if Ref.ftst b != Ext.ftst x || X87.ftst b != Ext.ftst x ||
        Ref.compare true (opd x) zero != X87.Fast.compare true (opd x) zero then
      fail s!"ftst {hx}" fails; fails := fails + 1
  -- the loads and the integer conversions
  for a in inputs32 do
    checked := checked + 3
    let r := Ext.ofF32With a
    if Ext.lift (X87.fld32 a.toBits) != r then fail s!"spec fld32 {a.toBits.toNat}" fails; fails := fails + 1
    if Ext.lift (X87.fldFrom Format.binary32 a.toBits) != r then fail s!"spec fldFrom32 {a.toBits.toNat}" fails; fails := fails + 1
    if Ref.mem32 a.toBits != X87.mem32 a.toBits ||
        some (Ref.widenMem Format.binary32 a.toBits) != X87.mem32 a.toBits then
      fail s!"ref mem32 {a.toBits.toNat}" fails; fails := fails + 1
  for a in inputs64 do
    checked := checked + 5
    let r := Ext.ofF64With a
    if Ext.lift (X87.fld64 a.toBits) != r then fail s!"spec fld64 {a.toBits.toNat}" fails; fails := fails + 1
    if Ext.lift (X87.fldFrom Format.binary64 a.toBits) != r then fail s!"spec fldFrom64 {a.toBits.toNat}" fails; fails := fails + 1
    if Ref.mem64 a.toBits != X87.mem64 a.toBits ||
        some (Ref.widenMem Format.binary64 a.toBits) != X87.mem64 a.toBits then
      fail s!"ref mem64 {a.toBits.toNat}" fails; fails := fails + 1
    let n64 : Int64 := ⟨⟨a.toBits⟩⟩
    let u64 : UInt64 := ⟨a.toBits⟩
    if Ext.ofBits (X87.ofInt64 n64) != Ext.ofInt64 n64 then fail s!"spec ofInt64 {a.toBits.toNat}" fails; fails := fails + 1
    if Ext.ofBits (X87.ofUInt64 u64) != Ext.ofUInt64 u64 then fail s!"spec ofUInt64 {a.toBits.toNat}" fails; fails := fails + 1
  for n in ints do
    for rm in modes do
      checked := checked + 2
      let b := BitVec.ofInt 128 n
      if Ext.lift (X87.ofInt128With rm b) != Ext.ofInt128With rm b then fail s!"spec ofInt128With {repr rm} {n}" fails; fails := fails + 1
      if Ext.lift (X87.ofUInt128With rm b) != Ext.ofUInt128With rm b then fail s!"spec ofUInt128With {repr rm} {n}" fails; fails := fails + 1
    for w in [16, 32] do
      checked := checked + 2
      let v := BitVec.ofInt w n
      if Ref.memInt w v != X87.memInt w v then fail s!"ref memInt {w} {n}" fails; fails := fails + 1
      if Ref.memIntX fmt w v != X87.memInt w v then fail s!"ref memIntX {w} {n}" fails; fails := fails + 1
  -- two-operand forms, on a third of the pairs
  for ((x, y), i) in pairs80.zipIdx do
    if i % 3 != 0 then continue
    let h := s!"{x.toBits.toNat} {y.toBits.toNat}"
    let (bx, by_) := (x.toBits, y.toBits)
    let (ox, oy) := (opd x, opd y)
    for rm in specModes do
      checked := checked + 8
      if Ext.lift (X87.add rm ox oy) != Ext.addWith rm x y then fail s!"spec add {repr rm} {h}" fails; fails := fails + 1
      if Ext.lift (X87.sub rm ox oy) != Ext.subWith rm x y then fail s!"spec sub {repr rm} {h}" fails; fails := fails + 1
      if Ext.lift (X87.mul rm ox oy) != Ext.mulWith rm x y then fail s!"spec mul {repr rm} {h}" fails; fails := fails + 1
      if Ext.lift (X87.div rm ox oy) != Ext.divWith rm x y then fail s!"spec div {repr rm} {h}" fails; fails := fails + 1
      if Ext.lift (Ref.add rm ox oy) != Ext.addWith rm x y then fail s!"ref add {repr rm} {h}" fails; fails := fails + 1
      if Ext.lift (Ref.sub rm ox oy) != Ext.subWith rm x y then fail s!"ref sub {repr rm} {h}" fails; fails := fails + 1
      if Ext.lift (Ref.mul rm ox oy) != Ext.mulWith rm x y then fail s!"ref mul {repr rm} {h}" fails; fails := fails + 1
      if Ext.lift (Ref.div rm ox oy) != Ext.divWith rm x y then fail s!"ref div {repr rm} {h}" fails; fails := fails + 1
    -- each operation in one mode per pair, rotating over the six modes
    let rm := modes[(i / 3) % modes.length]!
    let m64 := inputs64[i % inputs64.size]!
    let m32 := inputs32[i % inputs32.size]!
    let n := ints[i % ints.size]!
    let (n16, n32) := (Int16.ofInt n, Int32.ofInt n)
    for op in ops do
      let want := Ext.arithWith op rm x y
      checked := checked + 12
      if Ext.lift (X87.arith op rm ox oy) != want then fail s!"spec arith {repr op} {repr rm} {h}" fails; fails := fails + 1
      if Ext.lift (X87.arithReg op rm bx by_) != want then fail s!"spec arithReg {repr op} {repr rm} {h}" fails; fails := fails + 1
      if Ext.lift (Ref.arith op rm ox oy) != want then fail s!"ref arith {repr op} {repr rm} {h}" fails; fails := fails + 1
      if Ext.lift (Ref.arithReg op rm bx by_) != want then fail s!"ref arithReg {repr op} {repr rm} {h}" fails; fails := fails + 1
      let w32 := Ext.arithF32With op rm x m32
      let w64 := Ext.arithF64With op rm x m64
      let wi16 := Ext.arithInt16With op rm x n16
      let wi32 := Ext.arithInt32With op rm x n32
      if Ext.lift (X87.arithM32 op rm bx m32.toBits) != w32 then fail s!"spec arithM32 {repr op} {h}" fails; fails := fails + 1
      if Ext.lift (Ref.arithM32 op rm bx m32.toBits) != w32 then fail s!"ref arithM32 {repr op} {h}" fails; fails := fails + 1
      if Ext.lift (X87.arithM64 op rm bx m64.toBits) != w64 then fail s!"spec arithM64 {repr op} {h}" fails; fails := fails + 1
      if Ext.lift (Ref.arithM64 op rm bx m64.toBits) != w64 then fail s!"ref arithM64 {repr op} {h}" fails; fails := fails + 1
      if Ext.lift (X87.arithInt op rm 16 bx n16.toBitVec) != wi16 then fail s!"spec arithInt 16 {repr op} {h}" fails; fails := fails + 1
      if Ext.lift (Ref.arithInt op rm 16 bx n16.toBitVec) != wi16 then fail s!"ref arithInt 16 {repr op} {h}" fails; fails := fails + 1
      if Ext.lift (X87.arithInt op rm 32 bx n32.toBitVec) != wi32 then fail s!"spec arithInt 32 {repr op} {h}" fails; fails := fails + 1
      if Ext.lift (Ref.arithInt op rm 32 bx n32.toBitVec) != wi32 then fail s!"ref arithInt 32 {repr op} {h}" fails; fails := fails + 1
    -- the comparisons
    checked := checked + 12
    if X87.fcom bx by_ != Ext.fcom x y then fail s!"spec fcom {h}" fails; fails := fails + 1
    if X87.fucom bx by_ != Ext.fucom x y then fail s!"spec fucom {h}" fails; fails := fails + 1
    if X87.fcomi bx by_ != Ext.fcomi x y then fail s!"spec fcomi {h}" fails; fails := fails + 1
    if X87.fucomi bx by_ != Ext.fucomi x y then fail s!"spec fucomi {h}" fails; fails := fails + 1
    if Ref.fcom bx by_ != Ext.fcom x y then fail s!"ref fcom {h}" fails; fails := fails + 1
    if Ref.fucom bx by_ != Ext.fucom x y then fail s!"ref fucom {h}" fails; fails := fails + 1
    if Ref.fcomi bx by_ != Ext.fcomi x y then fail s!"ref fcomi {h}" fails; fails := fails + 1
    if Ref.fucomi bx by_ != Ext.fucomi x y then fail s!"ref fucomi {h}" fails; fails := fails + 1
    if Ref.fcomM32 bx m32.toBits != Ext.fcomF32 x m32 then fail s!"ref fcomM32 {h}" fails; fails := fails + 1
    if Ref.fcomM64 bx m64.toBits != Ext.fcomF64 x m64 then fail s!"ref fcomM64 {h}" fails; fails := fails + 1
    let fc := X87.Fast.compare
    if Ref.compare true ox oy != fc true ox oy then fail s!"ref compare true {h}" fails; fails := fails + 1
    if Ref.compare false ox oy != fc false ox oy then fail s!"ref compare false {h}" fails; fails := fails + 1
    for p in [CmpPred.eq, .lt, .le, .gt, .ge, .unordered, .ne] do
      checked := checked + 4
      for sig in [false, true] do
        let want := Ext.cmpPredWith sig p x y
        checked := checked + 2
        if X87.cmpPredWith sig p bx by_ != want then fail s!"spec cmpPredWith {sig} {h}" fails; fails := fails + 1
        if Ref.cmpPredWith sig p bx by_ != want then fail s!"ref cmpPredWith {sig} {h}" fails; fails := fails + 1
      let want := Ext.cmpPred p x y
      if X87.cmpPred p bx by_ != want then fail s!"spec cmpPred {h}" fails; fails := fails + 1
      if Ref.cmpPred p bx by_ != want then fail s!"ref cmpPred {h}" fails; fails := fails + 1
      if Ref.cmpPredX p bx by_ != want then fail s!"ref cmpPredX {h}" fails; fails := fails + 1
      if want != (Ext.cmpPredWith false p x y).1 then fail s!"cmpPred {h}" fails; fails := fails + 1
  -- fma, on a third of the triples
  for ((x, y, z), i) in triples80.zipIdx do
    if i % 3 != 0 then continue
    let rm := modes[(i / 3) % modes.length]!
    let want := Ext.fmaWith rm x y z
    checked := checked + 2
    if Ext.lift (X87.fma rm x.toBits y.toBits z.toBits) != want then
      fail s!"spec fma {repr rm} {x.toBits.toNat} {y.toBits.toNat} {z.toBits.toNat}" fails; fails := fails + 1
    if Ext.lift (Ref.fma rm x.toBits y.toBits z.toBits) != want then
      fail s!"ref fma {repr rm} {x.toBits.toNat} {y.toBits.toNat} {z.toBits.toNat}" fails; fails := fails + 1
  return (checked, fails)

/-! ### The value-level wrappers and the environment forms

The round-to-nearest value functions (`Ext.add`, `Ext.toF32`, `Ext.cvt32`
…) against the specification or the reference in mode `.nearestEven`;
`Ext.cmpPred` against a comparison of the operands' values; and the
register forms `Ext.addEnv` … against `Ext.arithEnv` and the
specification `X87.execArithReg`, under control words with each rounding
control, each precision control (the reserved one included), unmasked
exceptions and a pending exception. -/

/-- The sign bit, from the sign-and-exponent word. -/
def signW (x : Ext) : Bool := x.se >>> 15 == 1

/-- An order key of a supported non-NaN encoding: `(0, value)` for a
finite one, `(±1, 0)` for an infinity; `none` for a NaN or an unsupported
encoding. -/
def orderKey (x : Ext) : Option (Int × Rat) :=
  if x.isUnsupported then none
  else match x.toRat? with
    | some r => some (0, r)
    | none => match x.cls with
      | .canonical .infinite => some (if signW x then -1 else 1, 0)
      | _ => none

/-- The IEEE 754 relation of two encodings, from their order keys. -/
def relOf (x y : Ext) : Spec.Cmp :=
  match orderKey x, orderKey y with
  | some a, some b =>
    if a.1 < b.1 || (a.1 == b.1 && a.2 < b.2) then .lt else if a == b then .eq else .gt
  | _, _ => .unordered

def allPreds : List CmpPred :=
  [.eq, .ne, .lt, .le, .gt, .ge, .ult, .ule, .ugt, .uge, .unordered, .ordered]

/-- Control words: the default, each rounding control, precision control
24, 53 and the reserved `01`, exceptions unmasked; and a status word with a
pending exception under `0x037E`. -/
def apiEnvs : List X87.Env :=
  ([0x037F, 0x077F, 0x0B7F, 0x0F7F, 0x007F, 0x027F, 0x017F, 0x0340, 0x0F40] : List (BitVec 16)).map
    (fun cw => { cw := cw, sw := { flags := { precision := true }, c1 := true } }) ++
  [{ cw := 0x037E, sw := { flags := { invalid := true } } }]

def checkApi (maxReport : Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  let fail (name : String) (fails : Nat) : IO Unit := do
    if fails < maxReport then IO.println s!"FAIL x87-fast {name}"
  let rn := RoundingMode.nearestEven
  for x in inputs80 do
    let hx := s!"{x.toBits.toNat}"
    checked := checked + 10
    if x.sign != signW x then fail s!"sign {hx}" fails; fails := fails + 1
    if x.toF32 != F32.ofBits (Ref.fst32 rn x.toBits).1 then fail s!"toF32 {hx}" fails; fails := fails + 1
    if x.toF64 != F64.ofBits (Ref.fst64 rn x.toBits).1 then fail s!"toF64 {hx}" fails; fails := fails + 1
    if x.cvt16.toBitVec != (Ref.fist rn 16 x.toBits).1 then fail s!"cvt16 {hx}" fails; fails := fails + 1
    if x.cvt32.toBitVec != (Ref.fist rn 32 x.toBits).1 then fail s!"cvt32 {hx}" fails; fails := fails + 1
    if x.cvt64.toBitVec != (Ref.fist rn 64 x.toBits).1 then fail s!"cvt64 {hx}" fails; fails := fails + 1
    if x.cvtt16.toBitVec != (Ref.fisttp 16 x.toBits).1 then fail s!"cvtt16 {hx}" fails; fails := fails + 1
    if x.cvtt32.toBitVec != (Ref.fisttp 32 x.toBits).1 then fail s!"cvtt32 {hx}" fails; fails := fails + 1
    if x.cvtt64.toBitVec != (Ref.fisttp 64 x.toBits).1 then fail s!"cvtt64 {hx}" fails; fails := fails + 1
    if x.sqrt != (specSqrt rn (opd x)).1 then fail s!"sqrt {hx}" fails; fails := fails + 1
  for a in inputs64 do
    checked := checked + 1
    if Ext.ofF64 a != Ext.ofBits (Ref.fld64 a.toBits).1 then fail s!"ofF64 {a.toBits.toNat}" fails; fails := fails + 1
  for n in ints do
    checked := checked + 3
    if Ext.ofInt n != Ext.ofBits (Ref.ofInt rn n).1 then fail s!"ofInt {n}" fails; fails := fails + 1
    let b := BitVec.ofInt 128 n
    if Ext.ofInt128 b != Ext.ofBits (Ref.ofInt128With rn b).1 then fail s!"ofInt128 {n}" fails; fails := fails + 1
    if Ext.ofUInt128 b != Ext.ofBits (Ref.ofUInt128With rn b).1 then fail s!"ofUInt128 {n}" fails; fails := fails + 1
  for ((x, y), i) in pairs80.zipIdx do
    let h := s!"{x.toBits.toNat} {y.toBits.toNat}"
    checked := checked + 4
    if x.add y != (specArith .add rn (opd x) (opd y)).1 then fail s!"add {h}" fails; fails := fails + 1
    if x.sub y != (specArith .sub rn (opd x) (opd y)).1 then fail s!"sub {h}" fails; fails := fails + 1
    if x.mul y != (specArith .mul rn (opd x) (opd y)).1 then fail s!"mul {h}" fails; fails := fails + 1
    if x.div y != (specArith .div rn (opd x) (opd y)).1 then fail s!"div {h}" fails; fails := fails + 1
    let c := relOf x y
    for p in allPreds do
      checked := checked + 1
      if Ext.cmpPred p x y != p.holds c then fail s!"cmpPred {repr p} {h}" fails; fails := fails + 1
    if i % 4 == 0 then
      for env in apiEnvs do
        let spec (op : ArithOp) := (X87.execArithReg env op x.toBits y.toBits).map (Step.map Ext.ofBits)
        let ck (op : ArithOp) (r : Option (Step Ext)) : Bool :=
          r == Ext.arithEnv env op x y && r == spec op
        checked := checked + 4
        if !ck .add (Ext.addEnv env x y) then fail s!"addEnv {env.cw.toHex} {h}" fails; fails := fails + 1
        if !ck .sub (Ext.subEnv env x y) then fail s!"subEnv {env.cw.toHex} {h}" fails; fails := fails + 1
        if !ck .mul (Ext.mulEnv env x y) then fail s!"mulEnv {env.cw.toHex} {h}" fails; fails := fails + 1
        if !ck .div (Ext.divEnv env x y) then fail s!"divEnv {env.cw.toHex} {h}" fails; fails := fails + 1
  for (x, y, z) in triples80 do
    checked := checked + 1
    if Ext.fma x y z != (specFma rn x y z).1 then
      fail s!"fma {x.toBits.toNat} {y.toBits.toNat} {z.toBits.toNat}" fails; fails := fails + 1
  return (checked, fails)

/-! ### The checked conversions to integers

`Ext.toInt16?` … `Ext.toUInt128?` against their value: truncation toward
zero, `none` for a NaN, an infinity, an unsupported encoding or a result
outside the type's range; on every input above and on the values next to
each integer bound (`±2^(w-1)`, `2^w`, and the halves beside them). -/

/-- Ordinary C (6.3.1.4) conversion of the value of `x` to a `w`-bit
integer: truncation, `none` for a NaN, an infinity, an unsupported
encoding or an out-of-range result. -/
def truncOf (signed : Bool) (w : Nat) (x : Ext) : Option Int :=
  match orderKey x with
  | some (0, r) =>
    let t := r.num.tdiv (r.den : Int)
    let lo : Int := if signed then -2 ^ (w - 1) else 0
    let hi : Int := if signed then 2 ^ (w - 1) else 2 ^ w
    if lo ≤ t && t < hi then some t else none
  | _ => none

/-- The normal encoding of `±n / 2^k` (`n > 0`), with the significand
truncated to its leading 64 bits. -/
def dyadic (neg : Bool) (n k : Nat) : Ext :=
  let b := Nat.log2 n
  let m := if b ≤ 63 then n <<< (63 - b) else n >>> (b - 63)
  x80 ((0x3FFF + b - k) + (if neg then 0x8000 else 0)) m

/-- The values next to the bounds of every width: `2^(w-1)` and `2^w`,
one below, and the halves on either side, both signs. -/
def intBoundInputs : Array Ext := Id.run do
  let mut out := #[]
  for w in [16, 32, 64, 128] do
    for t in [2 ^ (w - 1), 2 ^ w] do
      for neg in [false, true] do
        -- t - 1, t, t + 1, t - 1/2 and t + 1/2 (truncated to 64 bits above 2^64)
        for n in [t - 1, t, t + 1] do
          out := out.push (dyadic neg n 0)
        for n in [2 * t - 1, 2 * t + 1] do
          out := out.push (dyadic neg n 1)
  return out

def checkToInt (maxReport : Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  let fail (name : String) (fails : Nat) : IO Unit := do
    if fails < maxReport then IO.println s!"FAIL x87-fast {name}"
  for x in inputs80 ++ intBoundInputs do
    let hx := s!"{x.toBits.toNat}"
    checked := checked + 8
    if x.toInt16?.map (·.toInt) != truncOf true 16 x then fail s!"toInt16? {hx}" fails; fails := fails + 1
    if x.toInt32?.map (·.toInt) != truncOf true 32 x then fail s!"toInt32? {hx}" fails; fails := fails + 1
    if x.toInt64?.map (·.toInt) != truncOf true 64 x then fail s!"toInt64? {hx}" fails; fails := fails + 1
    if x.toUInt16?.map (·.toNat : UInt16 → Int) != truncOf false 16 x then fail s!"toUInt16? {hx}" fails; fails := fails + 1
    if x.toUInt32?.map (·.toNat : UInt32 → Int) != truncOf false 32 x then fail s!"toUInt32? {hx}" fails; fails := fails + 1
    if x.toUInt64?.map (·.toNat : UInt64 → Int) != truncOf false 64 x then fail s!"toUInt64? {hx}" fails; fails := fails + 1
    if x.toInt128?.map (·.toInt) != truncOf true 128 x then fail s!"toInt128? {hx}" fails; fails := fails + 1
    if x.toUInt128?.map (·.toNat : BitVec 128 → Int) != truncOf false 128 x then
      fail s!"toUInt128? {hx}" fails; fails := fails + 1
  -- known answers at the 16-bit bounds
  let kats : List (String × Bool) := [
    ("32767.5 → Int16 32767", (dyadic false 65535 1).toInt16?.map (·.toInt) == some 32767),
    ("32768 → Int16 none", (dyadic false 32768 0).toInt16? == none),
    ("-32768.5 → Int16 -32768", (dyadic true 65537 1).toInt16?.map (·.toInt) == some (-32768)),
    ("-32769 → Int16 none", (dyadic true 32769 0).toInt16? == none),
    ("65535.5 → UInt16 65535", (dyadic false 131071 1).toUInt16?.map (·.toNat) == some 65535),
    ("65536 → UInt16 none", (dyadic false 65536 0).toUInt16? == none),
    ("-0.5 → UInt16 0", (dyadic true 1 1).toUInt16?.map (·.toNat) == some 0),
    ("-1 → UInt16 none", (dyadic true 1 0).toUInt16? == none)]
  for (n, ok) in kats do
    checked := checked + 1
    if !ok then fail s!"toInt? {n}" fails; fails := fails + 1
  return (checked, fails)

/-- Block `x87-fast`: (checked, failures). -/
def check (maxReport : Nat := 20) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut fails := 0
  let fail (name : String) (fails : Nat) : IO Unit := do
    if fails < maxReport then IO.println s!"FAIL x87-fast {name}"
  for x in inputs80 do
    let hx := s!"{x.toBits.toNat}"
    for rm in modes do
      checked := checked + 2
      if Ext.toF32With rm x != (F32.ofBits (Ref.fst32 rm x.toBits).1, (Ref.fst32 rm x.toBits).2) then fail s!"toF32With {repr rm} {hx}" fails; fails := fails + 1
      if Ext.toF64With rm x != (F64.ofBits (Ref.fst64 rm x.toBits).1, (Ref.fst64 rm x.toBits).2) then fail s!"toF64With {repr rm} {hx}" fails; fails := fails + 1
      checked := checked + 3
      let (a, s) := Ext.cvt16With rm x
      if (a.toBitVec, s) != Ref.fist rm 16 x.toBits then fail s!"cvt16With {repr rm} {hx}" fails; fails := fails + 1
      let (a, s) := Ext.cvt32With rm x
      if (a.toBitVec, s) != Ref.fist rm 32 x.toBits then fail s!"cvt32With {repr rm} {hx}" fails; fails := fails + 1
      let (a, s) := Ext.cvt64With rm x
      if (a.toBitVec, s) != Ref.fist rm 64 x.toBits then fail s!"cvt64With {repr rm} {hx}" fails; fails := fails + 1
    checked := checked + 3
    let (a, s) := Ext.cvtt16With x
    if (a.toBitVec, s) != Ref.fisttp 16 x.toBits then fail s!"cvtt16With {hx}" fails; fails := fails + 1
    let (a, s) := Ext.cvtt32With x
    if (a.toBitVec, s) != Ref.fisttp 32 x.toBits then fail s!"cvtt32With {hx}" fails; fails := fails + 1
    let (a, s) := Ext.cvtt64With x
    if (a.toBitVec, s) != Ref.fisttp 64 x.toBits then fail s!"cvtt64With {hx}" fails; fails := fails + 1
    checked := checked + 13
    if x.toInt16? != Ref.toInt16? x.toBits then fail s!"toInt16? {hx}" fails; fails := fails + 1
    if x.toInt32? != Ref.toInt32? x.toBits then fail s!"toInt32? {hx}" fails; fails := fails + 1
    if x.toInt64? != Ref.toInt64? x.toBits then fail s!"toInt64? {hx}" fails; fails := fails + 1
    if x.toUInt16? != Ref.toUInt16? x.toBits then fail s!"toUInt16? {hx}" fails; fails := fails + 1
    if x.toUInt32? != Ref.toUInt32? x.toBits then fail s!"toUInt32? {hx}" fails; fails := fails + 1
    if x.toUInt64? != Ref.toUInt64? x.toBits then fail s!"toUInt64? {hx}" fails; fails := fails + 1
    if x.toInt128? != Ref.toInt128? x.toBits then fail s!"toInt128? {hx}" fails; fails := fails + 1
    if x.toUInt128? != Ref.toUInt128? x.toBits then fail s!"toUInt128? {hx}" fails; fails := fails + 1
    if x.cls != Ref.cls x.toBits then fail s!"cls {hx}" fails; fails := fails + 1
    if x.fxamClass != Ref.fxamClass x.toBits then fail s!"fxamClass {hx}" fails; fails := fails + 1
    if x.fxam != Ref.fxam x.toBits then fail s!"fxam {hx}" fails; fails := fails + 1
    if (x.neg, (Ref.fchs x.toBits).2) != Ext.lift (Ref.fchs x.toBits) then fail s!"neg {hx}" fails; fails := fails + 1
    if (x.abs, (Ref.fabs x.toBits).2) != Ext.lift (Ref.fabs x.toBits) then fail s!"abs {hx}" fails; fails := fails + 1
    -- the environment forms, with `C1` and a sticky flag preset: the value is
    -- written, `C1` is cleared, the sticky flag stays; a pending exception
    -- (a set flag whose exception is unmasked) gives `none`
    let envS : X87.Env := { sw := { flags := { precision := true }, c1 := true } }
    let envP : X87.Env := { cw := 0x037E, sw := { flags := { invalid := true }, c1 := true } }
    let envOk (r : Option (X87.Step Ext)) (v : Ext) : Bool :=
      match r with
      | some st => st.dest == some v && st.pops && !st.sw.c1 && st.sw.flags == envS.sw.flags &&
          !st.sw.es
      | none => false
    checked := checked + 4
    if !envOk (Ext.negEnv envS x) x.neg then fail s!"negEnv {hx}" fails; fails := fails + 1
    if !envOk (Ext.absEnv envS x) x.abs then fail s!"absEnv {hx}" fails; fails := fails + 1
    if (Ext.negEnv envP x).isSome then fail s!"negEnv pending {hx}" fails; fails := fails + 1
    if (Ext.absEnv envP x).isSome then fail s!"absEnv pending {hx}" fails; fails := fails + 1
  for a in inputs64 do
    checked := checked + 2
    let hb := s!"{a.toBits.toNat}"
    if Ext.ofF64With a != Ext.lift (Ref.fld64 a.toBits) then fail s!"ofF64With {hb}" fails; fails := fails + 1
    if X87.Fast.fild 64 a.toBits != Ext.lift (Ref.fild 64 a.toBits) then fail s!"fild 64 {hb}" fails; fails := fails + 1
    let n64 : Int64 := ⟨⟨a.toBits⟩⟩
    let u64 : UInt64 := ⟨a.toBits⟩
    checked := checked + 2
    if Ext.ofInt64 n64 != Ext.ofBits (Ref.ofInt64 n64) then fail s!"ofInt64 {hb}" fails; fails := fails + 1
    if Ext.ofUInt64 u64 != Ext.ofBits (Ref.ofUInt64 u64) then fail s!"ofUInt64 {hb}" fails; fails := fails + 1
  for a in inputs32 do
    checked := checked + 3
    let hb := s!"{a.toBits.toNat}"
    if Ext.ofF32With a != Ext.lift (Ref.fld32 a.toBits) then fail s!"ofF32With {hb}" fails; fails := fails + 1
    if (Ext.ofInt32 (Int32.ofBitVec a.toBits), ({} : Status)) != Ext.lift (Ref.fild 32 a.toBits) then
      fail s!"ofInt32 {hb}" fails; fails := fails + 1
    let a16 : BitVec 16 := a.toBits.truncate 16
    if (Ext.ofInt16 (Int16.ofBitVec a16), ({} : Status)) != Ext.lift (Ref.fild 16 a16) then
      fail s!"ofInt16 {a16.toNat}" fails; fails := fails + 1
  for n in ints do
    for rm in modes do
      checked := checked + 3
      if Ext.ofIntWith rm n != Ext.lift (Ref.ofInt rm n) then fail s!"ofIntWith {repr rm} {n}" fails; fails := fails + 1
      let b := BitVec.ofInt 128 n
      if Ext.ofInt128With rm b != Ext.lift (Ref.ofInt128With rm b) then fail s!"ofInt128With {repr rm} {n}" fails; fails := fails + 1
      if Ext.ofUInt128With rm b != Ext.lift (Ref.ofUInt128With rm b) then fail s!"ofUInt128With {repr rm} {n}" fails; fails := fails + 1
  let (c2, f2) ← checkArith (maxReport - min maxReport fails)
  checked := checked + c2
  fails := fails + f2
  let (c3, f3) ← checkSpecRef (maxReport - min maxReport fails)
  checked := checked + c3
  fails := fails + f3
  let (c4, f4) ← checkApi (maxReport - min maxReport fails)
  checked := checked + c4
  fails := fails + f4
  let (c5, f5) ← checkToInt (maxReport - min maxReport fails)
  checked := checked + c5
  fails := fails + f5
  IO.println s!"x87-fast: {checked} checks, {fails} failures"
  return (checked, fails)

end X87Fast
end HardwareFloatTest
