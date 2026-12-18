/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import HardwareFloatTest.X86Bits
import AArch64Float
import HardwareFloatTest.Rng
import HardwareFloatTest.Fault

/-!
# Lean core's `Float`/`Float32` against the models (block `core-float`)

Runs the statements of the core-float bridge theorems on compiled code, on
edge values and random encodings, for `+ - * /`, `sqrt` and `fma` in both
widths and on both architectures:

* `X86Float.F64.float_add` and the rest: core's result bits on `Float`
  inputs are the model's result on the inputs' bits, NaN-canonicalised;
* `X86Float.F64.isNaN_add`, `X86Float.F64.add_eq_float` and the rest: on
  raw encodings (NaN payloads and signalling NaNs included), the model's
  result is a NaN exactly when core's result on `Float.ofBits` is, and
  otherwise has core's bits;
* the comparisons `lt`, `le`, `beq` on both architectures, classification,
  `ofBits`/`toBits`, `neg` and `abs`;
* `minimum`, `maximum` and the `…Number` forms against the neutral
  `Spec.minimum`, … on every input, signalling NaNs included, with the
  flags of the specification (x86's denormal flag, invalid);
* `minimum`/`maximum` against A64 `fmin`/`fmax` on every input, the
  `…Number` forms against `fminnm`/`fmaxnm` without signalling NaNs, and
  both against x86 `minsd`/`maxsd` on numbers that are not both zeros;
* the conversions to `Int32`, `Int64`, `UInt32`, `UInt64` against A64
  `fcvtzs`/`fcvtzu` on every input and x86 `cvttsd2si` (and the
  specification forms `toInt32?`, …) in range; to 8- and 16-bit types
  against the generic `Spec.toInt` under the A64 policy; and from integers
  against `cvtsi2sd`/`scvtf`/`ucvtf` and the generic `Spec.ofInt`;
* `Float.ofScientific`/`Float32.ofScientific` against `ofDecimal` in round
  to nearest even, on both sides of core's fast-path bounds and of its
  model short cuts; `ofNat`/`ofInt` against `Spec.ofInt`; and the `USize` and
  `ISize` conversions at the platform width.

Under `--fault` (`swap`, `ulp`, `zerosign`) the model results are faulted
(`swap` exchanges the operands of the binary arithmetic), so the block must
then fail.

Compiled `Float` runs on the host FPU, so this also checks the host against
core's model on these inputs.
-/

namespace HardwareFloatTest.CoreFloat

open IEEEFloat

/-- One width: its format, edge encodings, and the host and model operations on raw encodings. -/
structure Width where
  name : String
  fmt : Format
  wf : fmt.IsWF
  bits : Nat
  edges : List Nat
  /-- Host operation on raw encodings (through `ofBits`), result bits. -/
  host : String → List Nat → Nat
  /-- Bits of the host value `ofBits a` (NaNs canonicalised by core). -/
  hostIn : Nat → Nat
  /-- Model operations on raw encodings: x86 and A64. -/
  x86 : String → List Nat → Nat
  a64 : String → List Nat → Nat

def ops : List (String × Nat) :=
  [("add", 2), ("sub", 2), ("mul", 2), ("div", 2), ("sqrt", 1), ("fma", 3)]

def edges64 : List Nat :=
  let pos : List Nat := [0, 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x3FF0000000000000,
    0x3FF0000000000001, 0x4000000000000000, 0x3FE0000000000000, 0x7FEFFFFFFFFFFFFF,
    0x7FF0000000000000, 0x7FF8000000000000, 0x7FF0000000000001, 0x7FFC000000000123,
    0x3CA0000000000000, 0x0000000000000003]
  pos ++ pos.map (· + 0x8000000000000000)

def edges32 : List Nat :=
  let pos : List Nat := [0, 1, 0x007FFFFF, 0x00800000, 0x3F800000, 0x3F800001, 0x40000000,
    0x3F000000, 0x7F7FFFFF, 0x7F800000, 0x7FC00000, 0x7F800001, 0x7FE00123, 0x33800000, 3]
  pos ++ pos.map (· + 0x80000000)

def get (l : List Nat) (i : Nat) : Nat := l.getD i 0

def w64 : Width where
  name := "binary64"
  fmt := Format.binary64
  wf := inferInstance
  bits := 64
  edges := edges64
  host op l :=
    let f i := Float.ofBits (get l i).toUInt64
    let r := match op with
      | "add" => f 0 + f 1 | "sub" => f 0 - f 1 | "mul" => f 0 * f 1 | "div" => f 0 / f 1
      | "sqrt" => (f 0).sqrt | _ => Float.fma (f 0) (f 1) (f 2)
    r.toBits.toNat
  hostIn a := (Float.ofBits a.toUInt64).toBits.toNat
  x86 op l :=
    let b i : BitVec 64 := BitVec.ofNat 64 (get l i)
    (match op with
      | "add" => X86Bits.F64.add (b 0) (b 1) | "sub" => X86Bits.F64.sub (b 0) (b 1)
      | "mul" => X86Bits.F64.mul (b 0) (b 1) | "div" => X86Bits.F64.div (b 0) (b 1)
      | "sqrt" => X86Bits.F64.sqrt (b 0) | _ => X86Bits.F64.fma (b 0) (b 1) (b 2)).toNat
  a64 op l :=
    let b i : IEEEFloat.F64 := .ofBits (BitVec.ofNat 64 (get l i))
    (match op with
      | "add" => AArch64Float.F64.add (b 0) (b 1) | "sub" => AArch64Float.F64.sub (b 0) (b 1)
      | "mul" => AArch64Float.F64.mul (b 0) (b 1) | "div" => AArch64Float.F64.div (b 0) (b 1)
      | "sqrt" => AArch64Float.F64.sqrt (b 0) | _ => AArch64Float.F64.madd (b 0) (b 1) (b 2)).toBits.toNat

def w32 : Width where
  name := "binary32"
  fmt := Format.binary32
  wf := inferInstance
  bits := 32
  edges := edges32
  host op l :=
    let f i := Float32.ofBits (get l i).toUInt32
    let r := match op with
      | "add" => f 0 + f 1 | "sub" => f 0 - f 1 | "mul" => f 0 * f 1 | "div" => f 0 / f 1
      | "sqrt" => (f 0).sqrt | _ => Float32.fma (f 0) (f 1) (f 2)
    r.toBits.toNat
  hostIn a := (Float32.ofBits a.toUInt32).toBits.toNat
  x86 op l :=
    let b i : BitVec 32 := BitVec.ofNat 32 (get l i)
    (match op with
      | "add" => X86Bits.F32.add (b 0) (b 1) | "sub" => X86Bits.F32.sub (b 0) (b 1)
      | "mul" => X86Bits.F32.mul (b 0) (b 1) | "div" => X86Bits.F32.div (b 0) (b 1)
      | "sqrt" => X86Bits.F32.sqrt (b 0) | _ => X86Bits.F32.fma (b 0) (b 1) (b 2)).toNat
  a64 op l :=
    let b i : IEEEFloat.F32 := .ofBits (BitVec.ofNat 32 (get l i))
    (match op with
      | "add" => AArch64Float.F32.add (b 0) (b 1) | "sub" => AArch64Float.F32.sub (b 0) (b 1)
      | "mul" => AArch64Float.F32.mul (b 0) (b 1) | "div" => AArch64Float.F32.div (b 0) (b 1)
      | "sqrt" => AArch64Float.F32.sqrt (b 0) | _ => AArch64Float.F32.madd (b 0) (b 1) (b 2)).toBits.toNat

def isNaN (W : Width) (x : Nat) : Bool :=
  haveI := W.wf; Bits.isNaN (f := W.fmt) (BitVec.ofNat _ x)

def canon (W : Width) (x : Nat) : Nat :=
  haveI := W.wf; (Core.canon (f := W.fmt) (BitVec.ofNat _ x)).toNat

/-- A fault variant applied to one model result `r` (an encoding of `W`'s format):
`ulp` and `zerosign` change the bits, the others leave them. -/
def fz (fault : FaultKind) (W : Width) (r : Nat) : Nat :=
  (fault.applyBits (if W.bits == 64 then .f64 else .f32) r 0).1

/-- The operands a model sees under `fault`: `swap` exchanges the first two. -/
def faultOps (fault : FaultKind) (l : List Nat) : List Nat :=
  match fault, l with
  | .swap, a :: b :: rest => b :: a :: rest
  | _, _ => l

/-- Operand lists: all edge tuples (pairs only for `fma`, with a third edge from a
short list), then random encodings and random values of moderate exponent. -/
def operands (W : Width) (n : Nat) (seed : UInt64) : List (List Nat) := Id.run do
  let mut out : List (List Nat) := []
  match n with
  | 1 => for a in W.edges do out := [a] :: out
  | 2 => for a in W.edges do for b in W.edges do out := [a, b] :: out
  | _ =>
    for a in W.edges do
      for b in W.edges do
        for c in W.edges.take 8 do out := [a, b, c] :: out
  let mut g := Rng.ofSeed seed
  for _ in [0:4000] do
    let mut l : List Nat := []
    for _ in [0:n] do
      let (x, g') := g.next
      let (k, g'') := g'.below 4
      g := g''
      -- k = 0: raw bits; otherwise exponent field near the middle (or low) of the range
      let raw := x.toNat % 2 ^ W.bits
      let v := if k == 0 then raw else
        let eb := if W.bits == 64 then 11 else 8
        let fb := W.bits - 1 - eb
        let mid := 2 ^ (eb - 1) - 1
        let e := if k == 3 then raw / 2 ^ fb % 4 else mid - 4 + raw / 2 ^ fb % 8
        (raw / 2 ^ (W.bits - 1)) * 2 ^ (W.bits - 1) + e * 2 ^ fb + raw % 2 ^ fb
      l := l ++ [v]
    out := l :: out
  return out.reverse

def checkArith (fault : FaultKind) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut failures := 0
  IO.println "core Float/Float32 against the x86 and A64 models"
  for W in [w64, w32] do
    for (op, n) in ops do
      let mut bad := 0
      for l in operands W n (Rng.deriveSeed 17 (W.name ++ op)) do
        let h := W.host op l
        let hin := l.map W.hostIn
        for (arch, m₀) in [("x86", W.x86), ("a64", W.a64)] do
          let m := fun op l => fz fault W (m₀ op (faultOps fault l))
          -- `float_op`: core on `Float` inputs is the model on their bits, canonicalised
          checked := checked + 1
          if h != canon W (m op hin) then
            bad := bad + 1
            if bad ≤ 5 then
              IO.println s!"  FAIL float_{op} {W.name} {arch} {l.map (·.toDigits 16 |> String.ofList)}"
          -- `isNaN_op`, `op_eq_float`: on raw encodings
          checked := checked + 1
          let r := m op l
          if isNaN W r != isNaN W h || (!isNaN W h && r != h) then
            bad := bad + 1
            if bad ≤ 5 then
              IO.println s!"  FAIL raw {op} {W.name} {arch} {l.map (·.toDigits 16 |> String.ofList)}"
      failures := failures + bad
  IO.println s!"  checked {checked}, failures {failures}"
  return (checked, failures)


/-! ## Comparisons, classification, bits, sign operations, minimum and maximum, integer conversions -/

/-- Record one check. -/
def tally (name : String) (ok : Bool) (bad : Nat) (args : List Nat) : IO Nat := do
  if ok then return bad
  if bad < 5 then IO.println s!"  FAIL {name} {args.map (·.toDigits 16 |> String.ofList)}"
  return bad + 1

/-- Random integers: small, near powers of two, and raw. -/
def ints (seed : UInt64) (bits : Nat) : List Nat := Id.run do
  let mut out : List Nat := [0, 1, 2, 3, 2 ^ (bits - 1) - 1, 2 ^ (bits - 1), 2 ^ (bits - 1) + 1,
    2 ^ bits - 1, 2 ^ bits - 2, 2 ^ 24 + 1, 2 ^ 53 + 1]
  let mut g := Rng.ofSeed seed
  for _ in [0:4000] do
    let (x, g') := g.next
    let (k, g'') := g'.below 3
    g := g''
    let v := if k == 0 then x.toNat % 2 ^ bits
      else if k == 1 then x.toNat % 2 ^ (x.toNat % bits + 1)
      else (2 ^ bits - x.toNat % 2 ^ (x.toNat % bits + 1)) % 2 ^ bits
    out := v :: out
  return out.map (· % 2 ^ bits)

def more64 (fault : FaultKind) : IO (Nat × Nat) := do
  let W := w64
  let f := fz fault W
  let mut checked := 0
  let mut bad := 0
  let pairs := operands W 2 (Rng.deriveSeed 17 "binary64-cmp")
  let singles := operands W 1 (Rng.deriveSeed 17 "binary64-unary")
  for l in pairs do
    let a := get l 0
    let b := get l 1
    let fa := (Float.ofBits (a).toUInt64)
    let fb := (Float.ofBits (b).toUInt64)
    let ba : BitVec 64 := BitVec.ofNat 64 a
    let bb : BitVec 64 := BitVec.ofNat 64 b
    let (va, vb) : IEEEFloat.F64 × IEEEFloat.F64 := (.ofBits ba, .ofBits bb)
    -- comparisons: `lt_eq_float` and the rest, both architectures
    for (nm, x, y, c) in [("lt", X86Bits.F64.lt ba bb, AArch64Float.F64.lt va vb, fa.lt fb),
        ("le", X86Bits.F64.le ba bb, AArch64Float.F64.le va vb, fa.le fb),
        ("beq", X86Bits.F64.eq ba bb, AArch64Float.F64.eq va vb, fa.beq fb)] do
      checked := checked + 2
      bad ← tally s!"{nm} binary64" (x == c && y == c) bad [a, b]
    -- `float_lt`: on `Float` inputs
    checked := checked + 1
    bad ← tally "float_lt binary64" (fa.lt fb == X86Bits.F64.lt (W.hostIn a |> BitVec.ofNat 64) (W.hostIn b |> BitVec.ofNat 64)) bad [a, b]
    -- A64 `fmin`/`fmax`: as the arithmetic, NaN-canonical on `Float`, isNaN/eq on raw
    for (nm, r, c) in [("minimum", (AArch64Float.F64.min va vb).toBits, (Float.minimum fa fb).toBits.toNat),
        ("maximum", (AArch64Float.F64.max va vb).toBits, (Float.maximum fa fb).toBits.toNat)] do
      checked := checked + 1
      bad ← tally s!"a64 {nm} binary64" (isNaN W (f r.toNat) == isNaN W c && (isNaN W c || (f r.toNat) == c)) bad [a, b]
    -- A64 `fminnm`/`fmaxnm` without signalling NaNs
    if !(Bits.isSNaN (f := Format.binary64) ba) && !(Bits.isSNaN (f := Format.binary64) bb) then
      for (nm, r, c) in [("minimumNumber", (AArch64Float.F64.minnm va vb).toBits, (Float.minimumNumber fa fb).toBits.toNat),
          ("maximumNumber", (AArch64Float.F64.maxnm va vb).toBits, (Float.maximumNumber fa fb).toBits.toNat)] do
        checked := checked + 1
        bad ← tally s!"a64 {nm} binary64" (isNaN W (f r.toNat) == isNaN W c && (isNaN W c || (f r.toNat) == c)) bad [a, b]
    -- the neutral IEEE forms on every input, signalling NaNs included (`isNaN64_minimumNumber`,
    -- `eq64_minimumNumber`, …); a signalling NaN beside a number gives the number
    for (nm, r, c) in [("minimum", Spec.minimum X86Float.x86Policy Format.binary64 ba bb, (Float.minimum fa fb).toBits.toNat),
        ("maximum", Spec.maximum X86Float.x86Policy Format.binary64 ba bb, (Float.maximum fa fb).toBits.toNat),
        ("minimumNumber", Spec.minimumNumber X86Float.x86Policy Format.binary64 ba bb, (Float.minimumNumber fa fb).toBits.toNat),
        ("maximumNumber", Spec.maximumNumber X86Float.x86Policy Format.binary64 ba bb, (Float.maximumNumber fa fb).toBits.toNat)] do
      checked := checked + 2
      bad ← tally s!"spec {nm} binary64" (isNaN W (f r.1.toNat) == isNaN W c && (isNaN W c || (f r.1.toNat) == c)) bad [a, b]
      -- flags: the policy's denormal flag for two numbers (x86 raises it), invalid for a signalling NaN
      let num := !(Bits.isNaN (f := Format.binary64) ba) && !(Bits.isNaN (f := Format.binary64) bb)
      let sub := Bits.isSubnormal (f := Format.binary64) ba || Bits.isSubnormal (f := Format.binary64) bb
      let snan := Bits.isSNaN (f := Format.binary64) ba || Bits.isSNaN (f := Format.binary64) bb
      bad ← tally s!"spec {nm} flags binary64" (r.2.denormal == (num && sub) && r.2.invalid == snan) bad [a, b]
    -- x86 `minsd`/`maxsd` on numbers that are not both zeros
    if !X86Bits.F64.isNaN ba && !X86Bits.F64.isNaN bb &&
        !(X86Bits.F64.isZero ba && X86Bits.F64.isZero bb) then
      checked := checked + 2
      bad ← tally "x86 minimum binary64" ((f (X86Bits.F64.min ba bb).toNat) == (Float.minimum fa fb).toBits.toNat) bad [a, b]
      bad ← tally "x86 maximum binary64" ((f (X86Bits.F64.max ba bb).toNat) == (Float.maximum fa fb).toBits.toNat) bad [a, b]
  for l in singles do
    let a := get l 0
    let fa := (Float.ofBits (a).toUInt64)
    let ba : BitVec 64 := BitVec.ofNat 64 a
    -- classification and bits
    checked := checked + 4
    bad ← tally "isNaN binary64" (X86Bits.F64.isNaN ba == fa.isNaN) bad [a]
    bad ← tally "isInf binary64" (X86Bits.F64.isInf ba == fa.isInf) bad [a]
    bad ← tally "isFinite binary64" (X86Bits.F64.isFinite ba == fa.isFinite) bad [a]
    bad ← tally "toBits binary64" (fa.toBits.toNat == canon W a) bad [a]
    -- sign operations
    for (nm, x, y, c) in [("neg", X86Bits.F64.neg ba, (IEEEFloat.F64.neg (.ofBits ba)).toBits, (-fa).toBits.toNat),
        ("abs", X86Bits.F64.abs ba, (IEEEFloat.F64.abs (.ofBits ba)).toBits, (Float.abs fa).toBits.toNat)] do
      checked := checked + 2
      for r in [x, y] do
        bad ← tally s!"{nm} binary64" (isNaN W (f r.toNat) == isNaN W c && (isNaN W c || (f r.toNat) == c)) bad [a]
    -- to integers: A64 saturating on every input; x86 in range
    checked := checked + 4
    bad ← tally "toUInt32 binary64" (fa.toUInt32.toBitVec == (AArch64Float.F64.cvtzu32 (.ofBits ba)).toBitVec) bad [a]
    bad ← tally "toUInt64 binary64" (fa.toUInt64.toBitVec == (AArch64Float.F64.cvtzu64 (.ofBits ba)).toBitVec) bad [a]
    bad ← tally "toInt32 binary64" (fa.toInt32.toBitVec == (AArch64Float.F64.cvtzs32 (.ofBits ba)).toBitVec) bad [a]
    bad ← tally "toInt64 binary64" (fa.toInt64.toBitVec == (AArch64Float.F64.cvtzs64 (.ofBits ba)).toBitVec) bad [a]
    for (nm, s, n, c) in [("toInt8", true, 8, fa.toInt8.toBitVec.toNat), ("toInt16", true, 16, fa.toInt16.toBitVec.toNat),
        ("toUInt8", false, 8, fa.toUInt8.toNat), ("toUInt16", false, 16, fa.toUInt16.toNat)] do
      checked := checked + 1
      bad ← tally s!"{nm} binary64" ((IEEEFloat.Spec.toInt (AArch64Float.aarch64Policy .default) Format.binary64
        .towardZero s n ba).1.toNat == c) bad [a]
    if let some i := X86Bits.F64.toInt32? ba then
      checked := checked + 2
      bad ← tally "x86 toInt32 binary64" (fa.toInt32 == i && fa.toInt32.toBitVec == X86Bits.F64.cvtt32 ba) bad [a]
    if let some i := X86Bits.F64.toInt64? ba then
      checked := checked + 1
      bad ← tally "x86 toInt64 binary64" (fa.toInt64 == i && fa.toInt64.toBitVec == X86Bits.F64.cvtt64 ba) bad [a]
    if let some u := X86Bits.F64.toUInt32? ba then
      checked := checked + 1
      bad ← tally "x86 toUInt32 binary64" (fa.toUInt32 == u) bad [a]
    if let some u := X86Bits.F64.toUInt64? ba then
      checked := checked + 1
      bad ← tally "x86 toUInt64 binary64" (fa.toUInt64 == u) bad [a]
  -- from integers
  for n in ints (Rng.deriveSeed 17 "binary64-int64") 64 do
    let b : BitVec 64 := BitVec.ofNat 64 n
    checked := checked + 4
    bad ← tally "UInt64.toFloat binary64" ((n.toUInt64.toFloat).toBits.toNat == (f (X86Bits.F64.ofUInt64 b).toNat) &&
      (n.toUInt64.toFloat).toBits.toNat == (f (AArch64Float.F64.ofUInt64 (.ofBitVec b)).toBits.toNat)) bad [n]
    bad ← tally "Int64.toFloat binary64" ((n.toUInt64.toInt64.toFloat).toBits.toNat == (f (X86Bits.F64.ofInt64 b).toNat) &&
      (n.toUInt64.toInt64.toFloat).toBits.toNat == (f (AArch64Float.F64.ofInt64 (.ofBitVec b)).toBits.toNat)) bad [n]
    let c : BitVec 32 := BitVec.ofNat 32 n
    bad ← tally "UInt32.toFloat binary64" ((n.toUInt32.toFloat).toBits.toNat == (f (X86Bits.F64.ofUInt32 c).toNat) &&
      (n.toUInt32.toFloat).toBits.toNat == (f (AArch64Float.F64.ofUInt32 (.ofBitVec c)).toBits.toNat)) bad [n]
    bad ← tally "Int32.toFloat binary64" ((n.toUInt32.toInt32.toFloat).toBits.toNat == (f (X86Bits.F64.ofInt32 c).toNat) &&
      (n.toUInt32.toInt32.toFloat).toBits.toNat == (f (AArch64Float.F64.ofInt32 (.ofBitVec c)).toBits.toNat)) bad [n]
    checked := checked + 2
    bad ← tally "UInt16.toFloat binary64" ((n.toUInt16.toFloat).toBits.toNat ==
      (f (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary64 .nearestEven n.toUInt16.toNat).1.toNat)) bad [n]
    bad ← tally "Int8.toFloat binary64" ((n.toUInt8.toInt8.toFloat).toBits.toNat ==
      (f (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary64 .nearestEven n.toUInt8.toInt8.toInt).1.toNat)) bad [n]
    checked := checked + 2
    bad ← tally "UInt8.toFloat binary64" ((n.toUInt8.toFloat).toBits.toNat ==
      (f (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary64 .nearestEven n.toUInt8.toNat).1.toNat)) bad [n]
    bad ← tally "Int16.toFloat binary64" ((n.toUInt16.toInt16.toFloat).toBits.toNat ==
      (f (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary64 .nearestEven n.toUInt16.toInt16.toInt).1.toNat)) bad [n]
  return (checked, bad)

def more32 (fault : FaultKind) : IO (Nat × Nat) := do
  let W := w32
  let f := fz fault W
  let mut checked := 0
  let mut bad := 0
  let pairs := operands W 2 (Rng.deriveSeed 17 "binary32-cmp")
  let singles := operands W 1 (Rng.deriveSeed 17 "binary32-unary")
  for l in pairs do
    let a := get l 0
    let b := get l 1
    let fa := (Float32.ofBits (a).toUInt32)
    let fb := (Float32.ofBits (b).toUInt32)
    let ba : BitVec 32 := BitVec.ofNat 32 a
    let bb : BitVec 32 := BitVec.ofNat 32 b
    let (va, vb) : IEEEFloat.F32 × IEEEFloat.F32 := (.ofBits ba, .ofBits bb)
    -- comparisons: `lt_eq_float` and the rest, both architectures
    for (nm, x, y, c) in [("lt", X86Bits.F32.lt ba bb, AArch64Float.F32.lt va vb, fa.lt fb),
        ("le", X86Bits.F32.le ba bb, AArch64Float.F32.le va vb, fa.le fb),
        ("beq", X86Bits.F32.eq ba bb, AArch64Float.F32.eq va vb, fa.beq fb)] do
      checked := checked + 2
      bad ← tally s!"{nm} binary32" (x == c && y == c) bad [a, b]
    -- `float_lt`: on `Float` inputs
    checked := checked + 1
    bad ← tally "float_lt binary32" (fa.lt fb == X86Bits.F32.lt (W.hostIn a |> BitVec.ofNat 32) (W.hostIn b |> BitVec.ofNat 32)) bad [a, b]
    -- A64 `fmin`/`fmax`: as the arithmetic, NaN-canonical on `Float`, isNaN/eq on raw
    for (nm, r, c) in [("minimum", (AArch64Float.F32.min va vb).toBits, (Float32.minimum fa fb).toBits.toNat),
        ("maximum", (AArch64Float.F32.max va vb).toBits, (Float32.maximum fa fb).toBits.toNat)] do
      checked := checked + 1
      bad ← tally s!"a64 {nm} binary32" (isNaN W (f r.toNat) == isNaN W c && (isNaN W c || (f r.toNat) == c)) bad [a, b]
    -- A64 `fminnm`/`fmaxnm` without signalling NaNs
    if !(Bits.isSNaN (f := Format.binary32) ba) && !(Bits.isSNaN (f := Format.binary32) bb) then
      for (nm, r, c) in [("minimumNumber", (AArch64Float.F32.minnm va vb).toBits, (Float32.minimumNumber fa fb).toBits.toNat),
          ("maximumNumber", (AArch64Float.F32.maxnm va vb).toBits, (Float32.maximumNumber fa fb).toBits.toNat)] do
        checked := checked + 1
        bad ← tally s!"a64 {nm} binary32" (isNaN W (f r.toNat) == isNaN W c && (isNaN W c || (f r.toNat) == c)) bad [a, b]
    -- the neutral IEEE forms on every input, signalling NaNs included (`isNaN32_minimumNumber`,
    -- `eq32_minimumNumber`, …); a signalling NaN beside a number gives the number
    for (nm, r, c) in [("minimum", Spec.minimum X86Float.x86Policy Format.binary32 ba bb, (Float32.minimum fa fb).toBits.toNat),
        ("maximum", Spec.maximum X86Float.x86Policy Format.binary32 ba bb, (Float32.maximum fa fb).toBits.toNat),
        ("minimumNumber", Spec.minimumNumber X86Float.x86Policy Format.binary32 ba bb, (Float32.minimumNumber fa fb).toBits.toNat),
        ("maximumNumber", Spec.maximumNumber X86Float.x86Policy Format.binary32 ba bb, (Float32.maximumNumber fa fb).toBits.toNat)] do
      checked := checked + 2
      bad ← tally s!"spec {nm} binary32" (isNaN W (f r.1.toNat) == isNaN W c && (isNaN W c || (f r.1.toNat) == c)) bad [a, b]
      -- flags: the policy's denormal flag for two numbers (x86 raises it), invalid for a signalling NaN
      let num := !(Bits.isNaN (f := Format.binary32) ba) && !(Bits.isNaN (f := Format.binary32) bb)
      let sub := Bits.isSubnormal (f := Format.binary32) ba || Bits.isSubnormal (f := Format.binary32) bb
      let snan := Bits.isSNaN (f := Format.binary32) ba || Bits.isSNaN (f := Format.binary32) bb
      bad ← tally s!"spec {nm} flags binary32" (r.2.denormal == (num && sub) && r.2.invalid == snan) bad [a, b]
    -- x86 `minsd`/`maxsd` on numbers that are not both zeros
    if !X86Bits.F32.isNaN ba && !X86Bits.F32.isNaN bb &&
        !(X86Bits.F32.isZero ba && X86Bits.F32.isZero bb) then
      checked := checked + 2
      bad ← tally "x86 minimum binary32" ((f (X86Bits.F32.min ba bb).toNat) == (Float32.minimum fa fb).toBits.toNat) bad [a, b]
      bad ← tally "x86 maximum binary32" ((f (X86Bits.F32.max ba bb).toNat) == (Float32.maximum fa fb).toBits.toNat) bad [a, b]
  for l in singles do
    let a := get l 0
    let fa := (Float32.ofBits (a).toUInt32)
    let ba : BitVec 32 := BitVec.ofNat 32 a
    -- classification and bits
    checked := checked + 4
    bad ← tally "isNaN binary32" (X86Bits.F32.isNaN ba == fa.isNaN) bad [a]
    bad ← tally "isInf binary32" (X86Bits.F32.isInf ba == fa.isInf) bad [a]
    bad ← tally "isFinite binary32" (X86Bits.F32.isFinite ba == fa.isFinite) bad [a]
    bad ← tally "toBits binary32" (fa.toBits.toNat == canon W a) bad [a]
    -- sign operations
    for (nm, x, y, c) in [("neg", X86Bits.F32.neg ba, (IEEEFloat.F32.neg (.ofBits ba)).toBits, (-fa).toBits.toNat),
        ("abs", X86Bits.F32.abs ba, (IEEEFloat.F32.abs (.ofBits ba)).toBits, (Float32.abs fa).toBits.toNat)] do
      checked := checked + 2
      for r in [x, y] do
        bad ← tally s!"{nm} binary32" (isNaN W (f r.toNat) == isNaN W c && (isNaN W c || (f r.toNat) == c)) bad [a]
    -- to integers: A64 saturating on every input; x86 in range
    checked := checked + 4
    bad ← tally "toUInt32 binary32" (fa.toUInt32.toBitVec == (AArch64Float.F32.cvtzu32 (.ofBits ba)).toBitVec) bad [a]
    bad ← tally "toUInt64 binary32" (fa.toUInt64.toBitVec == (AArch64Float.F32.cvtzu64 (.ofBits ba)).toBitVec) bad [a]
    bad ← tally "toInt32 binary32" (fa.toInt32.toBitVec == (AArch64Float.F32.cvtzs32 (.ofBits ba)).toBitVec) bad [a]
    bad ← tally "toInt64 binary32" (fa.toInt64.toBitVec == (AArch64Float.F32.cvtzs64 (.ofBits ba)).toBitVec) bad [a]
    for (nm, s, n, c) in [("toInt8", true, 8, fa.toInt8.toBitVec.toNat), ("toInt16", true, 16, fa.toInt16.toBitVec.toNat),
        ("toUInt8", false, 8, fa.toUInt8.toNat), ("toUInt16", false, 16, fa.toUInt16.toNat)] do
      checked := checked + 1
      bad ← tally s!"{nm} binary32" ((IEEEFloat.Spec.toInt (AArch64Float.aarch64Policy .default) Format.binary32
        .towardZero s n ba).1.toNat == c) bad [a]
    if let some i := X86Bits.F32.toInt32? ba then
      checked := checked + 2
      bad ← tally "x86 toInt32 binary32" (fa.toInt32 == i && fa.toInt32.toBitVec == X86Bits.F32.cvtt32 ba) bad [a]
    if let some i := X86Bits.F32.toInt64? ba then
      checked := checked + 1
      bad ← tally "x86 toInt64 binary32" (fa.toInt64 == i && fa.toInt64.toBitVec == X86Bits.F32.cvtt64 ba) bad [a]
    if let some u := X86Bits.F32.toUInt32? ba then
      checked := checked + 1
      bad ← tally "x86 toUInt32 binary32" (fa.toUInt32 == u) bad [a]
    if let some u := X86Bits.F32.toUInt64? ba then
      checked := checked + 1
      bad ← tally "x86 toUInt64 binary32" (fa.toUInt64 == u) bad [a]
  -- from integers
  for n in ints (Rng.deriveSeed 17 "binary32-int64") 64 do
    let b : BitVec 64 := BitVec.ofNat 64 n
    checked := checked + 4
    bad ← tally "UInt64.toFloat32 binary32" ((n.toUInt64.toFloat32).toBits.toNat == (f (X86Bits.F32.ofUInt64 b).toNat) &&
      (n.toUInt64.toFloat32).toBits.toNat == (f (AArch64Float.F32.ofUInt64 (.ofBitVec b)).toBits.toNat)) bad [n]
    bad ← tally "Int64.toFloat32 binary32" ((n.toUInt64.toInt64.toFloat32).toBits.toNat == (f (X86Bits.F32.ofInt64 b).toNat) &&
      (n.toUInt64.toInt64.toFloat32).toBits.toNat == (f (AArch64Float.F32.ofInt64 (.ofBitVec b)).toBits.toNat)) bad [n]
    let c : BitVec 32 := BitVec.ofNat 32 n
    bad ← tally "UInt32.toFloat32 binary32" ((n.toUInt32.toFloat32).toBits.toNat == (f (X86Bits.F32.ofUInt32 c).toNat) &&
      (n.toUInt32.toFloat32).toBits.toNat == (f (AArch64Float.F32.ofUInt32 (.ofBitVec c)).toBits.toNat)) bad [n]
    bad ← tally "Int32.toFloat32 binary32" ((n.toUInt32.toInt32.toFloat32).toBits.toNat == (f (X86Bits.F32.ofInt32 c).toNat) &&
      (n.toUInt32.toInt32.toFloat32).toBits.toNat == (f (AArch64Float.F32.ofInt32 (.ofBitVec c)).toBits.toNat)) bad [n]
    checked := checked + 2
    bad ← tally "UInt16.toFloat32 binary32" ((n.toUInt16.toFloat32).toBits.toNat ==
      (f (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary32 .nearestEven n.toUInt16.toNat).1.toNat)) bad [n]
    bad ← tally "Int8.toFloat32 binary32" ((n.toUInt8.toInt8.toFloat32).toBits.toNat ==
      (f (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary32 .nearestEven n.toUInt8.toInt8.toInt).1.toNat)) bad [n]
    checked := checked + 2
    bad ← tally "UInt8.toFloat32 binary32" ((n.toUInt8.toFloat32).toBits.toNat ==
      (f (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary32 .nearestEven n.toUInt8.toNat).1.toNat)) bad [n]
    bad ← tally "Int16.toFloat32 binary32" ((n.toUInt16.toInt16.toFloat32).toBits.toNat ==
      (f (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary32 .nearestEven n.toUInt16.toInt16.toInt).1.toNat)) bad [n]
  return (checked, bad)

/-! ## Decimal literals, `ofNat`/`ofInt`, `USize`/`ISize` -/

/-- Decimal exponents: both sides of core's fast-path bounds (22 and 10), of
the overflow and underflow ranges, and of core's model short cuts (`2^11`, `2^8`). -/
def decExps : List Nat :=
  [0, 1, 2, 5, 9, 10, 11, 15, 21, 22, 23, 30, 37, 38, 39, 45, 46, 50, 100, 255, 256, 257, 300, 307, 308,
    309, 320, 323, 324, 325, 340, 400, 1000, 2047, 2048, 2049, 2100]

/-- Significands: random integers of every size, the fast-path bounds, and wide ones. -/
def decMants : List Nat :=
  [2 ^ 23 - 1, 2 ^ 23, 2 ^ 53 - 1, 2 ^ 53, 10 ^ 17 + 1, 10 ^ 25 + 7, 2 ^ 64 + 3,
    123456789012345678901234567890, 17976931348623157 * 10 ^ 300] ++
    (ints (Rng.deriveSeed 17 "decimal-mant") 64).take 120

def checkConv (fault : FaultKind) : IO (Nat × Nat) := do
  IO.println "core Float/Float32 decimal literals, ofNat/ofInt, USize/ISize"
  let mut checked := 0
  let mut bad := 0
  let f64 := fz fault w64
  let f32 := fz fault w32
  -- `float64_ofScientific`, `float32_ofScientific`
  for m in decMants do
    for e in decExps do
      for s in [false, true] do
        let z : Int := if s then -(e : Int) else e
        checked := checked + 2
        bad ← tally "ofScientific binary64" ((Float.ofScientific m s e).toBits.toNat ==
          f64 (ofDecimal Format.binary64 .nearestEven m z).1.toNat) bad [m, e, s.toNat]
        bad ← tally "ofScientific binary32" ((Float32.ofScientific m s e).toBits.toNat ==
          f32 (ofDecimal Format.binary32 .nearestEven m z).1.toNat) bad [m, e, s.toNat]
  -- `float64_ofNat`, `float64_ofInt` (and `Float32`), against the generic `Spec.ofInt`
  for n in decMants do
    for z in [(n : Int), -(n : Int)] do
      checked := checked + 2
      bad ← tally "ofInt binary64" ((Float.ofInt z).toBits.toNat ==
        f64 (Spec.ofInt X86Float.x86Policy Format.binary64 .nearestEven z).1.toNat) bad [n]
      bad ← tally "ofInt binary32" ((Float32.ofInt z).toBits.toNat ==
        f32 (Spec.ofInt X86Float.x86Policy Format.binary32 .nearestEven z).1.toNat) bad [n]
    checked := checked + 2
    bad ← tally "ofNat binary64" ((Float.ofNat n).toBits.toNat ==
      f64 (Spec.ofInt X86Float.x86Policy Format.binary64 .nearestEven n).1.toNat) bad [n]
    bad ← tally "ofNat binary32" ((Float32.ofNat n).toBits.toNat ==
      f32 (Spec.ofInt X86Float.x86Policy Format.binary32 .nearestEven n).1.toNat) bad [n]
  -- `float64_toUSize`, `float64_toISize`, under the A64 (saturating) policy
  let P := AArch64Float.aarch64Policy .default
  let nb := System.Platform.numBits
  for l in operands w64 1 (Rng.deriveSeed 17 "binary64-size") do
    let a := get l 0
    let fa := Float.ofBits a.toUInt64
    let ba : BitVec 64 := BitVec.ofNat 64 a
    checked := checked + 2
    bad ← tally "toUSize binary64" (fa.toUSize.toNat == (Spec.toInt P Format.binary64 .towardZero false nb ba).1.toNat) bad [a]
    bad ← tally "toISize binary64" (fa.toISize.toBitVec.toNat == (Spec.toInt P Format.binary64 .towardZero true nb ba).1.toNat) bad [a]
  for l in operands w32 1 (Rng.deriveSeed 17 "binary32-size") do
    let a := get l 0
    let fa := Float32.ofBits a.toUInt32
    let ba : BitVec 32 := BitVec.ofNat 32 a
    checked := checked + 2
    bad ← tally "toUSize binary32" (fa.toUSize.toNat == (Spec.toInt P Format.binary32 .towardZero false nb ba).1.toNat) bad [a]
    bad ← tally "toISize binary32" (fa.toISize.toBitVec.toNat == (Spec.toInt P Format.binary32 .towardZero true nb ba).1.toNat) bad [a]
  -- `ofUSize_toFloat`, `ofISize_toFloat` (and `Float32`)
  for n in ints (Rng.deriveSeed 17 "size-ints") nb do
    let u := n.toUSize
    let i := ISize.ofBitVec (BitVec.ofNat nb n)
    checked := checked + 4
    bad ← tally "USize.toFloat binary64" (u.toFloat.toBits.toNat ==
      f64 (Spec.ofInt X86Float.x86Policy Format.binary64 .nearestEven u.toNat).1.toNat) bad [n]
    bad ← tally "ISize.toFloat binary64" (i.toFloat.toBits.toNat ==
      f64 (Spec.ofInt X86Float.x86Policy Format.binary64 .nearestEven i.toInt).1.toNat) bad [n]
    bad ← tally "USize.toFloat32 binary32" (u.toFloat32.toBits.toNat ==
      f32 (Spec.ofInt X86Float.x86Policy Format.binary32 .nearestEven u.toNat).1.toNat) bad [n]
    bad ← tally "ISize.toFloat32 binary32" (i.toFloat32.toBits.toNat ==
      f32 (Spec.ofInt X86Float.x86Policy Format.binary32 .nearestEven i.toInt).1.toNat) bad [n]
  IO.println s!"  checked {checked}, failures {bad}"
  return (checked, bad)

def checkMore (fault : FaultKind) : IO (Nat × Nat) := do
  IO.println "core Float/Float32 comparisons, classification, bits, sign operations, min/max, integer conversions"
  let (c1, b1) ← more64 fault
  let (c2, b2) ← more32 fault
  IO.println s!"  checked {c1 + c2}, failures {b1 + b2}"
  return (c1 + c2, b1 + b2)

/-- The block: the arithmetic, then the rest.  `fault` is applied to the model results
(`swap` to the operands of the binary arithmetic). -/
def check (fault : FaultKind := .none) : IO (Nat × Nat) := do
  let (c1, b1) ← checkArith fault
  let (c2, b2) ← checkMore fault
  let (c3, b3) ← checkConv fault
  return (c1 + c2 + c3, b1 + b2 + b3)

end HardwareFloatTest.CoreFloat
