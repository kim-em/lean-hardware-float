/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float
import X86FloatTest.Rng

/-!
# Lean core's `Float`/`Float32` against the models (block `core-float`)

Runs the statements of the milestone 17 bridge theorems on compiled code, on
edge values and random encodings, for `+ - * /`, `sqrt` and `fma` in both
widths and on both architectures:

* `X86Float.F64.float_add` and the rest: core's result bits on `Float`
  inputs are the model's result on the inputs' bits, NaN-canonicalised;
* `X86Float.F64.isNaN_add`, `X86Float.F64.add_eq_float` and the rest: on
  raw encodings (NaN payloads and signalling NaNs included), the model's
  result is a NaN exactly when core's result on `Float.ofBits` is, and
  otherwise has core's bits.

Compiled `Float` runs on the host FPU, so this also checks the host against
core's model on these inputs.
-/

namespace X86FloatTest.CoreFloat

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
      | "add" => X86Float.F64.add (b 0) (b 1) | "sub" => X86Float.F64.sub (b 0) (b 1)
      | "mul" => X86Float.F64.mul (b 0) (b 1) | "div" => X86Float.F64.div (b 0) (b 1)
      | "sqrt" => X86Float.F64.sqrt (b 0) | _ => X86Float.F64.fma (b 0) (b 1) (b 2)).toNat
  a64 op l :=
    let b i : BitVec 64 := BitVec.ofNat 64 (get l i)
    (match op with
      | "add" => AArch64Float.F64.add (b 0) (b 1) | "sub" => AArch64Float.F64.sub (b 0) (b 1)
      | "mul" => AArch64Float.F64.mul (b 0) (b 1) | "div" => AArch64Float.F64.div (b 0) (b 1)
      | "sqrt" => AArch64Float.F64.sqrt (b 0) | _ => AArch64Float.F64.madd (b 0) (b 1) (b 2)).toNat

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
      | "add" => X86Float.F32.add (b 0) (b 1) | "sub" => X86Float.F32.sub (b 0) (b 1)
      | "mul" => X86Float.F32.mul (b 0) (b 1) | "div" => X86Float.F32.div (b 0) (b 1)
      | "sqrt" => X86Float.F32.sqrt (b 0) | _ => X86Float.F32.fma (b 0) (b 1) (b 2)).toNat
  a64 op l :=
    let b i : BitVec 32 := BitVec.ofNat 32 (get l i)
    (match op with
      | "add" => AArch64Float.F32.add (b 0) (b 1) | "sub" => AArch64Float.F32.sub (b 0) (b 1)
      | "mul" => AArch64Float.F32.mul (b 0) (b 1) | "div" => AArch64Float.F32.div (b 0) (b 1)
      | "sqrt" => AArch64Float.F32.sqrt (b 0) | _ => AArch64Float.F32.madd (b 0) (b 1) (b 2)).toNat

def isNaN (W : Width) (x : Nat) : Bool :=
  haveI := W.wf; Bits.isNaN (f := W.fmt) (BitVec.ofNat _ x)

def canon (W : Width) (x : Nat) : Nat :=
  haveI := W.wf; (Core.canon (f := W.fmt) (BitVec.ofNat _ x)).toNat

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

def check : IO (Nat × Nat) := do
  let mut checked := 0
  let mut failures := 0
  IO.println "core Float/Float32 against the x86 and A64 models"
  for W in [w64, w32] do
    for (op, n) in ops do
      let mut bad := 0
      for l in operands W n (Rng.deriveSeed 17 (W.name ++ op)) do
        let h := W.host op l
        let hin := l.map W.hostIn
        for (arch, m) in [("x86", W.x86), ("a64", W.a64)] do
          -- `float_op`: core on `Float` inputs is the model on their bits, canonicalised
          checked := checked + 1
          if h != canon W (m op hin) then
            bad := bad + 1
            if bad ≤ 5 then
              IO.println s!"  FAIL float_{op} {W.name} {arch} {l.map (·.toDigits 16 |> String.mk)}"
          -- `isNaN_op`, `op_eq_float`: on raw encodings
          checked := checked + 1
          let r := m op l
          if isNaN W r != isNaN W h || (!isNaN W h && r != h) then
            bad := bad + 1
            if bad ≤ 5 then
              IO.println s!"  FAIL raw {op} {W.name} {arch} {l.map (·.toDigits 16 |> String.mk)}"
      failures := failures + bad
  IO.println s!"  checked {checked}, failures {failures}"
  return (checked, failures)

end X86FloatTest.CoreFloat
