/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import HardwareFloatTest.X86Bits
import HardwareFloatTest.Gen
import HardwareFloatTest.SpecModel

open IEEEFloat

/-!
# The compiled public API against the reference, in all six rounding modes

Every `F32` / `F64` function with a `@[csimp]` hook
(`X86Float/Fast/Csimp.lean`): the `*With` forms, the default-rounding
projections (`F64.add`, ...), comparisons, conversions, classification and
float-to-integer.  This module is compiled with the hooks visible, so each
API call below runs its fast implementation; it is compared, result bits
and flags, with `IEEEFloat.Ref` at `x86Policy` (for `min`, `max` and the
comparisons, `HardwareFloatTest.refImpl`, built on `Ref.cmp`; for `neg` and `abs`,
the specification's definition, which has no hook).

Unlike the hardware tests, the rounding mode here can be any of the six
`RoundingMode`s, including `.nearestAway` and `.odd`, which MXCSR cannot
select.  The operands are the edge-case corpus (`floatCorpus`,
`intCorpus`, all pairs for binary operations), the constructed
rounding-boundary cases (`boundaryOps`, `cvtBoundaryArgs`) and random
operands from a fixed seed.  Part of `lake -d tests test` (block `api`).

(The kernel's `decide` does not use `@[csimp]`, so this needs a compiled
test.)
-/
namespace HardwareFloatTest.ApiCheck
open X86Float

def modes : List RoundingMode := [.nearestEven, .nearestAway, .up, .down, .towardZero, .odd]

/-- A checked function on up to three operands (as `Nat`), with the
rounding mode; outputs are rendered as strings for comparison and
display. -/
structure Case where
  name : String
  arity : Nat
  /-- The kind of the operands. -/
  src : Kind
  /-- The boundary-case family (`boundaryOps`), if any. -/
  boundary : Option String := none
  /-- Whether the result depends on the rounding mode. -/
  rounds : Bool
  api : RoundingMode → Nat → Nat → Nat → String
  ref : RoundingMode → Nat → Nat → Nat → String

def showBF {w : Nat} (r : BitVec w × Flags) : String := s!"{r.1.toNat} {(IEEEFloat.Flags.toNat r.2)}"
def showCF (r : Spec.Cmp × Flags) : String := s!"{reprStr r.1} {(IEEEFloat.Flags.toNat r.2)}"

section
variable {w : Nat}

/-- `f` on `BitVec w` operands, from `Nat`. -/
def bv (n : Nat) : BitVec w := BitVec.ofNat w n

end

abbrev B32 := Format.binary32
abbrev B64 := Format.binary64

/-! ## binary32 -/

def cases32 : List Case :=
  let b (n : Nat) : BitVec 32 := bv n
  let i64 (n : Nat) : BitVec 64 := bv n
  -- `api` with `rm`, and the default projection in round to nearest even
  -- (result bits of the projection, flags of the `With` form)
  let both (r : BitVec 32 × Flags) (plain : BitVec 32) (rm : RoundingMode) : String :=
    showBF (if rm == .nearestEven then (plain, r.2) else r)
  [ { name := "F32.add", arity := 2, src := .f32, boundary := some "add", rounds := true
      api := fun rm x y _ => both (X86Bits.F32.addWith rm (b x) (b y)) (X86Bits.F32.add (b x) (b y)) rm
      ref := fun rm x y _ => showBF (Ref.add x86Policy B32 rm (b x) (b y)) },
    { name := "F32.sub", arity := 2, src := .f32, boundary := some "sub", rounds := true
      api := fun rm x y _ => both (X86Bits.F32.subWith rm (b x) (b y)) (X86Bits.F32.sub (b x) (b y)) rm
      ref := fun rm x y _ => showBF (Ref.sub x86Policy B32 rm (b x) (b y)) },
    { name := "F32.mul", arity := 2, src := .f32, boundary := some "mul", rounds := true
      api := fun rm x y _ => both (X86Bits.F32.mulWith rm (b x) (b y)) (X86Bits.F32.mul (b x) (b y)) rm
      ref := fun rm x y _ => showBF (Ref.mul x86Policy B32 rm (b x) (b y)) },
    { name := "F32.div", arity := 2, src := .f32, boundary := some "div", rounds := true
      api := fun rm x y _ => both (X86Bits.F32.divWith rm (b x) (b y)) (X86Bits.F32.div (b x) (b y)) rm
      ref := fun rm x y _ => showBF (Ref.div x86Policy B32 rm (b x) (b y)) },
    { name := "F32.sqrt", arity := 1, src := .f32, boundary := some "sqrt", rounds := true
      api := fun rm x _ _ => both (X86Bits.F32.sqrtWith rm (b x)) (X86Bits.F32.sqrt (b x)) rm
      ref := fun rm x _ _ => showBF (Ref.sqrt x86Policy B32 rm (b x)) },
    { name := "F32.fma", arity := 3, src := .f32, boundary := some "fma", rounds := true
      api := fun rm x y z => both (X86Bits.F32.fmaWith rm (b x) (b y) (b z)) (X86Bits.F32.fma (b x) (b y) (b z)) rm
      ref := fun rm x y z => showBF (Ref.fma x86Policy B32 rm (b x) (b y) (b z)) },
    { name := "F32.fmadd132", arity := 3, src := .f32, rounds := true
      api := fun rm x y z =>
        both (X86Bits.F32.fmadd132With rm (b x) (b y) (b z)) (X86Bits.F32.fmadd132 (b x) (b y) (b z)) rm
      ref := fun rm x y z => showBF (Ref.fma x86Policy B32 rm (b x) (b z) (b y)) },
    { name := "F32.fmadd213", arity := 3, src := .f32, rounds := true
      api := fun rm x y z =>
        both (X86Bits.F32.fmadd213With rm (b x) (b y) (b z)) (X86Bits.F32.fmadd213 (b x) (b y) (b z)) rm
      ref := fun rm x y z => showBF (Ref.fma x86Policy B32 rm (b y) (b x) (b z)) },
    { name := "F32.fmadd231", arity := 3, src := .f32, rounds := true
      api := fun rm x y z =>
        both (X86Bits.F32.fmadd231With rm (b x) (b y) (b z)) (X86Bits.F32.fmadd231 (b x) (b y) (b z)) rm
      ref := fun rm x y z => showBF (Ref.fma x86Policy B32 rm (b y) (b z) (b x)) },
    { name := "F32.ofInt32", arity := 1, src := .i32, rounds := true
      api := fun rm n _ _ => both (X86Bits.F32.ofInt32With rm (bv n)) (X86Bits.F32.ofInt32 (bv n)) rm
      ref := fun rm n _ _ => showBF (Ref.ofInt x86Policy B32 rm (bv (w := 32) n).toInt) },
    { name := "F32.ofInt64", arity := 1, src := .i64, rounds := true
      api := fun rm n _ _ => both (X86Bits.F32.ofInt64With rm (i64 n)) (X86Bits.F32.ofInt64 (i64 n)) rm
      ref := fun rm n _ _ => showBF (Ref.ofInt x86Policy B32 rm (i64 n).toInt) },
    { name := "F32.ofUInt32", arity := 1, src := .i32, rounds := true
      api := fun rm n _ _ => both (X86Bits.F32.ofUInt32With rm (bv n)) (X86Bits.F32.ofUInt32 (bv n)) rm
      ref := fun rm n _ _ => showBF (Ref.ofInt x86Policy B32 rm (n % 2 ^ 32 : Nat)) },
    { name := "F32.ofUInt64", arity := 1, src := .i64, rounds := true
      api := fun rm n _ _ => both (X86Bits.F32.ofUInt64With rm (i64 n)) (X86Bits.F32.ofUInt64 (i64 n)) rm
      ref := fun rm n _ _ => showBF (Ref.ofInt x86Policy B32 rm (n % 2 ^ 64 : Nat)) },
    { name := "F32.toF64", arity := 1, src := .f32, rounds := false
      api := fun _ x _ _ => let r := X86Bits.F32.toF64With (b x); showBF (X86Bits.F32.toF64 (b x), r.2) ++ " " ++ showBF r
      ref := fun _ x _ _ => let r := Ref.convert x86Policy .nearestEven B32 B64 (b x); showBF r ++ " " ++ showBF r },
    { name := "F32.min", arity := 2, src := .f32, rounds := false
      api := fun _ x y _ => let r := X86Bits.F32.minWith (b x) (b y); showBF (X86Bits.F32.min (b x) (b y), r.2) ++ " " ++ showBF r
      ref := fun _ x y _ => let r := refImpl.min B32 (b x) (b y); showBF r ++ " " ++ showBF r },
    { name := "F32.max", arity := 2, src := .f32, rounds := false
      api := fun _ x y _ => let r := X86Bits.F32.maxWith (b x) (b y); showBF (X86Bits.F32.max (b x) (b y), r.2) ++ " " ++ showBF r
      ref := fun _ x y _ => let r := refImpl.max B32 (b x) (b y); showBF r ++ " " ++ showBF r },
    { name := "F32.cmp", arity := 2, src := .f32, rounds := false
      api := fun _ x y _ =>
        s!"{reprStr (X86Bits.F32.cmp (b x) (b y))} {showCF (X86Bits.F32.ucomi (b x) (b y))} {showCF (X86Bits.F32.comi (b x) (b y))} \
          {(X86Bits.F32.cmpRflags (b x) (b y)).toNat} {X86Bits.F32.eq (b x) (b y)} {X86Bits.F32.lt (b x) (b y)} \
          {X86Bits.F32.le (b x) (b y)} {X86Bits.F32.unordered (b x) (b y)}"
      ref := fun _ x y _ =>
        let c := Ref.cmp B32 (b x) (b y)
        s!"{reprStr c} {showCF (refImpl.ucomi B32 (b x) (b y))} \
          {showCF (refImpl.comi B32 (b x) (b y))} {(X86Float.SSE.rflags c)} \
          {c == .eq} {c == .lt} {c == .lt || c == .eq} {c == .unordered}" },
    { name := "F32.cvtt", arity := 1, src := .f32, rounds := false
      api := fun _ x _ _ =>
        s!"{showBF (X86Bits.F32.cvtt32 (b x), (X86Bits.F32.cvtt32With (b x)).2)} {showBF (X86Bits.F32.cvtt32With (b x))} \
          {showBF (X86Bits.F32.cvtt64 (b x), (X86Bits.F32.cvtt64With (b x)).2)} {showBF (X86Bits.F32.cvtt64With (b x))}"
      ref := fun _ x _ _ =>
        s!"{showBF (Ref.toInt x86Policy B32 .towardZero true 32 (b x))} {showBF (Ref.toInt x86Policy B32 .towardZero true 32 (b x))} \
          {showBF (Ref.toInt x86Policy B32 .towardZero true 64 (b x))} {showBF (Ref.toInt x86Policy B32 .towardZero true 64 (b x))}" },
    { name := "F32.toInt?", arity := 1, src := .f32, rounds := false
      api := fun _ x _ _ =>
        s!"{(X86Bits.F32.toInt32? (b x)).map (·.toInt)} {(X86Bits.F32.toInt64? (b x)).map (·.toInt)} \
          {(X86Bits.F32.toUInt32? (b x)).map (·.toNat)} {(X86Bits.F32.toUInt64? (b x)).map (·.toNat)} {X86Bits.F32.toRat? (b x)}"
      ref := fun _ x _ _ =>
        s!"{(Ref.toInt? B32 (-(2 ^ 31)) (2 ^ 31 - 1) (b x))} {(Ref.toInt? B32 (-(2 ^ 63)) (2 ^ 63 - 1) (b x))} \
          {(Ref.toInt? B32 0 (2 ^ 32 - 1) (b x)).map (·.toNat)} \
          {(Ref.toInt? B32 0 (2 ^ 64 - 1) (b x)).map (·.toNat)} {Bits.toRat? (f := B32) (b x)}" },
    { name := "F32.class", arity := 1, src := .f32, rounds := false
      api := fun _ x _ _ =>
        s!"{(X86Bits.F32.neg (b x)).toNat} {(X86Bits.F32.abs (b x)).toNat} {reprStr (X86Bits.F32.cls (b x))} {X86Bits.F32.isNaN (b x)} \
          {X86Bits.F32.isSNaN (b x)} {X86Bits.F32.isInf (b x)} {X86Bits.F32.isZero (b x)} {X86Bits.F32.isFinite (b x)} \
          {X86Bits.F32.isSubnormal (b x)}"
      ref := fun _ x _ _ =>
        s!"{(Spec.neg B32 (b x)).toNat} {(Spec.abs B32 (b x)).toNat} {reprStr (Bits.cls (f := B32) (b x))} \
          {Bits.isNaN (f := B32) (b x)} {Bits.isSNaN (f := B32) (b x)} {Bits.isInf (f := B32) (b x)} \
          {Bits.isZero (f := B32) (b x)} {Bits.isFinite (f := B32) (b x)} \
          {Bits.isSubnormal (f := B32) (b x)}" } ]

/-! ## binary64 -/

def cases64 : List Case :=
  let b (n : Nat) : BitVec 64 := bv n
  let i32 (n : Nat) : BitVec 32 := bv n
  let both (r : BitVec 64 × Flags) (plain : BitVec 64) (rm : RoundingMode) : String :=
    showBF (if rm == .nearestEven then (plain, r.2) else r)
  [ { name := "F64.add", arity := 2, src := .f64, boundary := some "add", rounds := true
      api := fun rm x y _ => both (X86Bits.F64.addWith rm (b x) (b y)) (X86Bits.F64.add (b x) (b y)) rm
      ref := fun rm x y _ => showBF (Ref.add x86Policy B64 rm (b x) (b y)) },
    { name := "F64.sub", arity := 2, src := .f64, boundary := some "sub", rounds := true
      api := fun rm x y _ => both (X86Bits.F64.subWith rm (b x) (b y)) (X86Bits.F64.sub (b x) (b y)) rm
      ref := fun rm x y _ => showBF (Ref.sub x86Policy B64 rm (b x) (b y)) },
    { name := "F64.mul", arity := 2, src := .f64, boundary := some "mul", rounds := true
      api := fun rm x y _ => both (X86Bits.F64.mulWith rm (b x) (b y)) (X86Bits.F64.mul (b x) (b y)) rm
      ref := fun rm x y _ => showBF (Ref.mul x86Policy B64 rm (b x) (b y)) },
    { name := "F64.div", arity := 2, src := .f64, boundary := some "div", rounds := true
      api := fun rm x y _ => both (X86Bits.F64.divWith rm (b x) (b y)) (X86Bits.F64.div (b x) (b y)) rm
      ref := fun rm x y _ => showBF (Ref.div x86Policy B64 rm (b x) (b y)) },
    { name := "F64.sqrt", arity := 1, src := .f64, boundary := some "sqrt", rounds := true
      api := fun rm x _ _ => both (X86Bits.F64.sqrtWith rm (b x)) (X86Bits.F64.sqrt (b x)) rm
      ref := fun rm x _ _ => showBF (Ref.sqrt x86Policy B64 rm (b x)) },
    { name := "F64.fma", arity := 3, src := .f64, boundary := some "fma", rounds := true
      api := fun rm x y z => both (X86Bits.F64.fmaWith rm (b x) (b y) (b z)) (X86Bits.F64.fma (b x) (b y) (b z)) rm
      ref := fun rm x y z => showBF (Ref.fma x86Policy B64 rm (b x) (b y) (b z)) },
    { name := "F64.fmadd132", arity := 3, src := .f64, rounds := true
      api := fun rm x y z =>
        both (X86Bits.F64.fmadd132With rm (b x) (b y) (b z)) (X86Bits.F64.fmadd132 (b x) (b y) (b z)) rm
      ref := fun rm x y z => showBF (Ref.fma x86Policy B64 rm (b x) (b z) (b y)) },
    { name := "F64.fmadd213", arity := 3, src := .f64, rounds := true
      api := fun rm x y z =>
        both (X86Bits.F64.fmadd213With rm (b x) (b y) (b z)) (X86Bits.F64.fmadd213 (b x) (b y) (b z)) rm
      ref := fun rm x y z => showBF (Ref.fma x86Policy B64 rm (b y) (b x) (b z)) },
    { name := "F64.fmadd231", arity := 3, src := .f64, rounds := true
      api := fun rm x y z =>
        both (X86Bits.F64.fmadd231With rm (b x) (b y) (b z)) (X86Bits.F64.fmadd231 (b x) (b y) (b z)) rm
      ref := fun rm x y z => showBF (Ref.fma x86Policy B64 rm (b y) (b z) (b x)) },
    { name := "F64.ofInt32", arity := 1, src := .i32, rounds := true
      api := fun rm n _ _ => both (X86Bits.F64.ofInt32With (i32 n)) (X86Bits.F64.ofInt32 (i32 n)) rm
      ref := fun rm n _ _ => showBF (Ref.ofInt x86Policy B64 rm (i32 n).toInt) },
    { name := "F64.ofInt64", arity := 1, src := .i64, rounds := true
      api := fun rm n _ _ => both (X86Bits.F64.ofInt64With rm (b n)) (X86Bits.F64.ofInt64 (b n)) rm
      ref := fun rm n _ _ => showBF (Ref.ofInt x86Policy B64 rm (b n).toInt) },
    { name := "F64.ofUInt32", arity := 1, src := .i32, rounds := true
      api := fun rm n _ _ => both (X86Bits.F64.ofUInt32With (i32 n)) (X86Bits.F64.ofUInt32 (i32 n)) rm
      ref := fun rm n _ _ => showBF (Ref.ofInt x86Policy B64 rm (n % 2 ^ 32 : Nat)) },
    { name := "F64.ofUInt64", arity := 1, src := .i64, rounds := true
      api := fun rm n _ _ => both (X86Bits.F64.ofUInt64With rm (b n)) (X86Bits.F64.ofUInt64 (b n)) rm
      ref := fun rm n _ _ => showBF (Ref.ofInt x86Policy B64 rm (n % 2 ^ 64 : Nat)) },
    { name := "F64.toF32", arity := 1, src := .f64, boundary := some "cvt", rounds := true
      api := fun rm x _ _ =>
        let r := X86Bits.F64.toF32With rm (b x)
        showBF (if rm == .nearestEven then (X86Bits.F64.toF32 (b x), r.2) else r)
      ref := fun rm x _ _ => showBF (Ref.convert x86Policy rm B64 B32 (b x)) },
    { name := "F64.min", arity := 2, src := .f64, rounds := false
      api := fun _ x y _ => let r := X86Bits.F64.minWith (b x) (b y); showBF (X86Bits.F64.min (b x) (b y), r.2) ++ " " ++ showBF r
      ref := fun _ x y _ => let r := refImpl.min B64 (b x) (b y); showBF r ++ " " ++ showBF r },
    { name := "F64.max", arity := 2, src := .f64, rounds := false
      api := fun _ x y _ => let r := X86Bits.F64.maxWith (b x) (b y); showBF (X86Bits.F64.max (b x) (b y), r.2) ++ " " ++ showBF r
      ref := fun _ x y _ => let r := refImpl.max B64 (b x) (b y); showBF r ++ " " ++ showBF r },
    { name := "F64.cmp", arity := 2, src := .f64, rounds := false
      api := fun _ x y _ =>
        s!"{reprStr (X86Bits.F64.cmp (b x) (b y))} {showCF (X86Bits.F64.ucomi (b x) (b y))} {showCF (X86Bits.F64.comi (b x) (b y))} \
          {(X86Bits.F64.cmpRflags (b x) (b y)).toNat} {X86Bits.F64.eq (b x) (b y)} {X86Bits.F64.lt (b x) (b y)} \
          {X86Bits.F64.le (b x) (b y)} {X86Bits.F64.unordered (b x) (b y)}"
      ref := fun _ x y _ =>
        let c := Ref.cmp B64 (b x) (b y)
        s!"{reprStr c} {showCF (refImpl.ucomi B64 (b x) (b y))} \
          {showCF (refImpl.comi B64 (b x) (b y))} {(X86Float.SSE.rflags c)} \
          {c == .eq} {c == .lt} {c == .lt || c == .eq} {c == .unordered}" },
    { name := "F64.cvtt", arity := 1, src := .f64, rounds := false
      api := fun _ x _ _ =>
        s!"{showBF (X86Bits.F64.cvtt32 (b x), (X86Bits.F64.cvtt32With (b x)).2)} {showBF (X86Bits.F64.cvtt32With (b x))} \
          {showBF (X86Bits.F64.cvtt64 (b x), (X86Bits.F64.cvtt64With (b x)).2)} {showBF (X86Bits.F64.cvtt64With (b x))}"
      ref := fun _ x _ _ =>
        s!"{showBF (Ref.toInt x86Policy B64 .towardZero true 32 (b x))} {showBF (Ref.toInt x86Policy B64 .towardZero true 32 (b x))} \
          {showBF (Ref.toInt x86Policy B64 .towardZero true 64 (b x))} {showBF (Ref.toInt x86Policy B64 .towardZero true 64 (b x))}" },
    { name := "F64.toInt?", arity := 1, src := .f64, rounds := false
      api := fun _ x _ _ =>
        s!"{(X86Bits.F64.toInt32? (b x)).map (·.toInt)} {(X86Bits.F64.toInt64? (b x)).map (·.toInt)} \
          {(X86Bits.F64.toUInt32? (b x)).map (·.toNat)} {(X86Bits.F64.toUInt64? (b x)).map (·.toNat)} {X86Bits.F64.toRat? (b x)}"
      ref := fun _ x _ _ =>
        s!"{(Ref.toInt? B64 (-(2 ^ 31)) (2 ^ 31 - 1) (b x))} {(Ref.toInt? B64 (-(2 ^ 63)) (2 ^ 63 - 1) (b x))} \
          {(Ref.toInt? B64 0 (2 ^ 32 - 1) (b x)).map (·.toNat)} \
          {(Ref.toInt? B64 0 (2 ^ 64 - 1) (b x)).map (·.toNat)} {Bits.toRat? (f := B64) (b x)}" },
    { name := "F64.class", arity := 1, src := .f64, rounds := false
      api := fun _ x _ _ =>
        s!"{(X86Bits.F64.neg (b x)).toNat} {(X86Bits.F64.abs (b x)).toNat} {reprStr (X86Bits.F64.cls (b x))} {X86Bits.F64.isNaN (b x)} \
          {X86Bits.F64.isSNaN (b x)} {X86Bits.F64.isInf (b x)} {X86Bits.F64.isZero (b x)} {X86Bits.F64.isFinite (b x)} \
          {X86Bits.F64.isSubnormal (b x)}"
      ref := fun _ x _ _ =>
        s!"{(Spec.neg B64 (b x)).toNat} {(Spec.abs B64 (b x)).toNat} {reprStr (Bits.cls (f := B64) (b x))} \
          {Bits.isNaN (f := B64) (b x)} {Bits.isSNaN (f := B64) (b x)} {Bits.isInf (f := B64) (b x)} \
          {Bits.isZero (f := B64) (b x)} {Bits.isFinite (f := B64) (b x)} \
          {Bits.isSubnormal (f := B64) (b x)}" } ]

/-! ## Inputs and the check -/

/-- A random operand of a kind. -/
def rand (k : Kind) (g : Rng) : Nat × Rng :=
  let (x, g) := randOperand k g
  (x.toNat, g)

/-- The operand triples of a case: corpus (all pairs for binary operations;
for ternary ones, each corpus value in each position with random others),
boundary cases, and `n` random triples. -/
def inputs (c : Case) (n : Nat) (seed : UInt64) : List (Nat × Nat × Nat) := Id.run do
  let corp := (corpus c.src).map (·.toNat)
  let mut out : Array (Nat × Nat × Nat) := #[]
  let mut g := Rng.ofSeed (Rng.deriveSeed seed c.name)
  match c.arity with
  | 1 => for x in corp do out := out.push (x, 0, 0)
  | 2 => for x in corp do for y in corp do out := out.push (x, y, 0)
  | _ =>
    for x in corp do
      let (r1, g1) := rand c.src g
      let (r2, g2) := rand c.src g1
      g := g2
      out := out.push (x, r1, r2) |>.push (r1, x, r2) |>.push (r1, r2, x)
  match c.boundary, RawFmt.ofKind c.src with
  | some "cvt", _ => for x in cvtBoundaryArgs do out := out.push (x.toNat, 0, 0)
  | some k, some f =>
    for (x, y, z) in boundaryOps f k do out := out.push (x.toNat, y.toNat, z.toNat)
  | _, _ => pure ()
  for _ in [0:n] do
    let (x, g1) := rand c.src g
    let (y, g2) := rand c.src g1
    let (z, g3) := rand c.src g2
    g := g3
    out := out.push (x, y, z)
  return out.toList

/-- Check every case in every mode (once, if the result does not depend on
the mode), with `n` random triples per case.  Returns (checked, failures). -/
def check (n : Nat := 2000) (seed : UInt64 := 1) (quiet : Bool := false) (maxReport : Nat := 20) :
    IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  for c in cases32 ++ cases64 do
    let ins := inputs c n seed
    let ms := if c.rounds then modes else [.nearestEven]
    let mut cbad := 0
    for rm in ms do
      for (x, y, z) in ins do
        checked := checked + 1
        let a := c.api rm x y z
        let r := c.ref rm x y z
        if a != r then
          cbad := cbad + 1
          if bad + cbad ≤ maxReport then
            IO.println s!"FAIL {c.name} {reprStr rm} ({toHex x}, {toHex y}, {toHex z}): api {a}, ref {r}"
    bad := bad + cbad
    if !quiet || cbad != 0 then
      IO.println s!"  api {c.name}: {ins.length * ms.length} checked, {cbad} failures"
  if !quiet || bad != 0 then
    IO.println s!"  compiled API against Ref, all six modes: {checked} checked, {bad} failures"
  return (checked, bad)

end HardwareFloatTest.ApiCheck
