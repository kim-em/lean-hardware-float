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
operands from a fixed seed.  The same for the `F16`/`BF16` API on the
corpus of each format.  The block also checks the MXCSR encoding
(`Env.ofMXCSR`, `Env.toMXCSR`), the outcome accessors and `Env.update`,
`EnvOps.fma` against `F32`/`F64.fmaEnv`, `NaN.invalid`, and the C view's
evaluations (`C.BinOp.eval`, ...) against `C.Double`/`C.Single` with the
decidable `…Permitted` predicates.  Part of `lake -d tests test` (block `api`).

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


/-! ## binary16 and bfloat16

The x86 `F16`/`BF16` API (`X86Float/APIHalf/Basic.lean`), whose functions
run `X86Float.Fast.F16`/`BF16` through `@[csimp]` hooks, against
`IEEEFloat.Ref` at `x86Policy` and the format (`F16.fmt`, `BF16.fmt`): the
`*With` forms in all six modes and the default-rounding projections
(`add`, ..., `toF64`) in round to nearest even, on the edge-case corpus of
the format (all pairs for binary operations) and random bit patterns. -/

/-- The x86 API of a 16-bit format, as functions on its value type. -/
structure HalfApi (α : Type) where
  name : String
  fmt : Format
  raw : RawFmt
  ofB : BitVec 16 → α
  toB : α → BitVec 16
  addWith : RoundingMode → α → α → α × Flags
  add : α → α → α
  subWith : RoundingMode → α → α → α × Flags
  sub : α → α → α
  mulWith : RoundingMode → α → α → α × Flags
  mul : α → α → α
  divWith : RoundingMode → α → α → α × Flags
  div : α → α → α
  sqrtWith : RoundingMode → α → α × Flags
  sqrt : α → α
  fmaWith : RoundingMode → α → α → α → α × Flags
  fma : α → α → α → α
  minWith : α → α → α × Flags
  min : α → α → α
  maxWith : α → α → α × Flags
  max : α → α → α
  cmp : α → α → Spec.Cmp
  ucomi : α → α → Spec.Cmp × Flags
  comi : α → α → Spec.Cmp × Flags
  cmpRflags : α → α → UInt64
  eq : α → α → Bool
  lt : α → α → Bool
  le : α → α → Bool
  unordered : α → α → Bool
  ofInt32With : RoundingMode → Int32 → α × Flags
  ofInt32 : Int32 → α
  ofInt64With : RoundingMode → Int64 → α × Flags
  ofInt64 : Int64 → α
  ofUInt32With : RoundingMode → UInt32 → α × Flags
  ofUInt32 : UInt32 → α
  ofUInt64With : RoundingMode → UInt64 → α × Flags
  ofUInt64 : UInt64 → α
  toInt32? : α → Option Int32
  toInt64? : α → Option Int64
  toUInt32? : α → Option UInt32
  toUInt64? : α → Option UInt64
  defaultNaN : α
  toF32With : α → F32 × Flags
  toF32 : α → F32
  toF64With : α → F64 × Flags
  toF64 : α → F64
  ofF32With : RoundingMode → F32 → α × Flags
  ofF32 : F32 → α
  ofF64With : RoundingMode → F64 → α × Flags
  ofF64 : F64 → α

def f16Api : HalfApi IEEEFloat.F16 :=
  open X86Float.F16 in
  { name := "F16", fmt := fmt, raw := ⟨5, 11⟩, ofB := IEEEFloat.F16.ofBits, toB := IEEEFloat.F16.toBits,
    addWith, add, subWith, sub, mulWith, mul, divWith, div, sqrtWith, sqrt, fmaWith, fma,
    minWith, min, maxWith, max, cmp, ucomi, comi, cmpRflags, eq, lt, le, unordered,
    ofInt32With, ofInt32, ofInt64With, ofInt64, ofUInt32With, ofUInt32, ofUInt64With, ofUInt64,
    toInt32?, toInt64?, toUInt32?, toUInt64?, defaultNaN, toF32With, toF32, toF64With, toF64,
    ofF32With, ofF32, ofF64With, ofF64 }

def bf16Api : HalfApi IEEEFloat.BF16 :=
  open X86Float.BF16 in
  { name := "BF16", fmt := fmt, raw := ⟨8, 8⟩, ofB := IEEEFloat.BF16.ofBits, toB := IEEEFloat.BF16.toBits,
    addWith, add, subWith, sub, mulWith, mul, divWith, div, sqrtWith, sqrt, fmaWith, fma,
    minWith, min, maxWith, max, cmp, ucomi, comi, cmpRflags, eq, lt, le, unordered,
    ofInt32With, ofInt32, ofInt64With, ofInt64, ofUInt32With, ofUInt32, ofUInt64With, ofUInt64,
    toInt32?, toInt64?, toUInt32?, toUInt64?, defaultNaN, toF32With, toF32, toF64With, toF64,
    ofF32With, ofF32, ofF64With, ofF64 }

/-- The cases of a 16-bit format.  Operands are `Nat`: 16-bit patterns for
the format's own operands, 32- or 64-bit patterns for the others (`src`). -/
def halfCases {α : Type} (h : HalfApi α) : List (Case × List (Nat × Nat × Nat)) :=
  let f := h.fmt
  let x (n : Nat) : α := h.ofB (BitVec.ofNat 16 n)
  let b (n : Nat) : Bits f := BitVec.ofNat f.width n
  let sh (r : α × Flags) : String := showBF (h.toB r.1, r.2)
  -- the `With` form in every mode (bits and flags), and in round to nearest
  -- even also the plain projection's bits; `refR` is the same reading of `Ref`
  let both (r : α × Flags) (plain : α) (rm : RoundingMode) : String :=
    sh r ++ (if rm == .nearestEven then s!" {(h.toB plain).toNat}" else "")
  let refR {w : Nat} (rm : RoundingMode) (r : BitVec w × Flags) : String :=
    showBF r ++ (if rm == .nearestEven then s!" {r.1.toNat}" else "")
  let mk (name : String) (arity : Nat) (rounds : Bool) (api ref : RoundingMode → Nat → Nat → Nat → String) :
      Case := { name := s!"{h.name}.{name}", arity, src := .f32, rounds, api, ref }
  let c16 := (floatCorpus h.raw).map (·.toNat)
  let seed := Rng.deriveSeed 1 h.name
  let rand16 (k : Nat) (salt : String) : List Nat := Id.run do
    let mut g := Rng.ofSeed (Rng.deriveSeed seed salt)
    let mut out := #[]
    for _ in [0:k] do
      let (v, g') := g.next
      g := g'
      out := out.push (v.toNat % 2 ^ 16)
    return out.toList
  let un : List (Nat × Nat × Nat) := (c16 ++ rand16 300 "un").map (·, 0, 0)
  let bin : List (Nat × Nat × Nat) :=
    (c16.flatMap fun a => c16.map (a, ·, 0)) ++
      (List.zip (rand16 500 "b1") (rand16 500 "b2")).map fun (a, c) => (a, c, 0)
  let tern : List (Nat × Nat × Nat) :=
    (c16.flatMap fun a => [(a, 0x3C00, 0x8000), (0x3C00, a, 0x0001), (0x3555, 0x3555, a)]) ++
      (List.zip (rand16 500 "t1") (List.zip (rand16 500 "t2") (rand16 500 "t3"))).map
        fun (a, c, d) => (a, c, d)
  let i32s := (intCorpus 32).map (·.toNat)
  let i64s := (intCorpus 64).map (·.toNat)
  -- narrowing: each value of the format in the wider format `g`, the values
  -- of `g` next to it, and the midpoints of neighbouring finite values (ties):
  -- the exact rational midpoint, which `g` represents, encoded by `roundBits`
  let narrow (g : Format) : List Nat := c16.flatMap fun a =>
    let w (a : Nat) : Bits g := (Ref.convert x86Policy .nearestEven f g (b a)).1
    let mid : List Nat := match Bits.toRat? (f := f) (b a), Bits.toRat? (f := f) (b (a + 1)) with
      | some p, some q =>
        if a % 2 ^ 15 != 2 ^ 15 - 1 then [(IEEEFloat.roundBits g .nearestEven ((p + q) / 2)).1.toNat] else []
      | _, _ => []
    [(w a).toNat, (w a).toNat + 1, (w a).toNat - 1] ++ mid
  let c32 := (floatCorpus ⟨8, 24⟩).map (·.toNat) ++ narrow Format.binary32
  let c64 := (floatCorpus ⟨11, 53⟩).map (·.toNat) ++ narrow Format.binary64
  [ (mk "add" 2 true (fun rm a c _ => both (h.addWith rm (x a) (x c)) (h.add (x a) (x c)) rm)
      (fun rm a c _ => refR rm (Ref.add x86Policy f rm (b a) (b c))), bin),
    (mk "sub" 2 true (fun rm a c _ => both (h.subWith rm (x a) (x c)) (h.sub (x a) (x c)) rm)
      (fun rm a c _ => refR rm (Ref.sub x86Policy f rm (b a) (b c))), bin),
    (mk "mul" 2 true (fun rm a c _ => both (h.mulWith rm (x a) (x c)) (h.mul (x a) (x c)) rm)
      (fun rm a c _ => refR rm (Ref.mul x86Policy f rm (b a) (b c))), bin),
    (mk "div" 2 true (fun rm a c _ => both (h.divWith rm (x a) (x c)) (h.div (x a) (x c)) rm)
      (fun rm a c _ => refR rm (Ref.div x86Policy f rm (b a) (b c))), bin),
    (mk "sqrt" 1 true (fun rm a _ _ => both (h.sqrtWith rm (x a)) (h.sqrt (x a)) rm)
      (fun rm a _ _ => refR rm (Ref.sqrt x86Policy f rm (b a))), un),
    (mk "fma" 3 true (fun rm a c d => both (h.fmaWith rm (x a) (x c) (x d)) (h.fma (x a) (x c) (x d)) rm)
      (fun rm a c d => refR rm (Ref.fma x86Policy f rm (b a) (b c) (b d))), tern),
    (mk "min" 2 false (fun _ a c _ => let r := h.minWith (x a) (x c); showBF (h.toB (h.min (x a) (x c)), r.2) ++ " " ++ sh r)
      (fun _ a c _ => let r := refImpl.min f (b a) (b c); showBF r ++ " " ++ showBF r), bin),
    (mk "max" 2 false (fun _ a c _ => let r := h.maxWith (x a) (x c); showBF (h.toB (h.max (x a) (x c)), r.2) ++ " " ++ sh r)
      (fun _ a c _ => let r := refImpl.max f (b a) (b c); showBF r ++ " " ++ showBF r), bin),
    (mk "cmp" 2 false
      (fun _ a c _ =>
        s!"{reprStr (h.cmp (x a) (x c))} {showCF (h.ucomi (x a) (x c))} {showCF (h.comi (x a) (x c))} \
          {(h.cmpRflags (x a) (x c)).toNat} {h.eq (x a) (x c)} {h.lt (x a) (x c)} \
          {h.le (x a) (x c)} {h.unordered (x a) (x c)}")
      (fun _ a c _ =>
        let k := Ref.cmp f (b a) (b c)
        s!"{reprStr k} {showCF (refImpl.ucomi f (b a) (b c))} \
          {showCF (refImpl.comi f (b a) (b c))} {(X86Float.SSE.rflags k)} \
          {k == .eq} {k == .lt} {k == .lt || k == .eq} {k == .unordered}"), bin),
    (mk "ofInt32" 1 true
      (fun rm n _ _ => let v := Int32.ofBitVec (BitVec.ofNat 32 n)
        both (h.ofInt32With rm v) (h.ofInt32 v) rm ++ " " ++
        both (h.ofUInt32With rm (UInt32.ofNat n)) (h.ofUInt32 (UInt32.ofNat n)) rm)
      (fun rm n _ _ => refR rm (Ref.ofInt x86Policy f rm (BitVec.ofNat 32 n).toInt) ++ " " ++
        refR rm (Ref.ofInt x86Policy f rm (n % 2 ^ 32 : Nat))), i32s.map (·, 0, 0)),
    (mk "ofInt64" 1 true
      (fun rm n _ _ => let v := Int64.ofBitVec (BitVec.ofNat 64 n)
        both (h.ofInt64With rm v) (h.ofInt64 v) rm ++ " " ++
        both (h.ofUInt64With rm (UInt64.ofNat n)) (h.ofUInt64 (UInt64.ofNat n)) rm)
      (fun rm n _ _ => refR rm (Ref.ofInt x86Policy f rm (BitVec.ofNat 64 n).toInt) ++ " " ++
        refR rm (Ref.ofInt x86Policy f rm (n % 2 ^ 64 : Nat))), i64s.map (·, 0, 0)),
    (mk "toInt?" 1 false
      (fun _ a _ _ =>
        s!"{(h.toInt32? (x a)).map (·.toInt)} {(h.toInt64? (x a)).map (·.toInt)} \
          {(h.toUInt32? (x a)).map (·.toNat)} {(h.toUInt64? (x a)).map (·.toNat)}")
      (fun _ a _ _ =>
        s!"{Ref.toInt? f (-(2 ^ 31)) (2 ^ 31 - 1) (b a)} {Ref.toInt? f (-(2 ^ 63)) (2 ^ 63 - 1) (b a)} \
          {(Ref.toInt? f 0 (2 ^ 32 - 1) (b a)).map (·.toNat)} {(Ref.toInt? f 0 (2 ^ 64 - 1) (b a)).map (·.toNat)}"),
      un),
    (mk "widen" 1 false
      (fun _ a _ _ =>
        let r := h.toF32With (x a); let r' := h.toF64With (x a)
        s!"{(h.toF32 (x a)).toBits.toNat} {showBF (r.1.toBits, r.2)} {(h.toF64 (x a)).toBits.toNat} {showBF (r'.1.toBits, r'.2)}")
      (fun _ a _ _ =>
        let r := Ref.convert x86Policy .nearestEven f Format.binary32 (b a)
        let r' := Ref.convert x86Policy .nearestEven f Format.binary64 (b a)
        s!"{r.1.toNat} {showBF r} {r'.1.toNat} {showBF r'}"), un),
    (mk "ofF32" 1 true
      (fun rm a _ _ => let v := IEEEFloat.F32.ofBits (BitVec.ofNat 32 a); both (h.ofF32With rm v) (h.ofF32 v) rm)
      (fun rm a _ _ => refR rm (Ref.convert x86Policy rm Format.binary32 f (BitVec.ofNat 32 a))),
      c32.map (·, 0, 0)),
    (mk "ofF64" 1 true
      (fun rm a _ _ => let v := IEEEFloat.F64.ofBits (BitVec.ofNat 64 a); both (h.ofF64With rm v) (h.ofF64 v) rm)
      (fun rm a _ _ => refR rm (Ref.convert x86Policy rm Format.binary64 f (BitVec.ofNat 64 a))),
      c64.map (·, 0, 0)),
    -- the default NaN: `NaN.default`, and the result of `0 / 0` and `∞ - ∞`
    (mk "defaultNaN" 1 false
      (fun _ _ _ _ => s!"{(h.toB h.defaultNaN).toNat} {(h.toB h.defaultNaN).toNat} {(h.toB h.defaultNaN).toNat}")
      (fun _ _ _ _ =>
        let inf := (Ref.convert x86Policy .nearestEven Format.binary32 f 0x7F800000#32).1
        s!"{(X86Float.NaN.default f).toNat} {(Ref.div x86Policy f .nearestEven 0 0).1.toNat} \
          {(Ref.sub x86Policy f .nearestEven inf inf).1.toNat}"), [(0, 0, 0)]) ]

/-- The 16-bit cases in every mode.  Returns (checked, failures). -/
def checkHalf (quiet : Bool) (maxReport : Nat) : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  for (c, ins) in halfCases f16Api ++ halfCases bf16Api do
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
  return (checked, bad)


/-! ## MXCSR, outcomes, `EnvOps.fma` and the C view's evaluations -/

/-- The MXCSR environments of the outcome checks: the default, each
rounding control, FTZ and DAZ, every exception unmasked, and sticky flags
already set. -/
def envs : List Env :=
  [Env.default, Env.ofMXCSR 0x3F80, Env.ofMXCSR 0x5F80, Env.ofMXCSR 0x7F80, Env.ofMXCSR 0x9FC0,
   Env.ofMXCSR 0x0000, Env.ofMXCSR 0x1F3F, Env.ofMXCSR 0x1D80, Env.ofMXCSR 0x1B80]

/-- `(checked, failures)` of a list of named known answers. -/
def knownAnswers (what : String) (xs : List (String × Bool)) : IO (Nat × Nat) := do
  let mut bad := 0
  for (nm, ok) in xs do
    if !ok then bad := bad + 1; IO.println s!"FAIL {what}: {nm}"
  return (xs.length, bad)

def outcomeStr {α : Type} (sh : α → String) (o : Outcome α) : String :=
  s!"{(o.result?.map sh)} {(IEEEFloat.Flags.toNat o.raised)}"

/-- The MXCSR encoding and decoding, the outcome accessors, sticky-flag
accumulation, and the derived instances of `Env`, `Outcome` and
`RoundingControl`.  Returns (checked, failures). -/
def checkEnv : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  -- every 16-bit MXCSR value round-trips; the fields sit at their bits
  for m in [0:2 ^ 16] do
    let e := Env.ofMXCSR m
    checked := checked + 1
    let fieldsOk := e.toMXCSR % 2 ^ 6 == IEEEFloat.Flags.toNat e.flags &&
      e.toMXCSR / 2 ^ 13 % 4 == e.rc.toNat && e.rc.toNat == m / 2 ^ 13 % 4 &&
      e.rc == RoundingControl.ofBits (m / 2 ^ 13) && (e == Env.ofMXCSR e.toMXCSR)
    if e.toMXCSR != m || !fieldsOk then
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"FAIL MXCSR {toHex m}: {toHex e.toMXCSR}"
  -- each MXCSR field alone, against the literal word of the Intel SDM layout
  -- (IE DE ZE OE UE PE in bits 0-5, DAZ 6, IM DM ZM OM UM PM 7-12, RC 13-14, FTZ 15)
  let noFlags : Flags := ⟨false, false, false, false, false, false⟩
  let one (i : Nat) : Flags :=
    ⟨i == 0, i == 1, i == 2, i == 3, i == 4, i == 5⟩
  let base : Env := { rc := .nearest, ftz := false, daz := false, masks := noFlags, flags := noFlags }
  let layout : List (Nat × Env) :=
    [(0x0000, base), (0x0040, { base with daz := true }), (0x8000, { base with ftz := true }),
     (0x2000, { base with rc := .down }), (0x4000, { base with rc := .up }),
     (0x6000, { base with rc := .towardZero })] ++
    ([0, 1, 2, 3, 4, 5].map fun i => (2 ^ i, { base with flags := one i })) ++
    ([0, 1, 2, 3, 4, 5].map fun i => (2 ^ (7 + i), { base with masks := one i }))
  for (w, e) in layout do
    checked := checked + 1
    if Env.ofMXCSR w != e || e.toMXCSR != w then
      bad := bad + 1
      IO.println s!"FAIL MXCSR layout {toHex w}: decoded {toHex (Env.ofMXCSR w).toMXCSR}, encoded {toHex e.toMXCSR}"
  -- `Env.update` ORs an outcome's raised flags into the sticky flags (MXCSR bits 0-5)
  let mut accumulated := 0
  let xs : List (BitVec 64) := (floatCorpus ⟨11, 53⟩).map (·.toBitVec)
  for env in envs do
    for a in xs do
      for c in [0x3FF0000000000000#64, 0x0000000000000001#64, 0x7FF0000000000001#64, 0#64] do
        let o := EnvOps.div Format.binary64 env a c
        let o' := F64.divEnv env (F64.ofBits a) (F64.ofBits c)
        let e' := env.update o
        -- the raised flags, read off the constructor
        let fl := match o with | .ok _ fl => fl | .fault fl => fl
        let fl' := match o' with | .ok _ fl => fl | .fault fl => fl
        checked := checked + 1
        if e'.flags != env.flags then accumulated := accumulated + 1
        let ok := e'.toMXCSR == (env.toMXCSR ||| IEEEFloat.Flags.toNat fl) &&
          e'.flags == (env.flags ||| fl) &&
          o.raised == fl && o'.raised == fl' && fl == fl' && o.result? == o'.result?.map F64.toBits &&
          (match o with | .ok r _ => o.result? == some r | .fault _ => o.result?.isNone) &&
          (env.update o') == e'
        if !ok then
          bad := bad + 1
          if bad ≤ 5 then IO.println s!"FAIL Env.update {toHex env.toMXCSR} {a} {c}"
  checked := checked + 1
  if accumulated == 0 then
    bad := bad + 1; IO.println "FAIL Env.update: no case accumulated a new flag"
  -- `RoundingControl`: `toNat`, `ofBits` and decidable equality agree
  let rcs := [RoundingControl.nearest, .down, .up, .towardZero]
  for r in rcs do
    for r' in rcs do
      checked := checked + 1
      if (r == r') != (r.toNat == r'.toNat) || RoundingControl.ofBits r.toNat != r then bad := bad + 1
  let (c, f) ← knownAnswers "Env instances" [
    ("default Env", (default : Env) == Env.default && Env.default.toMXCSR == 0x1F80),
    ("default RoundingControl", (default : RoundingControl) == .nearest),
    ("Outcome ne", (Outcome.ok (1 : Nat) {}) != .fault {} && (Outcome.fault { invalid := true } : Outcome Nat) != .fault {}),
    ("Env ne", Env.ofMXCSR 0x1F80 != Env.ofMXCSR 0x1F81)]
  let reprs : List (String × String × String) := [
    ("default Outcome", outcomeStr toString (default : Outcome Nat), "none 0"),
    ("repr RoundingControl", (repr RoundingControl.towardZero).pretty 1000, "X86Float.RoundingControl.towardZero"),
    ("repr Env", (repr (Env.ofMXCSR 0x7FC1)).pretty 1000,
      "{ rc := X86Float.RoundingControl.towardZero, ftz := false, daz := true, masks := { invalid := true, denormal := true, divByZero := true, overflow := true, underflow := true, precision := true }, flags := { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false } }"),
    ("repr Outcome", (repr (Outcome.fault { overflow := true } : Outcome Nat)).pretty 1000,
      "X86Float.Outcome.fault { invalid := false, denormal := false, divByZero := false, overflow := true, underflow := false, precision := false }"),
    ("repr CValue", (repr (ofCLiteral "1.5f")).pretty 1000,
      "Except.ok (X86Float.CValue.float (IEEEFloat.F32.ofBits 0x3fc00000#32) { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })"),
    ("repr CValue double", (repr (CValue.double (F64.ofBits 0x3FF0000000000000#64) {})).pretty 1000,
      "X86Float.CValue.double (IEEEFloat.F64.ofBits 0x3ff0000000000000#64) { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false }")]
  let mut rbad := 0
  for (nm, got, want) in reprs do
    if got != want then rbad := rbad + 1; IO.println s!"FAIL {nm}: {got}"
  return (checked + c + reprs.length, bad + f + rbad)

/-- `EnvOps.fma` (the specification, compiled) against `F32.fmaEnv` and
`F64.fmaEnv` (which run the fast implementation) in every environment of
`envs`, on corpus triples.  Returns (checked, failures). -/
def checkEnvFma : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let c64 := (floatCorpus ⟨11, 53⟩).map (·.toBitVec)
  let c32 := (floatCorpus ⟨8, 24⟩).map (·.toUInt32.toBitVec)
  let one64 := 0x3FF0000000000000#64
  let tiny64 := 0x0010000000000000#64
  let one32 := 0x3F800000#32
  let tiny32 := 0x00800000#32
  for env in envs do
    for a in c64 do
      for (x, y, z) in [(a, one64, tiny64), (tiny64, a, 0x8000000000000000#64), (one64, tiny64, a),
          (a, a, 0xBFF0000000000000#64)] do
        checked := checked + 1
        if EnvOps.fma Format.binary64 env x y z !=
            (F64.fmaEnv env (F64.ofBits x) (F64.ofBits y) (F64.ofBits z)).map F64.toBits then
          bad := bad + 1
          if bad ≤ 5 then IO.println s!"FAIL EnvOps.fma binary64 {toHex env.toMXCSR} {x} {y} {z}"
    for a in c32 do
      for (x, y, z) in [(a, one32, tiny32), (tiny32, a, 0x80000000#32), (one32, tiny32, a),
          (a, a, 0xBF800000#32)] do
        checked := checked + 1
        if EnvOps.fma Format.binary32 env x y z !=
            (F32.fmaEnv env (F32.ofBits x) (F32.ofBits y) (F32.ofBits z)).map F32.toBits then
          bad := bad + 1
          if bad ≤ 5 then IO.println s!"FAIL EnvOps.fma binary32 {toHex env.toMXCSR} {x} {y} {z}"
  return (checked, bad)

/-- A result C does not permit when the reference permits only one value or
only quiet NaNs: the x86 result with its low bit flipped, or `+0` for a
NaN result. -/
def wrong {w : Nat} (f : Format) (r : BitVec w) : BitVec w :=
  if Bits.isNaN (f := f) (BitVec.ofNat f.width r.toNat) then 0 else r ^^^ 1

/-- The C view's evaluations (`C.BinOp.eval`, `C.UnOp.eval`, `C.fmaEval`,
`C.convertEval`) against `C.Double`/`C.Single`, and the decidable
`…Permitted` predicates on the x86 result (permitted, by `x86_permitted`)
and on a wrong result (`wrong`: permitted only for a signalling-NaN operand
of an operation other than `-x` and `fabs`).  Returns (checked, failures). -/
def checkCView : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let fail (what : String) : IO Unit := IO.println s!"FAIL C view: {what}"
  let c64 : List IEEEFloat.F64 := (floatCorpus ⟨11, 53⟩).map fun x => ⟨x⟩
  let c32 : List IEEEFloat.F32 := (floatCorpus ⟨8, 24⟩).map fun x => ⟨x.toUInt32⟩
  let b64 := Format.binary64
  let b32 := Format.binary32
  let binOps : List (C.BinOp × (C.Double.T → C.Double.T → C.Double.T) × (C.Single.T → C.Single.T → C.Single.T)) :=
    [(.add, C.Double.add, C.Single.add), (.sub, C.Double.sub, C.Single.sub),
     (.mul, C.Double.mul, C.Single.mul), (.div, C.Double.div, C.Single.div),
     (.fmin, C.Double.fmin, C.Single.fmin), (.fmax, C.Double.fmax, C.Single.fmax)]
  let unOps : List (C.UnOp × (C.Double.T → C.Double.T) × (C.Single.T → C.Single.T)) :=
    [(.sqrt, C.Double.sqrt, C.Single.sqrt), (.neg, C.Double.neg, C.Single.neg),
     (.fabs, C.Double.fabs, C.Single.fabs)]
  for (op, dop, sop) in binOps do
    for a in c64 do
      for b in c64 do
        let r := dop a b
        let snan := a.isSNaN || b.isSNaN
        checked := checked + 1
        if C.BinOp.eval b64 op a.toBits b.toBits != r.toBits ||
            !decide (C.Double.BinPermitted op a b r) ||
            decide (C.Double.BinPermitted op a b (F64.ofBits (wrong b64 r.toBits))) != snan then
          bad := bad + 1; if bad ≤ 5 then fail s!"double {reprStr op} {a.bits} {b.bits}"
    for a in c32 do
      for b in c32 do
        let r := sop a b
        let snan := a.isSNaN || b.isSNaN
        checked := checked + 1
        if C.BinOp.eval b32 op a.toBits b.toBits != r.toBits ||
            !decide (C.Single.BinPermitted op a b r) ||
            decide (C.Single.BinPermitted op a b (F32.ofBits (wrong b32 r.toBits))) != snan then
          bad := bad + 1; if bad ≤ 5 then fail s!"float {reprStr op} {a.bits} {b.bits}"
  for (op, dop, sop) in unOps do
    let exact := op != .sqrt
    for a in c64 do
      let r := dop a
      checked := checked + 1
      if C.UnOp.eval b64 op a.toBits != r.toBits || !decide (C.Double.UnPermitted op a r) ||
          decide (C.Double.UnPermitted op a (F64.ofBits (if exact then r.toBits ^^^ 1 else wrong b64 r.toBits))) !=
            (a.isSNaN && !exact) then
        bad := bad + 1; if bad ≤ 5 then fail s!"double {reprStr op} {a.bits}"
    for a in c32 do
      let r := sop a
      checked := checked + 1
      if C.UnOp.eval b32 op a.toBits != r.toBits || !decide (C.Single.UnPermitted op a r) ||
          decide (C.Single.UnPermitted op a (F32.ofBits (if exact then r.toBits ^^^ 1 else wrong b32 r.toBits))) !=
            (a.isSNaN && !exact) then
        bad := bad + 1; if bad ≤ 5 then fail s!"float {reprStr op} {a.bits}"
  -- fma: each corpus value in each position, with `1`, the smallest normal and `-0`
  let t64 : List (C.Double.T × C.Double.T × C.Double.T) := c64.flatMap fun a =>
    let o : C.Double.T := ⟨0x3FF0000000000000⟩; let t : C.Double.T := ⟨0x0010000000000000⟩
    [(a, o, t), (t, a, ⟨0x8000000000000000⟩), (o, t, a), (a, a, a)]
  for (x, y, z) in t64 do
    let r := C.Double.fma x y z
    checked := checked + 1
    if C.fmaEval b64 x.toBits y.toBits z.toBits != r.toBits || !decide (C.Double.FmaPermitted x y z r) ||
        decide (C.Double.FmaPermitted x y z (F64.ofBits (wrong b64 r.toBits))) !=
          (x.isSNaN || y.isSNaN || z.isSNaN) then
      bad := bad + 1; if bad ≤ 5 then fail s!"double fma {x.bits} {y.bits} {z.bits}"
  let t32 : List (C.Single.T × C.Single.T × C.Single.T) := c32.flatMap fun a =>
    let o : C.Single.T := ⟨0x3F800000⟩; let t : C.Single.T := ⟨0x00800000⟩
    [(a, o, t), (t, a, ⟨0x80000000⟩), (o, t, a), (a, a, a)]
  for (x, y, z) in t32 do
    let r := C.Single.fma x y z
    checked := checked + 1
    if C.fmaEval b32 x.toBits y.toBits z.toBits != r.toBits || !decide (C.Single.FmaPermitted x y z r) ||
        decide (C.Single.FmaPermitted x y z (F32.ofBits (wrong b32 r.toBits))) !=
          (x.isSNaN || y.isSNaN || z.isSNaN) then
      bad := bad + 1; if bad ≤ 5 then fail s!"float fma {x.bits} {y.bits} {z.bits}"
  -- conversions between the two formats
  for a in c64 do
    let r := C.Double.toFloat a
    checked := checked + 1
    if C.convertEval b64 b32 a.toBits != r.toBits || !decide (C.Double.ToFloatPermitted a r) ||
        decide (C.Double.ToFloatPermitted a (F32.ofBits (wrong b32 r.toBits))) != a.isSNaN then
      bad := bad + 1; if bad ≤ 5 then fail s!"(float) {a.bits}"
  for a in c32 do
    let r := C.Single.toDouble a
    checked := checked + 1
    if C.convertEval b32 b64 a.toBits != r.toBits || !decide (C.Single.ToDoublePermitted a r) ||
        decide (C.Single.ToDoublePermitted a (F64.ofBits (wrong b64 r.toBits))) != a.isSNaN then
      bad := bad + 1; if bad ≤ 5 then fail s!"(double) {a.bits}"
  -- `NaN.invalid`: the default NaN with invalid, the result of `0 / 0` and `∞ - ∞`
  for f in [Format.binary16, Format.bfloat16, b32, b64] do
    checked := checked + 1
    let inf : Bits f := encode (Value.inf false)
    if X86Float.NaN.invalid f != (X86Float.NaN.default f, { invalid := true }) ||
        X86Float.NaN.invalid f != Ref.div x86Policy f .nearestEven 0 0 ||
        X86Float.NaN.invalid f != Ref.sub x86Policy f .nearestEven inf inf then
      bad := bad + 1; fail s!"NaN.invalid {reprStr f}"
  return (checked, bad)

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
  let (hc, hb) ← checkHalf quiet maxReport
  if !quiet || hb != 0 then
    IO.println s!"  compiled F16/BF16 API against Ref: {hc} checked, {hb} failures"
  let mut extra := (0, 0)
  for (nm, t) in [("MXCSR, Outcome and Env.update", checkEnv), ("EnvOps.fma against F32/F64.fmaEnv", checkEnvFma),
      ("C view evaluations and permitted results", checkCView)] do
    let (c, b) ← t
    if !quiet || b != 0 then IO.println s!"  api {nm}: {c} checked, {b} failures"
    extra := (extra.1 + c, extra.2 + b)
  return (checked + hc + extra.1, bad + hb + extra.2)

end HardwareFloatTest.ApiCheck
