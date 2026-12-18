/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Spec.Basic
public import IEEEFloat.Ref.Generic

open IEEEFloat

@[expose] public section

/-!
# The x87 reference implementation

Each operation of `X86Float/X87/Spec/Basic.lean` with every rounding done by the
generic reference implementation (`IEEEFloat/Ref/Generic.lean`) in exact
integer arithmetic: `Ref.convert` under `x87Policy` and `x87StorePolicy`,
`Ref.ofInt` and `Ref.toInt` under `x87Policy`, and `Ref.toIntRoundI?`.  The
decoding of the 80-bit encodings (`XBits.operand`), the status bit `C1`
and the sign-bit operations are those of the specification.

`X87.Ref.fld32_eq_spec` and the rest prove each operation equal to its
specification on every input.  The fast implementations
(`X86Float/X87/Fast*.lean`) are proved equal to these.
-/

namespace X86Float
namespace X87
namespace Ref

/-- `fldFrom` (`fld m32fp`, `fld m64fp`), in integer arithmetic. -/
def fldFrom (src : Format) (a : Bits src) : F80 × Status :=
  let r := IEEEFloat.Ref.convert x87Policy .nearestEven src fmt a
  (ofCanon r.1, { flags := r.2 })

def fld32 (a : BitVec 32) : F80 × Status := fldFrom Format.binary32 a
def fld64 (a : BitVec 64) : F80 × Status := fldFrom Format.binary64 a

/-! The operations that read an operand are defined for every format
(`fstToX`, `fistX`, `toIntRoundX?`) and specialized to `fmt`.  The kernel
cannot unfold a match on `XBits.operand x` at the concrete format (it starts
evaluating the field arithmetic of a symbolic `x`); stated for every format,
the facts below never ask it to. -/

/-- `fstTo` for an operand of any format. -/
def fstToX {f : Format} (dst : Format) (rm : RoundingMode) (x : XBits f) : Bits dst × Status :=
  match x.operand with
  | none => (NaN.default dst, { flags := { invalid := true } })
  | some (b, _) =>
    let r := IEEEFloat.Ref.convert x87StorePolicy rm f dst b
    (r.1, { flags := r.2, c1 := roundedUp (decode b).rat (decode r.1) r.2 })

/-- `fstTo` (`fst`/`fstp m32fp`, `m64fp`), in integer arithmetic. -/
def fstTo (dst : Format) (rm : RoundingMode) (x : F80) : Bits dst × Status := fstToX dst rm x

def fst32 (rm : RoundingMode) (x : F80) : BitVec 32 × Status := fstTo Format.binary32 rm x
def fst64 (rm : RoundingMode) (x : F80) : BitVec 64 × Status := fstTo Format.binary64 rm x

/-- `ofInt`, in integer arithmetic. -/
def ofInt (rm : RoundingMode) (n : Int) : F80 × Status :=
  let r := IEEEFloat.Ref.ofInt x87Policy fmt rm n
  (ofCanon r.1, { flags := r.2, c1 := roundedUp (n : Rat) (decode r.1) r.2 })

def fild (w : Nat) (n : BitVec w) : F80 × Status := ofInt .nearestEven n.toInt

/-- `fist` for an operand of any format. -/
def fistX {f : Format} (rm : RoundingMode) (w : Nat) (x : XBits f) : BitVec w × Status :=
  match x.operand with
  | none => (intIndefinite w, { flags := { invalid := true } })
  | some (b, _) =>
    let r := IEEEFloat.Ref.toInt x87Policy f rm true w b
    (r.1, { flags := r.2, c1 := roundedUpInt (decode b).rat r.1.toInt r.2 })

/-- `fist`/`fistp`, in integer arithmetic. -/
def fist (rm : RoundingMode) (w : Nat) (x : F80) : BitVec w × Status := fistX rm w x

def fisttp (w : Nat) (x : F80) : BitVec w × Status :=
  let r := fist .towardZero w x
  (r.1, { r.2 with c1 := false })

/-- `toIntRound?` for an operand of any format. -/
def toIntRoundX? {f : Format} (rm : RoundingMode) (lo hi : Int) (x : XBits f) : Option Int :=
  match x.operand with
  | none => none
  | some (b, _) => IEEEFloat.Ref.toIntRoundI? f rm lo hi b

/-- `toInt?`, in integer arithmetic. -/
def toInt? (lo hi : Int) (x : F80) : Option Int := toIntRoundX? .towardZero lo hi x

/-- `toIntRound?`, in integer arithmetic. -/
def toIntRound? (rm : RoundingMode) (lo hi : Int) (x : F80) : Option Int :=
  toIntRoundX? rm lo hi x

def toInt16? (x : F80) : Option Int16 := (toInt? (-2 ^ 15) (2 ^ 15 - 1) x).map Int.toInt16
def toInt32? (x : F80) : Option Int32 := (toInt? (-2 ^ 31) (2 ^ 31 - 1) x).map Int.toInt32
def toInt64? (x : F80) : Option Int64 := (toInt? (-2 ^ 63) (2 ^ 63 - 1) x).map Int.toInt64
def toUInt16? (x : F80) : Option UInt16 := (toInt? 0 (2 ^ 16 - 1) x).map (·.toNat.toUInt16)
def toUInt32? (x : F80) : Option UInt32 := (toInt? 0 (2 ^ 32 - 1) x).map (·.toNat.toUInt32)
def toUInt64? (x : F80) : Option UInt64 := (toInt? 0 (2 ^ 64 - 1) x).map (·.toNat.toUInt64)
def toInt128? (x : F80) : Option (BitVec 128) :=
  (toInt? (-2 ^ 127) (2 ^ 127 - 1) x).map (BitVec.ofInt 128)
def toUInt128? (x : F80) : Option (BitVec 128) :=
  (toInt? 0 (2 ^ 128 - 1) x).map (BitVec.ofInt 128)

def ofInt64 (n : Int64) : F80 := (ofInt .nearestEven n.toInt).1
def ofUInt64 (n : UInt64) : F80 := (ofInt .nearestEven n.toNat).1
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : F80 × Status := ofInt rm n.toInt
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : F80 × Status := ofInt rm n.toNat

/-! The classification and the sign-bit operations compute on the bits
already; their reference forms are the specification's. -/

def cls (x : F80) : XClass := x.cls
/-- The `fxam` class of an encoding class. -/
def fxamOf : XClass → FxamClass
  | .canonical .zero => .zero
  | .canonical .subnormal => .denormal
  | .canonical .normal => .normal
  | .canonical .infinite => .infinity
  | .canonical .qnan | .canonical .snan => .nan
  | .pseudoDenormal => .denormal
  | .unnormal | .pseudoInfinity | .pseudoNaN => .unsupported

def fxamClass (x : F80) : FxamClass := fxamOf x.cls
def fxam (x : F80) : FxamClass × Bool := (fxamClass x, x.sign)
def fchs (x : F80) : F80 × Status := (x.neg, {})
def fabs (x : F80) : F80 × Status := (x.abs, {})

/-! ## The operand cases -/

theorem fstToX_none {f : Format} (dst : Format) (rm : RoundingMode) (x : XBits f)
    (h : x.operand = none) :
    fstToX dst rm x = (NaN.default dst, { flags := { invalid := true } }) := by
  unfold fstToX; rw [h]
theorem fstToX_some {f : Format} (dst : Format) (rm : RoundingMode) (x : XBits f)
    (b : Bits f) (d : Bool) (h : x.operand = some (b, d)) :
    fstToX dst rm x =
      ((IEEEFloat.Ref.convert x87StorePolicy rm f dst b).1,
        { flags := (IEEEFloat.Ref.convert x87StorePolicy rm f dst b).2,
          c1 := roundedUp (decode b).rat (decode (IEEEFloat.Ref.convert x87StorePolicy rm f dst b).1)
            (IEEEFloat.Ref.convert x87StorePolicy rm f dst b).2 }) := by
  unfold fstToX; rw [h]
theorem fistX_none {f : Format} (rm : RoundingMode) (w : Nat) (x : XBits f)
    (h : x.operand = none) :
    fistX rm w x = (intIndefinite w, { flags := { invalid := true } }) := by
  unfold fistX; rw [h]
theorem fistX_some {f : Format} (rm : RoundingMode) (w : Nat) (x : XBits f)
    (b : Bits f) (d : Bool) (h : x.operand = some (b, d)) :
    fistX rm w x =
      ((IEEEFloat.Ref.toInt x87Policy f rm true w b).1,
        { flags := (IEEEFloat.Ref.toInt x87Policy f rm true w b).2,
          c1 := roundedUpInt (decode b).rat (IEEEFloat.Ref.toInt x87Policy f rm true w b).1.toInt
            (IEEEFloat.Ref.toInt x87Policy f rm true w b).2 }) := by
  unfold fistX; rw [h]
theorem toIntRoundX?_none {f : Format} (rm : RoundingMode) (lo hi : Int) (x : XBits f)
    (h : x.operand = none) : toIntRoundX? rm lo hi x = none := by
  unfold toIntRoundX?; rw [h]
theorem toIntRoundX?_some {f : Format} (rm : RoundingMode) (lo hi : Int) (x : XBits f)
    (b : Bits f) (d : Bool) (h : x.operand = some (b, d)) :
    toIntRoundX? rm lo hi x = IEEEFloat.Ref.toIntRoundI? f rm lo hi b := by
  unfold toIntRoundX?; rw [h]

/-! ## Equal to the specification -/

theorem fldFrom_eq_spec (src : Format) (a : Bits src) : fldFrom src a = X87.fldFrom src a := by
  unfold fldFrom X87.fldFrom; rw [IEEEFloat.Ref.convert_eq_spec]
theorem fld32_eq_spec (a : BitVec 32) : fld32 a = X87.fld32 a := fldFrom_eq_spec Format.binary32 a
theorem fld64_eq_spec (a : BitVec 64) : fld64 a = X87.fld64 a := fldFrom_eq_spec Format.binary64 a

theorem fstTo_fun (dst : Format) (rm : RoundingMode) : fstTo dst rm = X87.fstTo dst rm := by
  delta X87.fstTo
  funext x
  unfold fstTo
  rw [fstToX]
  generalize XBits.operand x = o
  cases o with
  | none => rfl
  | some p => obtain ⟨b, d⟩ := p; simp only [IEEEFloat.Ref.convert_eq_spec]
theorem fstTo_eq_spec (dst : Format) (rm : RoundingMode) (x : F80) : fstTo dst rm x = X87.fstTo dst rm x :=
  congrFun (fstTo_fun dst rm) x
theorem fst32_eq_spec (rm : RoundingMode) (x : F80) : fst32 rm x = X87.fst32 rm x := fstTo_eq_spec Format.binary32 rm x
theorem fst64_eq_spec (rm : RoundingMode) (x : F80) : fst64 rm x = X87.fst64 rm x := fstTo_eq_spec Format.binary64 rm x

theorem ofInt_eq_spec (rm : RoundingMode) (n : Int) : ofInt rm n = X87.ofInt rm n := by
  unfold ofInt X87.ofInt; rw [IEEEFloat.Ref.ofInt_eq_spec]
theorem fild_eq_spec (w : Nat) (n : BitVec w) : fild w n = X87.fild w n := by
  unfold fild X87.fild; rw [ofInt_eq_spec]

theorem fist_fun (rm : RoundingMode) (w : Nat) : fist rm w = X87.fist rm w := by
  delta X87.fist
  funext x
  unfold fist
  rw [fistX]
  generalize XBits.operand x = o
  cases o with
  | none => rfl
  | some p => obtain ⟨b, d⟩ := p; simp only [IEEEFloat.Ref.toInt_eq_spec]
theorem fist_eq_spec (rm : RoundingMode) (w : Nat) (x : F80) : fist rm w x = X87.fist rm w x :=
  congrFun (fist_fun rm w) x
theorem fisttp_eq_spec (w : Nat) (x : F80) : fisttp w x = X87.fisttp w x := by
  unfold fisttp X87.fisttp; rw [fist_eq_spec]

theorem toInt?_fun (lo hi : Int) : toInt? lo hi = X87.toInt? lo hi := by
  delta X87.toInt?
  funext x
  unfold toInt?
  rw [toIntRoundX?]
  generalize XBits.operand x = o
  cases o with
  | none => rfl
  | some p => obtain ⟨b, d⟩ := p; simp only [IEEEFloat.Ref.toIntRoundI?_eq, Spec.toIntRound?_towardZero]
theorem toInt?_eq_spec (lo hi : Int) (x : F80) : toInt? lo hi x = X87.toInt? lo hi x :=
  congrFun (toInt?_fun lo hi) x
theorem toIntRound?_fun (rm : RoundingMode) (lo hi : Int) : toIntRound? rm lo hi = X87.toIntRound? rm lo hi := by
  delta X87.toIntRound?
  funext x
  unfold toIntRound?
  rw [toIntRoundX?]
  generalize XBits.operand x = o
  cases o with
  | none => rfl
  | some p => obtain ⟨b, d⟩ := p; simp only [IEEEFloat.Ref.toIntRoundI?_eq]
theorem toIntRound?_eq_spec (rm : RoundingMode) (lo hi : Int) (x : F80) : toIntRound? rm lo hi x = X87.toIntRound? rm lo hi x :=
  congrFun (toIntRound?_fun rm lo hi) x

theorem toInt16?_eq_spec (x : F80) : toInt16? x = X87.toInt16? x := by
  unfold toInt16? X87.toInt16?; rw [toInt?_eq_spec]
theorem toInt32?_eq_spec (x : F80) : toInt32? x = X87.toInt32? x := by
  unfold toInt32? X87.toInt32?; rw [toInt?_eq_spec]
theorem toInt64?_eq_spec (x : F80) : toInt64? x = X87.toInt64? x := by
  unfold toInt64? X87.toInt64?; rw [toInt?_eq_spec]
theorem toUInt16?_eq_spec (x : F80) : toUInt16? x = X87.toUInt16? x := by
  unfold toUInt16? X87.toUInt16?; rw [toInt?_eq_spec]
theorem toUInt32?_eq_spec (x : F80) : toUInt32? x = X87.toUInt32? x := by
  unfold toUInt32? X87.toUInt32?; rw [toInt?_eq_spec]
theorem toUInt64?_eq_spec (x : F80) : toUInt64? x = X87.toUInt64? x := by
  unfold toUInt64? X87.toUInt64?; rw [toInt?_eq_spec]
theorem toInt128?_eq_spec (x : F80) : toInt128? x = X87.toInt128? x := by
  unfold toInt128? X87.toInt128?; rw [toInt?_eq_spec]
theorem toUInt128?_eq_spec (x : F80) : toUInt128? x = X87.toUInt128? x := by
  unfold toUInt128? X87.toUInt128?; rw [toInt?_eq_spec]

theorem ofInt64_eq_spec (n : Int64) : ofInt64 n = X87.ofInt64 n := by
  unfold ofInt64 X87.ofInt64; rw [ofInt_eq_spec]
theorem ofUInt64_eq_spec (n : UInt64) : ofUInt64 n = X87.ofUInt64 n := by
  unfold ofUInt64 X87.ofUInt64; rw [ofInt_eq_spec]
theorem ofInt128With_eq_spec (rm : RoundingMode) (n : BitVec 128) : ofInt128With rm n = X87.ofInt128With rm n :=
  ofInt_eq_spec rm _
theorem ofUInt128With_eq_spec (rm : RoundingMode) (n : BitVec 128) : ofUInt128With rm n = X87.ofUInt128With rm n :=
  ofInt_eq_spec rm _

theorem cls_eq_spec (x : F80) : cls x = X87.cls x := rfl
theorem fxamClass_fun : fxamClass = X87.fxamClass := by
  delta X87.fxamClass
  funext x
  unfold fxamClass
  generalize XBits.cls x = c
  cases c with
  | canonical c => cases c <;> rfl
  | _ => rfl
theorem fxamClass_eq_spec (x : F80) : fxamClass x = X87.fxamClass x := congrFun fxamClass_fun x
theorem fxam_eq_spec (x : F80) : fxam x = X87.fxam x := by
  unfold fxam X87.fxam; rw [fxamClass_eq_spec]
theorem fchs_eq_spec (x : F80) : fchs x = X87.fchs x := rfl
theorem fabs_eq_spec (x : F80) : fabs x = X87.fabs x := rfl

end Ref
end X87
end X86Float
