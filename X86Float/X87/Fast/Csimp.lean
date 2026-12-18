/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.API.Basic
public import X86Float.X87.Fast.Fma
public import X86Float.X87.Fast.Cmp
public import X86Float.X87.Fast.Store
public import X86Float.X87.Ref.Basic

open IEEEFloat

@[expose] public section

/-!
# `@[csimp]` hooks: the x87 API runs the fast implementations

Each theorem states that a public `X86Float.X87.Ext` function (defined as
the specification on `toBits`, `X86Float/X87/API.lean`) equals a function of
`X86Float.X87.Fast` on the two words; the compiler then uses the fast
version.  The proofs go through the `Fast.*_eq_ref` lemmas, which equate
the fast functions with the integer references `X87.Ref`, and the
`Ref.*_eq_spec` lemmas (or `Fast.*_eq_spec` directly).

A hook applies only to code compiled where it is visible.  The value forms
(`Ext.add`, `Ext.ofF32`, …) are compiled in `X86Float/X87/API.lean`, so each
has its own hook here, to a fast function of the same shape
(`Fast.Ext.add`).  `Ext.indefinite` is a constant and `Ext.toRat?` is not
on a hot path; they have none.
-/

namespace X86Float
namespace X87

/-! ## The fast functions in the API's shapes -/

namespace Fast
namespace Ext

open X86Float.X87.Fast

def isCanonical (x : X87.Ext) : Bool := jU x.sig == (beU x.se != 0)
def isUnsupported (x : X87.Ext) : Bool := (Fast.cls x).isUnsupported
def sign (x : X87.Ext) : Bool := sgnU x.se
def neg (x : X87.Ext) : X87.Ext := (Fast.fchs x).1
def abs (x : X87.Ext) : X87.Ext := (Fast.fabs x).1

def ofF32 (a : F32) : X87.Ext := (Fast.fld32 a).1
def ofF64 (a : F64) : X87.Ext := (Fast.fld64 a).1
def toF32 (x : X87.Ext) : F32 := (Fast.fst32 .nearestEven x).1
def toF64 (x : X87.Ext) : F64 := (Fast.fst64 .nearestEven x).1
def ofInt (n : Int) : X87.Ext := (Fast.ofInt .nearestEven n).1
def ofInt16 (n : Int16) : X87.Ext := (Fast.fild 16 n.toBitVec).1
def ofInt32 (n : Int32) : X87.Ext := (Fast.fild 32 n.toBitVec).1
def ofInt128 (n : BitVec 128) : X87.Ext := (Fast.ofInt128With .nearestEven n).1
def ofUInt128 (n : BitVec 128) : X87.Ext := (Fast.ofUInt128With .nearestEven n).1

def cvt16With (rm : RoundingMode) (x : X87.Ext) : Int16 × Status :=
  let r := Fast.fistW rm 16 x; (r.1.toUInt16.toInt16, r.2)
def cvt32With (rm : RoundingMode) (x : X87.Ext) : Int32 × Status :=
  let r := Fast.fistW rm 32 x; (r.1.toUInt32.toInt32, r.2)
def cvt64With (rm : RoundingMode) (x : X87.Ext) : Int64 × Status :=
  let r := Fast.fistW rm 64 x; (r.1.toInt64, r.2)
def cvt16 (x : X87.Ext) : Int16 := (Fast.fistW .nearestEven 16 x).1.toUInt16.toInt16
def cvt32 (x : X87.Ext) : Int32 := (Fast.fistW .nearestEven 32 x).1.toUInt32.toInt32
def cvt64 (x : X87.Ext) : Int64 := (Fast.fistW .nearestEven 64 x).1.toInt64
def cvtt16With (x : X87.Ext) : Int16 × Status :=
  let r := Fast.fisttpW 16 x; (r.1.toUInt16.toInt16, r.2)
def cvtt32With (x : X87.Ext) : Int32 × Status :=
  let r := Fast.fisttpW 32 x; (r.1.toUInt32.toInt32, r.2)
def cvtt64With (x : X87.Ext) : Int64 × Status := let r := Fast.fisttpW 64 x; (r.1.toInt64, r.2)
def cvtt16 (x : X87.Ext) : Int16 := (Fast.fisttpW 16 x).1.toUInt16.toInt16
def cvtt32 (x : X87.Ext) : Int32 := (Fast.fisttpW 32 x).1.toUInt32.toInt32
def cvtt64 (x : X87.Ext) : Int64 := (Fast.fisttpW 64 x).1.toInt64

def arithInt16With (op : ArithOp) (rm : RoundingMode) (x : X87.Ext) (n : Int16) : X87.Ext × Status :=
  Fast.arithInt op rm 16 x n.toBitVec
def arithInt32With (op : ArithOp) (rm : RoundingMode) (x : X87.Ext) (n : Int32) : X87.Ext × Status :=
  Fast.arithInt op rm 32 x n.toBitVec
def addWith (rm : RoundingMode) (x y : X87.Ext) : X87.Ext × Status := Fast.arithReg .add rm x y
def subWith (rm : RoundingMode) (x y : X87.Ext) : X87.Ext × Status := Fast.arithReg .sub rm x y
def mulWith (rm : RoundingMode) (x y : X87.Ext) : X87.Ext × Status := Fast.arithReg .mul rm x y
def divWith (rm : RoundingMode) (x y : X87.Ext) : X87.Ext × Status := Fast.arithReg .div rm x y
def add (x y : X87.Ext) : X87.Ext := (Fast.arithReg .add .nearestEven x y).1
def sub (x y : X87.Ext) : X87.Ext := (Fast.arithReg .sub .nearestEven x y).1
def mul (x y : X87.Ext) : X87.Ext := (Fast.arithReg .mul .nearestEven x y).1
def div (x y : X87.Ext) : X87.Ext := (Fast.arithReg .div .nearestEven x y).1
def sqrt (x : X87.Ext) : X87.Ext := (Fast.fsqrt .nearestEven x).1
def fma (x y z : X87.Ext) : X87.Ext := (Fast.fma .nearestEven x y z).1

end Ext
end Fast

namespace Ext

/-! ## Classification -/

@[csimp] theorem cls_eq_fast : @cls = @Fast.cls := by
  funext x; rw [Fast.cls_eq_ref, Ref.cls_eq_spec]; rfl
@[csimp] theorem fxamClass_eq_fast : @fxamClass = @Fast.fxamClass := by
  funext x; rw [Fast.fxamClass_eq_ref, Ref.fxamClass_eq_spec]; rfl
@[csimp] theorem fxam_eq_fast : @fxam = @Fast.fxam := by
  funext x; rw [Fast.fxam_eq_ref, Ref.fxam_eq_spec]; rfl
@[csimp] theorem isCanonical_eq_fast : @isCanonical = @Fast.Ext.isCanonical := by
  funext x
  rw [isCanonical, XBits.isCanonical, Fast.Ext.isCanonical, Fast.jU_eq, XBits.impliedJ,
    bne, bne, Fast.beU_beq]
  rfl
@[csimp] theorem isUnsupported_eq_fast : @isUnsupported = @Fast.Ext.isUnsupported := by
  funext x; rw [Fast.Ext.isUnsupported, Fast.cls_eq_ref, Ref.cls_eq_spec]; rfl
@[csimp] theorem sign_eq_fast : @sign = @Fast.Ext.sign := by
  funext x; rw [Fast.Ext.sign, Fast.sgnU_eq]; rfl
@[csimp] theorem neg_eq_fast : @neg = @Fast.Ext.neg := by
  funext x; rw [Fast.Ext.neg, Fast.fchs_eq_ref, Ref.fchs_eq_spec]; rfl
@[csimp] theorem abs_eq_fast : @abs = @Fast.Ext.abs := by
  funext x; rw [Fast.Ext.abs, Fast.fabs_eq_ref, Ref.fabs_eq_spec]; rfl

/-! ## Conversions -/

@[csimp] theorem ofF32With_eq_fast : @ofF32With = @Fast.fld32 := by
  funext a; rw [Fast.fld32_eq_ref, Ref.fld32_eq_spec]; rfl
@[csimp] theorem ofF64With_eq_fast : @ofF64With = @Fast.fld64 := by
  funext a; rw [Fast.fld64_eq_ref, Ref.fld64_eq_spec]; rfl
@[csimp] theorem toF32With_eq_fast : @toF32With = @Fast.fst32 := by
  funext rm x; rw [Fast.fst32_eq_ref, Ref.fst32_eq_spec]; rfl
@[csimp] theorem toF64With_eq_fast : @toF64With = @Fast.fst64 := by
  funext rm x; rw [Fast.fst64_eq_ref, Ref.fst64_eq_spec]; rfl
@[csimp] theorem ofF32_eq_fast : @ofF32 = @Fast.Ext.ofF32 := by
  funext a; simp only [ofF32, Fast.Ext.ofF32, ofF32With_eq_fast]
@[csimp] theorem ofF64_eq_fast : @ofF64 = @Fast.Ext.ofF64 := by
  funext a; simp only [ofF64, Fast.Ext.ofF64, ofF64With_eq_fast]
@[csimp] theorem toF32_eq_fast : @toF32 = @Fast.Ext.toF32 := by
  funext x; simp only [toF32, Fast.Ext.toF32, toF32With_eq_fast]
@[csimp] theorem toF64_eq_fast : @toF64 = @Fast.Ext.toF64 := by
  funext x; simp only [toF64, Fast.Ext.toF64, toF64With_eq_fast]

/-! ## Integers -/

@[csimp] theorem ofIntWith_eq_fast : @ofIntWith = @Fast.ofInt := by
  funext rm n; rw [Fast.ofInt_eq_ref, Ref.ofInt_eq_spec]; rfl
@[csimp] theorem ofInt_eq_fast : @ofInt = @Fast.Ext.ofInt := by
  funext n; simp only [ofInt, Fast.Ext.ofInt, ofIntWith_eq_fast]
@[csimp] theorem ofInt16_eq_fast : @ofInt16 = @Fast.Ext.ofInt16 := by
  funext n; rw [Fast.Ext.ofInt16, Fast.fild_eq_ref, Ref.fild_eq_spec]; rfl
@[csimp] theorem ofInt32_eq_fast : @ofInt32 = @Fast.Ext.ofInt32 := by
  funext n; rw [Fast.Ext.ofInt32, Fast.fild_eq_ref, Ref.fild_eq_spec]; rfl
@[csimp] theorem ofInt64_eq_fast : @ofInt64 = @Fast.ofInt64 := by
  funext n; rw [Fast.ofInt64_eq_ref, Ref.ofInt64_eq_spec]; rfl
@[csimp] theorem ofUInt64_eq_fast : @ofUInt64 = @Fast.ofUInt64 := by
  funext n; rw [Fast.ofUInt64_eq_ref, Ref.ofUInt64_eq_spec]; rfl
@[csimp] theorem ofInt128With_eq_fast : @ofInt128With = @Fast.ofInt128With := by
  funext rm n; rw [Fast.ofInt128With_eq_ref, Ref.ofInt128With_eq_spec]; rfl
@[csimp] theorem ofUInt128With_eq_fast : @ofUInt128With = @Fast.ofUInt128With := by
  funext rm n; rw [Fast.ofUInt128With_eq_ref, Ref.ofUInt128With_eq_spec]; rfl
@[csimp] theorem ofInt128_eq_fast : @ofInt128 = @Fast.Ext.ofInt128 := by
  funext n; simp only [ofInt128, Fast.Ext.ofInt128, ofInt128With_eq_fast]
@[csimp] theorem ofUInt128_eq_fast : @ofUInt128 = @Fast.Ext.ofUInt128 := by
  funext n; simp only [ofUInt128, Fast.Ext.ofUInt128, ofUInt128With_eq_fast]

/-- A signed store of a zero-extended word is the word's low bits. -/
private theorem Int16_ofW (u : UInt64) : Int16.ofBitVec (BitVec.ofNat 16 u.toNat) = u.toUInt16.toInt16 := by
  apply Int16.toBitVec_inj.1; simp only [Int16.toBitVec_ofBitVec]; apply BitVec.eq_of_toNat_eq; simp
private theorem Int32_ofW (u : UInt64) : Int32.ofBitVec (BitVec.ofNat 32 u.toNat) = u.toUInt32.toInt32 := by
  apply Int32.toBitVec_inj.1; simp only [Int32.toBitVec_ofBitVec]; apply BitVec.eq_of_toNat_eq; simp
private theorem Int64_ofW (u : UInt64) : Int64.ofBitVec (BitVec.ofNat 64 u.toNat) = u.toInt64 := by
  apply Int64.toBitVec_inj.1; simp

@[csimp] theorem cvt16With_eq_fast : @cvt16With = @Fast.Ext.cvt16With := by
  funext rm x
  rw [cvt16With, Fast.Ext.cvt16With, ← Ref.fist_eq_spec, ← Fast.fist_eq_ref,
    Fast.fist_eq_W rm 16 (by decide) (by decide), Int16_ofW]
@[csimp] theorem cvt32With_eq_fast : @cvt32With = @Fast.Ext.cvt32With := by
  funext rm x
  rw [cvt32With, Fast.Ext.cvt32With, ← Ref.fist_eq_spec, ← Fast.fist_eq_ref,
    Fast.fist_eq_W rm 32 (by decide) (by decide), Int32_ofW]
@[csimp] theorem cvt64With_eq_fast : @cvt64With = @Fast.Ext.cvt64With := by
  funext rm x
  rw [cvt64With, Fast.Ext.cvt64With, ← Ref.fist_eq_spec, ← Fast.fist_eq_ref,
    Fast.fist_eq_W rm 64 (by decide) (by decide), Int64_ofW]
@[csimp] theorem cvt16_eq_fast : @cvt16 = @Fast.Ext.cvt16 := by
  funext x
  rw [cvt16, cvt16With, Fast.Ext.cvt16, ← Ref.fist_eq_spec, ← Fast.fist_eq_ref,
    Fast.fist_eq_W .nearestEven 16 (by decide) (by decide), Int16_ofW]
@[csimp] theorem cvt32_eq_fast : @cvt32 = @Fast.Ext.cvt32 := by
  funext x
  rw [cvt32, cvt32With, Fast.Ext.cvt32, ← Ref.fist_eq_spec, ← Fast.fist_eq_ref,
    Fast.fist_eq_W .nearestEven 32 (by decide) (by decide), Int32_ofW]
@[csimp] theorem cvt64_eq_fast : @cvt64 = @Fast.Ext.cvt64 := by
  funext x
  rw [cvt64, cvt64With, Fast.Ext.cvt64, ← Ref.fist_eq_spec, ← Fast.fist_eq_ref,
    Fast.fist_eq_W .nearestEven 64 (by decide) (by decide), Int64_ofW]
@[csimp] theorem cvtt16With_eq_fast : @cvtt16With = @Fast.Ext.cvtt16With := by
  funext x
  rw [cvtt16With, Fast.Ext.cvtt16With, ← Ref.fisttp_eq_spec, ← Fast.fisttp_eq_ref,
    Fast.fisttp_eq_W 16 (by decide) (by decide), Int16_ofW]
@[csimp] theorem cvtt32With_eq_fast : @cvtt32With = @Fast.Ext.cvtt32With := by
  funext x
  rw [cvtt32With, Fast.Ext.cvtt32With, ← Ref.fisttp_eq_spec, ← Fast.fisttp_eq_ref,
    Fast.fisttp_eq_W 32 (by decide) (by decide), Int32_ofW]
@[csimp] theorem cvtt64With_eq_fast : @cvtt64With = @Fast.Ext.cvtt64With := by
  funext x
  rw [cvtt64With, Fast.Ext.cvtt64With, ← Ref.fisttp_eq_spec, ← Fast.fisttp_eq_ref,
    Fast.fisttp_eq_W 64 (by decide) (by decide), Int64_ofW]
@[csimp] theorem cvtt16_eq_fast : @cvtt16 = @Fast.Ext.cvtt16 := by
  funext x
  rw [cvtt16, cvtt16With, Fast.Ext.cvtt16, ← Ref.fisttp_eq_spec, ← Fast.fisttp_eq_ref,
    Fast.fisttp_eq_W 16 (by decide) (by decide), Int16_ofW]
@[csimp] theorem cvtt32_eq_fast : @cvtt32 = @Fast.Ext.cvtt32 := by
  funext x
  rw [cvtt32, cvtt32With, Fast.Ext.cvtt32, ← Ref.fisttp_eq_spec, ← Fast.fisttp_eq_ref,
    Fast.fisttp_eq_W 32 (by decide) (by decide), Int32_ofW]
@[csimp] theorem cvtt64_eq_fast : @cvtt64 = @Fast.Ext.cvtt64 := by
  funext x
  rw [cvtt64, cvtt64With, Fast.Ext.cvtt64, ← Ref.fisttp_eq_spec, ← Fast.fisttp_eq_ref,
    Fast.fisttp_eq_W 64 (by decide) (by decide), Int64_ofW]

@[csimp] theorem toInt16?_eq_fast : @toInt16? = @Fast.toInt16? := by
  funext x; rw [Fast.toInt16?_eq_ref, Ref.toInt16?_eq_spec]; rfl
@[csimp] theorem toInt32?_eq_fast : @toInt32? = @Fast.toInt32? := by
  funext x; rw [Fast.toInt32?_eq_ref, Ref.toInt32?_eq_spec]; rfl
@[csimp] theorem toInt64?_eq_fast : @toInt64? = @Fast.toInt64? := by
  funext x; rw [Fast.toInt64?_eq_ref, Ref.toInt64?_eq_spec]; rfl
@[csimp] theorem toUInt16?_eq_fast : @toUInt16? = @Fast.toUInt16? := by
  funext x; rw [Fast.toUInt16?_eq_ref, Ref.toUInt16?_eq_spec]; rfl
@[csimp] theorem toUInt32?_eq_fast : @toUInt32? = @Fast.toUInt32? := by
  funext x; rw [Fast.toUInt32?_eq_ref, Ref.toUInt32?_eq_spec]; rfl
@[csimp] theorem toUInt64?_eq_fast : @toUInt64? = @Fast.toUInt64? := by
  funext x; rw [Fast.toUInt64?_eq_ref, Ref.toUInt64?_eq_spec]; rfl
@[csimp] theorem toInt128?_eq_fast : @toInt128? = @Fast.toInt128? := by
  funext x; rw [Fast.toInt128?_eq_ref, Ref.toInt128?_eq_spec]; rfl
@[csimp] theorem toUInt128?_eq_fast : @toUInt128? = @Fast.toUInt128? := by
  funext x; rw [Fast.toUInt128?_eq_ref, Ref.toUInt128?_eq_spec]; rfl

/-! ## Arithmetic -/

@[csimp] theorem arithWith_eq_fast : @arithWith = @Fast.arithReg := by
  funext op rm x y; rw [Fast.arithReg_eq_spec]; rfl
@[csimp] theorem arithF32With_eq_fast : @arithF32With = @Fast.arithM32 := by
  funext op rm x m; rw [Fast.arithM32_eq_spec]; rfl
@[csimp] theorem arithF64With_eq_fast : @arithF64With = @Fast.arithM64 := by
  funext op rm x m; rw [Fast.arithM64_eq_spec]; rfl
@[csimp] theorem arithInt16With_eq_fast : @arithInt16With = @Fast.Ext.arithInt16With := by
  funext op rm x n; rw [Fast.Ext.arithInt16With, Fast.arithInt_eq_spec]; rfl
@[csimp] theorem arithInt32With_eq_fast : @arithInt32With = @Fast.Ext.arithInt32With := by
  funext op rm x n; rw [Fast.Ext.arithInt32With, Fast.arithInt_eq_spec]; rfl
@[csimp] theorem addWith_eq_fast : @addWith = @Fast.Ext.addWith := by
  funext rm x y; rw [Fast.Ext.addWith, Fast.arithReg_eq_spec]; rfl
@[csimp] theorem subWith_eq_fast : @subWith = @Fast.Ext.subWith := by
  funext rm x y; rw [Fast.Ext.subWith, Fast.arithReg_eq_spec]; rfl
@[csimp] theorem mulWith_eq_fast : @mulWith = @Fast.Ext.mulWith := by
  funext rm x y; rw [Fast.Ext.mulWith, Fast.arithReg_eq_spec]; rfl
@[csimp] theorem divWith_eq_fast : @divWith = @Fast.Ext.divWith := by
  funext rm x y; rw [Fast.Ext.divWith, Fast.arithReg_eq_spec]; rfl
@[csimp] theorem add_eq_fast : @add = @Fast.Ext.add := by
  funext x y; rw [Fast.Ext.add, Fast.arithReg_eq_spec]; rfl
@[csimp] theorem sub_eq_fast : @sub = @Fast.Ext.sub := by
  funext x y; rw [Fast.Ext.sub, Fast.arithReg_eq_spec]; rfl
@[csimp] theorem mul_eq_fast : @mul = @Fast.Ext.mul := by
  funext x y; rw [Fast.Ext.mul, Fast.arithReg_eq_spec]; rfl
@[csimp] theorem div_eq_fast : @div = @Fast.Ext.div := by
  funext x y; rw [Fast.Ext.div, Fast.arithReg_eq_spec]; rfl
@[csimp] theorem sqrtWith_eq_fast : @sqrtWith = @Fast.fsqrt := by
  funext rm x; rw [Fast.fsqrt_eq_spec]; rfl
@[csimp] theorem sqrt_eq_fast : @sqrt = @Fast.Ext.sqrt := by
  funext x; rw [Fast.Ext.sqrt, Fast.fsqrt_eq_spec]; rfl
@[csimp] theorem fmaWith_eq_fast : @fmaWith = @Fast.fma := by
  funext rm x y z; rw [Fast.fma_eq_spec]; rfl
@[csimp] theorem fma_eq_fast : @fma = @Fast.Ext.fma := by
  funext x y z; rw [Fast.Ext.fma, Fast.fma_eq_spec]; rfl

/-! ## Comparisons -/

@[csimp] theorem fcom_eq_fast : @fcom = @Fast.fcom := by
  funext x y; rw [Fast.fcom_eq_spec]; rfl
@[csimp] theorem fucom_eq_fast : @fucom = @Fast.fucom := by
  funext x y; rw [Fast.fucom_eq_spec]; rfl
@[csimp] theorem fcomi_eq_fast : @fcomi = @Fast.fcomi := by
  funext x y; rw [Fast.fcomi_eq_spec]; rfl
@[csimp] theorem fucomi_eq_fast : @fucomi = @Fast.fucomi := by
  funext x y; rw [Fast.fucomi_eq_spec]; rfl
@[csimp] theorem ftst_eq_fast : @ftst = @Fast.ftst := by
  funext x; rw [Fast.ftst_eq_spec]; rfl
@[csimp] theorem fcomF32_eq_fast : @fcomF32 = @Fast.fcomM32 := by
  funext x m; rw [Fast.fcomM32_eq_spec]; rfl
@[csimp] theorem fcomF64_eq_fast : @fcomF64 = @Fast.fcomM64 := by
  funext x m; rw [Fast.fcomM64_eq_spec]; rfl
@[csimp] theorem cmpPredWith_eq_fast : @cmpPredWith = @Fast.cmpPredWith := by
  funext s p x y; rw [Fast.cmpPredWith_eq_spec]; rfl
@[csimp] theorem cmpPred_eq_fast : @cmpPred = @Fast.cmpPred := by
  funext p x y; rw [Fast.cmpPred_eq_spec]; rfl

end Ext
end X87
end X86Float
