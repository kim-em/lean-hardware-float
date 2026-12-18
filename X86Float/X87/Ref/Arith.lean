/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Spec.Arith
public import IEEEFloat.Ref.Generic

open IEEEFloat

@[expose] public section

/-!
# The x87 reference implementation: arithmetic and comparisons

Each operation of `X86Float/X87/Spec/Arith.lean`, defined for the explicit
integer-bit encoding of every format (`XBits f`, operands
`Option (Bits f × Bool)`) with every rounding done by the generic reference
implementation (`IEEEFloat/Ref/Generic.lean`) in exact integer arithmetic:
`Ref.add`, `Ref.sub`, `Ref.mul`, `Ref.div`, `Ref.sqrt`, `Ref.fma`,
`Ref.convert` and `Ref.ofInt` under `x87Policy`.  The comparisons compute on
the classification only, so their reference form is the specification's
`Spec.compare`.  The generic forms (`addX`, `arithRegX`, `fcomX`, …) are
what the tiny exhaustive tests run; the instances at `Format.x87` (`add`,
`arithReg`, `fcom`, …) are proved equal to the specification on every
input (`add_eq_spec`, `arithReg_eq_spec`, `fcom_eq_spec` and the rest).

As in `X86Float/X87/Ref/Basic.lean`, the operations that read an 80-bit register
are stated for every format, so that no proof asks the kernel to unfold a
match on `XBits.operand x` at the concrete format.
-/

namespace X86Float
namespace X87
namespace Ref

variable {f : Format}

/-! ## x87 NaN processing returns nothing without a NaN operand -/

theorem propagate_none {ops : List (Bits f)} (h : X87.propagate ops = none) :
    ops.any Bits.isNaN = false := by
  unfold X87.propagate at h
  split at h
  · rename_i hf
    rw [List.filter_eq_nil_iff] at hf
    rw [List.any_eq_false]
    intro a ha
    exact hf a ha
  · cases h

theorem x87_nan2_none (a b : Bits f) (h : x87Policy.nan.nan2 a b = none) : b.isNaN = false := by
  have := propagate_none (ops := [a, b]) h
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at this
  exact this.2

theorem x87_nan1_none (a : Bits f) (h : x87Policy.nan.nan1 a = none) : a.isNaN = false := by
  have := propagate_none (ops := [a]) h
  simp only [List.any_cons, List.any_nil, Bool.or_false] at this
  exact this

/-! ## Generic forms -/

/-- `markDE` for every format. -/
def markDEX (marked : Bool) (ops : List (Bits f)) (fl : Flags) : Flags :=
  if marked && !(ops.any Bits.isNaN) && !fl.invalid && !fl.divByZero then
    { fl with denormal := true }
  else fl

/-- `unsupportedResult` for every format: the default NaN with invalid. -/
def unsupportedX (f : Format) : XBits f × Status :=
  (XBits.ofCanon (NaN.default f), { flags := { invalid := true } })

/-- `arith2` for every format. -/
def arith2X (op : Bits f → Bits f → Bits f × Flags) (exact : Rat → Rat → Rat)
    (x y : Option (Bits f × Bool)) : XBits f × Status :=
  match x, y with
  | some (a, da), some (b, db) =>
    let r := op a b
    let fl := markDEX (da || db) [a, b] r.2
    let c1 := roundedUp (exact (decode a).rat (decode b).rat) (decode r.1) fl
    (XBits.ofCanon r.1, { flags := fl, c1 := c1 })
  | _, _ => unsupportedX f

/-- `add`, in integer arithmetic, for every format. -/
def addX (rm : RoundingMode) (x y : Option (Bits f × Bool)) : XBits f × Status :=
  arith2X (IEEEFloat.Ref.add x87Policy f rm) (· + ·) x y

def subX (rm : RoundingMode) (x y : Option (Bits f × Bool)) : XBits f × Status :=
  arith2X (IEEEFloat.Ref.sub x87Policy f rm) (· - ·) x y

def mulX (rm : RoundingMode) (x y : Option (Bits f × Bool)) : XBits f × Status :=
  arith2X (IEEEFloat.Ref.mul x87Policy f rm) (· * ·) x y

def divX (rm : RoundingMode) (x y : Option (Bits f × Bool)) : XBits f × Status :=
  arith2X (IEEEFloat.Ref.div x87Policy f rm) (· / ·) x y

/-- `sqrt`, in integer arithmetic, for every format. -/
def sqrtX (rm : RoundingMode) (x : Option (Bits f × Bool)) : XBits f × Status :=
  match x with
  | some (a, d) =>
    let r := IEEEFloat.Ref.sqrt x87Policy f rm a
    let fl := markDEX d [a] r.2
    let c1 := fl.precision && decide ((decode a).rat < (decode r.1).rat * (decode r.1).rat)
    (XBits.ofCanon r.1, { flags := fl, c1 := c1 })
  | none => unsupportedX f

/-- `fma` on three operands, in integer arithmetic, for every format. -/
def fmaOpX (rm : RoundingMode) (x y z : Option (Bits f × Bool)) : XBits f × Status :=
  match x, y, z with
  | some (a, da), some (b, db), some (c, dc) =>
    let r := IEEEFloat.Ref.fma x87Policy f rm a b c
    let fl := markDEX (da || db || dc) [a, b, c] r.2
    let c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat) (decode r.1) fl
    (XBits.ofCanon r.1, { flags := fl, c1 := c1 })
  | _, _, _ => unsupportedX f

/-- `fma` on three registers, for every format. -/
def fmaX (rm : RoundingMode) (x y z : XBits f) : XBits f × Status :=
  fmaOpX rm x.operand y.operand z.operand

/-- `arith` for every format. -/
def arithX (op : ArithOp) (rm : RoundingMode) (dst src : Option (Bits f × Bool)) :
    XBits f × Status :=
  match op with
  | .add => addX rm dst src
  | .sub => subX rm dst src
  | .subr => subX rm src dst
  | .mul => mulX rm dst src
  | .div => divX rm dst src
  | .divr => divX rm src dst

/-- A register form, for every format. -/
def arithRegX (op : ArithOp) (rm : RoundingMode) (dst src : XBits f) : XBits f × Status :=
  arithX op rm dst.operand src.operand

/-- `widenMem`, in integer arithmetic, to every format. -/
def widenMemX (src : Format) (a : Bits src) : Bits f × Bool :=
  if a.isNaN then
    (Bits.ofFields a.sign f.maxBExp (a.frac * 2 ^ (f.fracBits - src.fracBits)), false)
  else ((IEEEFloat.Ref.convert x87Policy .nearestEven src f a).1, a.isSubnormal)

/-- A memory form with a floating-point operand of format `src`, for every
format. -/
def arithMemX (op : ArithOp) (rm : RoundingMode) (src : Format) (st0 : XBits f) (m : Bits src) :
    XBits f × Status :=
  arithX op rm st0.operand (some (widenMemX src m))

/-- `memInt`, in integer arithmetic, for every format. -/
def memIntX (f : Format) (w : Nat) (n : BitVec w) : Option (Bits f × Bool) :=
  some ((IEEEFloat.Ref.ofInt x87Policy f .nearestEven n.toInt).1, false)

/-- `fsqrt`, for every format. -/
def fsqrtX (rm : RoundingMode) (x : XBits f) : XBits f × Status := sqrtX rm x.operand

/-- `compare`, for every format (the specification's comparison). -/
def compareX (signaling : Bool) (x y : Option (Bits f × Bool)) : Spec.Cmp × Flags :=
  match x, y with
  | some (a, da), some (b, db) =>
    let r := Spec.compare x87Policy f signaling a b
    (r.1, markDEX (da || db) [a, b] r.2)
  | _, _ => (.unordered, { invalid := true })

def fcomX (st0 sti : XBits f) : CmpOutcome :=
  cmpOutcome cmpCodes (compareX true st0.operand sti.operand)

/-- `fcom m32fp`/`m64fp` with a memory operand of format `src`, for every
format. -/
def fcomMemX (src : Format) (st0 : XBits f) (m : Bits src) : CmpOutcome :=
  cmpOutcome cmpCodes (compareX true st0.operand (some (widenMemX src m)))

def fucomX (st0 sti : XBits f) : CmpOutcome :=
  cmpOutcome cmpCodes (compareX false st0.operand sti.operand)

def ftstX (st0 : XBits f) : CmpOutcome :=
  cmpOutcome cmpCodes (compareX true st0.operand (some (Spec.zero f false, false)))

def fcomiX (st0 sti : XBits f) : CmpOutcome :=
  cmpOutcomeI cmpCodes (compareX true st0.operand sti.operand)

def fucomiX (st0 sti : XBits f) : CmpOutcome :=
  cmpOutcomeI cmpCodes (compareX false st0.operand sti.operand)

def cmpPredWithX (signaling : Bool) (p : CmpPred) (x y : XBits f) : Bool × Flags :=
  let r := compareX (p.signals signaling) x.operand y.operand
  (p.holds r.1, r.2)

def cmpPredX (p : CmpPred) (x y : XBits f) : Bool := (cmpPredWithX false p x y).1

/-! ## At the x87 format -/

def add (rm : RoundingMode) (x y : Operand) : F80 × Status := addX rm x y
def sub (rm : RoundingMode) (x y : Operand) : F80 × Status := subX rm x y
def mul (rm : RoundingMode) (x y : Operand) : F80 × Status := mulX rm x y
def div (rm : RoundingMode) (x y : Operand) : F80 × Status := divX rm x y
def sqrt (rm : RoundingMode) (x : Operand) : F80 × Status := sqrtX rm x
def fma (rm : RoundingMode) (x y z : F80) : F80 × Status := fmaOpX rm (reg x) (reg y) (reg z)
def widenMem (src : Format) (a : Bits src) : Bits fmt × Bool := widenMemX src a
def mem32 (a : BitVec 32) : Operand := some (widenMem Format.binary32 a)
def mem64 (a : BitVec 64) : Operand := some (widenMem Format.binary64 a)
def memInt (w : Nat) (n : BitVec w) : Operand := memIntX fmt w n
def arith (op : ArithOp) (rm : RoundingMode) (dst src : Operand) : F80 × Status :=
  arithX op rm dst src
def arithReg (op : ArithOp) (rm : RoundingMode) (dst src : F80) : F80 × Status :=
  arithRegX op rm dst src
def arithM32 (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) : F80 × Status :=
  arith op rm st0.operand (mem32 m)
def arithM64 (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) : F80 × Status :=
  arith op rm st0.operand (mem64 m)
def arithInt (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    F80 × Status :=
  arith op rm st0.operand (memInt w n)
def fsqrt (rm : RoundingMode) (x : F80) : F80 × Status := fsqrtX rm x
def compare (signaling : Bool) (x y : Operand) : Spec.Cmp × Flags := compareX signaling x y
def fcom (st0 sti : F80) : CmpOutcome := fcomX st0 sti
def fcomM32 (st0 : F80) (m : BitVec 32) : CmpOutcome :=
  cmpOutcome cmpCodes (compare true st0.operand (mem32 m))
def fcomM64 (st0 : F80) (m : BitVec 64) : CmpOutcome :=
  cmpOutcome cmpCodes (compare true st0.operand (mem64 m))
def fucom (st0 sti : F80) : CmpOutcome := fucomX st0 sti
def ftst (st0 : F80) : CmpOutcome := ftstX st0
def fcomi (st0 sti : F80) : CmpOutcome := fcomiX st0 sti
def fucomi (st0 sti : F80) : CmpOutcome := fucomiX st0 sti
def cmpPredWith (signaling : Bool) (p : CmpPred) (x y : F80) : Bool × Flags :=
  cmpPredWithX signaling p x y
def cmpPred (p : CmpPred) (x y : F80) : Bool := cmpPredX p x y

/-! ## Equal to the specification -/

theorem markDEX_eq : markDEX (f := fmt) = X87.markDE := rfl

theorem add_fun (rm : RoundingMode) :
    IEEEFloat.Ref.add x87Policy fmt rm = IEEEFloat.Spec.add x87Policy fmt rm := by
  funext a b; exact IEEEFloat.Ref.add_eq_spec _ _ _ a b
theorem sub_fun (rm : RoundingMode) :
    IEEEFloat.Ref.sub x87Policy fmt rm = IEEEFloat.Spec.sub x87Policy fmt rm := by
  funext a b; exact IEEEFloat.Ref.sub_eq_spec _ _ _ a b
theorem mul_fun (rm : RoundingMode) :
    IEEEFloat.Ref.mul x87Policy fmt rm = IEEEFloat.Spec.mul x87Policy fmt rm := by
  funext a b; exact IEEEFloat.Ref.mul_eq_spec _ _ _ a b
theorem div_fun (rm : RoundingMode) :
    IEEEFloat.Ref.div x87Policy fmt rm = IEEEFloat.Spec.div x87Policy fmt rm := by
  funext a b; exact IEEEFloat.Ref.div_eq_spec _ _ _ x87_nan2_none a b
theorem sqrt_fun (rm : RoundingMode) :
    IEEEFloat.Ref.sqrt x87Policy fmt rm = IEEEFloat.Spec.sqrt x87Policy fmt rm := by
  funext a; exact IEEEFloat.Ref.sqrt_eq_spec _ _ _ x87_nan1_none a
theorem fma_fun (rm : RoundingMode) :
    IEEEFloat.Ref.fma x87Policy fmt rm = IEEEFloat.Spec.fma x87Policy fmt rm := by
  funext a b c; exact IEEEFloat.Ref.fma_eq_spec _ _ _ a b c

theorem arith2X_eq_spec (op : Bits fmt → Bits fmt → Bits fmt × Flags) (exact : Rat → Rat → Rat)
    (x y : Operand) : arith2X op exact x y = X87.arith2 op exact x y := by
  rcases x with _ | ⟨a, da⟩ <;> rcases y with _ | ⟨b, db⟩ <;> rfl

theorem add_eq_spec (rm : RoundingMode) (x y : Operand) : add rm x y = X87.add rm x y := by
  unfold add addX X87.add; rw [add_fun]; exact arith2X_eq_spec _ _ x y
theorem sub_eq_spec (rm : RoundingMode) (x y : Operand) : sub rm x y = X87.sub rm x y := by
  unfold sub subX X87.sub; rw [sub_fun]; exact arith2X_eq_spec _ _ x y
theorem mul_eq_spec (rm : RoundingMode) (x y : Operand) : mul rm x y = X87.mul rm x y := by
  unfold mul mulX X87.mul; rw [mul_fun]; exact arith2X_eq_spec _ _ x y
theorem div_eq_spec (rm : RoundingMode) (x y : Operand) : div rm x y = X87.div rm x y := by
  unfold div divX X87.div; rw [div_fun]; exact arith2X_eq_spec _ _ x y

theorem sqrt_eq_spec (rm : RoundingMode) (x : Operand) : sqrt rm x = X87.sqrt rm x := by
  unfold sqrt sqrtX X87.sqrt; rw [sqrt_fun]
  rcases x with _ | ⟨a, d⟩ <;> rfl

/-- `X87.fma` as a function of its three operands, by definition and with
the same matcher (the kernel cannot unfold the match on `reg x` for a
variable `x`; see `X86Float/X87/Theory/Basic.lean`). -/
def fmaOp (rm : RoundingMode) (o1 o2 o3 : Operand) : F80 × Status :=
  X87.fma.match_1 (fun _ _ _ => F80 × Status) o1 o2 o3
    (fun a da b db c dc =>
      have r := IEEEFloat.Spec.fma x87Policy fmt rm a b c
      have fl := markDE (da || db || dc) [a, b, c] r.2
      have c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat) (decode r.1) fl
      (ofCanon r.1, { flags := fl, c1 := c1 }))
    (fun _ _ _ => unsupportedResult)

theorem fma_eq_fmaOp (rm : RoundingMode) (x y z : F80) :
    X87.fma rm x y z = fmaOp rm (reg x) (reg y) (reg z) := rfl

theorem fmaOpX_eq (rm : RoundingMode) (o1 o2 o3 : Operand) : fmaOpX rm o1 o2 o3 = fmaOp rm o1 o2 o3 := by
  unfold fmaOpX fmaOp
  rw [fma_fun]
  rcases o1 with _ | ⟨a, da⟩ <;> rcases o2 with _ | ⟨b, db⟩ <;> rcases o3 with _ | ⟨c, dc⟩ <;> rfl

theorem fma_eq_spec (rm : RoundingMode) (x y z : F80) : fma rm x y z = X87.fma rm x y z := by
  unfold fma; rw [fma_eq_fmaOp, fmaOpX_eq]

theorem arith_eq_spec (op : ArithOp) (rm : RoundingMode) (dst src : Operand) :
    arith op rm dst src = X87.arith op rm dst src := by
  cases op
  · exact add_eq_spec rm dst src
  · exact sub_eq_spec rm dst src
  · exact sub_eq_spec rm src dst
  · exact mul_eq_spec rm dst src
  · exact div_eq_spec rm dst src
  · exact div_eq_spec rm src dst

theorem arithReg_eq_spec (op : ArithOp) (rm : RoundingMode) (dst src : F80) :
    arithReg op rm dst src = X87.arithReg op rm dst src :=
  arith_eq_spec op rm dst.operand src.operand

theorem widenMem_eq_spec (src : Format) (a : Bits src) : widenMem src a = X87.widenMem src a := by
  unfold widenMem widenMemX X87.widenMem; rw [IEEEFloat.Ref.convert_eq_spec]

theorem mem32_eq_spec (a : BitVec 32) : mem32 a = X87.mem32 a := by
  unfold mem32 X87.mem32; rw [widenMem_eq_spec Format.binary32 a]
theorem mem64_eq_spec (a : BitVec 64) : mem64 a = X87.mem64 a := by
  unfold mem64 X87.mem64; rw [widenMem_eq_spec Format.binary64 a]
theorem memInt_eq_spec (w : Nat) (n : BitVec w) : memInt w n = X87.memInt w n := by
  unfold memInt memIntX X87.memInt; rw [IEEEFloat.Ref.ofInt_eq_spec]

theorem arithM32_eq_spec (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    arithM32 op rm st0 m = X87.arithM32 op rm st0 m := by
  unfold arithM32 X87.arithM32; rw [mem32_eq_spec]; exact arith_eq_spec op rm _ _
theorem arithM64_eq_spec (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    arithM64 op rm st0 m = X87.arithM64 op rm st0 m := by
  unfold arithM64 X87.arithM64; rw [mem64_eq_spec]; exact arith_eq_spec op rm _ _
theorem arithInt_eq_spec (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    arithInt op rm w st0 n = X87.arithInt op rm w st0 n := by
  unfold arithInt X87.arithInt; rw [memInt_eq_spec]; exact arith_eq_spec op rm _ _

theorem fsqrt_eq_spec (rm : RoundingMode) (x : F80) : fsqrt rm x = X87.fsqrt rm x :=
  sqrt_eq_spec rm x.operand

theorem compare_eq_spec (signaling : Bool) (x y : Operand) :
    compare signaling x y = X87.compare signaling x y := by
  rcases x with _ | ⟨a, da⟩ <;> rcases y with _ | ⟨b, db⟩ <;> rfl

theorem fcom_eq_spec (st0 sti : F80) : fcom st0 sti = X87.fcom st0 sti := by
  unfold fcom fcomX X87.fcom; rw [← compare_eq_spec]; rfl
theorem fcomM32_eq_spec (st0 : F80) (m : BitVec 32) : fcomM32 st0 m = X87.fcomM32 st0 m := by
  unfold fcomM32 X87.fcomM32; rw [mem32_eq_spec, compare_eq_spec]; rfl
theorem fcomM64_eq_spec (st0 : F80) (m : BitVec 64) : fcomM64 st0 m = X87.fcomM64 st0 m := by
  unfold fcomM64 X87.fcomM64; rw [mem64_eq_spec, compare_eq_spec]; rfl
theorem fucom_eq_spec (st0 sti : F80) : fucom st0 sti = X87.fucom st0 sti := by
  unfold fucom fucomX X87.fucom; rw [← compare_eq_spec]; rfl
theorem ftst_eq_spec (st0 : F80) : ftst st0 = X87.ftst st0 := by
  unfold ftst ftstX X87.ftst; rw [← compare_eq_spec]; rfl
theorem fcomi_eq_spec (st0 sti : F80) : fcomi st0 sti = X87.fcomi st0 sti := by
  unfold fcomi fcomiX X87.fcomi; rw [← compare_eq_spec]; rfl
theorem fucomi_eq_spec (st0 sti : F80) : fucomi st0 sti = X87.fucomi st0 sti := by
  unfold fucomi fucomiX X87.fucomi; rw [← compare_eq_spec]; rfl
theorem cmpPredWith_eq_spec (signaling : Bool) (p : CmpPred) (x y : F80) :
    cmpPredWith signaling p x y = X87.cmpPredWith signaling p x y := by
  unfold cmpPredWith cmpPredWithX X87.cmpPredWith; rw [← compare_eq_spec]; rfl
theorem cmpPred_eq_spec (p : CmpPred) (x y : F80) : cmpPred p x y = X87.cmpPred p x y := by
  unfold cmpPred cmpPredX X87.cmpPred; rw [← cmpPredWith_eq_spec]; rfl

end Ref
end X87
end X86Float
