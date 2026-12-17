/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Arith

open IEEEFloat

@[expose] public section

/-!
# x87 precision control

The seven instructions that precision control affects (`fadd`, `fsub`,
`fsubr`, `fmul`, `fdiv`, `fdivr`, `fsqrt`, with their memory forms; Intel
SDM Vol. 1 §8.1.5.2) at precision control single, double or extended.

* **The rounding.**  A finite result is `round` at the format
  `⟨15, p⟩` (`Precision.fmt`), with `p` = 24, 53 or 64: the precision is
  `p` bits, the exponent range is the extended one (`emin = −16382`), and
  below `2^emin` the quantum is fixed at `2^(emin − p + 1)`.  The rounded
  value is then written in the 80-bit encoding (`widenValue`, exact).  This
  is what both test machines do (tests/hw/x87/observations/note-3a-pc.txt,
  candidate A, 5828/5828 tiny cases at each of `PC = 00` and `10`).
* **Flags and `C1`** come from that rounding: overflow when the `p`-bit
  rounding with unbounded exponent reaches `2^16384` (the masked result is
  infinity or the largest `p`-bit value, by direction), underflow for a
  tiny inexact result with tininess after rounding at `p` bits, precision
  when inexact, and `C1` when inexact and rounded up in magnitude.
* **Everything else is the extended operation's**: NaN results (`x87Policy`),
  infinities, invalid operations, divide-by-zero, exact zeros and the
  denormal-operand flag do not depend on `PC`.
* At `.extended` every operation is the extended-precision operation
  (`addPC_extended` …), so its theorems and fast paths apply unchanged.

The square root at single and double cannot reuse `Spec.sqrtPos`, whose
nearest rule assumes that no exact tie occurs: at 24 or 53 bits the square
root of a 64-bit value can be exactly a midpoint.  `sqrtChooseTie` breaks
such a tie to even.
-/

namespace X86Float
namespace X87

/-- The three specified settings of the precision-control field (the
reserved `PC = 01` is not specified). -/
inductive Precision where
  | single | double | extended
deriving DecidableEq, Repr, Inhabited

/-- The precision `p` of a setting, in bits. -/
def Precision.bits : Precision → Nat
  | .single => 24
  | .double => 53
  | .extended => 64

/-- The rounding format of a setting: `⟨15, p⟩`, the extended exponent
range at `p` bits. -/
def Precision.fmt (pc : Precision) : Format := ⟨15, pc.bits⟩

theorem Precision.fmt_extended : Precision.extended.fmt = X87.fmt := rfl

theorem Precision.fmt_wf (pc : Precision) : pc.fmt.WF := by
  cases pc <;> decide

theorem Precision.bits_le (pc : Precision) : pc.bits ≤ 64 := by cases pc <;> decide

/-- A value of `pc.fmt` as a value of the x87 format: the same sign and
biased exponent, the fraction shifted to the top.  It has the same rational
value (`widenValue_rat`). -/
def widenValue (pc : Precision) : Value pc.fmt → Value fmt
  | .finite s be m => .finite s be (m * 2 ^ (64 - pc.bits))
  | .inf s => .inf s
  | .nan s m => .nan s (m * 2 ^ (64 - pc.bits))

theorem widenValue_extended (v : Value Precision.extended.fmt) : widenValue .extended v = v := by
  cases v <;> simp [widenValue, Precision.bits] <;> rfl

/-- Round `q` under precision control `pc` in mode `rm`: `round` at
`pc.fmt`, written in the x87 encoding. -/
def pcRoundBits (pc : Precision) (rm : RoundingMode) (q : Rat) : Bits fmt × Flags :=
  let r := round pc.fmt rm q
  (encode (widenValue pc r.1), r.2)

/-- A finite result under precision control: `q` rounded, with sign `zs`
if it is an exact zero (as `Policy.finite`). -/
def pcFinite (pc : Precision) (rm : RoundingMode) (q : Rat) (zs : Bool) : Bits fmt × Flags :=
  if q = 0 then (encode (Value.zero zs), {}) else pcRoundBits pc rm q

theorem pcFinite_extended : pcFinite .extended = x87Policy.finite fmt := by
  funext rm q zs
  unfold pcFinite pcRoundBits Policy.finite Policy.roundBits Policy.round
  simp only [widenValue_extended]
  rfl

/-! ## The operations on encodings

Each is the generic operation of `IEEEFloat.Spec.Generic` at `x87Policy`
and `Format.x87`, written out, with the rounding of a finite result
replaced by `pcFinite`. -/

/-- `a + b` rounded at `pc.fmt`: the generic operation written out, with
`pcFinite` for the rounding of a finite result. -/
def addBitsP (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) : Bits fmt × Flags :=
  x87Policy.unpack2 a b fun a b =>
  match x87Policy.nan.nan2 a b with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s == t then (Spec.inf fmt s, {}) else x87Policy.invalid fmt
    | .inf s, _ => (Spec.inf fmt s, x87Policy.denormalFlag fmt [b])
    | _, .inf t => (Spec.inf fmt t, x87Policy.denormalFlag fmt [a])
    | x, y =>
      let (r, fl) := pcFinite pc rm (x.rat + y.rat) (Spec.sumZeroSign fmt rm x y)
      (r, fl ||| x87Policy.denormalFlag fmt [a, b])

/-- `a − b` rounded at `pc.fmt`: the generic operation written out, with
`pcFinite` for the rounding of a finite result. -/
def subBitsP (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) : Bits fmt × Flags :=
  x87Policy.unpack2 a b fun a b =>
  match x87Policy.nan.nan2 a b with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s != t then (Spec.inf fmt s, {}) else x87Policy.invalid fmt
    | .inf s, _ => (Spec.inf fmt s, x87Policy.denormalFlag fmt [b])
    | _, .inf t => (Spec.inf fmt (!t), x87Policy.denormalFlag fmt [a])
    | x, y =>
      let y' : Value fmt := match y with | .finite s be m => .finite (!s) be m | v => v
      let (r, fl) := pcFinite pc rm (x.rat - y.rat) (Spec.sumZeroSign fmt rm x y')
      (r, fl ||| x87Policy.denormalFlag fmt [a, b])

/-- `a · b` rounded at `pc.fmt`: the generic operation written out, with
`pcFinite` for the rounding of a finite result. -/
def mulBitsP (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) : Bits fmt × Flags :=
  x87Policy.unpack2 a b fun a b =>
  match x87Policy.nan.nan2 a b with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, y => if y.isZero then x87Policy.invalid fmt else (Spec.inf fmt s, x87Policy.denormalFlag fmt [b])
    | x, .inf _ => if x.isZero then x87Policy.invalid fmt else (Spec.inf fmt s, x87Policy.denormalFlag fmt [a])
    | x, y =>
      let (r, fl) := pcFinite pc rm (x.rat * y.rat) s
      (r, fl ||| x87Policy.denormalFlag fmt [a, b])

/-- `a / b` rounded at `pc.fmt`: the generic operation written out, with
`pcFinite` for the rounding of a finite result. -/
def divBitsP (pc : Precision) (rm : RoundingMode) (a b : Bits fmt) : Bits fmt × Flags :=
  x87Policy.unpack2 a b fun a b =>
  match x87Policy.nan.nan2 a b with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, .inf _ => x87Policy.invalid fmt
    | .inf _, _ => (Spec.inf fmt s, x87Policy.denormalFlag fmt [b])
    | _, .inf _ => (Spec.zero fmt s, x87Policy.denormalFlag fmt [a])
    | x, y =>
      if y.isZero then
        if x.isZero then x87Policy.invalid fmt else (Spec.inf fmt s, { divByZero := true })
      else
        let (r, fl) := pcFinite pc rm (x.rat / y.rat) s
        (r, fl ||| x87Policy.denormalFlag fmt [a, b])

/-- The square-root candidates at quantum `2^Q` chosen by direction, with
an exact midpoint broken to the even candidate (nearest-even) or away from
zero (nearest-away).  Returns the chosen multiple of `2^Q` and whether it
is exact. -/
def sqrtChooseTie (rm : RoundingMode) (x : Rat) (Q : Int) : Rat × Bool :=
  let (lo, hi, m) := Spec.sqrtCandidates x Q
  let exact := lo * lo = x
  let mid := (lo + hi) / 2
  let r := if exact then lo else
    match rm with
    | .nearestEven =>
      if x < mid * mid then lo else if mid * mid < x then hi else if m % 2 = 0 then lo else hi
    | .nearestAway => if x < mid * mid then lo else hi
    | .towardZero | .down => lo
    | .up => hi
    | .odd => if m % 2 = 1 then lo else hi
  (r, exact)

/-- The square root of a finite positive `x` (the value of an x87
operand) under precision control: at `.extended` the 20c rounding
(`Policy.sqrtPosP`), otherwise the root rounded at `pc.fmt` with ties
handled (`sqrtChooseTie`), tininess after rounding. -/
def pcSqrtPos : Precision → RoundingMode → Rat → Bits fmt × Flags
  | .extended, rm, x => Spec.sqrtPosP x87Policy fmt rm x
  | pc, rm, x =>
    let E := Int.fdiv (floorLog2 x) 2
    let (r, exact) := sqrtChooseTie rm x (pc.fmt.quantumExp E)
    let tiny := decide ((sqrtChooseTie rm x (E - pc.fmt.fracBits)).1 < (2 : Rat) ^ pc.fmt.emin)
    ((pcRoundBits pc rm r).1, { precision := !exact, underflow := !exact && tiny })

/-- `√a` rounded at `pc.fmt` (the generic operation written out). -/
def sqrtBitsP (pc : Precision) (rm : RoundingMode) (a : Bits fmt) : Bits fmt × Flags :=
  x87Policy.unpack1 a fun a =>
  match x87Policy.nan.nan1 a with
  | some r => r
  | none =>
    match decode a with
    | .inf false => (Spec.inf fmt false, {})
    | .inf true => x87Policy.invalid fmt
    | x =>
      if x.isZero then (a, {})
      else if x.sign then x87Policy.invalid fmt
      else let (r, fl) := pcSqrtPos pc rm x.rat; (r, fl ||| x87Policy.denormalFlag fmt [a])

/-! The operations under precision control: at `.extended` the generic
operation itself (so that the extended-precision theorems and fast paths apply by
definition), at single and double the written-out form. -/

/-- `a + b` under precision control `pc`. -/
def addBitsPC (pc : Precision) (rm : RoundingMode) : Bits fmt → Bits fmt → Bits fmt × Flags :=
  match pc with
  | .extended => Spec.add x87Policy fmt rm
  | pc => addBitsP pc rm

/-- `a − b` under precision control `pc`. -/
def subBitsPC (pc : Precision) (rm : RoundingMode) : Bits fmt → Bits fmt → Bits fmt × Flags :=
  match pc with
  | .extended => Spec.sub x87Policy fmt rm
  | pc => subBitsP pc rm

/-- `a · b` under precision control `pc`. -/
def mulBitsPC (pc : Precision) (rm : RoundingMode) : Bits fmt → Bits fmt → Bits fmt × Flags :=
  match pc with
  | .extended => Spec.mul x87Policy fmt rm
  | pc => mulBitsP pc rm

/-- `a / b` under precision control `pc`. -/
def divBitsPC (pc : Precision) (rm : RoundingMode) : Bits fmt → Bits fmt → Bits fmt × Flags :=
  match pc with
  | .extended => Spec.div x87Policy fmt rm
  | pc => divBitsP pc rm

/-- `√a` under precision control `pc`. -/
def sqrtBitsPC (pc : Precision) (rm : RoundingMode) : Bits fmt → Bits fmt × Flags :=
  match pc with
  | .extended => Spec.sqrt x87Policy fmt rm
  | pc => sqrtBitsP pc rm

theorem addBitsPC_extended : addBitsPC .extended = Spec.add x87Policy fmt := rfl

theorem subBitsPC_extended : subBitsPC .extended = Spec.sub x87Policy fmt := rfl

theorem mulBitsPC_extended : mulBitsPC .extended = Spec.mul x87Policy fmt := rfl

theorem divBitsPC_extended : divBitsPC .extended = Spec.div x87Policy fmt := rfl

theorem sqrtBitsPC_extended : sqrtBitsPC .extended = Spec.sqrt x87Policy fmt := rfl

/-! ## The instructions -/

/-- `x + y` under precision control `pc` in mode `rm`. -/
def addPC (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  arith2 (addBitsPC pc rm) (· + ·) x y

/-- `x − y` under precision control `pc` in mode `rm`. -/
def subPC (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  arith2 (subBitsPC pc rm) (· - ·) x y

/-- `x · y` under precision control `pc` in mode `rm`. -/
def mulPC (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  arith2 (mulBitsPC pc rm) (· * ·) x y

/-- `x / y` under precision control `pc` in mode `rm`. -/
def divPC (pc : Precision) (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  arith2 (divBitsPC pc rm) (· / ·) x y

/-- `fsqrt` under precision control `pc` in mode `rm`. -/
def sqrtPC (pc : Precision) (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match x with
  | some (a, d) =>
    let r := sqrtBitsPC pc rm a
    let fl := markDE d [a] r.2
    let c1 := fl.precision && decide ((decode a).rat < (decode r.1).rat * (decode r.1).rat)
    (ofCanon r.1, { flags := fl, c1 := c1 })
  | none => unsupportedResult

/-- An arithmetic instruction on its destination and source operands under
precision control `pc` (`arith` at `.extended`). -/
def arithPC (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : Operand) : F80 × Status :=
  match op with
  | .add => addPC pc rm dst src
  | .sub => subPC pc rm dst src
  | .subr => subPC pc rm src dst
  | .mul => mulPC pc rm dst src
  | .div => divPC pc rm dst src
  | .divr => divPC pc rm src dst

/-- A register form under precision control (`arithReg`). -/
def arithRegPC (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : F80) : F80 × Status :=
  arithPC op pc rm (reg dst) (reg src)

/-- `op m32fp` under precision control. -/
def arithM32PC (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) :
    F80 × Status :=
  arithPC op pc rm (reg st0) (mem32 m)

/-- `op m64fp` under precision control. -/
def arithM64PC (op : ArithOp) (pc : Precision) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) :
    F80 × Status :=
  arithPC op pc rm (reg st0) (mem64 m)

/-- `fiop m16int`, `m32int` under precision control. -/
def arithIntPC (op : ArithOp) (pc : Precision) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    F80 × Status :=
  arithPC op pc rm (reg st0) (memInt w n)

/-- `fsqrt` under precision control. -/
def fsqrtPC (pc : Precision) (rm : RoundingMode) (x : F80) : F80 × Status := sqrtPC pc rm (reg x)

theorem addPC_extended : addPC .extended = add := by
  funext rm x y; unfold addPC add; rw [addBitsPC_extended]
theorem subPC_extended : subPC .extended = sub := by
  funext rm x y; unfold subPC sub; rw [subBitsPC_extended]
theorem mulPC_extended : mulPC .extended = mul := by
  funext rm x y; unfold mulPC mul; rw [mulBitsPC_extended]
theorem divPC_extended : divPC .extended = div := by
  funext rm x y; unfold divPC div; rw [divBitsPC_extended]
theorem sqrtPC_extended : sqrtPC .extended = sqrt := by
  funext rm x; rcases x with _ | ⟨a, d⟩ <;> rfl

/-- **At precision control extended, the arithmetic is the extended-precision one.** -/
theorem arithPC_extended (op : ArithOp) : arithPC op .extended = arith op := by
  funext rm x y
  cases op <;> simp only [arithPC, arith, addPC_extended, subPC_extended, mulPC_extended, divPC_extended]

theorem arithRegPC_extended (op : ArithOp) : arithRegPC op .extended = arithReg op := by
  funext rm x y; unfold arithRegPC arithReg; rw [arithPC_extended]
theorem arithM32PC_extended (op : ArithOp) : arithM32PC op .extended = arithM32 op := by
  funext rm x y; unfold arithM32PC arithM32; rw [arithPC_extended]
theorem arithM64PC_extended (op : ArithOp) : arithM64PC op .extended = arithM64 op := by
  funext rm x y; unfold arithM64PC arithM64; rw [arithPC_extended]
theorem arithIntPC_extended (op : ArithOp) : arithIntPC op .extended = arithInt op := by
  funext rm w x y; unfold arithIntPC arithInt; rw [arithPC_extended]
theorem fsqrtPC_extended : fsqrtPC .extended = fsqrt := by
  funext rm x; unfold fsqrtPC fsqrt; rw [sqrtPC_extended]

/-! ## What the unmasked rules need -/

/-- The exact result that an arithmetic instruction rounds, when it rounds
one: both operands finite, and for a division a nonzero divisor.  `none`
otherwise (an unsupported or NaN operand, an infinity, a division by
zero).  Every case with `some` is the finite branch of the operation. -/
def arithExact (op : ArithOp) (dst src : Operand) : Option Rat :=
  match dst, src with
  | some (a, _), some (b, _) =>
    let x := decode a
    let y := decode b
    if x.isFinite && y.isFinite then
      match op with
      | .add => some (x.rat + y.rat)
      | .sub => some (x.rat - y.rat)
      | .subr => some (y.rat - x.rat)
      | .mul => some (x.rat * y.rat)
      | .div => if y.isZero then none else some (x.rat / y.rat)
      | .divr => if x.isZero then none else some (y.rat / x.rat)
    else none
  | _, _ => none

/-- Is the exact result `q` tiny at precision control `pc`: nonzero, and
below `2^−16382` in magnitude once rounded to `p` bits with an unbounded
exponent range (tininess after rounding). -/
def pcTiny (pc : Precision) (rm : RoundingMode) (q : Rat) : Bool :=
  decide (q ≠ 0) && isTiny pc.fmt rm q

/-- The bias adjustment of an unmasked overflow or underflow with a
register destination (Intel SDM Vol. 1 §4.9.1.4, §4.9.1.5): `24576`,
that is `3 · 2^13`. -/
def rebiasExp : Nat := 24576

/-- The result written for an unmasked overflow (`ovf`) or underflow with a
register destination: the exact result `q` scaled by `2^−24576` or
`2^24576` and rounded at precision control `pc`, with its precision flag
and `C1` (rounded up in magnitude).  For every result that can arise the
scaled value is normal in the extended range (`rebias_noOverflow`,
`rebias_noUnderflow` in `X86Float.X87.TheoryExec`). -/
def rebiasResult (pc : Precision) (rm : RoundingMode) (q : Rat) (ovf : Bool) : F80 × Status :=
  let q' := q * (2 : Rat) ^ (if ovf then -(rebiasExp : Int) else (rebiasExp : Int))
  let r := pcRoundBits pc rm q'
  (ofCanon r.1, { flags := r.2, c1 := roundedUp q' (decode r.1) r.2 })

end X87
end X86Float
