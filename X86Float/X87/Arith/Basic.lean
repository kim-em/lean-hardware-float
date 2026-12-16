/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Spec.Basic
public import IEEEFloat.CmpPred

open IEEEFloat

@[expose] public section

/-!
# x87 extended: arithmetic and comparisons (milestone 20c)

The definitions, written over the specification, without their `@[csimp]`
hooks: code compiled against this module alone runs the specification.
Import `X86Float.X87.Arith` (or `X86Float`), which adds the hooks.

The x87 arithmetic instructions `fadd`, `fsub`, `fsubr`, `fmul`, `fdiv`,
`fdivr` and `fsqrt`, the library's correctly rounded `fma`, and the
comparisons `fcom`/`fcomp`/`fcompp`, `fucom`/`fucomp`/`fucompp`,
`fcomi`/`fcomip`, `fucomi`/`fucomip` and `ftst`, at precision control
extended with every exception masked, following the Intel SDM (Vol. 1
§4.9 and §8.1, the NaN table of §4.8.3.5, and each instruction's Vol. 2
page).

* **Operands.** An instruction reads each operand as an `Operand`: the
  encoding of `Format.x87` it computes with, and whether reading it raises
  the denormal-operand flag beyond what the generic operation raises (a
  pseudo-denormal register, read as the normal of biased exponent 1, and a
  subnormal binary32 or binary64 memory operand, widened exactly to a
  normal x87 value), or `none` for an unsupported register (unnormal,
  pseudo-infinity, pseudo-NaN).  A binary32 or binary64 memory operand is
  widened exactly and a signalling NaN stays signalling (`widenMem`), so
  this is not `fld` followed by the operation; an integer memory operand
  is converted exactly.
* **Results.** The generic operation at `x87Policy` in the rounding
  control's mode, returned as its canonical 80-bit encoding.  An
  unsupported operand gives the QNaN floating-point indefinite with
  invalid alone, whatever the other operand is.  The extra denormal flag
  of a marked operand follows the SDM's priority (Vol. 1 §4.9.2): it is
  raised unless an operand is a NaN or the operation raises invalid or
  divide-by-zero (`markDE`), as the generic operation does for a
  subnormal operand.
* **`C1`** is 1 exactly when the result is inexact and larger in magnitude
  than the exact result (an overflow to infinity counts).
* **Encoded forms.** `fsub` computes destination − source and `fsubr`
  source − destination, and likewise `fdiv` and `fdivr`: in the
  `ST(0), ST(i)` form the destination is `ST(0)`, in the `ST(i), ST(0)`
  form and its popping form it is `ST(i)`, and in a memory form it is
  `ST(0)` with the memory operand as source.  Which register is written
  and the popping are the instruction semantics' responsibility.
* **Comparisons** return the condition codes as an update (`some`), so that
  part 20d can return `none` (codes unchanged) for an unmasked invalid
  comparison.  The `fcom` family and `ftst` clear `C1`; the `fcomi` family
  leaves it unchanged (`CmpOutcome.writesC1`).  The ordered ones (`fcom`, `fcomi`, `ftst`)
  raise invalid for any NaN operand, the unordered ones (`fucom`,
  `fucomi`) for a signalling NaN; both raise it for an unsupported operand,
  which compares unordered.  The popping forms share the specification of
  the plain ones.
* **`fma`** has no x87 instruction.  It is the generic `fma` at
  `x87Policy` (one rounding of `x·y + z`; the NaN choices are library
  definitions), on register operands, with the operand rules above.
-/

namespace X86Float
namespace X87

/-! ## Operands -/

/-- The operand an instruction computes with: an encoding of the format and
whether reading it raises the denormal-operand flag beyond the generic
operation's; `none` for an unsupported encoding. -/
abbrev Operand := Option (Bits fmt × Bool)

/-- A register operand: `XBits.operand` (a pseudo-denormal is read as the
normal of biased exponent 1, and marked). -/
def reg (x : F80) : Operand := x.operand

/-- Widen a binary32 or binary64 memory operand exactly to the x87 format,
keeping a signalling NaN signalling: a NaN keeps its sign and its fraction
moves to the top of the 63-bit fraction; any other value is converted
exactly.  The mark is set for a subnormal source. -/
def widenMem (src : Format) (a : Bits src) : Bits fmt × Bool :=
  if a.isNaN then
    (Bits.ofFields a.sign fmt.maxBExp (a.frac * 2 ^ (fmt.fracBits - src.fracBits)), false)
  else ((Spec.convert x87Policy .nearestEven src fmt a).1, a.isSubnormal)

/-- An `m32fp` memory operand. -/
def mem32 (a : BitVec 32) : Operand := some (widenMem Format.binary32 a)

/-- An `m64fp` memory operand. -/
def mem64 (a : BitVec 64) : Operand := some (widenMem Format.binary64 a)

/-- An `m16int` or `m32int` memory operand (`w` = 16, 32): converted
exactly. -/
def memInt (w : Nat) (n : BitVec w) : Operand :=
  some ((Spec.ofInt x87Policy fmt .nearestEven n.toInt).1, false)

/-- Add the denormal-operand flag of a marked operand: unless an operand
is a NaN, or the operation raised invalid or divide-by-zero. -/
def markDE (marked : Bool) (ops : List (Bits fmt)) (fl : Flags) : Flags :=
  if marked && !(ops.any Bits.isNaN) && !fl.invalid && !fl.divByZero then
    { fl with denormal := true }
  else fl

/-- The result of an operation with an unsupported operand: the QNaN
floating-point indefinite, with invalid. -/
def unsupportedResult : F80 × Status := (indefinite, { flags := { invalid := true } })

/-! ## Arithmetic -/

/-- A two-operand arithmetic operation `op a b`, whose exact result on
finite values is `exact a b`. -/
def arith2 (op : Bits fmt → Bits fmt → Bits fmt × Flags) (exact : Rat → Rat → Rat)
    (x y : Operand) : F80 × Status :=
  match x, y with
  | some (a, da), some (b, db) =>
    let r := op a b
    let fl := markDE (da || db) [a, b] r.2
    let c1 := roundedUp (exact (decode a).rat (decode b).rat) (decode r.1) fl
    (ofCanon r.1, { flags := fl, c1 := c1 })
  | _, _ => unsupportedResult

/-- `x + y` in mode `rm`. -/
def add (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  arith2 (Spec.add x87Policy fmt rm) (· + ·) x y

/-- `x − y` in mode `rm`. -/
def sub (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  arith2 (Spec.sub x87Policy fmt rm) (· - ·) x y

/-- `x · y` in mode `rm`. -/
def mul (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  arith2 (Spec.mul x87Policy fmt rm) (· * ·) x y

/-- `x / y` in mode `rm`. -/
def div (rm : RoundingMode) (x y : Operand) : F80 × Status :=
  arith2 (Spec.div x87Policy fmt rm) (· / ·) x y

/-- `fsqrt` on `ST(0)` in mode `rm`.  `C1` is 1 when the result is inexact
and its square exceeds the operand. -/
def sqrt (rm : RoundingMode) (x : Operand) : F80 × Status :=
  match x with
  | some (a, d) =>
    let r := Spec.sqrt x87Policy fmt rm a
    let fl := markDE d [a] r.2
    let c1 := fl.precision && decide ((decode a).rat < (decode r.1).rat * (decode r.1).rat)
    (ofCanon r.1, { flags := fl, c1 := c1 })
  | none => unsupportedResult

/-- The library's `fma`: `x · y + z` rounded once in mode `rm`, under
`x87Policy` (three-operand NaN rule; `0 · ∞ + qNaN` gives the quiet NaN
and raises nothing).  An unsupported operand gives the indefinite with
invalid, a pseudo-denormal is read by its value with the denormal flag. -/
def fma (rm : RoundingMode) (x y z : F80) : F80 × Status :=
  match reg x, reg y, reg z with
  | some (a, da), some (b, db), some (c, dc) =>
    let r := Spec.fma x87Policy fmt rm a b c
    let fl := markDE (da || db || dc) [a, b, c] r.2
    let c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat) (decode r.1) fl
    (ofCanon r.1, { flags := fl, c1 := c1 })
  | _, _, _ => unsupportedResult

/-! ## Encoded forms -/

/-- The six two-operand x87 arithmetic instructions. -/
inductive ArithOp where
  | add | sub | subr | mul | div | divr
deriving DecidableEq, Repr, Inhabited

/-- An arithmetic instruction on its destination and source operands:
`fsub` is destination − source, `fsubr` source − destination, and the
same for `fdiv`/`fdivr`. -/
def arith (op : ArithOp) (rm : RoundingMode) (dst src : Operand) : F80 × Status :=
  match op with
  | .add => add rm dst src
  | .sub => sub rm dst src
  | .subr => sub rm src dst
  | .mul => mul rm dst src
  | .div => div rm dst src
  | .divr => div rm src dst

/-- A register form: `op ST(0), ST(i)` (`dst` = `ST(0)`, `src` = `ST(i)`),
or `op ST(i), ST(0)` and its popping form `opp ST(i), ST(0)` (`dst` =
`ST(i)`, `src` = `ST(0)`). -/
def arithReg (op : ArithOp) (rm : RoundingMode) (dst src : F80) : F80 × Status :=
  arith op rm (reg dst) (reg src)

/-- `op m32fp`: `dst` = `ST(0)`. -/
def arithM32 (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 32) : F80 × Status :=
  arith op rm (reg st0) (mem32 m)

/-- `op m64fp`: `dst` = `ST(0)`. -/
def arithM64 (op : ArithOp) (rm : RoundingMode) (st0 : F80) (m : BitVec 64) : F80 × Status :=
  arith op rm (reg st0) (mem64 m)

/-- `fiop m16int` (`w` = 16) and `fiop m32int` (`w` = 32): `dst` = `ST(0)`. -/
def arithInt (op : ArithOp) (rm : RoundingMode) (w : Nat) (st0 : F80) (n : BitVec w) :
    F80 × Status :=
  arith op rm (reg st0) (memInt w n)

/-- `fsqrt`. -/
def fsqrt (rm : RoundingMode) (x : F80) : F80 × Status := sqrt rm (reg x)

/-! ## Comparisons -/

/-- The condition codes `C3 C2 C0` of a comparison: greater `000`, less
`001`, equal `100`, unordered `111`. -/
def cmpCodes : Spec.Cmp → Bool × Bool × Bool
  | .gt => (false, false, false)
  | .lt => (false, false, true)
  | .eq => (true, false, false)
  | .unordered => (true, true, true)

/-- The flags `ZF PF CF` of `fcomi`/`fucomi`, as `ucomis*` sets them:
greater `000`, less `001`, equal `100`, unordered `111`. -/
def cmpZPC : Spec.Cmp → Bool × Bool × Bool := cmpCodes

/-- Compare two operands (`signaling`: invalid for any NaN, else only for
a signalling NaN): the generic comparison at `x87Policy`, with the marked
operands' denormal flag; an unsupported operand compares unordered with
invalid. -/
def compare (signaling : Bool) (x y : Operand) : Spec.Cmp × Flags :=
  match x, y with
  | some (a, da), some (b, db) =>
    let r := Spec.compare x87Policy fmt signaling a b
    (r.1, markDE (da || db) [a, b] r.2)
  | _, _ => (.unordered, { invalid := true })

/-- The outcome of an x87 comparison: the update of its condition codes
(`C3 C2 C0`, or `ZF PF CF` for `fcomi`/`fucomi`), `none` when they are left
unchanged (only with invalid unmasked, part 20d), the status, and whether
the instruction writes `C1` (`writesC1`).  The `fcom` family and `ftst`
clear `C1` (`status.c1 = false`); `fcomi`, `fcomip`, `fucomi` and `fucomip`
leave it unchanged, as the AMD EPYC 9R14 and the Intel Xeon 8488C do (the
SDM's `FCOMI` page says cleared; decision 48). -/
structure CmpOutcome where
  codes : Option (Bool × Bool × Bool)
  status : Status
  writesC1 : Bool := true
deriving DecidableEq, Repr, Inhabited

/-- A comparison's outcome with exceptions masked (`C1` cleared). -/
def cmpOutcome (codes : Spec.Cmp → Bool × Bool × Bool) (r : Spec.Cmp × Flags) : CmpOutcome :=
  { codes := some (codes r.1), status := { flags := r.2 } }

/-- The outcome of `fcomi`/`fucomi` with exceptions masked: `ZF PF CF`,
and `C1` unchanged. -/
def cmpOutcomeI (codes : Spec.Cmp → Bool × Bool × Bool) (r : Spec.Cmp × Flags) : CmpOutcome :=
  { codes := some (codes r.1), status := { flags := r.2 }, writesC1 := false }

/-- `fcom`/`fcomp`/`fcompp ST(i)`: `ST(0)` against `ST(i)`, invalid for any
NaN. -/
def fcom (st0 sti : F80) : CmpOutcome := cmpOutcome cmpCodes (compare true (reg st0) (reg sti))

/-- `fcom`/`fcomp m32fp`. -/
def fcomM32 (st0 : F80) (m : BitVec 32) : CmpOutcome :=
  cmpOutcome cmpCodes (compare true (reg st0) (mem32 m))

/-- `fcom`/`fcomp m64fp`. -/
def fcomM64 (st0 : F80) (m : BitVec 64) : CmpOutcome :=
  cmpOutcome cmpCodes (compare true (reg st0) (mem64 m))

/-- `fucom`/`fucomp`/`fucompp ST(i)`: invalid only for a signalling NaN
(or an unsupported operand). -/
def fucom (st0 sti : F80) : CmpOutcome := cmpOutcome cmpCodes (compare false (reg st0) (reg sti))

/-- `ftst`: `ST(0)` against `+0.0`, invalid for any NaN. -/
def ftst (st0 : F80) : CmpOutcome :=
  cmpOutcome cmpCodes (compare true (reg st0) (some (Spec.zero fmt false, false)))

/-- `fcomi`/`fcomip ST(0), ST(i)`: `ZF PF CF`, invalid for any NaN;
`C3 C2 C0` and `C1` are unchanged. -/
def fcomi (st0 sti : F80) : CmpOutcome := cmpOutcomeI cmpZPC (compare true (reg st0) (reg sti))

/-- `fucomi`/`fucomip ST(0), ST(i)`: `ZF PF CF`, invalid only for a
signalling NaN (or an unsupported operand); `C1` unchanged. -/
def fucomi (st0 sti : F80) : CmpOutcome := cmpOutcomeI cmpZPC (compare false (reg st0) (reg sti))

/-- The IEEE 754-2019 §5.11 predicate `p` on two registers, with the flags
of its quiet (`signaling = false`) or signalling operation. -/
def cmpPredWith (signaling : Bool) (p : CmpPred) (x y : F80) : Bool × Flags :=
  let r := compare (p.signals signaling) (reg x) (reg y)
  (p.holds r.1, r.2)

/-- The IEEE 754-2019 §5.11 predicate `p` on two registers. -/
def cmpPred (p : CmpPred) (x y : F80) : Bool := (cmpPredWith false p x y).1

end X87
end X86Float
