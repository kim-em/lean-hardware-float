/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Value

@[expose] public section

/-!
# Rounding

`round f rm q` rounds the rational `q` to format `f` in rounding mode `rm`,
returning the value and the flags rounding raises (overflow, underflow,
precision).  It follows IEEE 754-2019 §4.3 and §7.4–7.6:

* the result is `q` rounded to an integer multiple of the *quantum*
  `2^Q` of `q`'s binade, where `Q = max(E, emin) - (p - 1)` and
  `2^E ≤ |q| < 2^(E+1)`.  Below `2^emin` the quantum is fixed, which gives
  gradual underflow;
* **overflow** happens when the result rounded with an unbounded exponent
  range exceeds the largest finite value.  The result is then infinity or
  the largest finite value, by direction (§7.4), and precision is raised;
* **tininess is detected after rounding**, as on x86 SSE: the result is
  *tiny* when `q` rounded to `p` bits with an unbounded exponent range is
  nonzero and smaller than `2^emin` in magnitude.  With exceptions masked,
  underflow is raised when the result is tiny and inexact (§7.5);
* `q = 0` gives `+0`.  The sign of an *exact* zero result is chosen by each
  operation (§6.3).  A nonzero `q` that rounds to zero keeps its sign.
-/

namespace IEEEFloat

/-- Rounding-direction attributes (IEEE 754-2019 §4.3), plus round-to-odd,
an internal mode used by the double-rounding theory. -/
inductive RoundingMode where
  /-- roundTiesToEven: the SSE default (`RC = 00`). -/
  | nearestEven
  /-- roundTiesToAway. -/
  | nearestAway
  /-- roundTowardPositive (`RC = 10`). -/
  | up
  /-- roundTowardNegative (`RC = 01`). -/
  | down
  /-- roundTowardZero (`RC = 11`). -/
  | towardZero
  /-- Round to odd: truncate, then set the last bit if inexact. -/
  | odd
deriving DecidableEq, Repr, Inhabited

/-- The six MXCSR exception flags, in MXCSR bit order (IE, DE, ZE, OE, UE, PE). -/
structure Flags where
  invalid : Bool := false
  denormal : Bool := false
  divByZero : Bool := false
  overflow : Bool := false
  underflow : Bool := false
  precision : Bool := false
deriving DecidableEq, Repr, Inhabited

namespace Flags

def none : Flags := {}

instance : OrOp Flags where
  or a b := ⟨a.invalid || b.invalid, a.denormal || b.denormal, a.divByZero || b.divByZero,
    a.overflow || b.overflow, a.underflow || b.underflow, a.precision || b.precision⟩

/-- The flags as MXCSR bits 0–5. -/
def toNat (fl : Flags) : Nat :=
  (if fl.invalid then 1 else 0) + (if fl.denormal then 2 else 0) +
  (if fl.divByZero then 4 else 0) + (if fl.overflow then 8 else 0) +
  (if fl.underflow then 16 else 0) + (if fl.precision then 32 else 0)

def ofNat (n : Nat) : Flags :=
  ⟨n % 2 = 1, n / 2 % 2 = 1, n / 4 % 2 = 1, n / 8 % 2 = 1, n / 16 % 2 = 1, n / 32 % 2 = 1⟩

end Flags

namespace Rat'

/-- `⌊log₂ a⌋` for `a > 0`: the integer `E` with `2^E ≤ a < 2^(E+1)`.
Computed from the numerator and denominator; for `a ≤ 0` the result is
meaningless. -/
def log2 (a : Rat) : Int :=
  let k : Int := (Nat.log2 a.num.toNat : Int) - (Nat.log2 a.den : Int)
  if (2 : Rat) ^ k ≤ a then k else k - 1

end Rat'

/-- Round a nonnegative rational `x` to an integer in direction `rm`.  `neg`
says whether the value being rounded is really `-x` (it matters for the
directed modes). -/
def roundToInt (rm : RoundingMode) (neg : Bool) (x : Rat) : Nat :=
  let t := x.floor.toNat
  let r := x - t
  match rm with
  | .nearestEven =>
    if r < 1/2 then t else if 1/2 < r then t + 1 else if t % 2 = 0 then t else t + 1
  | .nearestAway => if r < 1/2 then t else t + 1
  | .towardZero => t
  | .up => if r = 0 || neg then t else t + 1
  | .down => if r = 0 || !neg then t else t + 1
  | .odd => if r = 0 || t % 2 = 1 then t else t + 1

namespace Format

/-- `2^Q` spacing exponent for magnitude exponent `E`, with gradual
underflow: `max E emin - (p - 1)`. -/
def quantumExp (f : Format) (E : Int) : Int := max E f.emin - f.fracBits

/-- Exponent of the quantum of the largest binade. -/
def maxQuantumExp (f : Format) : Int := f.emax - f.fracBits

end Format

/-- The result of an overflow, by direction (IEEE 754-2019 §7.4). -/
def overflowValue (f : Format) (rm : RoundingMode) (neg : Bool) : Value f :=
  match rm with
  | .nearestEven | .nearestAway => .inf neg
  | .towardZero | .odd => Value.maxFinite f neg
  | .up => if neg then Value.maxFinite f true else .inf false
  | .down => if neg then .inf true else Value.maxFinite f false

/-- Is `q ≠ 0` tiny after rounding?  That is: rounded to `p` significant
bits with an unbounded exponent range, is its magnitude below `2^emin`? -/
def isTiny (f : Format) (rm : RoundingMode) (q : Rat) : Bool :=
  let neg := decide (q < 0)
  let a := if neg then -q else q
  let Qu := Rat'.log2 a - f.fracBits
  let mu := roundToInt rm neg (a / (2 : Rat) ^ Qu)
  decide ((mu : Rat) * (2 : Rat) ^ Qu < (2 : Rat) ^ f.emin)

/-- Round a rational to format `f`.  See the module documentation. -/
def round (f : Format) (rm : RoundingMode) (q : Rat) : Value f × Flags :=
  if q = 0 then (Value.zero false, {}) else
  let neg := decide (q < 0)
  let a := if neg then -q else q
  let Q := f.quantumExp (Rat'.log2 a)
  let m := roundToInt rm neg (a / (2 : Rat) ^ Q)
  let inexact := decide ((m : Rat) * (2 : Rat) ^ Q ≠ a)
  -- a carry out of the top bit moves to the next binade
  let (m, Q) := if m = 2 ^ f.p then (2 ^ f.fracBits, Q + 1) else (m, Q)
  if f.maxQuantumExp < Q then
    (overflowValue f rm neg, { overflow := true, precision := true })
  else
    let fl : Flags := { precision := inexact, underflow := inexact && isTiny f rm q }
    if m < 2 ^ f.fracBits then
      -- zero or subnormal: the quantum is the subnormal quantum
      (.finite neg 0 m, fl)
    else
      (.finite neg (Q - (f.emin - f.fracBits) + 1).toNat (m - 2 ^ f.fracBits), fl)

/-- Round, then encode. -/
def roundBits (f : Format) (rm : RoundingMode) (q : Rat) : Bits f × Flags :=
  let (v, fl) := round f rm q
  (encode v, fl)



end IEEEFloat
