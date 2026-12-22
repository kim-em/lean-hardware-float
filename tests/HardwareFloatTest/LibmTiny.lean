/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Std.Data.HashSet
import HardwareFloatTest.TinyTest
import HardwareFloatTest.Fault
import X86Float
import AArch64Float

open IEEEFloat

/-!
# The exact library functions on tiny formats (block `libm-tiny`)

The integer implementations of `IEEEFloat/Fast/Libm.lean` (equal to the
specifications of `IEEEFloat/C/LibmSpec.lean` by the theorems there), with
the x86 parameters (tininess after rounding, the first NaN operand quieted,
the default NaN `NaN.default`), on every encoding (every pair for the binary
functions) of the tiny formats `⟨3, 3⟩`, `⟨3, 4⟩` and `⟨4, 3⟩`, against a
model written here from C11 7.12.6, 7.12.10 to 7.12.12 and F.10 and from
IEEE 754-2019 §5.3, on the brute-force rounding of `HardwareFloatTest.TinyOracle`
(the finite values enumerated, no call of the library's arithmetic):

* `fmod` and `remainder`: `x − n·y` for the integral quotient `n` of `x / y`
  truncated or rounded to nearest even, exactly, a zero with the sign of `x`;
  an infinite `x` or a zero `y` is invalid (the default NaN); a finite `x`
  with an infinite `y` is `x`;
* `remquo`'s quotient: the low three bits of that `n`, with the sign of
  `x / y`; `0` where the result is a NaN or `y` is infinite;
* `frexp`: `x / 2^e` in `[1/2, 1)` with `e = ⌊log₂|x|⌋ + 1`; zeros and
  infinities unchanged with `e = 0`;
* `scalbn`: `x · 2^n` rounded once in each rounding mode, for every `n` within
  two of the clamp bound `emax − emin + p + 1` and for `±2^40`;
* `logb` and `ilogb`: `⌊log₂|x|⌋`; `logb(±0) = −∞` with divide-by-zero,
  `logb(±∞) = +∞`; `ilogb` of a zero, an infinity and a NaN is `INT_MIN`,
  `INT_MAX` and `INT_MIN` with invalid;
* `nextafter`: `y` if `x = y`, else the neighbour of `x` toward `y` in value
  order (from a zero, the smallest subnormal of the direction's sign), with
  overflow and inexact for a finite `x` and an infinite result, underflow and
  inexact for a subnormal or zero result;
* `nexttoward` with `y` in the wider format `⟨4, 5⟩`: compared by value; a NaN
  `y` converted by keeping its leading fraction bits, quieted (invalid for a
  signalling one);
* `fdim`: `x − y` (the tiny oracle's subtraction) when `x > y`, else `+0`;
* NaN operands: the first NaN operand quieted, invalid iff some operand is
  signalling.

`--fault` perturbs the implementation's results as in the other tiny blocks,
and must then be detected for every function, format and rounding mode it
applies to (`faultApplies`); a gap is an error.
-/

namespace HardwareFloatTest.LibmTiny

open Tiny

def formats : List TFmt := [⟨3, 3⟩, ⟨3, 4⟩, ⟨4, 3⟩]
def wide : TFmt := ⟨4, 5⟩
def modes : List RoundingMode := [.nearestEven, .up, .down, .towardZero]

def K : ILogbConsts := ⟨-2 ^ 31, -2 ^ 31⟩

/-- `⌊log₂ q⌋` for `q > 0`, by search. -/
def flog2 (q : Rat) : Int := Id.run do
  let mut k : Int := 0
  while pow2 (k + 1) ≤ q do k := k + 1
  while q < pow2 k do k := k - 1
  return k

/-! ## The model -/

section
variable (T : Tables)

def nan1 (a : Nat) : Option Res := nanProp T [a]
def nan2 (a b : Nat) : Option Res := nanProp T [a, b]

/-- An exact result: `q` is representable. -/
def exact (q : Rat) (zs : Bool) : Except String Res := exactResult T .nearestEven q zs

/-- The integral quotient of `q`, truncated or rounded to nearest even. -/
def quot (near : Bool) (q : Rat) : Int :=
  let a := rabs q
  let t := a.floor
  let r := a - t
  let n := if near then
    (if r < 1/2 then t else if 1/2 < r then t + 1 else if t % 2 == 0 then t else t + 1) else t
  if q < 0 then -n else n

def rem (near : Bool) (a b : Nat) : Except String Res := do
  let t := T.t
  if let some r := nan2 T a b then return r
  if t.isInf a || t.isZero b then return invalidRes T
  if t.isInf b then return ⟨a, 0⟩
  let x := t.val a
  let y := t.val b
  exact T (x - (quot near (x / y) : Rat) * y) (t.sgn a)

def remquoN (a b : Nat) : Int :=
  let t := T.t
  if t.isNaN a || t.isNaN b || t.isInf a || t.isInf b || t.isZero b then 0 else
  let n := quot true (t.val a / t.val b)
  let m : Int := (n.natAbs % 8 : Nat)
  if n < 0 then -m else m

def frexpM (a : Nat) : Except String (Res × Int) := do
  let t := T.t
  if let some r := nan1 T a then return (r, 0)
  if t.isZero a || t.isInf a then return (⟨a, 0⟩, 0)
  let x := t.val a
  let e := flog2 (rabs x) + 1
  return (← exact T (x / pow2 e) (t.sgn a), e)

def scalbnM (rm : RoundingMode) (a : Nat) (n : Int) : Except String Res := do
  let t := T.t
  if let some r := nan1 T a then return r
  if t.isZero a || t.isInf a then return ⟨a, 0⟩
  -- far beyond the format's range (`2^±60`), `q` itself decides overflow and tininess,
  -- and any larger `|n|` gives the same result
  let q := t.val a * pow2 (max (-60) (min n 60))
  if n.natAbs > 40 then roundRatWith T rm q q else roundRat T rm q

def logbM (a : Nat) : Except String Res := do
  let t := T.t
  if let some r := nan1 T a then return r
  if t.isZero a then return ⟨t.inf true, ZE⟩
  if t.isInf a then return ⟨t.inf false, 0⟩
  exact T (flog2 (rabs (t.val a)) : Rat) false

def ilogbM (a : Nat) : Int × Nat :=
  let t := T.t
  if t.isNaN a then (K.ilogbNaN, IE)
  else if t.isInf a then (2 ^ 31 - 1, IE)
  else if t.isZero a then (K.ilogb0, IE)
  else (flog2 (rabs (t.val a)), 0)

/-- The neighbour of the non-NaN `a` toward `+∞` (`up`) or `−∞`, by value. -/
def step (up : Bool) (a : Nat) : Nat := Id.run do
  let t := T.t
  if t.isZero a then return t.enc (!up) 0 1
  let k := key T a
  let mut best : Option (Rat × Nat) := none
  -- the candidates: the finite values (zero with the sign of `a`) and the infinities
  let cands := (T.V.toList.map fun e => (e.q, if e.q == 0 then t.zero (t.sgn a) else e.bits)) ++
    [(T.maxF + 1, t.inf false), (-(T.maxF + 1), t.inf true)]
  for (q, b) in cands do
    if (up && k < q) || (!up && q < k) then
      match best with
      | none => best := some (q, b)
      | some (q', _) => if (up && q < q') || (!up && q' < q) then best := some (q, b)
  return (best.map (·.2)).getD a

def stepFlags (a r : Nat) : Nat :=
  let t := T.t
  if t.isFinite a && t.isInf r then OE ||| PE
  else if t.isSub r || t.isZero r then UE ||| PE else 0

def nextafterM (a b : Nat) : Res :=
  match nan2 T a b with
  | some r => r
  | none =>
    let ka := key T a
    let kb := key T b
    if ka == kb then ⟨b, 0⟩ else
    let r := step T (ka < kb) a
    ⟨r, stepFlags T a r⟩

/-- `nexttoward` with `b` in the format `G`. -/
def nexttowardM (G : Tables) (a b : Nat) : Res :=
  let t := T.t
  let g := G.t
  if g.isNaN b then
    let fr := g.frac b / 2 ^ (g.fb - t.fb)
    let n := t.enc (g.sgn b) t.topExp (fr ||| t.quietBit)
    let fy := flagIf (g.isSNaN b) IE
    match nan1 T a with
    | some r => ⟨r.bits, r.flags ||| fy⟩
    | none => ⟨n, fy⟩
  else
  match nan1 T a with
  | some r => r
  | none =>
    -- infinities beyond the finite values of both formats
    let far (u : TFmt) (n : Nat) : Rat :=
      if u.isInf n then (if u.sgn n then -pow2 200 else pow2 200) else u.val n
    let ka := far t a
    let kb := far g b
    if ka == kb then ⟨if t.isZero a then t.zero (g.sgn b) else a, 0⟩ else
    let r := step T (ka < kb) a
    ⟨r, stepFlags T a r⟩

def fdimM (rm : RoundingMode) (a b : Nat) : Except String Res := do
  if let some r := nan2 T a b then return r
  if key T b < key T a then sub T rm a b else return ⟨T.t.zero false, 0⟩

end

/-! ## The implementation -/

section
variable (f : Format)

def lNan1 : Bits f → Option (Bits f × Flags) := fun a => X86Float.NaN.propagate [a]
def lNan2 : Bits f → Bits f → Option (Bits f × Flags) := fun a b => X86Float.NaN.propagate [a, b]

end

def resOf {f : Format} (r : Bits f × Flags) : Res := ⟨r.1.toNat, Flags.toNat r.2⟩

/-- A fault on one result of format `t` (`FaultKind`): one ulp, a payload
bit, the inexact flag, the sign of a zero. -/
def perturb (k : FaultKind) (t : TFmt) (r : Res) : Res :=
  let b := r.bits.toNat
  match k with
  | .ulp => if t.isNaN b || t.isInf b || t.isZero b then r else { r with bits := b + 1 }
  | .nanPayload => if t.isNaN b && decide (t.fb ≥ 2) then { r with bits := ((b ^^^ 1 : Nat) : Int) } else r
  | .flag => { r with flags := r.flags ^^^ PE }
  | .zeroSign => if t.isZero b then { r with bits := t.flipSign b } else r
  | _ => r

structure Acc where
  checked : Nat := 0
  failures : Nat := 0
  /-- The detection keys (function, format, rounding mode) checked, and
  those with a failure. -/
  keys : Std.HashSet String := {}
  failedKeys : Std.HashSet String := {}

/-- Record one comparison under the detection key `key`. -/
def Acc.record (acc : Acc) (maxReport : Nat) (key what : String) (want got : String) : IO Acc := do
  let acc := { acc with checked := acc.checked + 1, keys := acc.keys.insert key }
  if want == got then return acc
  if acc.failures < maxReport then IO.println s!"  MISMATCH libm-tiny {what}: model {want}, implementation {got}"
  return { acc with failures := acc.failures + 1, failedKeys := acc.failedKeys.insert key }

/-- Whether fault `k` changes some result of function `fn` (`remquoq`: the
quotient of `remquo`, which only `swap` reaches), so that it must be
detected for every format and rounding mode `fn` is checked in. -/
def faultApplies (k : FaultKind) (fn : String) : Bool :=
  match k with
  | .swap => ["fmod", "remainder", "remquoq", "nextafter", "fdim"].contains fn
  | .ulp | .zeroSign => !["ilogb", "remquoq"].contains fn
  | .nanPayload => !["ilogb", "remquoq"].contains fn
  | .flag => fn != "remquoq"
  | _ => false

def showRes (r : Res) : String := s!"0x{toHex r.bits.toNat 2} flags {r.flags}"

def check (fault : FaultKind) (maxReport : Nat := 20) : IO (Nat × Nat) := do
  IO.println "exact library functions on tiny formats"
  let G := mkTables wide
  let gf : Format := ⟨wide.e, wide.p⟩
  let mut acc : Acc := {}
  for t in formats do
    let T := mkTables t
    let f : Format := ⟨t.e, t.p⟩
    let N := 2 ^ t.width
    let sb (n : Nat) : Bits f := BitVec.ofNat f.width n
    let c0 := acc.checked
    let f0 := acc.failures
    let pert := perturb fault t
    let hex (n : Nat) := s!"0x{toHex n 2}"
    let hcmp := fun a b => IEEEFloat.Fast.cmpKeyB (f := f) a b
    for na in List.range N do
      let a := sb na
      -- unary functions
      let w ← IO.ofExcept (frexpM T na)
      let r := Fast.Libm.frexp .afterRounding (lNan1 f) a
      acc ← acc.record maxReport s!"frexp/{t.e},{t.p}" s!"frexp {t.e},{t.p} {hex na}" s!"{showRes w.1} e {w.2}"
        s!"{showRes (pert (resOf r.1))} e {r.2}"
      let w ← IO.ofExcept (logbM T na)
      acc ← acc.record maxReport s!"logb/{t.e},{t.p}" s!"logb {t.e},{t.p} {hex na}" (showRes w)
        (showRes (pert (resOf (Fast.Libm.logb .afterRounding (lNan1 f) a))))
      let w := ilogbM T na
      let r := Fast.Libm.ilogb K a
      acc ← acc.record maxReport s!"ilogb/{t.e},{t.p}" s!"ilogb {t.e},{t.p} {hex na}" s!"{w.1} flags {w.2}"
        s!"{r.1} flags {(pert ⟨0, Flags.toNat r.2⟩).flags}"
      for rm in modes do
        -- every scale in `[−B−2, B+2]`, for `B = emax − emin + p + 1` the bound past
        -- which the result no longer changes (`Format.scaleBound`), and `±2^40`
        let emax : Int := 2 ^ (t.e - 1) - 1
        let B : Int := emax - (1 - emax) + t.p + 1
        let scales : List Int :=
          ((List.range (2 * (B.toNat + 2) + 1)).map fun (i : Nat) => (i : Int) - (B + 2)) ++ [-2 ^ 40, 2 ^ 40]
        for n in scales do
          let w ← IO.ofExcept (scalbnM T rm na n)
          acc ← acc.record maxReport s!"scalbn/{t.e},{t.p}/{repr rm}" s!"scalbn {t.e},{t.p} {repr rm} {hex na} {n}" (showRes w)
            (showRes (pert (resOf (Fast.Libm.scalbn .afterRounding (lNan1 f) rm a n))))
      -- `nexttoward` with every `y` of the wide format
      for nb in List.range (2 ^ wide.width) do
        let w := nexttowardM T G na nb
        let r := Fast.Libm.nexttoward (lNan1 f) (lNan2 f) (X86Float.NaN.convert gf f) a
          (BitVec.ofNat gf.width nb : Bits gf)
        acc ← acc.record maxReport s!"nexttoward/{t.e},{t.p}" s!"nexttoward {t.e},{t.p} {hex na} {hex nb}" (showRes w)
          (showRes (pert (resOf r)))
      -- binary functions
      for nb in List.range N do
        let (x, y, nx, ny) := if fault == .swap then (sb nb, a, nb, na) else (a, sb nb, na, nb)
        let _ := nx; let _ := ny
        let what (s : String) := s!"{s} {t.e},{t.p} {hex na} {hex nb}"
        let w ← IO.ofExcept (rem T false na nb)
        acc ← acc.record maxReport s!"fmod/{t.e},{t.p}" (what "fmod") (showRes w)
          (showRes (pert (resOf (Fast.Libm.remGen .afterRounding (lNan2 f) (X86Float.NaN.default f) false x y))))
        let w ← IO.ofExcept (rem T true na nb)
        acc ← acc.record maxReport s!"remainder/{t.e},{t.p}" (what "remainder") (showRes w)
          (showRes (pert (resOf (Fast.Libm.remGen .afterRounding (lNan2 f) (X86Float.NaN.default f) true x y))))
        acc ← acc.record maxReport s!"remquoq/{t.e},{t.p}" (what "remquo quotient") (toString (remquoN T na nb))
          (toString (Fast.Libm.remquoQuot 3 x y))
        acc ← acc.record maxReport s!"nextafter/{t.e},{t.p}" (what "nextafter") (showRes (nextafterM T na nb))
          (showRes (pert (resOf (Fast.Libm.nextafter (lNan2 f) hcmp x y))))
        for rm in modes do
          let w ← IO.ofExcept (fdimM T rm na nb)
          acc ← acc.record maxReport s!"fdim/{t.e},{t.p}/{repr rm}" (what s!"fdim {repr rm}") (showRes w)
            (showRes (pert (resOf (Fast.Libm.fdim (lNan2 f) hcmp (Spec.sub X86Float.x86Policy f rm) x y))))
    IO.println s!"  {t.e},{t.p}: {acc.checked - c0} checked, {acc.failures - f0} failures"
  -- under a fault, every function, format and rounding mode it applies to must fail
  let miss := (acc.keys.toList.filter fun k =>
    faultApplies fault ((k.splitOn "/").headD "") && !acc.failedKeys.contains k).mergeSort (· ≤ ·)
  unless miss.isEmpty do
    throw <| IO.userError s!"libm-tiny: fault {fault.name} undetected for {miss.length} of the functions, formats and modes it applies to: {miss.take 10}"
  return (acc.checked, acc.failures)

end HardwareFloatTest.LibmTiny

/-! # Known answers of the C views (block `libm-kat`)

Results worked out by hand from C11 7.12 and F.10 and IEEE 754-2019 for
`double`, `float` and `long double` on both targets: encoding, the C
exceptions (1 invalid, 4 divide-by-zero, 8 overflow, 16 underflow,
32 inexact) and the integer result. -/

namespace HardwareFloatTest.LibmKat

open IEEEFloat

/-- The C exceptions of a flag set (no denormal flag). -/
def cfl (fl : Flags) : Nat := let k := fl.toNat; k - k / 2 % 2 * 2

def d (n : Nat) : F64 := F64.ofBits (BitVec.ofNat 64 n)
def s (n : Nat) : F32 := F32.ofBits (BitVec.ofNat 32 n)

/-- One known answer: a description, the result (bits, flags, integer), the
expected result. -/
abbrev Kat := String × (Nat × Nat × Int) × (Nat × Nat × Int)

def r64 (r : F64 × Flags) : Nat × Nat × Int := (r.1.toBits.toNat, cfl r.2, 0)
def r32 (r : F32 × Flags) : Nat × Nat × Int := (r.1.toBits.toNat, cfl r.2, 0)

-- double constants
def one : Nat := 0x3ff0000000000000
def two : Nat := 0x4000000000000000
def three : Nat := 0x4008000000000000
def five : Nat := 0x4014000000000000
def fiveHalf : Nat := 0x4016000000000000
def seven : Nat := 0x401c000000000000
def eight : Nat := 0x4020000000000000
def infD : Nat := 0x7ff0000000000000
def maxD : Nat := 0x7fefffffffffffff
def minSub : Nat := 1
def negD (n : Nat) : Nat := n + 2 ^ 63

/-- The cases common to both targets' `double` (no NaN results). -/
def doubleKats (fmod remainder : F64 → F64 → F64 × Flags) (remquo : F64 → F64 → (F64 × Flags) × Int)
    (frexp : F64 → (F64 × Flags) × Int) (ldexp : RoundingMode → F64 → Int32 → F64 × Flags)
    (scalbln : RoundingMode → F64 → Int64 → F64 × Flags) (ilogb : F64 → Int32 × Flags)
    (logb : F64 → F64 × Flags) (nextafter : F64 → F64 → F64 × Flags)
    (fdim : RoundingMode → F64 → F64 → F64 × Flags) : List Kat :=
  let q (r : (F64 × Flags) × Int) : Nat × Nat × Int := (r.1.1.toBits.toNat, cfl r.1.2, r.2)
  [("fmod(5.5, 2) = 1.5", r64 (fmod (d fiveHalf) (d two)), (0x3ff8000000000000, 0, 0)),
   ("fmod(-5.5, 2) = -1.5", r64 (fmod (d (negD fiveHalf)) (d two)), (negD 0x3ff8000000000000, 0, 0)),
   ("fmod(5.5, -2) = 1.5", r64 (fmod (d fiveHalf) (d (negD two))), (0x3ff8000000000000, 0, 0)),
   ("fmod(-0, 1) = -0", r64 (fmod (d (negD 0)) (d one)), (negD 0, 0, 0)),
   ("fmod(4, 2) = +0", r64 (fmod (d 0x4010000000000000) (d two)), (0, 0, 0)),
   ("fmod(-4, 2) = -0", r64 (fmod (d (negD 0x4010000000000000)) (d two)), (negD 0, 0, 0)),
   ("fmod(3, inf) = 3", r64 (fmod (d three) (d infD)), (three, 0, 0)),
   ("fmod(minsub, max) = minsub", r64 (fmod (d minSub) (d maxD)), (minSub, 0, 0)),
   ("fmod(max, minsub) = +0", r64 (fmod (d maxD) (d minSub)), (0, 0, 0)),
   ("remainder(5, 2) = 1", r64 (remainder (d five) (d two)), (one, 0, 0)),
   ("remainder(7, 2) = -1", r64 (remainder (d seven) (d two)), (negD one, 0, 0)),
   ("remainder(3, 2) = -1", r64 (remainder (d three) (d two)), (negD one, 0, 0)),
   ("remainder(-4, 2) = -0", r64 (remainder (d (negD 0x4010000000000000)) (d two)), (negD 0, 0, 0)),
   ("remquo(7, 2) = (-1, 4)", q (remquo (d seven) (d two)), (negD one, 0, 4)),
   ("remquo(-7, 2) = (1, -4)", q (remquo (d (negD seven)) (d two)), (one, 0, -4)),
   ("remquo(5, -2) = (1, -2)", q (remquo (d five) (d (negD two))), (one, 0, -2)),
   ("remquo(19, 1) = (0, 3)", q (remquo (d 0x4033000000000000) (d one)), (0, 0, 3)),
   ("frexp(8) = (0.5, 4)", q (frexp (d eight)), (0x3fe0000000000000, 0, 4)),
   ("frexp(-3) = (-0.75, 2)", q (frexp (d (negD three))), (negD 0x3fe8000000000000, 0, 2)),
   ("frexp(minsub) = (0.5, -1073)", q (frexp (d minSub)), (0x3fe0000000000000, 0, -1073)),
   ("frexp(-0) = (-0, 0)", q (frexp (d (negD 0))), (negD 0, 0, 0)),
   ("frexp(inf) = (inf, 0)", q (frexp (d infD)), (infD, 0, 0)),
   ("ldexp(1, 1024) = inf", r64 (ldexp .nearestEven (d one) 1024), (infD, 40, 0)),
   ("ldexp(1, 1024) toward zero = max", r64 (ldexp .towardZero (d one) 1024), (maxD, 40, 0)),
   ("ldexp(1, -1074) = minsub, exact", r64 (ldexp .nearestEven (d one) (-1074)), (minSub, 0, 0)),
   ("ldexp(1, -1075) = +0 (tie to even)", r64 (ldexp .nearestEven (d one) (-1075)), (0, 48, 0)),
   ("ldexp(1, -1075) upward = minsub", r64 (ldexp .up (d one) (-1075)), (minSub, 48, 0)),
   ("ldexp(1.5, -1074) = 2 ulps (tie to even)", r64 (ldexp .nearestEven (d 0x3ff8000000000000) (-1074)), (2, 48, 0)),
   ("ldexp(-1, -1100) downward = -minsub", r64 (ldexp .down (d (negD one)) (-1100)), (negD minSub, 48, 0)),
   ("ldexp(max, -1) exact", r64 (ldexp .nearestEven (d maxD) (-1)), (0x7fdfffffffffffff, 0, 0)),
   ("ldexp(-0, 5) = -0", r64 (ldexp .nearestEven (d (negD 0)) 5), (negD 0, 0, 0)),
   ("scalbln(1, 2^40) = inf", r64 (scalbln .nearestEven (d one) (2 ^ 40)), (infD, 40, 0)),
   ("scalbln(minsub, 2^62) upward = inf", r64 (scalbln .up (d minSub) (2 ^ 62)), (infD, 40, 0)),
   ("scalbln(max, -2^62) = +0", r64 (scalbln .nearestEven (d maxD) (-2 ^ 62)), (0, 48, 0)),
   ("ilogb(1) = 0", let r := ilogb (d one); (0, cfl r.2, r.1.toInt), (0, 0, 0)),
   ("ilogb(minsub) = -1074", let r := ilogb (d minSub); (0, cfl r.2, r.1.toInt), (0, 0, -1074)),
   ("ilogb(-max) = 1023", let r := ilogb (d (negD maxD)); (0, cfl r.2, r.1.toInt), (0, 0, 1023)),
   ("ilogb(inf) = INT_MAX, invalid", let r := ilogb (d infD); (0, cfl r.2, r.1.toInt), (0, 1, 2 ^ 31 - 1)),
   ("logb(-8) = 3", r64 (logb (d (negD eight))), (three, 0, 0)),
   ("logb(minsub) = -1074", r64 (logb (d minSub)), (0xc090c80000000000, 0, 0)),
   ("logb(0) = -inf, divide-by-zero", r64 (logb (d 0)), (negD infD, 4, 0)),
   ("logb(-inf) = +inf", r64 (logb (d (negD infD))), (infD, 0, 0)),
   ("nextafter(1, 2)", r64 (nextafter (d one) (d two)), (one + 1, 0, 0)),
   ("nextafter(1, 0)", r64 (nextafter (d one) (d 0)), (0x3fefffffffffffff, 0, 0)),
   ("nextafter(0, -1) = -minsub", r64 (nextafter (d 0) (d (negD one))), (negD minSub, 48, 0)),
   ("nextafter(minsub, 0) = +0", r64 (nextafter (d minSub) (d 0)), (0, 48, 0)),
   ("nextafter(max, inf) = inf", r64 (nextafter (d maxD) (d infD)), (infD, 40, 0)),
   ("nextafter(inf, 0) = max", r64 (nextafter (d infD) (d 0)), (maxD, 0, 0)),
   ("nextafter(+0, -0) = -0", r64 (nextafter (d 0) (d (negD 0))), (negD 0, 0, 0)),
   ("nextafter(2^-1022, 0) is subnormal", r64 (nextafter (d 0x0010000000000000) (d 0)),
     (0x000fffffffffffff, 48, 0)),
   ("fdim(3, 1) = 2", r64 (fdim .nearestEven (d three) (d one)), (two, 0, 0)),
   ("fdim(1, 3) = +0", r64 (fdim .nearestEven (d one) (d three)), (0, 0, 0)),
   ("fdim(-0, +0) = +0", r64 (fdim .nearestEven (d (negD 0)) (d 0)), (0, 0, 0)),
   ("fdim(max, -max) = inf", r64 (fdim .nearestEven (d maxD) (d (negD maxD))), (infD, 40, 0)),
   ("fdim(max, -max) downward = max", r64 (fdim .down (d maxD) (d (negD maxD))), (maxD, 40, 0)),
   ("fdim(1, 2^-60) upward", r64 (fdim .up (d one) (d 0x3c30000000000000)), (one, 32, 0))]

/-- The scales at the ends of `int` and `long` (C11 7.12.6.6, 7.12.6.13):
`INT_MIN` and `INT_MAX` for `ldexp` and `scalbn`, `INT64_MIN` and
`INT64_MAX` for `scalbln`, for one type with the encodings of `1`, the
largest finite value, `+∞` and the sign bit. -/
def extremeKats {T : Type} (tag : String) (ofN : Nat → T) (toN : T → Nat)
    (ldexp scalbn : RoundingMode → T → Int32 → T × Flags) (scalbln : RoundingMode → T → Int64 → T × Flags)
    (one mx inf sgn : Nat) : List Kat :=
  let r (p : T × Flags) : Nat × Nat × Int := (toN p.1, cfl p.2, 0)
  let iMax := Int32.ofInt (2 ^ 31 - 1)
  let iMin := Int32.ofInt (-2 ^ 31)
  let lMax := Int64.ofInt (2 ^ 63 - 1)
  let lMin := Int64.ofInt (-2 ^ 63)
  [(s!"{tag} ldexp(1, INT_MAX) = inf", r (ldexp .nearestEven (ofN one) iMax), (inf, 40, 0)),
   (s!"{tag} ldexp(1, INT_MIN) = +0", r (ldexp .nearestEven (ofN one) iMin), (0, 48, 0)),
   (s!"{tag} ldexp(0, INT_MAX) = 0", r (ldexp .nearestEven (ofN 0) iMax), (0, 0, 0)),
   (s!"{tag} scalbn(-1, INT_MAX) toward zero = -max", r (scalbn .towardZero (ofN (one + sgn)) iMax),
     (mx + sgn, 40, 0)),
   (s!"{tag} scalbn(max, INT_MIN) upward = minsub", r (scalbn .up (ofN mx) iMin), (1, 48, 0)),
   (s!"{tag} scalbn(-inf, INT_MIN) = -inf", r (scalbn .nearestEven (ofN (inf + sgn)) iMin), (inf + sgn, 0, 0)),
   (s!"{tag} scalbln(1, INT64_MAX) = inf", r (scalbln .nearestEven (ofN one) lMax), (inf, 40, 0)),
   (s!"{tag} scalbln(1, INT64_MIN) = +0", r (scalbln .nearestEven (ofN one) lMin), (0, 48, 0)),
   (s!"{tag} scalbln(-minsub, INT64_MIN) downward = -minsub", r (scalbln .down (ofN (1 + sgn)) lMin),
     (1 + sgn, 48, 0)),
   (s!"{tag} scalbln(minsub, INT64_MAX) toward zero = max", r (scalbln .towardZero (ofN 1) lMax), (mx, 40, 0))]

def x86Kats : List Kat :=
  open X86Float in
  doubleKats C.Double.fmodWith C.Double.remainderWith C.Double.remquoWith C.Double.frexpWith
    C.Double.ldexpWith C.Double.scalblnWith C.Double.ilogbWith C.Double.logbWith
    C.Double.nextafterWith C.Double.fdimWith ++
  extremeKats "x86 float" s (fun a => a.toBits.toNat) C.Single.ldexpWith C.Single.scalbnWith
    C.Single.scalblnWith 0x3f800000 0x7f7fffff 0x7f800000 (2 ^ 31) ++
  extremeKats "x86 double" d (fun a => a.toBits.toNat) C.Double.ldexpWith C.Double.scalbnWith
    C.Double.scalblnWith one maxD infD (2 ^ 63) ++
  extremeKats "x87 long double" (fun n => X87.Ext.ofBits (BitVec.ofNat 80 n)) (fun a => a.toBits.toNat)
    C.LongDouble.ldexpWith C.LongDouble.scalbnWith C.LongDouble.scalblnWith
    0x3fff8000000000000000 0x7ffeffffffffffffffff 0x7fff8000000000000000 (2 ^ 79) ++
  -- x86: the default NaN is the QNaN floating-point indefinite; FP_ILOGB0 = FP_ILOGBNAN = INT_MIN
  [("x86 fmod(1, 0) = indefinite, invalid", r64 (C.Double.fmodWith (d one) (d 0)), (0xfff8000000000000, 1, 0)),
   ("x86 remainder(inf, 1) = indefinite, invalid", r64 (C.Double.remainderWith (d infD) (d one)),
     (0xfff8000000000000, 1, 0)),
   ("x86 fmod(sNaN, 1) = quieted, invalid", r64 (C.Double.fmodWith (d 0x7ff0000000000001) (d one)),
     (0x7ff8000000000001, 1, 0)),
   ("x86 nextafter(qNaN, sNaN) = the first, quiet, invalid",
     r64 (C.Double.nextafterWith (d 0x7ff8000000000005) (d 0x7ff0000000000001)), (0x7ff8000000000005, 1, 0)),
   ("x86 ilogb(0) = INT_MIN, invalid", let r := C.Double.ilogbWith (d 0); (0, cfl r.2, r.1.toInt),
     (0, 1, -2 ^ 31)),
   ("x86 ilogb(NaN) = INT_MIN, invalid", let r := C.Double.ilogbWith (d 0x7ff8000000000000);
     (0, cfl r.2, r.1.toInt), (0, 1, -2 ^ 31)),
   ("x86 nexttoward(1, 1.0L) = 1", r64 (C.Double.nexttowardWith (d one)
     (X87.Ext.ofBits (BitVec.ofNat 80 0x3fff8000000000000000))), (one, 0, 0)),
   ("x86 nexttoward(1, 1.0L + 2^-63)", r64 (C.Double.nexttowardWith (d one)
     (X87.Ext.ofBits (BitVec.ofNat 80 0x3fff8000000000000001))), (one + 1, 0, 0)),
   ("x86 nexttoward(+0, -0.0L) = -0", r64 (C.Double.nexttowardWith (d 0)
     (X87.Ext.ofBits (BitVec.ofNat 80 0x80000000000000000000))), (negD 0, 0, 0)),
   ("x86 nexttoward(1, unnormal) = indefinite, invalid", r64 (C.Double.nexttowardWith (d one)
     (X87.Ext.ofBits (BitVec.ofNat 80 0x3fff4000000000000000))), (0xfff8000000000000, 1, 0)),
   ("x86 fmodf(5.5, 2) = 1.5", r32 (C.Single.fmodWith (s 0x40b00000) (s 0x40000000)), (0x3fc00000, 0, 0)),
   ("x86 nextafterf(0, 1) = minsub", r32 (C.Single.nextafterWith (s 0) (s 0x3f800000)), (1, 48, 0)),
   ("x86 frexpf(minsub) = (0.5, -148)", let r := C.Single.frexpWith (s 1); (r.1.1.toBits.toNat, cfl r.1.2, r.2),
     (0x3f000000, 0, -148)),
   ("x87 fmodl(6, 2.5) = 1", let r := C.LongDouble.fmodWith (X87.Ext.ofBits (BitVec.ofNat 80 0x4001c000000000000000)) (X87.Ext.ofBits (BitVec.ofNat 80 0x4000a000000000000000)); (r.1.toBits.toNat, cfl r.2, 0),
     (0x3fff8000000000000000, 0, 0)),
   ("x87 nextafterl(1, 2)", let r := C.LongDouble.nextafterWith (X87.Ext.ofBits (BitVec.ofNat 80 0x3fff8000000000000000)) (X87.Ext.ofBits (BitVec.ofNat 80 0x40008000000000000000)); (r.1.toBits.toNat, cfl r.2, 0),
     (0x3fff8000000000000001, 0, 0)),
   ("x87 ilogbl(2^-16445) = -16445", let r := C.LongDouble.ilogbWith (X87.Ext.ofBits (BitVec.ofNat 80 1));
     (0, cfl r.2, r.1.toInt), (0, 0, -16445)),
   ("x87 fmodl(unnormal, 1) = indefinite, invalid", let r := C.LongDouble.fmodWith (X87.Ext.ofBits (BitVec.ofNat 80 0x3fff4000000000000000)) (X87.Ext.ofBits (BitVec.ofNat 80 0x3fff8000000000000000));
     (r.1.toBits.toNat, cfl r.2, 0), (0xffffc000000000000000, 1, 0))]

def a64Kats : List Kat :=
  open AArch64Float in
  doubleKats C.Double.fmodWith C.Double.remainderWith C.Double.remquoWith C.Double.frexpWith
    C.Double.ldexpWith C.Double.scalblnWith C.Double.ilogbWith C.Double.logbWith
    C.Double.nextafterWith C.Double.fdimWith ++
  extremeKats "a64 float" s (fun a => a.toBits.toNat) C.Single.ldexpWith C.Single.scalbnWith
    C.Single.scalblnWith 0x3f800000 0x7f7fffff 0x7f800000 (2 ^ 31) ++
  extremeKats "a64 double" d (fun a => a.toBits.toNat) C.Double.ldexpWith C.Double.scalbnWith
    C.Double.scalblnWith one maxD infD (2 ^ 63) ++
  extremeKats "a64 long double" (fun n => F128.ofBits (BitVec.ofNat 128 n)) (fun a => a.toBits.toNat)
    C.LongDouble.ldexpWith C.LongDouble.scalbnWith C.LongDouble.scalblnWith
    0x3fff0000000000000000000000000000 0x7ffeffffffffffffffffffffffffffff
    0x7fff0000000000000000000000000000 (2 ^ 127) ++
  -- AArch64: the default NaN is positive; FP_ILOGB0 and FP_ILOGBNAN are those of
  -- `AArch64Float.C.ilogbConsts` (their values are the hardware run's to check)
  [("a64 fmod(1, 0) = default NaN, invalid", r64 (C.Double.fmodWith (d one) (d 0)), (0x7ff8000000000000, 1, 0)),
   ("a64 fmod(sNaN, 1) = quieted, invalid", r64 (C.Double.fmodWith (d 0x7ff0000000000001) (d one)),
     (0x7ff8000000000001, 1, 0)),
   ("a64 ilogb(NaN) = FP_ILOGBNAN, invalid", let r := C.Double.ilogbWith (d 0x7ff8000000000000);
     (0, cfl r.2, r.1.toInt), (0, 1, C.ilogbConsts.ilogbNaN)),
   ("a64 ilogb(-0) = FP_ILOGB0, invalid", let r := C.Double.ilogbWith (d (negD 0));
     (0, cfl r.2, r.1.toInt), (0, 1, C.ilogbConsts.ilogb0)),
   ("a64 ilogbl(+0) = FP_ILOGB0, invalid", let r := C.LongDouble.ilogbWith (F128.ofBits 0);
     (0, cfl r.2, r.1.toInt), (0, 1, C.ilogbConsts.ilogb0)),
   -- `nexttowardl` is `nextafterl`: a quiet NaN `x` and a signalling NaN `y` give
   -- `y` quieted (the signalling NaN first), with invalid
   ("a64 nextafterl(qNaN 1, sNaN 2) = qNaN 2, invalid",
     let r := C.LongDouble.nextafterWith (F128.ofBits (BitVec.ofNat 128 0x7fff8000000000000000000000000001))
       (F128.ofBits (BitVec.ofNat 128 0x7fff0000000000000000000000000002));
     (r.1.toBits.toNat, cfl r.2, 0), (0x7fff8000000000000000000000000002, 1, 0)),
   ("a64 nexttowardl(qNaN 1, sNaN 2) = qNaN 2, invalid",
     let r := C.LongDouble.nexttowardWith (F128.ofBits (BitVec.ofNat 128 0x7fff8000000000000000000000000001))
       (F128.ofBits (BitVec.ofNat 128 0x7fff0000000000000000000000000002));
     (r.1.toBits.toNat, cfl r.2, 0), (0x7fff8000000000000000000000000002, 1, 0)),
   ("a64 remquo(1, +inf) = (1, quotient 0)", let r := C.Double.remquoWith (d one) (d infD);
     (r.1.1.toBits.toNat, cfl r.1.2, r.2), (one, 0, 0)),
   ("a64 nexttoward(1, 1.0L + 2^-112)", r64 (C.Double.nexttowardWith (d one)
     (F128.ofBits (BitVec.ofNat 128 0x3fff0000000000000000000000000001))), (one + 1, 0, 0)),
   ("a64 fmodl(6, 2.5) = 1", let r := C.LongDouble.fmodWith (F128.ofBits (BitVec.ofNat 128 0x40018000000000000000000000000000)) (F128.ofBits (BitVec.ofNat 128 0x40004000000000000000000000000000)); (r.1.toBits.toNat, cfl r.2, 0),
     (0x3fff0000000000000000000000000000, 0, 0)),
   ("a64 frexpl(2^-16494) = (0.5, -16493)", let r := C.LongDouble.frexpWith (F128.ofBits (BitVec.ofNat 128 1));
     (r.1.1.toBits.toNat, cfl r.1.2, r.2), (0x3ffe0000000000000000000000000000, 0, -16493))]

def check (quiet : Bool) : IO (Nat × Nat) := do
  let mut bad := 0
  let all := x86Kats ++ a64Kats
  for (what, got, want) in all do
    if got != want then
      bad := bad + 1
      IO.println s!"  MISMATCH libm-kat {what}: got {got}, expected {want}"
  unless quiet do IO.println s!"libm known answers: {all.length} checked, {bad} failures"
  return (all.length, bad)

end HardwareFloatTest.LibmKat
