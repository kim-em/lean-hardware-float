/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Std.Data.HashSet
import X86Float
import AArch64Float

open IEEEFloat

/-!
# Cases and judgement for the C library oracle of the exact functions

The corpus, the library's answers and the comparison of `libmoracle`
(`HardwareFloatTest/LibmOracleMain.lean`, the oracle `tests/libm/exact_oracle.c`).
Encodings are natural numbers: `float` and `double` are binary32 and
binary64; `long double` is the x87 80-bit format on x86-64 and binary128 on
AArch64.  Test code only.
-/

namespace HardwareFloatTest.LibmOracle

inductive Target | x86 | a64
  deriving BEq, Inhabited

def Target.ofString? : String → Option Target
  | "x86" => some .x86
  | "a64" => some .a64
  | _ => none

/-! ## Encodings -/

/-- An encoding format: its width and exponent width, and whether it has an
explicit integer bit (the x87 format). -/
structure Fmt where
  w : Nat
  e : Nat
  x87 : Bool := false

def Fmt.sigBits (f : Fmt) : Nat := if f.x87 then 64 else f.w - 1 - f.e
def Fmt.maxE (f : Fmt) : Nat := 2 ^ f.e - 1
def Fmt.bexp (f : Fmt) (b : Nat) : Nat := b / 2 ^ f.sigBits % 2 ^ f.e
def Fmt.sig (f : Fmt) (b : Nat) : Nat := b % 2 ^ f.sigBits
/-- The fraction: the significand without the explicit integer bit. -/
def Fmt.frac (f : Fmt) (b : Nat) : Nat := if f.x87 then f.sig b % 2 ^ 63 else f.sig b
def Fmt.isNaN (f : Fmt) (b : Nat) : Bool :=
  f.bexp b == f.maxE && f.frac b != 0 && (!f.x87 || f.sig b / 2 ^ 63 == 1)
/-- A signalling NaN: the top fraction bit clear. -/
def Fmt.isSNaN (f : Fmt) (b : Nat) : Bool :=
  f.isNaN b && (f.frac b / 2 ^ (if f.x87 then 62 else f.sigBits - 1)) % 2 == 0
def Fmt.isInf (f : Fmt) (b : Nat) : Bool :=
  f.bexp b == f.maxE && f.frac b == 0 && (!f.x87 || f.sig b / 2 ^ 63 == 1)
/-- An x87 encoding the floating-point unit does not support as an operand:
a nonzero exponent with the integer bit clear (an unnormal, pseudo-infinity
or pseudo-NaN; Intel SDM Vol. 1 §8.2.2). -/
def Fmt.unsupported (f : Fmt) (b : Nat) : Bool :=
  f.x87 && f.bexp b != 0 && f.sig b / 2 ^ 63 == 0
/-- A non-canonical x87 encoding: an unsupported one, or a pseudo-denormal
(a zero exponent with the integer bit set), which the floating-point unit
reads as the normal of the same value (Intel SDM Vol. 1 §8.2.2). -/
def Fmt.nonCanonical (f : Fmt) (b : Nat) : Bool :=
  f.unsupported b || (f.x87 && f.bexp b == 0 && f.sig b / 2 ^ 63 == 1)
/-- The encoding of sign `s`, biased exponent `be` and fraction `fr` (for
the x87 format the integer bit is set for a nonzero exponent). -/
def Fmt.enc (f : Fmt) (s : Bool) (be fr : Nat) : Nat :=
  (if s then 2 ^ (f.w - 1) else 0) + be * 2 ^ f.sigBits +
    (if f.x87 && be != 0 then 2 ^ 63 else 0) + fr % (if f.x87 then 2 ^ 63 else 2 ^ f.sigBits)

def f32 : Fmt := ⟨32, 8, false⟩
def f64 : Fmt := ⟨64, 11, false⟩
def f80 : Fmt := ⟨80, 15, true⟩
def f128 : Fmt := ⟨128, 15, false⟩

def ldFmt : Target → Fmt
  | .x86 => f80
  | .a64 => f128

def fmtOf (t : Target) : String → Fmt
  | "f" => f32
  | "d" => f64
  | _ => ldFmt t

/-- Special operands: zeros, the extreme subnormals and normals, small
integers and halves, infinities, NaNs (quiet, with a payload, signalling),
with both signs; for the x87 format also unsupported encodings and a
pseudo-denormal. -/
def specials (f : Fmt) : List Nat :=
  let fb := if f.x87 then 63 else f.sigBits
  let bias := 2 ^ (f.e - 1) - 1
  let pos := [f.enc false 0 0, f.enc false 0 1, f.enc false 0 (2 ^ fb - 1), f.enc false 1 0,
    f.enc false 1 1, f.enc false bias 0, f.enc false bias (2 ^ (fb - 1)), f.enc false (bias + 1) 0,
    f.enc false (bias + 1) (2 ^ (fb - 1)), f.enc false (bias - 1) (2 ^ (fb - 1)), f.enc false (bias + 3) 5,
    f.enc false (bias + fb) 0, f.enc false (f.maxE - 1) (2 ^ fb - 1), f.enc false (f.maxE - 1) 0,
    f.enc false f.maxE 0, f.enc false f.maxE (2 ^ (fb - 1)), f.enc false f.maxE (2 ^ (fb - 1) + 0x15),
    f.enc false f.maxE 1]
  let x87extra := if f.x87 then
      [bias * 2 ^ 64 + 2 ^ 62, f.maxE * 2 ^ 64, f.maxE * 2 ^ 64 + 2 ^ 62, 2 ^ 63 + 3]
    else []
  let all := pos ++ x87extra
  all ++ all.map (· + 2 ^ (f.w - 1))

/-! ## Random operands -/

/-- splitmix64. -/
def next (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

/-- `k` random bits. -/
def bits (s : UInt64) (k : Nat) : Nat × UInt64 := Id.run do
  let mut s := s
  let mut v := 0
  for _ in [0:(k + 63) / 64] do
    let (z, s') := next s
    s := s'
    v := v * 2 ^ 64 + z.toNat
  return (v % 2 ^ k, s)

/-- A random finite or special encoding: one in eight has an extreme
exponent (zero or all ones), the rest a uniform exponent; with `near`, an
exponent within 40 of `near`. -/
def randomOf (f : Fmt) (s : UInt64) (near : Option Nat := none) : Nat × UInt64 :=
  let (r, s) := bits s 8
  let (sg, s) := bits s 1
  let (fr, s) := bits s 63
  let (fr2, s) := bits s (if f.x87 then 63 else f.sigBits)
  let fr := fr * 2 ^ 63 + fr2
  let (eu, s) := bits s f.e
  let be := match near with
    | some n => let d := r % 81; Nat.min (f.maxE - 1) ((n + d) - Nat.min (n + d) 40)
    | none => if r % 8 == 0 then (if r / 8 % 2 == 0 then 0 else f.maxE) else Nat.min eu (f.maxE - 1)
  (f.enc (sg == 1) be fr, s)

/-! ## Cases -/

inductive Arg | bits (b : Nat) | int (n : Int) | none
  deriving Inhabited

structure Case where
  fn : String
  ty : String
  rm : String
  x : Nat
  y : Arg
  deriving Inhabited

def hexN (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def Case.line (c : Case) : String :=
  let y := match c.y with | .bits b => hexN b | .int n => toString n | .none => "-"
  s!"{c.fn} {c.ty} {c.rm} {hexN c.x} {y}"

def modes : List (String × RoundingMode) :=
  [("rne", .nearestEven), ("rdn", .down), ("rup", .up), ("rtz", .towardZero)]

def binFns : List String := ["fmod", "remainder", "remquo", "nextafter", "fdim"]
def unFns : List String := ["frexp", "ilogb", "logb"]
def intFns : List String := ["ldexp", "scalbn", "scalbln"]

/-- The exponent arguments: small, at the formats' scaling boundaries, the
`int` extremes, and (for `scalbln`) beyond the range of `int`. -/
def ints (fn : String) : List Int :=
  [0, 1, -1, 2, -2, 10, -10, 64, -64, 128, -149, -150, 1024, -1074, -1075, 1100, -1100, 16383,
   -16383, 16445, -16445, 16446, -16446, 16447, -16496, 20000, -20000, 2147483647, -2147483648] ++
  (if fn == "scalbln" then [2 ^ 40, -2 ^ 40, 2 ^ 63 - 1, -2 ^ 63] else [])

/-- The value of an encoding widened to `long double` (exact), for
`nexttoward`'s `y`. -/
def widen (t : Target) (ty : String) (x : Nat) : Nat :=
  match t, ty with
  | .x86, "f" => (X86Float.X87.Ext.ofF32 (F32.ofBits (BitVec.ofNat 32 x))).toBits.toNat
  | .x86, "d" => (X86Float.X87.Ext.ofF64 (F64.ofBits (BitVec.ofNat 64 x))).toBits.toNat
  | .a64, "f" => (AArch64Float.F128.ofF32 (F32.ofBits (BitVec.ofNat 32 x))).toBits.toNat
  | .a64, "d" => (AArch64Float.F128.ofF64 (F64.ofBits (BitVec.ofNat 64 x))).toBits.toNat
  | _, _ => x

/-- Every case: for each type and function, the specials (pairs of them for
the binary functions) and `n` random operands (pairs with nearby exponents
for half of the binary ones), in each rounding mode. -/
def allCases (t : Target) (seed : UInt64) (n : Nat) : Array Case := Id.run do
  let mut out : Array Case := #[]
  let mut s := seed
  let ld := ldFmt t
  for ty in ["f", "d", "l"] do
    let f := fmtOf t ty
    let sp := specials f
    let mut rnd : Array (Nat × Nat) := #[]
    for i in [0:n] do
      let (x, s1) := randomOf f s
      let (y, s2) := randomOf f s1 (if i % 2 == 0 then some (f.bexp x) else none)
      s := s2
      rnd := rnd.push (x, y)
    let xs := sp ++ rnd.toList.map (·.1)
    let pairs := (sp.flatMap fun x => sp.map fun y => (x, y)) ++ rnd.toList
    for (rmName, _) in modes do
      for fn in binFns do
        for (x, y) in pairs do out := out.push ⟨fn, ty, rmName, x, .bits y⟩
      for fn in unFns do
        for x in xs do out := out.push ⟨fn, ty, rmName, x, .none⟩
      for fn in intFns do
        for x in sp ++ (rnd.toList.take (n / 4)).map (·.1) do
          for k in ints fn do out := out.push ⟨fn, ty, rmName, x, .int k⟩
      -- `nexttoward`: `y` a `long double`: the specials, `x` widened and its neighbours
      for x in xs do
        let w := widen t ty x
        let near := if ld.isNaN w || ld.isInf w || ld.nonCanonical w then [w] else
          [w, w + 1, if ld.frac w == 0 then w else w - 1]
        let ys := (if sp.contains x then specials ld else []) ++ near
        for y in ys do out := out.push ⟨"nexttoward", ty, rmName, x, .bits y⟩
  return out

/-! ## The library's answers -/

/-- The C exceptions of a flag set: the five of C, without the x86 denormal
flag. -/
def cFlags (fl : Flags) : Nat := let k := fl.toNat; k - k / 2 % 2 * 2

/-- The library's result: encoding, exceptions and integer result. -/
abbrev Ans := Nat × Nat × Int

/-- The operations of one C view on one type, `T` the type and `L` its
`long double`. -/
structure Ops (T L : Type) where
  ofN : Nat → T
  toN : T → Nat
  lOfN : Nat → L
  fmod : T → T → T × Flags
  remainder : T → T → T × Flags
  remquo : T → T → (T × Flags) × Int
  frexp : T → (T × Flags) × Int
  ldexp : RoundingMode → T → Int32 → T × Flags
  scalbn : RoundingMode → T → Int32 → T × Flags
  scalbln : RoundingMode → T → Int64 → T × Flags
  ilogb : T → Int32 × Flags
  logb : T → T × Flags
  nextafter : T → T → T × Flags
  nexttoward : T → L → T × Flags
  fdim : RoundingMode → T → T → T × Flags

def Ops.run {T L : Type} (o : Ops T L) (c : Case) (rm : RoundingMode) : Option Ans :=
  let x := o.ofN c.x
  let r1 (r : T × Flags) : Ans := (o.toN r.1, cFlags r.2, 0)
  match c.fn, c.y with
  | "fmod", .bits y => some (r1 (o.fmod x (o.ofN y)))
  | "remainder", .bits y => some (r1 (o.remainder x (o.ofN y)))
  | "remquo", .bits y => let r := o.remquo x (o.ofN y); some (o.toN r.1.1, cFlags r.1.2, r.2)
  | "frexp", _ => let r := o.frexp x; some (o.toN r.1.1, cFlags r.1.2, r.2)
  | "ldexp", .int k => some (r1 (o.ldexp rm x (Int32.ofInt k)))
  | "scalbn", .int k => some (r1 (o.scalbn rm x (Int32.ofInt k)))
  | "scalbln", .int k => some (r1 (o.scalbln rm x (Int64.ofInt k)))
  | "ilogb", _ => let r := o.ilogb x; some (0, cFlags r.2, r.1.toInt)
  | "logb", _ => some (r1 (o.logb x))
  | "nextafter", .bits y => some (r1 (o.nextafter x (o.ofN y)))
  | "nexttoward", .bits y => some (r1 (o.nexttoward x (o.lOfN y)))
  | "fdim", .bits y => some (r1 (o.fdim rm x (o.ofN y)))
  | _, _ => none

section
open X86Float

def x86Single : Ops F32 X87.Ext :=
  { ofN := fun n => F32.ofBits (BitVec.ofNat 32 n), toN := fun a => a.toBits.toNat,
    lOfN := fun n => X87.Ext.ofBits (BitVec.ofNat 80 n),
    fmod := C.Single.fmodWith, remainder := C.Single.remainderWith, remquo := C.Single.remquoWith,
    frexp := C.Single.frexpWith, ldexp := C.Single.ldexpWith, scalbn := C.Single.scalbnWith,
    scalbln := C.Single.scalblnWith, ilogb := C.Single.ilogbWith, logb := C.Single.logbWith,
    nextafter := C.Single.nextafterWith, nexttoward := C.Single.nexttowardWith,
    fdim := C.Single.fdimWith }

def x86Double : Ops F64 X87.Ext :=
  { ofN := fun n => F64.ofBits (BitVec.ofNat 64 n), toN := fun a => a.toBits.toNat,
    lOfN := fun n => X87.Ext.ofBits (BitVec.ofNat 80 n),
    fmod := C.Double.fmodWith, remainder := C.Double.remainderWith, remquo := C.Double.remquoWith,
    frexp := C.Double.frexpWith, ldexp := C.Double.ldexpWith, scalbn := C.Double.scalbnWith,
    scalbln := C.Double.scalblnWith, ilogb := C.Double.ilogbWith, logb := C.Double.logbWith,
    nextafter := C.Double.nextafterWith, nexttoward := C.Double.nexttowardWith,
    fdim := C.Double.fdimWith }

def x87Long : Ops X87.Ext X87.Ext :=
  { ofN := fun n => X87.Ext.ofBits (BitVec.ofNat 80 n), toN := fun a => a.toBits.toNat,
    lOfN := fun n => X87.Ext.ofBits (BitVec.ofNat 80 n),
    fmod := C.LongDouble.fmodWith, remainder := C.LongDouble.remainderWith,
    remquo := C.LongDouble.remquoWith, frexp := C.LongDouble.frexpWith,
    ldexp := C.LongDouble.ldexpWith, scalbn := C.LongDouble.scalbnWith,
    scalbln := C.LongDouble.scalblnWith, ilogb := C.LongDouble.ilogbWith,
    logb := C.LongDouble.logbWith, nextafter := C.LongDouble.nextafterWith,
    nexttoward := C.LongDouble.nexttowardWith, fdim := C.LongDouble.fdimWith }

end

section
open AArch64Float

def a64Single : Ops F32 F128 :=
  { ofN := fun n => F32.ofBits (BitVec.ofNat 32 n), toN := fun a => a.toBits.toNat,
    lOfN := fun n => F128.ofBits (BitVec.ofNat 128 n),
    fmod := C.Single.fmodWith, remainder := C.Single.remainderWith, remquo := C.Single.remquoWith,
    frexp := C.Single.frexpWith, ldexp := C.Single.ldexpWith, scalbn := C.Single.scalbnWith,
    scalbln := C.Single.scalblnWith, ilogb := C.Single.ilogbWith, logb := C.Single.logbWith,
    nextafter := C.Single.nextafterWith, nexttoward := C.Single.nexttowardWith,
    fdim := C.Single.fdimWith }

def a64Double : Ops F64 F128 :=
  { ofN := fun n => F64.ofBits (BitVec.ofNat 64 n), toN := fun a => a.toBits.toNat,
    lOfN := fun n => F128.ofBits (BitVec.ofNat 128 n),
    fmod := C.Double.fmodWith, remainder := C.Double.remainderWith, remquo := C.Double.remquoWith,
    frexp := C.Double.frexpWith, ldexp := C.Double.ldexpWith, scalbn := C.Double.scalbnWith,
    scalbln := C.Double.scalblnWith, ilogb := C.Double.ilogbWith, logb := C.Double.logbWith,
    nextafter := C.Double.nextafterWith, nexttoward := C.Double.nexttowardWith,
    fdim := C.Double.fdimWith }

def a64Long : Ops F128 F128 :=
  { ofN := fun n => F128.ofBits (BitVec.ofNat 128 n), toN := fun a => a.toBits.toNat,
    lOfN := fun n => F128.ofBits (BitVec.ofNat 128 n),
    fmod := C.LongDouble.fmodWith, remainder := C.LongDouble.remainderWith,
    remquo := C.LongDouble.remquoWith, frexp := C.LongDouble.frexpWith,
    ldexp := C.LongDouble.ldexpWith, scalbn := C.LongDouble.scalbnWith,
    scalbln := C.LongDouble.scalblnWith, ilogb := C.LongDouble.ilogbWith,
    logb := C.LongDouble.logbWith, nextafter := C.LongDouble.nextafterWith,
    nexttoward := C.LongDouble.nexttowardWith, fdim := C.LongDouble.fdimWith }

end

def answer (t : Target) (c : Case) : Option Ans :=
  let rm := ((modes.find? (·.1 == c.rm)).map (·.2)).getD .nearestEven
  match t, c.ty with
  | .x86, "f" => x86Single.run c rm
  | .x86, "d" => x86Double.run c rm
  | .x86, _ => x87Long.run c rm
  | .a64, "f" => a64Single.run c rm
  | .a64, "d" => a64Double.run c rm
  | .a64, _ => a64Long.run c rm

/-! ## Fault injection (`scripts/fault-injection.sh`) -/

/-- The functions with an integer output (`intout`). -/
def intOutFns : List String := ["ilogb", "frexp", "remquo"]

/-- The library's answer with a deliberate fault: `swap` the operands of the
binary functions, move a finite nonzero result one encoding (`ulp`), flip
inexact (`flag`), flip the sign of a zero result (`zerosign`), or add one
to the integer output (`intout`): `ilogb`'s result, `frexp`'s exponent and
`remquo`'s quotient. -/
def faulty (fault : String) (t : Target) (c : Case) : Option Ans :=
  let f := fmtOf t c.ty
  match fault with
  | "swap" =>
    match c.y with
    | .bits y => if binFns.contains c.fn then answer t { c with x := y, y := .bits c.x } else answer t c
    | _ => answer t c
  | "ulp" => (answer t c).map fun a =>
    if c.fn != "ilogb" && !f.isNaN a.1 && !f.isInf a.1 && !(f.bexp a.1 == 0 && f.sig a.1 == 0) then
      (a.1 + 1, a.2) else a
  | "flag" => (answer t c).map fun (b, fl, n) => (b, fl ^^^ 32, n)
  | "zerosign" => (answer t c).map fun a =>
    if c.fn != "ilogb" && f.bexp a.1 == 0 && f.sig a.1 == 0 then (a.1 ^^^ 2 ^ (f.w - 1), a.2) else a
  | "intout" => (answer t c).map fun (b, fl, n) =>
    if intOutFns.contains c.fn then (b, fl, n + 1) else (b, fl, n)
  | _ => answer t c

/-- The faults of `faulty`. -/
def faults : List String := ["swap", "ulp", "flag", "zerosign", "intout"]

/-- Whether fault `fault` changes some answer of function `fn`, so that a
run under it must detect it for every type and rounding mode `fn` is
checked in. -/
def faultApplies (fault fn : String) : Bool :=
  match fault with
  | "swap" => binFns.contains fn
  | "ulp" | "zerosign" => fn != "ilogb"
  | "flag" => true
  | "intout" => intOutFns.contains fn
  | _ => false

/-- The detection key of a case: function, type and rounding mode. -/
def Case.key (c : Case) : String := s!"{c.fn}/{c.ty}/{c.rm}"

/-! ## The contract

The library's own answer is checked against the Annex F contract that the C
views are proved to meet (`IEEEFloat.C.FmodPermitted` and the others,
`IEEEFloat/C/LibmPermitted.lean`), independently of the C library's
answer.  The contract of `ldexp`, `scalbn`, `scalbln` and `fdim` is stated
in round to nearest, so in the other modes they are not checked here.  The
scale of `scalbn` is clamped first (`Format.clampScale`), which
`Libm.scalbn_clamp` proves changes nothing, so that `2^n` stays small. -/

section Contract
open IEEEFloat.C

variable {f g : Format}

instance (a : Bits f) (n : Int) (r : Bits f) : Decidable (ScalbnPermitted a n r) := by
  unfold ScalbnPermitted; infer_instance
instance (a r : Bits f) : Decidable (LogbPermitted a r) := by unfold LogbPermitted; infer_instance
instance (a : Bits f) (b : Bits g) (r : Bits f) : Decidable (NexttowardPermitted a b r) := by
  unfold NexttowardPermitted; infer_instance
instance (a b r : Bits f) : Decidable (FdimPermitted a b r) := by unfold FdimPermitted; infer_instance
instance (a r : Bits f) (e : Int) : Decidable (FrexpPermitted a r e) := by
  unfold FrexpPermitted; infer_instance
instance (a b r : Bits f) (q : Int) : Decidable (RemquoPermitted a b r q) := by
  unfold RemquoPermitted; exact instDecidableAnd (dq := instDecidableAnd)
instance (a : Bits f) (n : Int) : Decidable (IlogbPermitted a n) := by
  unfold IlogbPermitted; split
  · split <;> infer_instance
  · infer_instance
  · infer_instance

/-- Whether the result `r` (with integer result `q`) of function `fn` on
`x` (and `y`, or `long double` `yl`, or the scale `k`) meets the contract,
in the specification's format `f`; `none` where the contract states
nothing. -/
def contractOf (fn : String) (rm : RoundingMode) (x : Bits f) (y : Option (Bits f))
    (yl : Option (Bits g)) (k : Int) (r : Bits f) (q : Int) : Option Bool :=
  let scal (n : Int) : Option Bool :=
    if rm == .nearestEven then some (decide (ScalbnPermitted x (f.clampScale n) r)) else none
  match fn with
  | "fmod" => y.map fun y => decide (FmodPermitted x y r)
  | "remainder" => y.map fun y => decide (RemainderPermitted x y r)
  | "remquo" => y.map fun y => decide (RemquoPermitted x y r q)
  | "frexp" => some (decide (FrexpPermitted x r q))
  | "ldexp" => scal (Int32.ofInt k).toInt
  | "scalbn" => scal (Int32.ofInt k).toInt
  | "scalbln" => scal (Int64.ofInt k).toInt
  | "ilogb" => some (decide (IlogbPermitted x q))
  | "logb" => some (decide (LogbPermitted x r))
  | "nextafter" => y.map fun y => decide (NextafterPermitted x y r)
  | "nexttoward" => yl.map fun y => decide (NexttowardPermitted x y r)
  | "fdim" => if rm == .nearestEven then y.map fun y => decide (FdimPermitted x y r) else none
  | _ => none

/-- The contract of the library's answer `r` to case `c` on target `t`.
For the x87 `long double` the contract is stated on the operand values of
supported encodings (`X86Float.C.LongDouble.fmod_permitted` and the others):
the answer must be the canonical encoding of a permitted value, and the
case is not checked when an operand is unsupported. -/
def contract (t : Target) (c : Case) (r : Ans) : Option Bool :=
  let rm := ((modes.find? (·.1 == c.rm)).map (·.2)).getD .nearestEven
  let k := match c.y with | .int k => k | _ => 0
  let yN := match c.y with | .bits b => some b | _ => none
  let b32 (n : Nat) : Bits Format.binary32 := BitVec.ofNat _ n
  let b64 (n : Nat) : Bits Format.binary64 := BitVec.ofNat _ n
  let b128 (n : Nat) : Bits Format.binary128 := BitVec.ofNat _ n
  let xt (n : Nat) : Bits X86Float.X87.fmt :=
    X86Float.C.towardValue (X86Float.X87.Ext.ofBits (BitVec.ofNat 80 n))
  match t, c.ty with
  | .x86, "f" => contractOf c.fn rm (b32 c.x) (yN.map b32) (yN.map xt) k (b32 r.1) r.2.2
  | .x86, "d" => contractOf c.fn rm (b64 c.x) (yN.map b64) (yN.map xt) k (b64 r.1) r.2.2
  | .x86, _ =>
    let e (n : Nat) := X86Float.X87.Ext.ofBits (BitVec.ofNat 80 n)
    let v (n : Nat) := X86Float.C.LongDouble.val (e n)
    let s (n : Nat) := X86Float.C.LongDouble.supp (e n)
    if !(s c.x && (yN.map s).getD true) then none
    else
      let rc := v r.1
      let canonical := c.fn == "ilogb" || (X86Float.X87.ofCanon rc).toNat == r.1
      (contractOf (if c.fn == "nexttoward" then "nextafter" else c.fn) rm (v c.x) (yN.map v)
        (yN.map v) k rc r.2.2).map (· && canonical)
  | .a64, "f" => contractOf c.fn rm (b32 c.x) (yN.map b32) (yN.map b128) k (b32 r.1) r.2.2
  | .a64, "d" => contractOf c.fn rm (b64 c.x) (yN.map b64) (yN.map b128) k (b64 r.1) r.2.2
  | .a64, _ => contractOf c.fn rm (b128 c.x) (yN.map b128) (yN.map b128) k (b128 r.1) r.2.2

/-- The contract check of one case: checked, failed. -/
structure ContractTally where
  checked : Nat := 0
  notApplicable : Nat := 0
  failures : Nat := 0
  shown : Array String := #[]
  /-- The keys (`Case.key`) of the cases checked, and of those that failed. -/
  keys : Std.HashSet String := {}
  failedKeys : Std.HashSet String := {}

def ContractTally.add (t : ContractTally) (tgt : Target) (c : Case) (lib : Ans) : ContractTally :=
  match contract tgt c lib with
  | none => { t with notApplicable := t.notApplicable + 1 }
  | some true => { t with checked := t.checked + 1, keys := t.keys.insert c.key }
  | some false =>
    { t with checked := t.checked + 1, failures := t.failures + 1, keys := t.keys.insert c.key,
             failedKeys := t.failedKeys.insert c.key,
             shown := if t.shown.size < 20 then t.shown.push s!"{c.line}: library {hexN lib.1} {hexN lib.2.1} {lib.2.2}" else t.shown }

def ContractTally.print (t : ContractTally) : IO Unit := do
  for s in t.shown do IO.println s!"CONTRACT {s}"
  IO.println s!"contract (IEEEFloat.C.*Permitted) of the library's answers: {t.checked} checked, {t.failures} failures, {t.notApplicable} not covered (directed rounding of ldexp, scalbn, scalbln, fdim; unsupported x87 operands)"

end Contract

/-! ## Judgement -/

/-- An oracle line `R <bits> <flags> <n>`. -/
def parseAns (s : String) : Option Ans :=
  match s.splitOn " " with
  | ["R", b, fl, n] =>
    let hex (t : String) : Option Nat := t.toList.foldlM (init := 0) fun acc ch =>
      if '0' ≤ ch && ch ≤ '9' then some (acc * 16 + (ch.toNat - '0'.toNat))
      else if 'a' ≤ ch && ch ≤ 'f' then some (acc * 16 + (ch.toNat - 'a'.toNat + 10)) else none
    match hex b, hex fl, n.toInt? with
    | some b, some fl, some n => some (b, fl, n)
    | _, _, _ => none
  | _ => none

/-- The tallies of a run: checks per function, failures, oracle errors, and
the open choices observed. -/
structure Tally where
  perFn : List (String × Nat) := []
  failures : Nat := 0
  shown : Array String := #[]
  errors : Nat := 0
  nanPayloadSame : Nat := 0
  nanPayloadDiffer : Nat := 0
  nanPayloadExample : Option String := none
  snanFlagsSame : Nat := 0
  snanFlagsDiffer : Nat := 0
  snanFlagsExample : Option String := none
  remquoSame : Nat := 0
  remquoLow3 : Nat := 0
  remquoNaN : Nat := 0
  frexpSpecial : List (Int × Int) := []
  unsupportedSame : Nat := 0
  unsupportedDiffer : Nat := 0
  unsupportedExample : Option String := none
  zeroSign : Nat := 0
  zeroSignExample : Option String := none
  /-- The keys (`Case.key`) of the cases compared, and of those that failed. -/
  keys : Std.HashSet String := {}
  failedKeys : Std.HashSet String := {}

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  if l.any (·.1 == k) then l.map fun (a, n) => if a == k then (a, n + 1) else (a, n) else l ++ [(k, 1)]

def showAns (a : Ans) : String := s!"{hexN a.1} {hexN a.2.1} {a.2.2}"

def Tally.add (t : Tally) (tgt : Target) (c : Case) (got : String) (fault : String := "none") :
    Tally := Id.run do
  let mut t := { t with perFn := bump t.perFn s!"{c.fn}/{c.ty}", keys := t.keys.insert c.key }
  let some ora := parseAns got | return { t with errors := t.errors + 1 }
  let some lib := faulty fault tgt c | return { t with errors := t.errors + 1 }
  let f := fmtOf tgt c.ty
  let yf := if c.fn == "nexttoward" then ldFmt tgt else f
  let yb := match c.y with | .bits b => some b | _ => none
  let what := s!"{c.line}: oracle {showAns ora}, library {showAns lib}"
  -- non-canonical x87 encodings: reported
  if f.nonCanonical c.x || (yb.map yf.nonCanonical).getD false then
    if ora == lib then return { t with unsupportedSame := t.unsupportedSame + 1 }
    return { t with unsupportedDiffer := t.unsupportedDiffer + 1,
                    unsupportedExample := t.unsupportedExample <|> some what }
  let snanIn := f.isSNaN c.x || (yb.map yf.isSNaN).getD false
  let mut ok := true
  -- the encoding: a NaN result's payload is reported
  let isBitsFn := c.fn != "ilogb"
  let bothNaN := isBitsFn && f.isNaN ora.1 && f.isNaN lib.1
  let signBit := 2 ^ (f.w - 1)
  let isZero (b : Nat) : Bool := f.bexp b == 0 && f.sig b == 0
  -- a zero remainder has the sign of `x` (IEEE 754-2019 §5.3.1, C11 F.10.7.2):
  -- an oracle zero of the other sign is the oracle's deviation, reported
  let zeroDev := (c.fn == "remainder" || c.fn == "remquo") && isZero ora.1 && isZero lib.1 &&
    ora.1 != lib.1 && lib.1 / signBit == c.x / signBit % 2
  if zeroDev then
    t := { t with zeroSign := t.zeroSign + 1, zeroSignExample := t.zeroSignExample <|> some what }
  else if bothNaN then
    if ora.1 == lib.1 then t := { t with nanPayloadSame := t.nanPayloadSame + 1 }
    else t := { t with nanPayloadDiffer := t.nanPayloadDiffer + 1,
                       nanPayloadExample := t.nanPayloadExample <|> some what }
  else if ora.1 != lib.1 then ok := false
  -- the exceptions: those of a signalling NaN operand are reported
  if snanIn then
    if ora.2.1 == lib.2.1 then t := { t with snanFlagsSame := t.snanFlagsSame + 1 }
    else t := { t with snanFlagsDiffer := t.snanFlagsDiffer + 1,
                       snanFlagsExample := t.snanFlagsExample <|> some what }
  else if ora.2.1 != lib.2.1 then ok := false
  -- the integer result
  let (on, ln) := (ora.2.2, lib.2.2)
  match c.fn with
  | "remquo" =>
    if bothNaN then t := { t with remquoNaN := t.remquoNaN + 1 }
    else
      -- a nonzero stored quotient has the sign of `x / y` (7.12.10.3), whatever
      -- its low three bits: the sign bit of `x` differs from that of `y`
      let neg := (c.x / signBit % 2 == 1) != ((yb.map (· / signBit % 2 == 1)).getD false)
      if on != 0 && (on < 0) != neg then ok := false
      else if on == ln then t := { t with remquoSame := t.remquoSame + 1 }
      else if on.natAbs % 8 == ln.natAbs % 8 then t := { t with remquoLow3 := t.remquoLow3 + 1 }
      else ok := false
  | "frexp" =>
    if f.isNaN c.x || f.isInf c.x then
      unless t.frexpSpecial.contains (on, ln) do t := { t with frexpSpecial := t.frexpSpecial ++ [(on, ln)] }
    else if on != ln then ok := false
  | _ => if on != ln then ok := false
  if !ok then
    t := { t with failures := t.failures + 1, failedKeys := t.failedKeys.insert c.key }
    let key := s!"{c.fn} {c.ty} "
    if t.shown.size < 60 && (t.shown.filter (·.startsWith key)).size < 4 then
      t := { t with shown := t.shown.push what }
  return t

def Tally.print (t : Tally) : IO Unit := do
  for s in t.shown do IO.println s!"MISMATCH {s}"
  IO.println s!"checks per function and type: {t.perFn.map fun (k, n) => s!"{k} {n}"}"
  IO.println s!"open: NaN result payload same {t.nanPayloadSame}, different {t.nanPayloadDiffer}{(t.nanPayloadExample.map (s!" (e.g. {·})")).getD ""}"
  IO.println s!"open: exceptions with a signalling NaN operand same {t.snanFlagsSame}, different {t.snanFlagsDiffer}{(t.snanFlagsExample.map (s!" (e.g. {·})")).getD ""}"
  IO.println s!"open: remquo quotient equal {t.remquoSame}, equal in its low three bits only {t.remquoLow3} (a nonzero host quotient must have the sign of x / y), NaN result (not compared) {t.remquoNaN}"
  IO.println s!"open: frexp exponent of an infinity or NaN (oracle, library): {t.frexpSpecial}"
  IO.println s!"oracle deviation: zero remainder without the sign of x {t.zeroSign}{(t.zeroSignExample.map (s!" (e.g. {·})")).getD ""}"
  IO.println s!"open: non-canonical x87 operands (unsupported, pseudo-denormal) same {t.unsupportedSame}, different {t.unsupportedDiffer}{(t.unsupportedExample.map (s!" (e.g. {·})")).getD ""}"

/-- The keys a run under `fault` must detect and did not: those of the
cases checked (`keys`) whose function the fault applies to, without a
failure (`failedKeys`), sorted. -/
def undetected (fault : String) (keys failedKeys : Std.HashSet String) : List String :=
  if fault == "none" then [] else
  (keys.toList.filter fun k =>
    faultApplies fault ((k.splitOn "/").headD "") && !failedKeys.contains k).mergeSort (· ≤ ·)

end HardwareFloatTest.LibmOracle
