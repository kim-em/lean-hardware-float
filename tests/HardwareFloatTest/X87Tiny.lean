/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import HardwareFloatTest.Fault
import HardwareFloatTest.Hex

open IEEEFloat

/-!
# Exhaustive tests of the explicit-integer-bit encodings (block `x87-tiny`)

The encoding layer (`IEEEFloat.Explicit`) on every
pattern of the explicit-bit forms of the tiny formats `⟨3, 3⟩`
(`Format.tiny33`, 128 patterns), `⟨3, 4⟩` and `⟨4, 3⟩` (256 each), against
a field-by-field reading written here (sign, biased exponent, integer bit
`J`, fraction, by division of the pattern):

* `xencode (xdecode x) = x`, and `xdecode` tags `x` canonical exactly when
  `J` is the implied bit;
* `XBits.cls` against the class read from the fields (Intel SDM Vol. 1
  §8.2.2: biased exponent 0 with `J = 1` a pseudo-denormal, all ones with
  `J = 0` a pseudo-infinity or pseudo-NaN, any other with `J = 0` an
  unnormal);
* `jbit`, `sign`, `bexp`, `frac`, `isCanonical`, `neg` and `abs` against the
  fields; `ofCanon` of the `J`-dropped bits of a canonical pattern is the
  pattern;
* `XBits.operand`: a canonical pattern is its `J`-dropped bits, a
  pseudo-denormal the normal of biased exponent 1 with the same sign and
  fraction, flagged as a denormal operand, of the same value (`toRat?` on
  both sides against the value computed from the fields), an unsupported
  pattern `none`; and `XBits.toRat?` against that value;
* the derived `DecidableEq`, `Repr` and `Inhabited` of `XValue` and `XClass`
  (`checkXInstances`).

Then the conversions between each of these explicit formats and the tiny
IEEE formats `⟨3, 3⟩ ⟨2, 3⟩ ⟨3, 4⟩ ⟨4, 3⟩ ⟨2, 4⟩`, through wrappers shaped as
`X86Float.X87.fstTo` and `X86Float.X87.fldFrom` but in every rounding mode
of the x87 rounding control (`nearestEven down up towardZero`):

* store (explicit to IEEE): `XBits.operand`, then `Spec.convert
  x87StorePolicy rm`; an unsupported operand gives the default NaN with
  invalid;
* load (IEEE to explicit): `Spec.convert x87Policy rm`, then `ofCanon`.

The oracle reads the source's fields, rounds its exact value directly
(locating the binade, rounding to the quantum of the binade, clamped at
the subnormal quantum; overflow if the value rounded with an unbounded
exponent range exceeds the largest finite value; tininess after
rounding), and writes the result's fields, `J` included.  NaNs are quieted
by setting the top fraction bit, with the fraction then padded with zeros
or truncated at the bottom (SDM Vol. 1 §4.8.3.5), invalid iff signalling;
the default NaN is the negative quiet NaN with zero payload (the *QNaN
floating-point indefinite*).  Result bits and all six flags are compared;
the denormal-operand flag is expected on a load from an IEEE subnormal
and never on a store.

`--fault ulp|nan|flag|zerosign` perturbs the conversion results, `--fault
ulp` also the operand bits of the encoding checks.  The run prints how
many oracle outcomes raise each flag, so that a vacuous oracle shows.
-/

namespace HardwareFloatTest.X87Tiny

open X86Float

/-- A tiny format by its exponent width and precision. -/
structure Fmt where
  e : Nat
  p : Nat
deriving BEq

instance : ToString Fmt := ⟨fun t => s!"({t.e},{t.p})"⟩

def Fmt.fmt (t : Fmt) : Format := ⟨t.e, t.p⟩
def Fmt.bias (t : Fmt) : Nat := 2 ^ (t.e - 1) - 1
def Fmt.emin (t : Fmt) : Int := 1 - (t.bias : Int)
def Fmt.maxE (t : Fmt) : Nat := 2 ^ t.e - 1
/-- Trailing fraction bits. -/
def Fmt.fb (t : Fmt) : Nat := t.p - 1

def q2 (k : Int) : Rat :=
  if 0 ≤ k then ((2 ^ k.toNat : Nat) : Rat) else 1 / ((2 ^ (-k).toNat : Nat) : Rat)

def Fmt.maxF (t : Fmt) : Rat := ((2 ^ t.p - 1 : Nat) : Rat) * q2 ((t.bias : Int) - t.fb)

/-- The fields of a pattern: sign, biased exponent, integer bit (always
false for an IEEE pattern, where it is implied), fraction. -/
structure Fields where
  s : Bool
  bexp : Nat
  j : Bool
  frac : Nat

/-- Read an explicit-bit pattern (`1 + e + p` bits). -/
def readX (t : Fmt) (n : Nat) : Fields :=
  { s := n / 2 ^ (t.e + t.p) % 2 == 1, bexp := n / 2 ^ t.p % 2 ^ t.e,
    j := n / 2 ^ t.fb % 2 == 1, frac := n % 2 ^ t.fb }

/-- Read an IEEE pattern (`e + p` bits). -/
def readI (t : Fmt) (n : Nat) : Fields :=
  { s := n / 2 ^ (t.e + t.fb) % 2 == 1, bexp := n / 2 ^ t.fb % 2 ^ t.e,
    j := false, frac := n % 2 ^ t.fb }

def isQuietFrac (t : Fmt) (frac : Nat) : Bool := frac / 2 ^ (t.fb - 1) % 2 == 1

/-- The class of an explicit-bit pattern from its fields. -/
def clsX (t : Fmt) (x : Fields) : XClass :=
  if x.bexp = 0 then
    if x.j then .pseudoDenormal else if x.frac = 0 then .canonical .zero else .canonical .subnormal
  else if x.bexp = t.maxE then
    if x.j then
      if x.frac = 0 then .canonical .infinite
      else if isQuietFrac t x.frac then .canonical .qnan else .canonical .snan
    else if x.frac = 0 then .pseudoInfinity else .pseudoNaN
  else if x.j then .canonical .normal else .unnormal

/-- The value of a finite pattern, from its significand (the integer bit
`J` and the fraction) at the exponent of biased exponent `max bexp 1`. -/
def finiteValue (t : Fmt) (s : Bool) (bexp sig : Nat) : Rat :=
  let v : Rat := (sig : Rat) * q2 ((max bexp 1 : Nat) - (t.bias : Int) - t.fb)
  if s then -v else v

/-- The value of an explicit-bit pattern: canonical finite and
pseudo-denormal patterns only. -/
def valueX (t : Fmt) (x : Fields) : Option Rat :=
  match clsX t x with
  | .canonical .zero | .canonical .subnormal | .canonical .normal | .pseudoDenormal =>
    some (finiteValue t x.s x.bexp ((if x.j then 2 ^ t.fb else 0) + x.frac))
  | _ => none

/-- The IEEE pattern with these sign, biased exponent and fraction fields. -/
def encI (t : Fmt) (s : Bool) (bexp frac : Nat) : Nat :=
  (if s then 2 ^ (t.e + t.fb) else 0) + bexp * 2 ^ t.fb + frac

/-! ## The rounding oracle -/

/-- A result by its fields: `sig` is the full significand, with the
integer bit (`2^(p-1)`) set for a normal, infinity or NaN. -/
structure R where
  s : Bool
  bexp : Nat
  sig : Nat

def R.ieee (t : Fmt) (r : R) : Nat := encI t r.s r.bexp (r.sig % 2 ^ t.fb)
def R.explicit (t : Fmt) (r : R) : Nat :=
  (if r.s then 2 ^ (t.e + t.p) else 0) + r.bexp * 2 ^ t.p + r.sig

/-- `⌊log₂ a⌋` for `a > 0`. -/
def flog2 (a : Rat) : Int := Id.run do
  let mut k : Int := 0
  while q2 (k + 1) ≤ a do k := k + 1
  while a < q2 k do k := k - 1
  return k

/-- Round `a ≥ 0` to a multiple of `u` in mode `rm`, for a value of sign `neg`. -/
def roundMag (a u : Rat) (rm : RoundingMode) (neg : Bool) : Rat :=
  let m := a / u
  let fl := m.floor
  let fr := m - fl
  let up : Bool := match rm with
    | .nearestEven => fr > 1 / 2 || (fr == 1 / 2 && fl % 2 == 1)
    | .nearestAway => fr ≥ 1 / 2
    | .towardZero | .odd => false
    | .up => !neg && fr > 0
    | .down => neg && fr > 0
  ((if up then fl + 1 else fl : Int) : Rat) * u

/-- Round the finite value `q` (of sign `s`, for zeros) to `t`. -/
def roundTo (t : Fmt) (rm : RoundingMode) (s : Bool) (q : Rat) : R × Flags :=
  if q == 0 then (⟨s, 0, 0⟩, {}) else
  let neg := decide (q < 0)
  let a := if neg then -q else q
  let k := flog2 a
  let rU := roundMag a (q2 (k - t.fb)) rm neg
  if rU > t.maxF then
    let toInf := match rm with
      | .nearestEven | .nearestAway => true
      | .towardZero | .odd => false
      | .up => !neg
      | .down => neg
    (if toInf then ⟨neg, t.maxE, 2 ^ t.fb⟩ else ⟨neg, t.maxE - 1, 2 ^ t.p - 1⟩,
      { overflow := true, precision := true })
  else
    let r := roundMag a (q2 (max k t.emin - t.fb)) rm neg
    let inexact := r != a
    let fl : Flags := { underflow := decide (rU < q2 t.emin) && inexact, precision := inexact }
    if r == 0 then (⟨neg, 0, 0⟩, fl) else
    let k' := flog2 r
    if k' < t.emin then (⟨neg, 0, (r / q2 (t.emin - t.fb)).floor.toNat⟩, fl)
    else (⟨neg, (k' + t.bias).toNat, (r / q2 (k' - t.fb)).floor.toNat⟩, fl)

/-- A NaN of `src` with fraction `frac`, converted to `dst`. -/
def nanTo (src dst : Fmt) (s : Bool) (frac : Nat) : R × Flags :=
  let qf := frac ||| 2 ^ (src.fb - 1)
  let f' := if dst.fb ≥ src.fb then qf * 2 ^ (dst.fb - src.fb) else qf / 2 ^ (src.fb - dst.fb)
  (⟨s, dst.maxE, 2 ^ dst.fb + f'⟩, { invalid := !isQuietFrac src frac })

def defaultNaN (t : Fmt) : R := ⟨true, t.maxE, 2 ^ t.fb + 2 ^ (t.fb - 1)⟩

/-- The oracle of a store of the explicit pattern `n` of `X` to `D`. -/
def storeOracle (X D : Fmt) (rm : RoundingMode) (n : Nat) : Nat × Flags :=
  let x := readX X n
  let (r, fl) := match clsX X x with
    | .canonical .infinite => ((⟨x.s, D.maxE, 2 ^ D.fb⟩ : R), ({} : Flags))
    | .canonical .qnan | .canonical .snan => nanTo X D x.s x.frac
    | .unnormal | .pseudoInfinity | .pseudoNaN => (defaultNaN D, { invalid := true })
    | _ => roundTo D rm x.s ((valueX X x).getD 0)
  (r.ieee D, fl)

/-- The oracle of a load of the IEEE pattern `n` of `D` to `X`. -/
def loadOracle (D X : Fmt) (rm : RoundingMode) (n : Nat) : Nat × Flags :=
  let a := readI D n
  let (r, fl) :=
    if a.bexp = D.maxE then
      if a.frac = 0 then ((⟨a.s, X.maxE, 2 ^ X.fb⟩ : R), ({} : Flags))
      else nanTo D X a.s a.frac
    else
      let sig := (if a.bexp = 0 then 0 else 2 ^ D.fb) + a.frac
      let (r, fl) := roundTo X rm a.s (finiteValue D a.s a.bexp sig)
      (r, { fl with denormal := a.bexp == 0 && a.frac != 0 })
  (r.explicit X, fl)

/-! ## The specification side -/

/-- A store, shaped as `X87.fstTo`. -/
def specStore (X D : Fmt) (rm : RoundingMode) (n : Nat) : Nat × Flags :=
  let x : XBits X.fmt := BitVec.ofNat _ n
  match XBits.operand x with
  | none => ((NaN.default D.fmt).toNat, { invalid := true })
  | some (b, _) =>
    let r := IEEEFloat.Spec.convert x87StorePolicy rm X.fmt D.fmt b
    (r.1.toNat, r.2)

/-- A load, shaped as `X87.fldFrom` but in mode `rm`. -/
def specLoad (D X : Fmt) (rm : RoundingMode) (n : Nat) : Nat × Flags :=
  let a : Bits D.fmt := BitVec.ofNat _ n
  let r := IEEEFloat.Spec.convert x87Policy rm D.fmt X.fmt a
  ((XBits.ofCanon r.1).toNat, r.2)

/-! ## Checks -/

def explicitFormats : List Fmt := [⟨3, 3⟩, ⟨3, 4⟩, ⟨4, 3⟩]
def ieeeFormats : List Fmt := [⟨3, 3⟩, ⟨2, 3⟩, ⟨3, 4⟩, ⟨4, 3⟩, ⟨2, 4⟩]
def x87Modes : List RoundingMode := [.nearestEven, .down, .up, .towardZero]

def modeName : RoundingMode → String
  | .nearestEven => "nearestEven" | .nearestAway => "nearestAway" | .up => "up"
  | .down => "down" | .towardZero => "towardZero" | .odd => "odd"

/-- Check every encoding property of the explicit pattern `n` of `X`;
`none` if all hold, else the failed properties. -/
def checkPattern (fault : FaultKind) (X : Fmt) (n : Nat) : Option String :=
  let x : XBits X.fmt := BitVec.ofNat _ n
  let fl := readX X n
  let c := clsX X fl
  let dropped := encI X fl.s fl.bexp fl.frac
  let canonical := match c with | .canonical _ => true | _ => false
  let expOperand : Option (Nat × Bool) := match c with
    | .canonical _ => some (dropped, false)
    | .pseudoDenormal => some (encI X fl.s 1 fl.frac, true)
    | _ => none
  let gotOperand := (XBits.operand x).map fun (b, d) =>
    ((if fault == .ulp then b.toNat ^^^ 1 else b.toNat), d)
  -- the value of the operand's bits, for a pseudo-denormal as for the rest
  let operandValue : Option Rat := (XBits.operand x).bind fun (b, _) => b.toRat?
  let signMask := 2 ^ (X.e + X.p)
  let checks : List (String × Bool) := [
    ("xencode (xdecode x) = x", xencode (xdecode x) == x),
    ("xdecode tag", match xdecode x with
      | .canonical b => canonical && b.toNat == dropped
      | .noncanonical b => !canonical && b.toNat == dropped),
    ("cls", XBits.cls x == c),
    ("jbit", XBits.jbit x == fl.j),
    ("sign", XBits.sign x == fl.s),
    ("bexp", XBits.bexp x == fl.bexp),
    ("frac", XBits.frac x == fl.frac),
    ("isCanonical", XBits.isCanonical x == canonical),
    ("ofCanon", !canonical || XBits.ofCanon (BitVec.ofNat X.fmt.width dropped) == x),
    ("neg", (XBits.neg x).toNat == n ^^^ signMask),
    ("abs", (XBits.abs x).toNat == n % signMask),
    ("operand", gotOperand == expOperand),
    ("operand value", operandValue == valueX X fl),
    ("toRat?", XBits.toRat? x == valueX X fl)]
  match checks.filter (!·.2) with
  | [] => none
  | bad => some (", ".intercalate (bad.map (·.1)))

/-- A fault applied to a conversion result of format `t` (explicit or not). -/
def perturb (fault : FaultKind) (ex : Bool) (t : Fmt) (r : Nat × Flags) : Nat × Flags :=
  let f := if ex then readX t r.1 else readI t r.1
  let finite := f.bexp != t.maxE
  let zero := finite && f.bexp == 0 && f.frac == 0 && !f.j
  let signBit := if ex then 2 ^ (t.e + t.p) else 2 ^ (t.e + t.fb)
  match fault with
  | .ulp => if finite && !zero then (r.1 ^^^ 1, r.2) else r
  | .flag => (r.1, { r.2 with precision := !r.2.precision })
  | .zeroSign => if zero then (r.1 ^^^ signBit, r.2) else r
  -- the lowest fraction bit of a NaN is never its quiet bit (p ≥ 3)
  | .nanPayload => if !finite && f.frac != 0 then (r.1 ^^^ 1, r.2) else r
  | _ => r

def tally (seen : Array Nat) (fl : Flags) : Array Nat :=
  let bump (a : Array Nat) (i : Nat) (b : Bool) := if b then a.modify i (· + 1) else a
  bump (bump (bump (bump (bump seen 0 fl.invalid) 1 fl.denormal) 2 fl.overflow) 3 fl.underflow)
    4 fl.precision

def showFlags (fl : Flags) : String :=
  let names := [(fl.invalid, "IE"), (fl.denormal, "DE"), (fl.divByZero, "ZE"),
    (fl.overflow, "OE"), (fl.underflow, "UE"), (fl.precision, "PE")]
  let s := " ".intercalate ((names.filter (·.1)).map (·.2))
  if s.isEmpty then "-" else s

def showR (r : Nat × Flags) : String := s!"0x{toHex r.1 2} [{showFlags r.2}]"

/-- The derived instances of `XValue` and `XClass` on compiled code: on
every pair of explicit patterns of `⟨3, 3⟩`, `xdecode` values are equal
exactly when the patterns are (`DecidableEq`, as `xdecode` is injective);
`Repr` prints the constructor and the dropped-`J` bits; and the `Inhabited`
defaults are the canonical zero.  Returns (checks, failures). -/
def checkXInstances : IO (Nat × Nat) := do
  let f := Format.tiny33
  let xs : List (XBits f) := (List.range (2 ^ (f.width + 1))).map (BitVec.ofNat _)
  let mut checked := 0
  let mut bad := 0
  for x in xs do
    let v := xdecode x
    let want := match v with
      | .canonical b => s!"IEEEFloat.XValue.canonical {reprStr b}"
      | .noncanonical b => s!"IEEEFloat.XValue.noncanonical {reprStr b}"
    checked := checked + 1
    if reprStr v != want then bad := bad + 1; IO.println s!"FAIL XValue repr {x.toNat}: {reprStr v}"
    for y in xs do
      checked := checked + 1
      if (v == xdecode y) != (x == y) then bad := bad + 1; IO.println s!"FAIL XValue eq {x.toNat} {y.toNat}"
  let kats := [(default : XValue f) == .canonical 0, (default : XClass) == .canonical .zero,
    reprStr (XClass.canonical .qnan) == "IEEEFloat.XClass.canonical (IEEEFloat.FpClass.qnan)",
    reprStr XClass.pseudoDenormal == "IEEEFloat.XClass.pseudoDenormal"]
  checked := checked + kats.length
  let kb := (kats.filter (! ·)).length
  if kb != 0 then IO.println s!"FAIL XValue/XClass known answers: {kats}"
  IO.println s!"  XValue and XClass instances: {checked} checked, {bad + kb} failures"
  return (checked, bad + kb)

def check (fault : FaultKind) (maxReport : Nat := 20) : IO (Nat × Nat) := do
  IO.println "explicit-integer-bit encodings and x87-style conversions on tiny formats"
  let mut checked := 0
  let mut failures := 0
  let mut reported := 0
  -- oracle outcomes raising IE DE OE UE PE
  let mut seen : Array Nat := #[0, 0, 0, 0, 0]
  for X in explicitFormats do
    let mut c := 0
    let mut bad := 0
    for n in List.range (2 ^ (X.e + X.p + 1)) do
      c := c + 1
      if let some msg := checkPattern fault X n then
        bad := bad + 1
        if reported < maxReport then
          IO.println s!"MISMATCH encoding {X} 0x{toHex n 2}: {msg}"
          reported := reported + 1
    IO.println s!"  encodings {X}: {c} checked, {bad} failures"
    checked := checked + c
    failures := failures + bad
    for D in ieeeFormats do
      let mut cc := 0
      let mut cbad := 0
      for rm in x87Modes do
        for n in List.range (2 ^ (X.e + X.p + 1)) do
          let got := perturb fault false D (specStore X D rm n)
          let exp := storeOracle X D rm n
          cc := cc + 1
          seen := tally seen exp.2
          if got.1 != exp.1 || got.2 != exp.2 then
            cbad := cbad + 1
            if reported < maxReport then
              IO.println s!"MISMATCH store {X}->{D} {modeName rm} 0x{toHex n 2}: \
                expected {showR exp}, got {showR got}"
              reported := reported + 1
        for n in List.range (2 ^ (D.e + D.p)) do
          let got := perturb fault true X (specLoad D X rm n)
          let exp := loadOracle D X rm n
          cc := cc + 1
          seen := tally seen exp.2
          if got.1 != exp.1 || got.2 != exp.2 then
            cbad := cbad + 1
            if reported < maxReport then
              IO.println s!"MISMATCH load {D}->{X} {modeName rm} 0x{toHex n 2}: \
                expected {showR exp}, got {showR got}"
              reported := reported + 1
      IO.println s!"  conversions {X}<->{D}: {cc} checked, {cbad} failures"
      checked := checked + cc
      failures := failures + cbad
  IO.println s!"  oracle outcomes raising IE {seen[0]!}, DE {seen[1]!}, OE {seen[2]!}, \
    UE {seen[3]!}, PE {seen[4]!}"
  let (c, b) ← checkXInstances
  return (checked + c, failures + b)

end HardwareFloatTest.X87Tiny
