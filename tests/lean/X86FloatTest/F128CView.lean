/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import X86FloatTest.Fault
import X86FloatTest.A64CView

open IEEEFloat

/-!
# The AArch64 `long double` C view (block `f128-c`)

Elaboration-time checks of `AArch64Float.C.LongDouble` and its contract:
positive and negative examples of the core C contract on binary128 results
(`decide +kernel`), and the differences from the `double` view (the
soft-float default NaN, NaN to integer by sign).

The compiled block `f128-c` (`check`) evaluates the C view's compiled
operations on special values and random operands and decides each result's
contract: the result bits of every arithmetic operation, `fminl`/`fmaxl`,
the conversions to and from `float` and `double`, the value and flags of the
Annex F conversions to integers (`ToIntPermitted`), and the integer to
`long double` conversions against the reference rounding.  Under a fault
variant (`swap`, `ulp`, `flag`, `zerosign`, and `nan` for the payload of
`-x` and `fabsl`) the results are broken before the check, which must then
fail.
-/

namespace X86FloatTest.F128C

open IEEEFloat AArch64Float
open AArch64Float.C (LongDouble.BinPermitted LongDouble.UnPermitted LongDouble.FmaPermitted)
open IEEEFloat.C (BinOp UnOp ConvertPermitted ToIntPermitted CopysignPermitted)

abbrev fmt : Format := Format.binary128

/-! ## The contract on binary128 results -/

-- `1 + 1 = 2`, and nothing else is permitted
example : C.LongDouble.add 0x3FFF0000000000000000000000000000#128 0x3FFF0000000000000000000000000000#128 =
    0x40000000000000000000000000000000#128 := by decide +kernel
example : C.LongDouble.BinPermitted .add 0x3FFF0000000000000000000000000000#128
    0x3FFF0000000000000000000000000000#128 0x40000000000000000000000000000000#128 := by decide +kernel
example : ¬ C.LongDouble.BinPermitted .add 0x3FFF0000000000000000000000000000#128
    0x3FFF0000000000000000000000000000#128 0x40000000000000000000000000000001#128 := by decide +kernel
-- `0/0`: the soft-float default NaN `0x7FFF_FFFF_…`, a quiet NaN, permitted;
-- the `double` view gives the A64 default NaN `0x7FF8…`
example : C.LongDouble.div 0 0 = 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF#128 ∧
    C.Double.div ⟨0⟩ ⟨0⟩ = ⟨0x7FF8000000000000⟩ := by decide +kernel
example : C.LongDouble.BinPermitted .div 0 0 (C.LongDouble.div 0 0) := by decide +kernel
example : ¬ C.LongDouble.BinPermitted .div 0 0 0x7FFF0000000000000000000000000001#128 := by
  decide +kernel
-- `sqrtl(-1)`: the A64 default NaN `0x7FFF_8000_…`
example : C.LongDouble.sqrt 0xBFFF0000000000000000000000000000#128 =
    0x7FFF8000000000000000000000000000#128 := by decide +kernel
example : C.LongDouble.UnPermitted .sqrt 0xBFFF0000000000000000000000000000#128
    (C.LongDouble.sqrt 0xBFFF0000000000000000000000000000#128) := by decide +kernel
-- `sqrtl(4) = 2` exactly
example : C.LongDouble.sqrt 0x40010000000000000000000000000000#128 =
    0x40000000000000000000000000000000#128 := by decide +kernel
-- `fminl(1, qNaN) = 1`; the NaN is not permitted
example : C.LongDouble.fmin 0x3FFF0000000000000000000000000000#128 0x7FFF8000000000000000000000000000#128 =
    0x3FFF0000000000000000000000000000#128 := by decide +kernel
example : ¬ C.LongDouble.BinPermitted .fmin 0x3FFF0000000000000000000000000000#128
    0x7FFF8000000000000000000000000000#128 0x7FFF8000000000000000000000000000#128 := by decide +kernel
-- `fmaxl(-0, +0) = +0`, `fminl(+0, -0) = -0`; either zero is permitted
example : C.LongDouble.fmax 0x80000000000000000000000000000000#128 0 = 0 ∧
    C.LongDouble.fmin 0 0x80000000000000000000000000000000#128 = 0x80000000000000000000000000000000#128 := by
  decide +kernel
example : C.LongDouble.BinPermitted .fmax 0x80000000000000000000000000000000#128 0
    0x80000000000000000000000000000000#128 := by decide +kernel
-- `fmal(0, ∞, qNaN)`: the default NaN with invalid (as A64 `fmadd`), permitted
example : C.LongDouble.fma 0 0x7FFF0000000000000000000000000000#128 0x7FFF8000000000000000000000000001#128 =
    0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF#128 := by decide +kernel
example : C.LongDouble.FmaPermitted 0 0x7FFF0000000000000000000000000000#128
    0x7FFF8000000000000000000000000001#128
    (C.LongDouble.fma 0 0x7FFF0000000000000000000000000000#128 0x7FFF8000000000000000000000000001#128) := by
  decide +kernel
-- `-x` is exact on NaNs, signalling ones included
example : C.LongDouble.UnPermitted .neg 0x7FFF0000000000000000000000000001#128
    (C.LongDouble.neg 0x7FFF0000000000000000000000000001#128) := by decide +kernel
example : ¬ C.LongDouble.UnPermitted .neg 0x7FFF0000000000000000000000000001#128
    0xFFFF8000000000000000000000000001#128 := by decide +kernel
-- `copysignl(qNaN, -1)`
example : C.LongDouble.copysign 0x7FFF8000000000000000000000000000#128 0xBFFF0000000000000000000000000000#128 =
    0xFFFF8000000000000000000000000000#128 := by decide

/-! ### Conversions -/

-- `(double) x` of a quiet NaN keeps the sign and the top payload bits
example : (C.LongDouble.toDouble 0xFFFF8000000000000000000000000001#128).toBits = 0xFFF8000000000000#64 := by
  decide +kernel
example : C.LongDouble.ToDoublePermitted 0xFFFF8000000000000000000000000001#128
    (C.LongDouble.toDouble 0xFFFF8000000000000000000000000001#128).toBits := by decide +kernel
-- `(double) (1 + 2^-112)` rounds to `1.0`
example : (C.LongDouble.toDouble 0x3FFF0000000000000000000000000001#128).toBits = 0x3FF0000000000000#64 := by
  decide +kernel
example : ¬ C.LongDouble.ToDoublePermitted 0x3FFF0000000000000000000000000001#128 0x3FF0000000000001#64 := by
  decide +kernel
-- `(long double) 1.5` and `(long double)(float) -0.0` are exact
example : C.LongDouble.ofDouble (.ofBits 0x3FF8000000000000#64) = 0x3FFF8000000000000000000000000000#128 := by
  decide +kernel
example : C.LongDouble.ofFloat (.ofBits 0x80000000#32) = 0x80000000000000000000000000000000#128 := by decide +kernel
-- integers: `(long double) INT64_MIN` is exact, `(long double) (2^113 + 1)` rounds to `2^113`
example : C.LongDouble.ofInt64 0x8000000000000000#64 = 0xC03E0000000000000000000000000000#128 := by
  decide +kernel
example : C.LongDouble.ofUInt128 ((1 <<< 113) + 1 : BitVec 128) = 0x40700000000000000000000000000000#128 := by
  decide +kernel

/-! ### Conversions to integers -/

-- `(int) 1.5 = 1`, inexact, permitted
example : C.LongDouble.toInt32AnnexF 0x3FFF8000000000000000000000000000#128 = (1#32, { precision := true }) := by
  decide +kernel
-- `(int) NaN`: the bound on the NaN's sign side with invalid (the `double`
-- view gives 0), permitted; without invalid it is not
example : C.LongDouble.toInt32AnnexF 0x7FFF8000000000000000000000000000#128 =
      (0x7FFFFFFF#32, { invalid := true }) ∧
    C.LongDouble.toInt32AnnexF 0xFFFF8000000000000000000000000000#128 =
      (0x80000000#32, { invalid := true }) ∧
    C.Double.toInt32AnnexF ⟨0x7FF8000000000000⟩ = (0, { invalid := true }) := by decide +kernel
example : ToIntPermitted (f := fmt) true 32 (0x7FFF8000000000000000000000000000 : Bits fmt)
    (C.LongDouble.toInt32AnnexF 0x7FFF8000000000000000000000000000#128).1
    (C.LongDouble.toInt32AnnexF 0x7FFF8000000000000000000000000000#128).2 := by decide +kernel
example : ¬ ToIntPermitted (f := fmt) true 32 (0x7FFF8000000000000000000000000000 : Bits fmt) 0x7FFFFFFF#32 {} := by
  decide +kernel
-- `(unsigned __int128) 2^127` is in range, `(__int128) 2^127` is not
example : C.LongDouble.toUInt128AnnexF 0x407E0000000000000000000000000000#128 =
    ((1 <<< 127 : BitVec 128), {}) := by decide +kernel
example : C.LongDouble.toInt128AnnexF 0x407E0000000000000000000000000000#128 =
    ((1 <<< 127 : BitVec 128) - 1, { invalid := true }) := by decide +kernel
example : C.LongDouble.toInt128? 0x407E0000000000000000000000000000#128 = none ∧
    C.LongDouble.toUInt128? 0x407E0000000000000000000000000000#128 = some (1 <<< 127) := by decide +kernel
-- a wrapping cast without invalid is rejected
example : ¬ ToIntPermitted (f := fmt) false 32 (0xBFFF0000000000000000000000000000 : Bits fmt) 0xFFFFFFFF#32 {} := by
  decide +kernel

/-! ### Comparisons -/

example : C.LongDouble.lt 0x80000000000000000000000000000000#128 0 = false ∧
    C.LongDouble.eq 0x80000000000000000000000000000000#128 0 = true ∧
    C.LongDouble.ne 0x7FFF8000000000000000000000000000#128 0x7FFF8000000000000000000000000000#128 = true ∧
    C.LongDouble.cmpPred .ult 0x7FFF8000000000000000000000000000#128 0 = true := by decide +kernel

/-! ## The compiled contract check -/

/-- A fault variant on a `long double` result. -/
def faultFloat {f : Format} (k : FaultKind) (r : Bits f) : Bits f := A64C.faultFloat k r

def specials : List (Bits fmt) :=
  [0, 0x80000000000000000000000000000000, 1, 0x80000000000000000000000000000001,
   0x0000FFFFFFFFFFFFFFFFFFFFFFFFFFFF, 0x00010000000000000000000000000000,
   0x3FFF0000000000000000000000000000, 0xBFFF0000000000000000000000000000,
   0x3FFF8000000000000000000000000000, 0xBFFF8000000000000000000000000000,
   0x40000000000000000000000000000000, 0x3FFE0000000000000000000000000000,
   0x7FFEFFFFFFFFFFFFFFFFFFFFFFFFFFFF, 0xFFFEFFFFFFFFFFFFFFFFFFFFFFFFFFFF,
   0x7FFF0000000000000000000000000000, 0xFFFF0000000000000000000000000000,
   0x7FFF8000000000000000000000000000, 0xFFFF8000000000000000000000000001,
   0x7FFF0000000000000000000000000001, 0x401E0000000000000000000000000000,
   0xC01E0000000000000000000000000000, 0x401F0000000000000000000000000000,
   0x403E0000000000000000000000000000, 0x403F0000000000000000000000000000,
   0xC03E0000000000000000000000000000, 0x407E0000000000000000000000000000,
   0x407F0000000000000000000000000000, 0x3FFF0000000000000000000000000001,
   0x401DFFFFFFFC00000000000000000000, 0x3C00FFFFFFFFFFFFFFFFFFFFFFFFFFFF]

/-- Random binary128 patterns: two 64-bit halves, and patterns with
exponents near 1 so that sums and products need rounding. -/
def randoms128 (n : Nat) (seed : UInt64) : List (BitVec 128) :=
  let hs := A64C.randoms 64 (2 * n) seed
  let rec go : List (BitVec 64) → List (BitVec 128)
    | a :: b :: rest => (a ++ b) :: go rest
    | _ => []
  let xs := go hs
  xs.zipIdx.map fun (x, i) =>
    if i % 2 == 0 then x
    else (x &&& 0x8000FFFFFFFFFFFFFFFFFFFFFFFFFFFF) ||| (BitVec.ofNat 128 (0x3FF0 + i % 32) <<< 112)

/-- `randoms128` as `long double` values. -/
def randoms (n : Nat) (seed : UInt64) : List (Bits fmt) := randoms128 n seed

def report (msg : String) (bad maxReport : Nat) : IO Unit :=
  if bad < maxReport then IO.println s!"FAIL f128-c {msg}" else pure ()

/-- Block `f128-c`. -/
def check (k : FaultKind := .none) (quiet : Bool := false) (maxReport : Nat := 10) :
    IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let xs := specials ++ randoms 10 11
  let bin : BinOp → Bits fmt → Bits fmt → Bits fmt
    | .add => C.LongDouble.add | .sub => C.LongDouble.sub | .mul => C.LongDouble.mul
    | .div => C.LongDouble.div | .fmin => C.LongDouble.fmin | .fmax => C.LongDouble.fmax
  let un : UnOp → Bits fmt → Bits fmt
    | .sqrt => C.LongDouble.sqrt | .neg => C.LongDouble.neg | .fabs => C.LongDouble.fabs
  for a in xs do
    for op in [UnOp.sqrt, .neg, .fabs] do
      checked := checked + 1
      let r := faultFloat k (un op a)
      let r := if k == .nanPayload && op != .sqrt && r.isNaN then r ^^^ 1 else r
      if !decide ((UnOp.Permitted op) a r) then
        report s!"{repr op} {a.toHex} -> {r.toHex}" bad maxReport; bad := bad + 1
    -- to `float` and `double`
    checked := checked + 2
    let r32 := faultFloat (f := Format.binary32) k (C.LongDouble.toFloat a).toBits
    if !decide (ConvertPermitted fmt Format.binary32 a r32) then
      report s!"toFloat {a.toHex} -> {r32.toHex}" bad maxReport; bad := bad + 1
    let r64 := faultFloat (f := Format.binary64) k (C.LongDouble.toDouble a).toBits
    if !decide (ConvertPermitted fmt Format.binary64 a r64) then
      report s!"toDouble {a.toHex} -> {r64.toHex}" bad maxReport; bad := bad + 1
    -- Annex F conversions to integers
    let ints : List (String × Bool × (Σ w, BitVec w × Flags)) :=
      [("toInt32", true, ⟨32, A64C.faultInt k (C.LongDouble.toInt32AnnexF a)⟩),
       ("toInt64", true, ⟨64, A64C.faultInt k (C.LongDouble.toInt64AnnexF a)⟩),
       ("toInt128", true, ⟨128, A64C.faultInt k (C.LongDouble.toInt128AnnexF a)⟩),
       ("toUInt32", false, ⟨32, A64C.faultInt k (C.LongDouble.toUInt32AnnexF a)⟩),
       ("toUInt64", false, ⟨64, A64C.faultInt k (C.LongDouble.toUInt64AnnexF a)⟩),
       ("toUInt128", false, ⟨128, A64C.faultInt k (C.LongDouble.toUInt128AnnexF a)⟩)]
    for (n, signed, ⟨w, r, fl⟩) in ints do
      checked := checked + 1
      if !decide (ToIntPermitted signed w a r fl) then
        report s!"{n} {a.toHex} -> {r.toHex} {repr fl}" bad maxReport; bad := bad + 1
    for b in xs do
      for op in [BinOp.add, .sub, .mul, .div, .fmin, .fmax] do
        checked := checked + 1
        let r := faultFloat k (if k == .swap then bin op b a else bin op a b)
        if !decide ((BinOp.Permitted op) a b r) then
          report s!"{repr op} {a.toHex} {b.toHex} -> {r.toHex}" bad maxReport; bad := bad + 1
  -- `fmal` on triples of the first operands
  let ys := xs.take 10
  for x in ys do
    for y in ys do
      for z in ys do
        checked := checked + 1
        let r := faultFloat (f := fmt) k (if k == .swap then C.LongDouble.fma y z x else C.LongDouble.fma x y z)
        if !decide (IEEEFloat.C.FmaPermitted x y z r) then
          report s!"fma {x.toHex} {y.toHex} {z.toHex} -> {r.toHex}" bad maxReport; bad := bad + 1
  -- from `float` and `double`
  for d in A64C.specials64 ++ A64C.randoms 64 20 12 do
    checked := checked + 1
    let r : C.LongDouble.T := faultFloat (f := fmt) k (C.LongDouble.ofDouble (.ofBits d))
    if !decide (C.LongDouble.OfDoublePermitted d r) then
      report s!"ofDouble {d.toHex} -> {r.toHex}" bad maxReport; bad := bad + 1
  for s in A64C.specials32 ++ A64C.randoms 32 20 13 do
    checked := checked + 1
    let r : C.LongDouble.T := faultFloat (f := fmt) k (C.LongDouble.ofFloat (.ofBits s))
    if !decide (C.LongDouble.OfFloatPermitted s r) then
      report s!"ofFloat {s.toHex} -> {r.toHex}" bad maxReport; bad := bad + 1
  -- integers to `long double`, against the reference rounding
  let ns64 := A64C.intSpecials ++ A64C.randoms 64 20 14
  for x in ns64 do
    let cases : List (String × Int × Bits fmt) :=
      [("ofInt64", x.toInt, C.LongDouble.ofInt64 x), ("ofUInt64", x.toNat, C.LongDouble.ofUInt64 x),
       ("ofInt32", (x.setWidth 32).toInt, C.LongDouble.ofInt32 (x.setWidth 32)),
       ("ofUInt32", (x.setWidth 32).toNat, C.LongDouble.ofUInt32 (x.setWidth 32))]
    for (n, v, r) in cases do
      checked := checked + 1
      let r := faultFloat (f := fmt) k r
      let e := (IEEEFloat.Spec.ofInt C.refPolicy fmt .nearestEven v).1
      if r != e then report s!"{n} {x.toHex} -> {r.toHex}, expected {e.toHex}" bad maxReport; bad := bad + 1
  let ns128 : List (BitVec 128) := ([0, 1, -1, 1 <<< 127, (1 <<< 127) - 1, (1 <<< 113) + 1,
    (1 <<< 113) + 3, (1 <<< 114) + 2, (1 <<< 113) - 1] : List (BitVec 128)) ++ randoms128 10 15
  for x in ns128 do
    for (n, v, r) in [("ofInt128", x.toInt, C.LongDouble.ofInt128 x),
        ("ofUInt128", (x.toNat : Int), C.LongDouble.ofUInt128 x)] do
      checked := checked + 1
      let r := faultFloat (f := fmt) k r
      let e := (IEEEFloat.Spec.ofInt C.refPolicy fmt .nearestEven v).1
      if r != e then report s!"{n} {x.toHex} -> {r.toHex}, expected {e.toHex}" bad maxReport; bad := bad + 1
  if !quiet || bad != 0 then
    IO.println s!"  f128-c: {checked} checked, {bad} failures"
  return (checked, bad)

end X86FloatTest.F128C
