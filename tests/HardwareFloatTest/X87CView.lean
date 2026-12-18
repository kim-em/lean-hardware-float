/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# The x87 environment, consumer sequences and `long double` C view

Model-side checks (`lake -d tests test` block `x87-cview`), on `X87.Ext`:

* `Consumer.u64ToExtWith rm n` is `Ext.ofIntWith .nearestEven n` in every
  rounding control (the theorems `u64ToExtWith_eq` and `u64ToF80With_eq`);
* `Consumer.extToU64With rm x` returns `u` without invalid whenever
  `x.toUInt64? = some u` (`f80ToU64With_of_toUInt64?`, through
  `extToU64With_eq`);
* `Consumer.fistTrunc16Env env x` (and the 32- and 64-bit forms) is
  `fisttp` threaded through `env` (`Masked.run env fun _ => Ext.cvtt16With x`)
  in every environment (`fistTruncEnv_eq`);
* the `C.LongDouble` operations give permitted results, evaluated with the
  decidable predicates, on operands that include NaNs, pseudo-denormals and
  unsupported encodings.
-/
namespace HardwareFloatTest
namespace X87CView

open IEEEFloat X86Float X87

def x80 (se : Nat) (m : Nat) : Ext := Ext.ofBits (BitVec.ofNat 80 (se * 2 ^ 64 + m))

def hx (x : Ext) : String := x.toBits.toHex

def modes : List RoundingMode := [.nearestEven, .down, .up, .towardZero]

def u64s : List UInt64 :=
  [0, 1, 2, 3, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0x8000000000000001,
   0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFE, 0x8000000000000400, 0xC000000000000000,
   0x0123456789ABCDEF, 0xFEDCBA9876543210, 0x00000000FFFFFFFF, 0x9E3779B97F4A7C15]

/-- `long double` operands: zeros, integers around `2^63` and `2^64`,
fractions, negatives, infinities, NaNs, a pseudo-denormal and unsupported
encodings. -/
def f80s : List Ext :=
  [x80 0x0000 0, x80 0x8000 0, x80 0x3FFF 0x8000000000000000, x80 0x3FFE 0x8000000000000000,
   x80 0x3FFF 0xC000000000000000, x80 0xBFFF 0x8000000000000000, x80 0xBFFE 0xFFFFFFFFFFFFFFFF,
   x80 0x403D 0xFFFFFFFFFFFFFFFF, x80 0x403E 0x8000000000000000, x80 0x403E 0x8000000000000001,
   x80 0x403E 0xFFFFFFFFFFFFFFFF, x80 0x403F 0x8000000000000000, x80 0x403E 0xC000000000000000,
   x80 0x403D (0xFFFFFFFFFFFFFFFF + 0), x80 0x403F 0xFFFFFFFFFFFFFFFF, x80 0x401E 0x8000000000000000,
   x80 0x401D 0xFFFFFFFE00000000, x80 0x7FFF 0x8000000000000000, x80 0xFFFF 0x8000000000000000,
   x80 0x7FFF 0xC000000000000000, x80 0x7FFF 0x8000000000000001, x80 0xFFFF 0xC000000000000000,
   x80 0x0000 0x8000000000000001, x80 0x0000 0x0000000000000001,
   x80 0x3FFF 0x4000000000000000, x80 0x7FFF 0x0000000000000000, x80 0x7FFF 0x4000000000000001,
   x80 0x4040 0x0000000000000001]

/-- Control words: the default, each rounding control, an unmasked
exception, and non-extended precision control. -/
def cws : List (BitVec 16) := [0x037F, 0x077F, 0x0B7F, 0x0F7F, 0x037E, 0x027F, 0x007F, 0x0F40]

def envs : List X87.Env :=
  cws.flatMap fun cw =>
    [{ cw := cw }, { cw := cw, sw := { flags := { precision := true, invalid := true }, c1 := true } }]

def u64Check : List String := Id.run do
  let mut out := []
  for rm in modes do
    for n in u64s do
      if Consumer.u64ToExtWith rm n != Ext.ofIntWith .nearestEven (n.toNat : Int) then
        out := s!"u64ToExtWith {repr rm} {n.toBitVec.toHex}" :: out
  return out

def f80ToU64Check : List String := Id.run do
  let mut out := []
  for rm in modes do
    for x in f80s do
      match x.toUInt64? with
      | some u =>
        let r := Consumer.extToU64With rm x
        if r.1 != u || r.2.flags.invalid then
          out := s!"extToU64With {repr rm} {hx x}" :: out
      | none => pure ()
  return out

def fistCheck : List String := Id.run do
  let mut out := []
  for env in envs do
    for x in f80s do
      if Consumer.fistTrunc16Env env x != Masked.run env (fun _ => Ext.cvtt16With x) then
        out := s!"fistTrunc16Env {env.cw.toHex} {hx x}" :: out
      if Consumer.fistTrunc32Env env x != Masked.run env (fun _ => Ext.cvtt32With x) then
        out := s!"fistTrunc32Env {env.cw.toHex} {hx x}" :: out
      if Consumer.fistTrunc64Env env x != Masked.run env (fun _ => Ext.cvtt64With x) then
        out := s!"fistTrunc64Env {env.cw.toHex} {hx x}" :: out
  return out

open C.LongDouble in
def permittedCheck : List String := Id.run do
  let mut out := []
  for x in f80s do
    let un := decide (UnPermitted .sqrt x (sqrt x)) && decide (UnPermitted .neg x (neg x)) &&
      decide (UnPermitted .fabs x (fabs x)) && decide (ToFloatPermitted x (toFloat x)) &&
      decide (ToDoublePermitted x (toDouble x)) &&
      decide (ToIntAnnexFPermitted true 32 x (toInt32AnnexF x).1.toBitVec (toInt32AnnexF x).2) &&
      decide (ToIntAnnexFPermitted true 64 x (toInt64AnnexF x).1.toBitVec (toInt64AnnexF x).2) &&
      decide (ToIntAnnexFPermitted false 32 x (toUInt32AnnexF x).1.toBitVec (toUInt32AnnexF x).2) &&
      decide (ToIntAnnexFPermitted false 64 x (toUInt64AnnexF x).1.toBitVec (toUInt64AnnexF x).2) &&
      decide (NaNRel x x)
    if !un then out := s!"unary {hx x}" :: out
    for y in f80s do
      let bin := decide (BinPermitted .add x y (add x y)) &&
        decide (BinPermitted .sub x y (sub x y)) && decide (BinPermitted .mul x y (mul x y)) &&
        decide (BinPermitted .div x y (div x y)) && decide (BinPermitted .fmin x y (fmin x y)) &&
        decide (BinPermitted .fmax x y (fmax x y)) &&
        decide (CopysignPermitted x y (copysign x y)) &&
        decide (FmaPermitted x y x (fma x y x))
      if !bin then out := s!"binary {hx x} {hx y}" :: out
  return out

/-- `fminl`/`fmaxl` examples, C11 F.10.9.2: a NaN operand gives the other
operand and two NaNs a quiet NaN.  For two zeros of opposite signs C
permits either zero; the implementation gives `-0` for `fminl` and `+0`
for `fmaxl`.  Each expected result is also checked against
`BinPermitted`. -/
def fminmaxExamples : List (String × Bool) :=
  let pz := x80 0x0000 0
  let nz := x80 0x8000 0
  let one := x80 0x3FFF 0x8000000000000000
  let two := x80 0x4000 0x8000000000000000
  let mone := x80 0xBFFF 0x8000000000000000
  let mtwo := x80 0xC000 0x8000000000000000
  let pinf := x80 0x7FFF 0x8000000000000000
  let ninf := x80 0xFFFF 0x8000000000000000
  let qnan := x80 0x7FFF 0xC000000000000001
  let qnan2 := x80 0xFFFF 0xC000000000000000
  let snan := x80 0x7FFF 0x8000000000000001
  -- 2^-16382 as a pseudo-denormal and as its canonical twin
  let pd := x80 0x0000 0x8000000000000000
  let tw := x80 0x0001 0x8000000000000000
  let mn (name : String) (x y r : Ext) : List (String × Bool) :=
    [(s!"fminl {name}", C.LongDouble.fmin x y = r),
     (s!"fminl {name} permitted", decide (C.LongDouble.BinPermitted .fmin x y r))]
  let mx (name : String) (x y r : Ext) : List (String × Bool) :=
    [(s!"fmaxl {name}", C.LongDouble.fmax x y = r),
     (s!"fmaxl {name} permitted", decide (C.LongDouble.BinPermitted .fmax x y r))]
  mn "(+0, -0)" pz nz nz ++ mn "(-0, +0)" nz pz nz ++
  mx "(+0, -0)" pz nz pz ++ mx "(-0, +0)" nz pz pz ++
  mn "(1, 2)" one two one ++ mn "(-1, -2)" mone mtwo mtwo ++
  mx "(1, 2)" one two two ++ mx "(-1, -2)" mone mtwo mone ++
  mn "(qNaN, 1)" qnan one one ++ mn "(1, qNaN)" one qnan one ++
  mx "(qNaN, 1)" qnan one one ++ mx "(1, qNaN)" one qnan one ++
  mn "(qNaN, qNaN')" qnan qnan2 qnan ++ mx "(qNaN', qNaN)" qnan2 qnan qnan2 ++
  mn "(sNaN, 1)" snan one one ++ mx "(1, sNaN)" one snan one ++
  mn "(sNaN, sNaN)" snan snan qnan ++
  mn "(pseudo-denormal, twin)" pd tw tw ++ mn "(twin, pseudo-denormal)" tw pd tw ++
  mx "(pseudo-denormal, twin)" pd tw tw ++ mx "(twin, pseudo-denormal)" tw pd tw ++
  mn "(-inf, +inf)" ninf pinf ninf ++ mx "(-inf, +inf)" ninf pinf pinf ++
  mn "(+inf, 1)" pinf one one ++ mx "(-inf, 1)" ninf one one ++
  mn "(-inf, qNaN)" ninf qnan ninf ++ mx "(qNaN, +inf)" qnan pinf pinf ++
  -- the sNaN case permits any encoding, the pseudo-denormal case its value
  [("fminl (sNaN, 1) permits an unsupported result",
      decide (C.LongDouble.BinPermitted .fmin snan one (x80 0x3FFF 0x4000000000000000))),
   ("fminl (pseudo-denormal, twin) permits the pseudo-denormal",
      decide (C.LongDouble.BinPermitted .fmin pd tw pd)),
   ("fminl (1, 2) rejects 2", !decide (C.LongDouble.BinPermitted .fmin one two two)),
   -- C11 F.10.9.2-3 leave the sign of a zero result from opposite zeros
   -- open: both zeros are permitted, nothing else is
   ("fmaxl (+0, -0) permits -0", decide (C.LongDouble.BinPermitted .fmax pz nz nz)),
   ("fmaxl (+0, -0) rejects 1", !decide (C.LongDouble.BinPermitted .fmax pz nz one)),
   ("fminl (qNaN, 1) rejects the NaN", !decide (C.LongDouble.BinPermitted .fmin qnan one qnan))]

/-- Spot values, each observed behaviour of the instruction sequences. -/
def spot : List (String × Bool) :=
  [("ofUInt64 max", C.LongDouble.ofUInt64 0xFFFFFFFFFFFFFFFF = x80 0x403E 0xFFFFFFFFFFFFFFFF),
   ("ofUInt64 2^63", C.LongDouble.ofUInt64 0x8000000000000000 = x80 0x403E 0x8000000000000000),
   ("extToU64 -1", Consumer.extToU64With .nearestEven (x80 0xBFFF 0x8000000000000000) =
      (0xFFFFFFFFFFFFFFFF, {})),
   ("extToU64 NaN", (Consumer.extToU64With .nearestEven (x80 0x7FFF 0xC000000000000000)).1 =
      0x8000000000000000),
   ("toUInt64AnnexF 2^64", C.LongDouble.toUInt64AnnexF (x80 0x403F 0x8000000000000000) =
      (0xFFFFFFFFFFFFFFFF, { invalid := true })),
   ("unsupported related", decide (C.LongDouble.NaNRel (x80 0x3FFF 0x4000000000000000)
      (x80 0x7FFF 0x0000000000000000))),
   ("unsupported not NaN", !decide (C.LongDouble.NaNRel (x80 0x3FFF 0x4000000000000000)
      (x80 0x7FFF 0xC000000000000000))),
   ("NaNs related", decide (C.LongDouble.NaNRel (x80 0x7FFF 0xC000000000000000)
      (x80 0xFFFF 0x8000000000000001))),
   ("fistTrunc out of scope", Consumer.fistTrunc32Env { cw := 0x027F } (x80 0 0) = none),
   -- Permitted results are values: an sNaN operand permits any result,
   -- canonical, pseudo-denormal or unsupported.
   ("sNaN + 0 permits a canonical normal", decide (C.LongDouble.BinPermitted .add
      (x80 0x7FFF 0x8000000000000001) (x80 0x0000 0) (x80 0x0001 0x8000000000000000))),
   ("sNaN + 0 permits a pseudo-denormal", decide (C.LongDouble.BinPermitted .add
      (x80 0x7FFF 0x8000000000000001) (x80 0x0000 0) (x80 0x0000 0x8000000000000000))),
   ("sNaN + 0 permits an unsupported result", decide (C.LongDouble.BinPermitted .add
      (x80 0x7FFF 0x8000000000000001) (x80 0x0000 0) (x80 0x3FFF 0x4000000000000000))),
   -- 2^-16382 + 0: the canonical normal and the pseudo-denormal of the same
   -- value are both permitted; another value and an unsupported result are not.
   ("2^-16382 + 0 permits the canonical normal", decide (C.LongDouble.BinPermitted .add
      (x80 0x0001 0x8000000000000000) (x80 0x0000 0) (x80 0x0001 0x8000000000000000))),
   ("2^-16382 + 0 permits the pseudo-denormal", decide (C.LongDouble.BinPermitted .add
      (x80 0x0001 0x8000000000000000) (x80 0x0000 0) (x80 0x0000 0x8000000000000000))),
   ("2^-16382 + 0 rejects another value", !decide (C.LongDouble.BinPermitted .add
      (x80 0x0001 0x8000000000000000) (x80 0x0000 0) (x80 0x0001 0x8000000000000001))),
   ("2^-16382 + 0 rejects an unsupported result", !decide (C.LongDouble.BinPermitted .add
      (x80 0x0001 0x8000000000000000) (x80 0x0000 0) (x80 0x3FFF 0x4000000000000000))),
   ("sqrt of a pseudo-denormal-valued result", decide (C.LongDouble.UnPermitted .sqrt
      (x80 0x0000 0x8000000000000000) (C.LongDouble.sqrt (x80 0x0001 0x8000000000000000)))),
   ("(long double) of float 2^-126 via its value", decide (C.LongDouble.OfFloatPermitted
      (.ofBits 0x00800000) (C.LongDouble.ofFloat (.ofBits 0x00800000)))),
   ("env default flags kept", ((Ext.cvtt32Env { sw := { flags := { invalid := true } } }
      (x80 0x3FFF 0xC000000000000000)).map (·.sw.flags.invalid)) = some true)]

def check (quiet : Bool := false) : IO (Nat × Nat) := do
  let groups := [("u64ToExtWith = ofIntWith", u64Check, modes.length * u64s.length),
    ("extToU64With agrees with toUInt64?", f80ToU64Check, modes.length * f80s.length),
    ("fistTruncNEnv = fisttp", fistCheck, 3 * envs.length * f80s.length),
    ("C.LongDouble permitted", permittedCheck, f80s.length * (f80s.length + 1))]
  let mut checked := 0
  let mut fails := 0
  for (name, bad, n) in groups do
    checked := checked + n
    fails := fails + bad.length
    for b in bad.reverse do IO.println s!"FAIL x87-cview {name}: {b}"
    if bad.isEmpty && !quiet then IO.println s!"ok   x87-cview {name} ({n})"
  for (name, ok) in spot ++ fminmaxExamples do
    checked := checked + 1
    if !ok then
      fails := fails + 1
      IO.println s!"FAIL x87-cview {name}"
    else if !quiet then
      IO.println s!"ok   x87-cview {name}"
  return (checked, fails)

end X87CView
end HardwareFloatTest
