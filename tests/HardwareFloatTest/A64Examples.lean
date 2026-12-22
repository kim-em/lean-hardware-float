/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.A64Kat
import X86Float

/-!
# AArch64 bit examples (block `a64-examples`)

The worked bit examples of `docs/SPEC.md` §18 (the AArch64 section), in the
driver's command form, checked against the specification.  Each expected
value was worked out by hand from the Arm ARM pseudocode; those that are
also driver self-check cases (`A64Kat`) were confirmed on a Graviton4.

The same block checks known answers of the `float` constant parser
`AArch64Float.F32.ofCLiteral?` (tininess before rounding), each against
`ofCLiteralWith? .nearestEven` and, in the bits and every flag but
underflow, against `X86Float.F32.ofCLiteral?` (`litExamples`).
-/

namespace HardwareFloatTest.A64

def FZ : Nat := 0x1000000
def DN : Nat := 0x2000000
def AHP : Nat := 0x4000000
def FZ16 : Nat := 0x80000

def ex (what op : String) (fpcr a b c r fpsr : Nat) : Kat := ⟨what, op, fpcr, a, b, c, 0, r, fpsr, none⟩

def examples : List Kat := [
  -- NaN selection
  ex "fadd: a signalling second operand beats a quiet first" "fadd_s" 0 0x7fc00002 0x7f800001 0 0x7fc00001 0x01,
  ex "fadd: two signalling NaNs, the first, quieted" "fadd_d" 0 0x7ff0000000000001 0x7ff0000000000002 0
    0x7ff8000000000001 0x01,
  ex "fmadd: quiet NaNs, Va first" "fmadd_s" 0 0x7fc00001 0x7fc00002 0x7fc00003 0x7fc00003 0,
  ex "fmadd: a signalling Vn beats a quiet Va" "fmadd_s" 0 0x7f800001 0x3f800000 0x7fc00003 0x7fc00001 0x01,
  -- the default NaN, DN, fneg, fnmul
  ex "fdiv(0, 0) = default NaN, sign 0" "fdiv_s" 0 0 0 0 0x7fc00000 0x01,
  ex "DN: sNaN operand gives the default NaN" "fadd_s" DN 0x7f800001 0x3f800000 0 0x7fc00000 0x01,
  ex "DN: fneg of sNaN changes only the sign" "fneg_s" DN 0x7f800001 0 0 0xff800001 0,
  ex "DN: fnmul negates the default NaN" "fnmul_s" DN 0x7fc00002 0x3f800000 0 0xffc00000 0,
  -- fused 0 * inf + qNaN
  ex "fmadd 0 * inf + qNaN = default NaN, IOC" "fmadd_s" 0 0 0x7f800000 0x7fc00003 0x7fc00000 0x01,
  ex "fmadd 0 * inf + sNaN = the addend quieted, IOC" "fmadd_s" 0 0 0x7f800000 0x7f800003 0x7fc00003 0x01,
  -- fmin against fminnm
  ex "fmin(qNaN, 1) = the NaN" "fmin_s" 0 0x7fc00002 0x3f800000 0 0x7fc00002 0,
  ex "fminnm(qNaN, 1) = 1" "fminnm_s" 0 0x7fc00002 0x3f800000 0 0x3f800000 0,
  ex "fminnm(sNaN, 1) = the NaN quieted, IOC" "fminnm_s" 0 0x7f800001 0x3f800000 0 0x7fc00001 0x01,
  ex "fmin(-0, +0) = -0" "fmin_s" 0 0x80000000 0 0 0x80000000 0,
  ex "fmax(+0, -0) = +0" "fmax_s" 0 0 0x80000000 0 0 0,
  ex "FZ: fmin(+subnormal, -0) = -0, IDC" "fmin_s" FZ 1 0x80000000 0 0x80000000 0x80,
  ex "FZ: fminnm(qNaN, +subnormal) = +0, IDC" "fminnm_s" FZ 0x7fc00000 1 0 0 0x80,
  ex "fminnm(qNaN, +subnormal) = the subnormal" "fminnm_s" 0 0x7fc00000 1 0 1 0,
  -- saturating conversions
  ex "fcvtzs(2^31) to W = INT32_MAX, IOC" "fcvtzs_d2w" 0 0x41e0000000000000 0 0 0x7fffffff 0x01,
  ex "fcvtzs(-2^31 - 1) to W = INT32_MIN, IOC" "fcvtzs_d2w" 0 0xc1e0000000200000 0 0 0x80000000 0x01,
  ex "fcvtzs(-2^31) to W = INT32_MIN, no flags" "fcvtzs_d2w" 0 0xc1e0000000000000 0 0 0x80000000 0,
  ex "fcvtzu(2^32) to W = UINT32_MAX, IOC" "fcvtzu_d2w" 0 0x41f0000000000000 0 0 0xffffffff 0x01,
  ex "fcvtzu(-1) to X = 0, IOC" "fcvtzu_d2x" 0 0xbff0000000000000 0 0 0 0x01,
  ex "fcvtzs(2^63) to X = INT64_MAX, IOC" "fcvtzs_d2x" 0 0x43e0000000000000 0 0 0x7fffffffffffffff 0x01,
  ex "fcvtzs(-2^63) to X = INT64_MIN, no flags" "fcvtzs_d2x" 0 0xc3e0000000000000 0 0 0x8000000000000000 0,
  ex "fcvtzs(NaN) to X = 0, IOC" "fcvtzs_d2x" 0 0x7ff8000000000000 0 0 0 0x01,
  ex "fcvtzu(-0.5) = 0, IXC only" "fcvtzu_s2w" 0 0xbf000000 0 0 0 0x10,
  ex "fcvtpu(2^32 - 0.5) rounds to 2^32: saturates, IOC only" "fcvtpu_d2w" 0 0x41effffffff00000 0 0
    0xffffffff 0x01,
  ex "FZ: fcvtpu(+subnormal) = 0, IDC (not 1)" "fcvtpu_s2w" FZ 1 0 0 0 0x80,
  -- tininess before rounding
  ex "fmul 2^-126 * (1 - 2^-24): min normal, UFC IXC" "fmul_s" 0 0x00800000 0x3f7fffff 0 0x00800000 0x18,
  ex "fcvt 2^-126 - 2^-152 to single: min normal, UFC IXC (x86: PE only)" "fcvt_d2s" 0
    0x380ffffff8000000 0 0 0x00800000 0x18,
  -- flushed outputs
  ex "FZ: tiny product flushed to +0, UFC, no IXC" "fmul_s" FZ 0x0d800001 0x30800000 0 0 0x08,
  ex "FZ: an exact tiny result is flushed too, UFC" "fmul_s" FZ 0x00800000 0x3f000000 0 0 0x08,
  ex "FZ: exact tiny result without FZ: the subnormal, no flags" "fmul_s" 0 0x00800000 0x3f000000 0
    0x00400000 0,
  -- AHP and FZ16 in conversions
  ex "AHP: qNaN to half = +0, IOC" "fcvt_s2h" AHP 0x7fc00000 0 0 0 0x01,
  ex "AHP: +inf to half = 0x7fff, IOC" "fcvt_s2h" AHP 0x7f800000 0 0 0x7fff 0x01,
  ex "AHP: 2^16 to half is finite, exponent field 31" "fcvt_s2h" AHP 0x47800000 0 0 0x7c00 0,
  ex "IEEE half: 2^16 overflows to inf, OFC IXC" "fcvt_s2h" 0 0x47800000 0 0 0x7c00 0x14,
  ex "AHP: 2^17 to half = 0x7fff, IOC, no OFC or IXC" "fcvt_s2h" AHP 0x48000000 0 0 0x7fff 0x01,
  ex "AHP: half 0x7fff is 131008" "fcvt_h2s" AHP 0x7fff 0 0 0x47ffe000 0,
  ex "fcvt ignores FZ16: half 0x0001 to single = 2^-24" "fcvt_h2s" FZ16 1 0 0 0x33800000 0,
  ex "fcvt ignores FZ16: 2^-24 to half = 0x0001" "fcvt_s2h" FZ16 0x33800000 0 0 1 0,
  ex "FZ16 flushes half arithmetic without IDC" "fadd_h" FZ16 1 0 0 0 0,
  -- rounding to an integral value: frintz never raises IXC, FPRoundIntN
  -- (frint32z, frint64z, as frint32x, frint64x) does when inexact, and
  -- out of range gives -2^(n-1) with IOC alone
  ex "frintz(1.5) = 1.0, no IXC" "frintz_s" 0 0x3fc00000 0 0 0x3f800000 0,
  ex "frintx(2.5) = 2.0, IXC" "frintx_s" 0 0x40200000 0 0 0x40000000 0x10,
  ex "frint32z(1.5) = 1.0, IXC" "frint32z_s" 0 0x3fc00000 0 0 0x3f800000 0x10,
  ex "frint32z(-2^31) = -2^31, no flags" "frint32z_s" 0 0xcf000000 0 0 0xcf000000 0,
  ex "frint32z(2^31) = -2^31, IOC only" "frint32z_s" 0 0x4f000000 0 0 0xcf000000 0x01,
  ex "frint32z(qNaN) = -2^31, IOC only" "frint32z_s" 0 0x7fc00000 0 0 0xcf000000 0x01,
  ex "frint64z(1.5) = 1.0, IXC" "frint64z_s" 0 0x3fc00000 0 0 0x3f800000 0x10,
  ex "frint64z(2^63) = -2^63, IOC only" "frint64z_s" 0 0x5f000000 0 0 0xdf000000 0x01,
  ex "frint32z(1.5) = 1.0, IXC (double)" "frint32z_d" 0 0x3ff8000000000000 0 0 0x3ff0000000000000 0x10,
  ex "frint32z(2^31 - 0.5) = 2^31 - 1, IXC" "frint32z_d" 0 0x41dfffffffe00000 0 0
    0x41dfffffffc00000 0x10,
  ex "frint32z(2^31) = -2^31, IOC only (double)" "frint32z_d" 0 0x41e0000000000000 0 0
    0xc1e0000000000000 0x01,
  ex "frint64z(1.5) = 1.0, IXC (double)" "frint64z_d" 0 0x3ff8000000000000 0 0 0x3ff0000000000000 0x10,
  ex "frint64z(2^63) = -2^63, IOC only (double)" "frint64z_d" 0 0x43e0000000000000 0 0
    0xc3e0000000000000 0x01,
  ex "frint32x(2^31 - 0.5) rounds to 2^31: -2^31, IOC only" "frint32x_d" 0 0x41dfffffffe00000 0 0
    0xc1e0000000000000 0x01]

/-- `float` constants: `(constant, bits, flags)`, `none` for a constant
that is not a `float` (`wrongType`). -/
def litExamples : List (String × Option (Nat × IEEEFloat.Flags)) := [
  ("0.1f", some (0x3DCCCCCD, { precision := true })),
  ("1.0F", some (0x3F800000, {})),
  ("0x1p-149f", some (0x00000001, {})),
  -- 1.5 · 2^-149 is a tie: to the even 2^-148, underflow
  ("0x1.8p-149f", some (0x00000002, { underflow := true, precision := true })),
  -- 2^-126 - 2^-150 rounds up to the smallest normal: tiny before rounding,
  -- so underflow (x86, after rounding: inexact only)
  ("0x1.fffffep-127f", some (0x00800000, { underflow := true, precision := true })),
  ("1e40f", some (0x7F800000, { overflow := true, precision := true })),
  ("3.4028235e38f", some (0x7F7FFFFF, { precision := true })),
  ("0.0f", some (0, {})),
  ("1.0", none), ("1.0L", none)]

def checkLiterals : IO (Nat × Nat) := do
  let mut bad := 0
  for (lit, want) in litExamples do
    let got := AArch64Float.F32.ofCLiteral? lit
    let viaWith := AArch64Float.F32.ofCLiteralWith? .nearestEven lit
    let x86 := X86Float.F32.ofCLiteral? lit
    let ok := match want, got, viaWith, x86 with
      | some (b, fl), .ok (r, rf), .ok (r', rf'), .ok (rx, rfx) =>
        r.toBits.toNat == b && rf == fl && r' == r && rf' == rf && rx == r &&
          { rfx with underflow := false } == { rf with underflow := false }
      | none, .error (.wrongType .float _), .error (.wrongType .float _), .error (.wrongType .float _) => true
      | _, _, _, _ => false
    if !ok then
      bad := bad + 1
      IO.println s!"FAIL a64 literal {lit}: {repr (got.toOption.map fun (r, fl) => (r.toBits.toHex, fl))}"
  return (litExamples.length, bad)

def checkExamples (fault : FaultKind := .none) (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut bad := 0
  for k in examples do
    let (a, b) := faultOperands fault k.op k.a k.b
    match model k.op k.fpcr a b k.c k.fpsrIn with
    | none => IO.println s!"FAIL example {k.what}: the model does not cover {k.op}"; bad := bad + 1
    | some got =>
      let got := applyFault fault k.op k.fpcr got
      if got != .ok k.result k.fpsr then
        bad := bad + 1
        IO.println s!"FAIL example {k.what}: {k.op} fpcr={k.fpcr} a={a} b={b} c={k.c}: expected {(Reply.ok k.result k.fpsr).render}, spec gives {got.render}"
  if !quiet || bad != 0 then
    IO.println s!"  A64 bit examples (docs/SPEC.md): {examples.length} checked, {bad} failures"
  let (c2, b2) ← checkLiterals
  if !quiet || b2 != 0 then
    IO.println s!"  A64 float constants: {c2} checked, {b2} failures"
  return (examples.length + c2, bad + b2)

end HardwareFloatTest.A64
