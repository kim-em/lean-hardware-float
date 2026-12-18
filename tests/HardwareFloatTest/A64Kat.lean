/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.A64Model
import HardwareFloatTest.Fault

open IEEEFloat

/-!
# Known answers: the A64 hardware driver's self-check (block `a64-kat`)

Every known-answer case of `tests/hw/a64/driver.c` (`kats[]`, 88 cases, and
the result of the caller-state case 89), with the same inputs and the same
expected outputs, checked against the specification (`HardwareFloatTest.A64.model`,
that is `AArch64Float.EnvOps`).  The 84 cases that set no trap enable and
case 89 were confirmed on a Graviton4 (Neoverse V2).  No trap enable sticks
there, so the four cases that set one are derived from the Arm ARM
pseudocode only: the three trap cases (expected: a trap leaving the
destination, reporting divide by zero or invalid) and `FZ` with `UFE`
(expected: the flush takes no trap).  For a trap case the reported exceptions must include the expected
one (the driver does not compare FPSR on a trap either).

The expected values were copied from `driver.c` by script (op, FPCR, `a`,
`b`, `c`, FPSR in, result, FPSR out, expected `si_code`); a change there
must be copied here.
-/

namespace HardwareFloatTest.A64

structure Kat where
  what : String
  op : String
  fpcr : Nat
  a : Nat
  b : Nat
  c : Nat
  fpsrIn : Nat
  result : Nat
  fpsr : Nat
  /-- `none`, or the trap cause: `"div"` (`FPE_FLTDIV`) or `"inv"` (`FPE_FLTINV`). -/
  fault : Option String

def kats : List Kat := [
  ⟨"sNaN (2nd) beats qNaN (1st)", "fadd_s", 0x0, 0x7fc00002, 0x7f800001, 0x0, 0x0, 0x7fc00001, 0x1, none⟩,
  ⟨"two sNaNs: the first, quieted", "fadd_s", 0x0, 0xff800005, 0x7f800001, 0x0, 0x0, 0xffc00005, 0x1, none⟩,
  ⟨"two qNaNs: the first, no flags", "fadd_s", 0x0, 0x7fc00002, 0xffc00003, 0x0, 0x0, 0x7fc00002, 0x0, none⟩,
  ⟨"sNaN (2nd) beats qNaN, double", "fmul_d", 0x0, 0x7ff8000000000002, 0x7ff0000000000001, 0x0, 0x0, 0x7ff8000000000001, 0x1, none⟩,
  ⟨"sNaN (2nd) beats qNaN, half", "fsub_h", 0x0, 0x7e02, 0x7c01, 0x0, 0x0, 0x7e01, 0x1, none⟩,
  ⟨"fused: sNaN factor beats qNaN addend", "fmadd_s", 0x0, 0x7f800001, 0x3f800000, 0x7fc00003, 0x0, 0x7fc00001, 0x1, none⟩,
  ⟨"fused: quiet order Va first", "fmadd_s", 0x0, 0x7fc00001, 0x7fc00002, 0x7fc00003, 0x0, 0x7fc00003, 0x0, none⟩,
  ⟨"fused: signalling order Va first", "fmadd_d", 0x0, 0x7ff0000000000001, 0x7ff0000000000002, 0x7ff0000000000003, 0x0, 0x7ff8000000000003, 0x1, none⟩,
  ⟨"fmsub negates the Vn NaN", "fmsub_s", 0x0, 0x7fc00001, 0x3f800000, 0x3f800000, 0x0, 0xffc00001, 0x0, none⟩,
  ⟨"fnmadd negates the Va NaN", "fnmadd_s", 0x0, 0x3f800000, 0x3f800000, 0x7fc00003, 0x0, 0xffc00003, 0x0, none⟩,
  ⟨"0*inf+qNaN: default NaN, IOC", "fmadd_s", 0x0, 0x0, 0x7f800000, 0x7fc00003, 0x0, 0x7fc00000, 0x1, none⟩,
  ⟨"inf*(-0)+(-qNaN): default NaN, IOC", "fmadd_d", 0x0, 0x7ff0000000000000, 0x8000000000000000, 0xfff8000000000005, 0x0, 0x7ff8000000000000, 0x1, none⟩,
  ⟨"0*inf+sNaN: addend quieted, IOC", "fmadd_s", 0x0, 0x0, 0x7f800000, 0x7f800003, 0x0, 0x7fc00003, 0x1, none⟩,
  ⟨"fminnm(qNaN, 1.0) = 1.0", "fminnm_s", 0x0, 0x7fc00002, 0x3f800000, 0x0, 0x0, 0x3f800000, 0x0, none⟩,
  ⟨"fmaxnm(1.0, qNaN) = 1.0, double", "fmaxnm_d", 0x0, 0x3ff0000000000000, 0x7ff8000000000001, 0x0, 0x0, 0x3ff0000000000000, 0x0, none⟩,
  ⟨"fmin(qNaN, 1.0) = qNaN", "fmin_s", 0x0, 0x7fc00002, 0x3f800000, 0x0, 0x0, 0x7fc00002, 0x0, none⟩,
  ⟨"fminnm(sNaN, 1.0): quieted sNaN, IOC", "fminnm_s", 0x0, 0x7f800001, 0x3f800000, 0x0, 0x0, 0x7fc00001, 0x1, none⟩,
  ⟨"FZ: fminnm(qNaN, +subnormal) = +0, IDC", "fminnm_s", 0x1000000, 0x7fc00000, 0x1, 0x0, 0x0, 0x0, 0x80, none⟩,
  ⟨"fmin(-0, +0) = -0", "fmin_s", 0x0, 0x80000000, 0x0, 0x0, 0x0, 0x80000000, 0x0, none⟩,
  ⟨"fmax(-0, +0) = +0", "fmax_s", 0x0, 0x80000000, 0x0, 0x0, 0x0, 0x0, 0x0, none⟩,
  ⟨"fcvtzs(NaN) to W = 0, IOC", "fcvtzs_s2w", 0x0, 0x7fc00000, 0x0, 0x0, 0x0, 0x0, 0x1, none⟩,
  ⟨"fcvtzs(2^40) to W = INT32_MAX, IOC", "fcvtzs_d2w", 0x0, 0x4270000000000000, 0x0, 0x0, 0x0, 0x7fffffff, 0x1, none⟩,
  ⟨"fcvtzu(-0.5) = 0, IXC only", "fcvtzu_s2w", 0x0, 0xbf000000, 0x0, 0x0, 0x0, 0x0, 0x10, none⟩,
  ⟨"fcvtzs(-2^63) to X exact", "fcvtzs_s2x", 0x0, 0xdf000000, 0x0, 0x0, 0x0, 0x8000000000000000, 0x0, none⟩,
  ⟨"fcvtzu(-1.0) to X = 0, IOC", "fcvtzu_d2x", 0x0, 0xbff0000000000000, 0x0, 0x0, 0x0, 0x0, 0x1, none⟩,
  ⟨"fcvtns(2.5) = 2, IXC", "fcvtns_s2w", 0x0, 0x40200000, 0x0, 0x0, 0x0, 0x2, 0x10, none⟩,
  ⟨"fcvtas(2.5) = 3, IXC", "fcvtas_s2w", 0x0, 0x40200000, 0x0, 0x0, 0x0, 0x3, 0x10, none⟩,
  ⟨"fcvtms(-2.5) to W = -3 zero-extended", "fcvtms_d2w", 0x0, 0xc004000000000000, 0x0, 0x0, 0x0, 0xfffffffd, 0x10, none⟩,
  ⟨"fcvtps(-2.5) to X = -2", "fcvtps_s2x", 0x0, 0xc0200000, 0x0, 0x0, 0x0, 0xfffffffffffffffe, 0x10, none⟩,
  ⟨"fcvtzs(-1.0) to W zero-extends", "fcvtzs_s2w", 0x0, 0xbf800000, 0x0, 0x0, 0x0, 0xffffffff, 0x0, none⟩,
  ⟨"fcvtzs(-inf half) to X = INT64_MIN, IOC", "fcvtzs_h2x", 0x0, 0xfc00, 0x0, 0x0, 0x0, 0x8000000000000000, 0x1, none⟩,
  ⟨"fcvtzu(65504 half) to W", "fcvtzu_h2w", 0x0, 0x7bff, 0x0, 0x0, 0x0, 0xffe0, 0x0, none⟩,
  ⟨"fcvtnu(2^32-0.5): rounded 2^32 saturates, IOC only", "fcvtnu_d2w", 0x0, 0x41effffffff00000, 0x0, 0x0, 0x0, 0xffffffff, 0x1, none⟩,
  ⟨"fcvtzu(2^32-0.5) = UINT32_MAX, IXC", "fcvtzu_d2w", 0x0, 0x41effffffff00000, 0x0, 0x0, 0x0, 0xffffffff, 0x10, none⟩,
  ⟨"fcvtzs(-2^31-0.5) to W = INT32_MIN, IXC", "fcvtzs_d2w", 0x0, 0xc1e0000000100000, 0x0, 0x0, 0x0, 0x80000000, 0x10, none⟩,
  ⟨"fcvtms(-2^31-0.5) to W saturates, IOC", "fcvtms_d2w", 0x0, 0xc1e0000000100000, 0x0, 0x0, 0x0, 0x80000000, 0x1, none⟩,
  ⟨"FZ output flush: +0, UFC, no IXC", "fmul_s", 0x1000000, 0xd800001, 0x30800000, 0x0, 0x0, 0x0, 0x8, none⟩,
  ⟨"same without FZ: subnormal, UFC|IXC", "fmul_s", 0x0, 0xd800001, 0x30800000, 0x0, 0x0, 0x80000, 0x18, none⟩,
  ⟨"tininess before rounding: fmadd(2^-126,-2^-26,2^-126)", "fmadd_s", 0x0, 0x800000, 0xb2800000, 0x800000, 0x0, 0x800000, 0x18, none⟩,
  ⟨"FZ: tiny before rounding is flushed", "fmadd_s", 0x1000000, 0x800000, 0xb2800000, 0x800000, 0x0, 0x0, 0x8, none⟩,
  ⟨"FZ input flush: 1/subnormal = inf, IDC|DZC", "fdiv_s", 0x1000000, 0x3f800000, 0x1, 0x0, 0x0, 0x7f800000, 0x82, none⟩,
  ⟨"FZ16 input flush: no IDC", "fadd_h", 0x80000, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0, none⟩,
  ⟨"FZ does not flush half", "fadd_h", 0x1000000, 0x1, 0x0, 0x0, 0x0, 0x1, 0x0, none⟩,
  ⟨"fcvt ignores FZ16", "fcvt_h2s", 0x80000, 0x1, 0x0, 0x0, 0x0, 0x33800000, 0x0, none⟩,
  ⟨"FZ: fcmp(+subnormal, 0) equal, IDC", "fcmp_s", 0x1000000, 0x1, 0x0, 0x0, 0x0, 0x6, 0x80, none⟩,
  ⟨"DN: sNaN gives default NaN, IOC", "fadd_s", 0x2000000, 0x7f800001, 0x3f800000, 0x0, 0x0, 0x7fc00000, 0x1, none⟩,
  ⟨"DN: qNaN gives default NaN", "fmul_d", 0x2000000, 0xfff8000000000123, 0x3ff0000000000000, 0x0, 0x0, 0x7ff8000000000000, 0x0, none⟩,
  ⟨"DN: fnmul negates after, sign 1", "fnmul_s", 0x2000000, 0x7fc00002, 0x3f800000, 0x0, 0x0, 0xffc00000, 0x0, none⟩,
  ⟨"fneg(sNaN): sign only, no flags", "fneg_s", 0x0, 0x7f800001, 0x0, 0x0, 0x0, 0xff800001, 0x0, none⟩,
  ⟨"fneg(sNaN) under DN: sign only", "fneg_d", 0x2000000, 0x7ff0000000000001, 0x0, 0x0, 0x0, 0xfff0000000000001, 0x0, none⟩,
  ⟨"fabs(-sNaN) half: sign only", "fabs_h", 0x0, 0xfc01, 0x0, 0x0, 0x0, 0x7c01, 0x0, none⟩,
  ⟨"AHP: qNaN to half = +0, IOC", "fcvt_s2h", 0x4000000, 0x7fc00000, 0x0, 0x0, 0x0, 0x0, 0x1, none⟩,
  ⟨"AHP: -sNaN double to half = -0, IOC", "fcvt_d2h", 0x4000000, 0xfff0000000000001, 0x0, 0x0, 0x0, 0x8000, 0x1, none⟩,
  ⟨"AHP+DN: NaN still gives signed zero", "fcvt_s2h", 0x6000000, 0xffc00001, 0x0, 0x0, 0x0, 0x8000, 0x1, none⟩,
  ⟨"AHP: +inf to half = max, IOC", "fcvt_s2h", 0x4000000, 0x7f800000, 0x0, 0x0, 0x0, 0x7fff, 0x1, none⟩,
  ⟨"AHP: half exponent 31 is finite (2^16)", "fcvt_h2s", 0x4000000, 0x7c00, 0x0, 0x0, 0x0, 0x47800000, 0x0, none⟩,
  ⟨"fcvt sNaN single to double: quieted, IOC", "fcvt_s2d", 0x0, 0x7f800001, 0x0, 0x0, 0x0, 0x7ff8000020000000, 0x1, none⟩,
  ⟨"fcvt qNaN double to single: low bits dropped", "fcvt_d2s", 0x0, 0x7ff8000020000001, 0x0, 0x0, 0x0, 0x7fc00001, 0x0, none⟩,
  ⟨"fcvt sNaN half to double: quieted, IOC", "fcvt_h2d", 0x0, 0x7c01, 0x0, 0x0, 0x0, 0x7ff8040000000000, 0x1, none⟩,
  ⟨"fcvt DN: sNaN to half = default NaN, IOC", "fcvt_s2h", 0x2000000, 0x7f800001, 0x0, 0x0, 0x0, 0x7e00, 0x1, none⟩,
  ⟨"fcmp(qNaN, 1) unordered, no IOC", "fcmp_s", 0x0, 0x7fc00000, 0x3f800000, 0x0, 0x0, 0x3, 0x0, none⟩,
  ⟨"fcmpe(qNaN, 1) unordered, IOC", "fcmpe_s", 0x0, 0x7fc00000, 0x3f800000, 0x0, 0x0, 0x3, 0x1, none⟩,
  ⟨"fcmp(sNaN, 1) unordered, IOC", "fcmp_d", 0x0, 0x7ff0000000000001, 0x3ff0000000000000, 0x0, 0x0, 0x3, 0x1, none⟩,
  ⟨"fcmp(1, 2) less", "fcmp_d", 0x0, 0x3ff0000000000000, 0x4000000000000000, 0x0, 0x0, 0x8, 0x0, none⟩,
  ⟨"fcmp(-0, +0) equal", "fcmp_s", 0x0, 0x80000000, 0x0, 0x0, 0x0, 0x6, 0x0, none⟩,
  ⟨"fcmpe(2, 1) half greater", "fcmpe_h", 0x0, 0x4000, 0x3c00, 0x0, 0x0, 0x2, 0x0, none⟩,
  ⟨"scvtf(2^24+1) to single: tie to even", "scvtf_w2s", 0x0, 0x1000001, 0x0, 0x0, 0x0, 0x4b800000, 0x10, none⟩,
  ⟨"ucvtf(2^64-1) to double = 2^64", "ucvtf_x2d", 0x0, 0xffffffffffffffff, 0x0, 0x0, 0x0, 0x43f0000000000000, 0x10, none⟩,
  ⟨"scvtf(65520) to half overflows, OFC|IXC", "scvtf_w2h", 0x0, 0xfff0, 0x0, 0x0, 0x0, 0x7c00, 0x14, none⟩,
  ⟨"scvtf W reads only 32 bits", "scvtf_w2d", 0x0, 0xffffffff80000000, 0x0, 0x0, 0x0, 0xc1e0000000000000, 0x0, none⟩,
  ⟨"ucvtf(2^32-1) to single = 2^32", "ucvtf_w2s", 0x0, 0xffffffff, 0x0, 0x0, 0x0, 0x4f800000, 0x10, none⟩,
  ⟨"bfcvt tie to even (down)", "bfcvt", 0x0, 0x3f808000, 0x0, 0x0, 0x0, 0x3f80, 0x10, none⟩,
  ⟨"bfcvt tie to even (up)", "bfcvt", 0x0, 0x3f818000, 0x0, 0x0, 0x0, 0x3f82, 0x10, none⟩,
  ⟨"bfcvt sNaN: quieted, IOC", "bfcvt", 0x0, 0x7f810000, 0x0, 0x0, 0x0, 0x7fc1, 0x1, none⟩,
  ⟨"fsqrt(-0) = -0", "fsqrt_s", 0x0, 0x80000000, 0x0, 0x0, 0x0, 0x80000000, 0x0, none⟩,
  ⟨"fsqrt(-1) = default NaN, IOC", "fsqrt_d", 0x0, 0xbff0000000000000, 0x0, 0x0, 0x0, 0x7ff8000000000000, 0x1, none⟩,
  ⟨"fdiv(0, 0) half = default NaN, IOC", "fdiv_h", 0x0, 0x0, 0x0, 0x0, 0x0, 0x7e00, 0x1, none⟩,
  ⟨"fdiv(1, 0) = inf, DZC", "fdiv_s", 0x0, 0x3f800000, 0x0, 0x0, 0x0, 0x7f800000, 0x2, none⟩,
  ⟨"overflow, RN: inf, OFC|IXC", "fmul_s", 0x0, 0x7f000000, 0x40000000, 0x0, 0x0, 0x7f800000, 0x14, none⟩,
  ⟨"overflow, RZ: max, OFC|IXC", "fmul_s", 0xc00000, 0x7f000000, 0x40000000, 0x0, 0x0, 0x7f7fffff, 0x14, none⟩,
  ⟨"x - x in RM = -0", "fsub_s", 0x800000, 0x3f800000, 0x3f800000, 0x0, 0x0, 0x80000000, 0x0, none⟩,
  ⟨"fnmul in RP: rounded, then negated", "fnmul_s", 0x400000, 0x3f800001, 0x3f800001, 0x0, 0x0, 0xbf800003, 0x10, none⟩,
  ⟨"FPSR accumulates: all flags in, exact op", "fadd_s", 0x0, 0x3f800000, 0x3f800000, 0x0, 0x9f, 0x40000000, 0x9f, none⟩,
  ⟨"FPSR accumulates: IXC in, IOC added", "fsqrt_s", 0x0, 0xbf800000, 0x0, 0x0, 0x10, 0x7fc00000, 0x11, none⟩,
  ⟨"trap DZE: fdiv(1,0), v0 unwritten", "fdiv_s", 0x200, 0x3f800000, 0x0, 0x0, 0x0, 0xa5a5a5a5a5a5a5a5, 0x0, some "div"⟩,
  ⟨"trap IOE: fcvtzs(NaN), x0 unwritten", "fcvtzs_s2w", 0x100, 0x7fc00000, 0x0, 0x0, 0x0, 0xa5a5a5a5a5a5a5a5, 0x0, some "inv"⟩,
  ⟨"trap IOE: fcmpe(qNaN), NZCV unwritten", "fcmpe_s", 0x100, 0x7fc00000, 0x0, 0x0, 0x0, 0x5, 0x0, some "inv"⟩,
  ⟨"FZ with UFE: the flush takes no trap", "fmul_s", 0x1000800, 0xd800001, 0x30800000, 0x0, 0x0, 0x0, 0x8, none⟩,
  -- case 89: the instruction run by the caller-state check, under FPCR = 0
  ⟨"caller FPCR/FPSR restored: the tie in RN", "fadd_s", 0x0, 0x3f800001, 0x33800000, 0x0, 0x0, 0x3f800002, 0x10, none⟩]

/-- The exponent and fraction widths of a driver op's floating-point
destination; `none` for an integer or `NZCV` destination. -/
def destFmt? (op : String) : Option (Nat × Nat) :=
  let fmt : Char → Option (Nat × Nat)
    | 'h' => some (5, 10) | 's' => some (8, 23) | 'd' => some (11, 52) | _ => none
  match op.splitOn "_" with
  | ["bfcvt"] => some (8, 7)
  | [mn, p] =>
    if mn == "fcmp" || mn == "fcmpe" then none
    else if mn == "fcvt" || mn == "scvtf" || mn == "ucvtf" then p.toList.getLast?.bind fmt
    else if mn.startsWith "fcvt" then none
    else p.toList.head?.bind fmt
  | _ => none

/-- The kind of a driver op's result. -/
inductive Dest
  /-- A floating-point result with these exponent and fraction widths;
  `ahp`: alternative half precision, where every encoding is finite. -/
  | float (e fb : Nat) (ahp : Bool)
  /-- An integer register. -/
  | int
  /-- `NZCV`. -/
  | nzcv

/-- The kind of the result of `op` under `fpcr`: a half `fcvt` result is
alternative half precision under `FPCR.AHP` (bit 26). -/
def dest (op : String) (fpcr : Nat) : Dest :=
  match destFmt? op with
  | some (e, fb) =>
    let ahp := (op.startsWith "fcvt_") && fb == 10 && (fpcr >>> 26) % 2 == 1
    .float e fb ahp
  | none => if op.startsWith "fcmp" then .nzcv else .int

/-- Does `op` take at least two operands (so that the `swap` fault changes
operand order rather than substituting an unused operand)? -/
def binaryOp (op : String) : Bool :=
  match op.splitOn "_" with
  | [mn, _] => ["fadd", "fsub", "fmul", "fdiv", "fnmul", "fmin", "fmax", "fminnm", "fmaxnm",
      "fcmp", "fcmpe", "fmadd", "fmsub", "fnmadd", "fnmsub"].contains mn
  | _ => false

/-- The operands `a`, `b` under fault `k`: swapped by `swap` for an
instruction with at least two operands. -/
def faultOperands (k : FaultKind) (op : String) (a b : Nat) : Nat × Nat :=
  if k == .swap && binaryOp op then (b, a) else (a, b)

/-- A fault variant applied to the model's reply (`swap` is applied to the
operands, by `faultOperands`).  `ulp` adds one to a finite nonzero
floating-point result or to an integer result (not to `NZCV`, an infinity
or a NaN); `nan` changes the payload of a NaN result and keeps it a NaN
(an alternative half result has no NaN); `zerosign` flips the sign of a
zero floating-point result; `flag` flips `IXC`.  `native` flips the lowest
bit of a result of the native path: a floating-point result
that is not a NaN, and the integer result of `fcvtzs`/`fcvtzu` for an
operand `a` that is not a NaN (every integer result when `a` is not given). -/
def applyFault (k : FaultKind) (op : String) (fpcr : Nat) (r : Reply) (a : Option Nat := none) :
    Reply :=
  match k, r, dest op fpcr with
  | .ulp, .ok x s, .int => .ok (x + 1) s
  | .ulp, .ok x s, .float e fb ahp =>
    let mag := x % 2 ^ (e + fb)
    let bexp := x / 2 ^ fb % 2 ^ e
    if mag != 0 && (ahp || bexp != 2 ^ e - 1) then .ok (x + 1) s else .ok x s
  | .nanPayload, .ok x s, .float e fb false =>
    let frac := x % 2 ^ fb
    let bexp := x / 2 ^ fb % 2 ^ e
    if bexp == 2 ^ e - 1 && frac != 0 then
      -- flip the lowest payload bit, or the next one if that would leave no fraction
      .ok (if frac ^^^ 1 == 0 then x ^^^ 2 else x ^^^ 1) s
    else .ok x s
  | .flag, .ok x s, _ => .ok x (s ^^^ AArch64Float.IXC)
  | .zeroSign, .ok x s, .float e fb _ =>
    if x % 2 ^ (e + fb) == 0 then .ok (x ^^^ 2 ^ (e + fb)) s else .ok x s
  -- the native path: a result that is not a NaN
  | .native, .ok x s, .float e fb false =>
    if x / 2 ^ fb % 2 ^ e == 2 ^ e - 1 && x % 2 ^ fb != 0 then .ok x s else .ok (x ^^^ 1) s
  | .native, .ok x s, .int =>
    if !(op.startsWith "fcvtzs_" || op.startsWith "fcvtzu_") then .ok x s else
    -- the operand's format is the first letter after the underscore
    let src : Option (Nat × Nat) := match (op.toList.drop 7).head? with
      | some 'h' => some (5, 10) | some 's' => some (8, 23) | some 'd' => some (11, 52) | _ => none
    let isNaN := match a, src with
      | some a, some (e, fb) => a / 2 ^ fb % 2 ^ e == 2 ^ e - 1 && a % 2 ^ fb != 0
      | _, _ => false
    if isNaN then .ok x s else .ok (x ^^^ 1) s
  | _, r, _ => r

def checkKat (fault : FaultKind := .none) (quiet : Bool := false) : IO (Nat × Nat) := do
  let mut bad := 0
  let mut traps := 0
  for k in kats do
    let (a, b) := faultOperands fault k.op k.a k.b
    match model k.op k.fpcr a b k.c k.fpsrIn with
    | none => IO.println s!"FAIL kat {k.what}: the model does not cover {k.op}"; bad := bad + 1
    | some got =>
      let got := applyFault fault k.op k.fpcr got
      let ok := match k.fault, got with
        | none, r => r == .ok k.result k.fpsr
        | some "div", .trap rep _ => rep.divByZero
        | some "inv", .trap rep _ => rep.invalid
        | _, _ => false
      if k.fault.isSome then traps := traps + 1
      if !ok then
        bad := bad + 1
        let exp := match k.fault with
          | none => (Reply.ok k.result k.fpsr).render
          | some c => s!"trap {c}"
        IO.println s!"FAIL kat {k.what}: {k.op} fpcr={k.fpcr} a={a} b={b} c={k.c}: expected {exp}, spec gives {got.render}"
  if !quiet || bad != 0 then
    IO.println s!"  A64 known answers (tests/hw/a64 self-check): {kats.length} checked ({traps} trap cases), {bad} failures"
  return (kats.length, bad)

end HardwareFloatTest.A64
