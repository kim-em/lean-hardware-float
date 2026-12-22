import HardwareFloatTest.SpecModel
import HardwareFloatTest.Fault

/-!
# Per-instruction bit examples

The worked examples of `docs/SPEC.md`: cases where numerical reasoning
misleads.  Each is checked against the specification (`lake -d tests test`) and
against the hardware (`hwdiff`, as part of the corpus).  Every expected value
here was observed on hardware.
-/
namespace HardwareFloatTest

structure BitExample where
  /-- Short description, matching docs/SPEC.md. -/
  name : String
  cmd : HwCmd
  result : UInt64
  flags : UInt8

def ex (name op : String) (mx : UInt32) (a b : UInt64) (r : UInt64) (fl : UInt8) : BitExample :=
  ⟨name, ⟨op, mx, a, b, 0⟩, r, fl⟩

/-- MXCSR values: default (nearest), down, up, toward zero. -/
def mxN : UInt32 := 0x1F80
def mxD : UInt32 := 0x3F80
def mxU : UInt32 := 0x5F80
def mxZ : UInt32 := 0x7F80

def bitExamples : List BitExample := [
  ex "sqrt(-0) = -0 (binary64)" "sqrtsd" mxN 0x8000000000000000 0 0x8000000000000000 0,
  ex "sqrt(-0) = -0 (binary32)" "sqrtss" mxN 0x80000000 0 0x80000000 0,
  ex "1 - 1 = +0, nearest" "subsd" mxN 0x3FF0000000000000 0x3FF0000000000000 0 0,
  ex "1 - 1 = -0, round down" "subsd" mxD 0x3FF0000000000000 0x3FF0000000000000 0x8000000000000000 0,
  ex "1 - 1 = +0, round up" "subsd" mxU 0x3FF0000000000000 0x3FF0000000000000 0 0,
  ex "1 - 1 = +0, toward zero" "subsd" mxZ 0x3FF0000000000000 0x3FF0000000000000 0 0,
  ex "-0 + +0 = +0, nearest" "addsd" mxN 0x8000000000000000 0 0 0,
  ex "-0 + +0 = -0, round down" "addsd" mxD 0x8000000000000000 0 0x8000000000000000 0,
  ex "-0 + -0 = -0" "addsd" mxN 0x8000000000000000 0x8000000000000000 0x8000000000000000 0,
  ex "tiny negative product rounds to -0 (DE UE PE)" "mulsd" mxN
    0x8000000000000001 0x3FD0000000000000 0x8000000000000000 0x32,
  ex "tiny negative product rounds to -0, round up" "mulsd" mxU
    0x8000000000000001 0x3FD0000000000000 0x8000000000000000 0x32,
  ex "tiny negative product rounds to -min subnormal, round down" "mulsd" mxD
    0x8000000000000001 0x3FD0000000000000 0x8000000000000001 0x32,
  ex "cvtss2sd quiets an SNaN, payload widened" "cvtss2sd" mxN 0x7F800001 0 0x7FF8000020000000 0x01,
  ex "cvtss2sd quiets a negative SNaN" "cvtss2sd" mxN 0xFFA5A5A5 0 0xFFFCB4B4A0000000 0x01,
  ex "cvtsd2ss quiets an SNaN, low payload bits dropped" "cvtsd2ss" mxN
    0x7FF0000000000001 0 0x7FC00000 0x01,
  ex "cvtsd2ss narrows a payload" "cvtsd2ss" mxN 0xFFF5A5A5A5A5A5A5 0 0xFFED2D2D 0x01,
  ex "minss returns a second-operand SNaN unchanged" "minss" mxN 0x3F800000 0x7F800001 0x7F800001 0x01,
  ex "minss with a first-operand SNaN returns the second operand" "minss" mxN
    0x7F800001 0x3F800000 0x3F800000 0x01,
  ex "maxss returns a second-operand SNaN unchanged" "maxss" mxN 0x3F800000 0x7F800001 0x7F800001 0x01,
  ex "minss(+0, -0) = -0 (second operand)" "minss" mxN 0 0x80000000 0x80000000 0,
  ex "minss(-0, +0) = +0 (second operand)" "minss" mxN 0x80000000 0 0 0,
  ex "maxss(-0, +0) = +0 (second operand)" "maxss" mxN 0x80000000 0 0 0,
  ex "maxss(+0, -0) = -0 (second operand)" "maxss" mxN 0 0x80000000 0x80000000 0,
  ex "cvttsd2si32(NaN) = indefinite, invalid" "cvttsd2si32" mxN 0x7FF8000000000000 0 0x80000000 0x01,
  ex "cvttsd2si32(2^31) = indefinite, invalid" "cvttsd2si32" mxN 0x41E0000000000000 0 0x80000000 0x01,
  ex "cvttsd2si32(-2^31 - 1) = indefinite, invalid" "cvttsd2si32" mxN
    0xC1E0000000200000 0 0x80000000 0x01,
  ex "cvttsd2si32(-2^31 - 1 + ulp) = INT_MIN, precision only" "cvttsd2si32" mxN
    0xC1E00000001FFFFF 0 0x80000000 0x20,
  ex "cvttsd2si32(-2^31) = INT_MIN, no flags" "cvttsd2si32" mxN 0xC1E0000000000000 0 0x80000000 0,
  ex "cvttsd2si32(2^31 - ulp) = INT_MAX, precision" "cvttsd2si32" mxN
    0x41DFFFFFFFFFFFFF 0 0x7FFFFFFF 0x20,
  ex "cvttsd2si64(2^63) = indefinite, invalid" "cvttsd2si64" mxN 0x43E0000000000000 0 0x8000000000000000 0x01,
  ex "cvttsd2si64(-2^63) = INT64_MIN, no flags" "cvttsd2si64" mxN 0xC3E0000000000000 0 0x8000000000000000 0,
  ex "cvttsd2si64(-2^63 - ulp) = indefinite, invalid" "cvttsd2si64" mxN
    0xC3E0000000000001 0 0x8000000000000000 0x01,
  ex "cvtsd2ss: tininess is detected after rounding (2^-126 - 2^-152 -> min normal, PE only)"
    "cvtsd2ss" mxN 0x380FFFFFF8000000 0 0x00800000 0x20,
  ex "mulss: 2^-126 - 2^-150 rounds to min normal but is tiny unbounded (UE PE)"
    "mulss" mxN 0x00800000 0x3F7FFFFF 0x00800000 0x30,
  ex "divsd(denormal, +0): divide-by-zero outranks denormal" "divsd" mxN 1 0 0x7FF0000000000000 0x04,
  ex "addsd(denormal, QNaN): a QNaN operand suppresses denormal" "addsd" mxN
    1 0x7FF8000000000001 0x7FF8000000000001 0,
  ex "sqrtsd(-denormal): invalid outranks denormal" "sqrtsd" mxN 0x8000000000000001 0 0xFFF8000000000000 0x01,
  ex "roundsd imm 0: 2.5 -> 2 (ties to even), precision" "roundsd_00" mxN
    0x4004000000000000 0 0x4000000000000000 0x20,
  ex "roundsd imm 0: 3.5 -> 4, precision" "roundsd_00" mxN 0x400C000000000000 0 0x4010000000000000 0x20,
  ex "roundsd imm 8: 2.5 -> 2, precision suppressed" "roundsd_08" mxN 0x4004000000000000 0 0x4000000000000000 0,
  ex "roundsd imm 1: -0.5 -> -1 (down)" "roundsd_01" mxN 0xBFE0000000000000 0 0xBFF0000000000000 0x20,
  ex "roundsd imm 2: -0.5 -> -0 (up), the sign kept" "roundsd_02" mxN
    0xBFE0000000000000 0 0x8000000000000000 0x20,
  ex "roundsd imm 3: 0.75 -> +0 (toward zero)" "roundsd_03" mxN 0x3FE8000000000000 0 0 0x20,
  ex "roundsd imm 0: a denormal -> +0, precision and no denormal flag" "roundsd_00" mxN 1 0 0 0x20,
  ex "roundsd imm 0: an SNaN is quieted, invalid" "roundsd_00" mxN
    0x7FF0000000000001 0 0x7FF8000000000001 0x01,
  ex "roundsd imm 4: MXCSR.RC (down): 1.5 -> 1" "roundsd_04" mxD 0x3FF8000000000000 0 0x3FF0000000000000 0x20,
  ex "roundsd imm 0x14: imm[7:4] ignored, MXCSR.RC (up): 1.25 -> 2" "roundsd_14" mxU
    0x3FF4000000000000 0 0x4000000000000000 0x20,
  ex "roundss imm 0x0a: 1.25 -> 2 (up), precision suppressed" "roundss_0a" mxN 0x3FA00000 0 0x40000000 0,
  ex "cvtsd2si32(2.5) = 2 (nearest even), precision" "cvtsd2si32" mxN 0x4004000000000000 0 2 0x20,
  ex "cvtsd2si64(-2.5) = -3 (down), precision" "cvtsd2si64" mxD 0xC004000000000000 0 0xFFFFFFFFFFFFFFFD 0x20,
  ex "cvtss2si32(NaN) = indefinite, invalid" "cvtss2si32" mxN 0x7FC00000 0 0x80000000 0x01
]

/-- Check every example against the specification model (with fault
variant `fault` applied, for fault injection).  Returns the number of
examples checked and the number of failures; part of `lake -d tests test`. -/
def checkBitExamples (fault : FaultKind := .none) (quiet : Bool := false) : IO (Nat × Nat) := do
  let m := fault.apply (specModelWith specImpl)
  let mut bad := 0
  for e in bitExamples do
    let some op := findOp? e.cmd.op | IO.println s!"unknown op in example {e.name}"; bad := bad + 1; continue
    let exp : Expect := { result := some e.result, flags := some e.flags }
    match m op e.cmd with
    | none => IO.println s!"FAIL {e.name}: spec model does not cover it"; bad := bad + 1
    | some got =>
      if got != exp then
        IO.println s!"FAIL {e.name} [{e.cmd.render}]: expected {exp}, spec gives {got}"
        bad := bad + 1
  if !quiet || bad != 0 then
    IO.println s!"  bit examples (docs/SPEC.md): {bitExamples.length} checked, {bad} failures"
  return (bitExamples.length, bad)

end HardwareFloatTest
