import HardwareFloatTest.Model

/-!
# Host model (test only)

Predicts results using Lean core's `Float`/`Float32`, which execute on the
host's hardware.  Contract: default MXCSR only; result bits only, and only
for non-NaN results; no flags.  Used to exercise the harness before the
library's own models exist, and as a cross-check oracle.
-/
namespace HardwareFloatTest

def f64 (x : UInt64) : Float := Float.ofBits x
def f32 (x : UInt64) : Float32 := Float32.ofBits x.toUInt32

def hostModel : Model := fun op c =>
  if c.mxcsr != 0x1F80 then none else
  let r : Option UInt64 := match op.name with
    | "addsd" => some (f64 c.a + f64 c.b).toBits
    | "subsd" => some (f64 c.a - f64 c.b).toBits
    | "mulsd" => some (f64 c.a * f64 c.b).toBits
    | "divsd" => some (f64 c.a / f64 c.b).toBits
    | "sqrtsd" => some (f64 c.a).sqrt.toBits
    | "addss" => some (f32 c.a + f32 c.b).toBits.toUInt64
    | "subss" => some (f32 c.a - f32 c.b).toBits.toUInt64
    | "mulss" => some (f32 c.a * f32 c.b).toBits.toUInt64
    | "divss" => some (f32 c.a / f32 c.b).toBits.toUInt64
    | "sqrtss" => some (f32 c.a).sqrt.toBits.toUInt64
    | "cvtss2sd" => some (f32 c.a).toFloat.toBits
    | "cvtsd2ss" => some (f64 c.a).toFloat32.toBits.toUInt64
    | "cvtsi2sd64" => some c.a.toInt64.toFloat.toBits
    | "cvtsi2sd32" => some c.a.toUInt32.toInt32.toFloat.toBits
    | "cvtsi2ss64" => some c.a.toInt64.toFloat32.toBits.toUInt64
    | "cvtsi2ss32" => some c.a.toUInt32.toInt32.toFloat32.toBits.toUInt64
    | _ => none
  r.bind fun r =>
    match RawFmt.ofKind op.dst with
    | some f => if f.isNaN r then none else some { result := some r, flags := none }
    | none => none

end HardwareFloatTest
