/-! The table of hardware-tested instructions (see `tests/hw/ops.S`). -/
namespace HardwareFloatTest

/-- Kind of an operand or result as it appears on the driver interface. -/
inductive Kind where
  | f32 | f64 | i32 | i64 | rflags
deriving DecidableEq, Repr, Inhabited

def Kind.width : Kind → Nat
  | .f32 => 32 | .f64 => 64 | .i32 => 32 | .i64 => 64 | .rflags => 64

def Kind.isFloat : Kind → Bool
  | .f32 | .f64 => true | _ => false

structure OpInfo where
  /-- Driver name, e.g. `addsd`. -/
  name : String
  /-- Number of meaningful source operands (a, b, c). -/
  arity : Nat
  /-- Kind of the source operands. -/
  src : Kind
  /-- Kind of the result. -/
  dst : Kind
  /-- For unary operations the driver's second operand is the prior
  destination contents rather than a source. -/
  priorDest : Bool := false
  /-- FMA3 instructions are skipped on CPUs without FMA. -/
  fma : Bool := false
deriving Repr, Inhabited

def opTable : List OpInfo := [
  ⟨"addss", 2, .f32, .f32, false, false⟩, ⟨"addsd", 2, .f64, .f64, false, false⟩,
  ⟨"subss", 2, .f32, .f32, false, false⟩, ⟨"subsd", 2, .f64, .f64, false, false⟩,
  ⟨"mulss", 2, .f32, .f32, false, false⟩, ⟨"mulsd", 2, .f64, .f64, false, false⟩,
  ⟨"divss", 2, .f32, .f32, false, false⟩, ⟨"divsd", 2, .f64, .f64, false, false⟩,
  ⟨"minss", 2, .f32, .f32, false, false⟩, ⟨"minsd", 2, .f64, .f64, false, false⟩,
  ⟨"maxss", 2, .f32, .f32, false, false⟩, ⟨"maxsd", 2, .f64, .f64, false, false⟩,
  ⟨"sqrtss", 1, .f32, .f32, true, false⟩, ⟨"sqrtsd", 1, .f64, .f64, true, false⟩,
  ⟨"cvtss2sd", 1, .f32, .f64, true, false⟩, ⟨"cvtsd2ss", 1, .f64, .f32, true, false⟩,
  ⟨"ucomiss", 2, .f32, .rflags, false, false⟩, ⟨"ucomisd", 2, .f64, .rflags, false, false⟩,
  ⟨"comiss", 2, .f32, .rflags, false, false⟩, ⟨"comisd", 2, .f64, .rflags, false, false⟩,
  ⟨"cvtsi2ss32", 1, .i32, .f32, true, false⟩, ⟨"cvtsi2ss64", 1, .i64, .f32, true, false⟩,
  ⟨"cvtsi2sd32", 1, .i32, .f64, true, false⟩, ⟨"cvtsi2sd64", 1, .i64, .f64, true, false⟩,
  ⟨"cvttss2si32", 1, .f32, .i32, true, false⟩, ⟨"cvttss2si64", 1, .f32, .i64, true, false⟩,
  ⟨"cvttsd2si32", 1, .f64, .i32, true, false⟩, ⟨"cvttsd2si64", 1, .f64, .i64, true, false⟩,
  ⟨"vfmadd132ss", 3, .f32, .f32, false, true⟩, ⟨"vfmadd213ss", 3, .f32, .f32, false, true⟩,
  ⟨"vfmadd231ss", 3, .f32, .f32, false, true⟩, ⟨"vfmadd132sd", 3, .f64, .f64, false, true⟩,
  ⟨"vfmadd213sd", 3, .f64, .f64, false, true⟩, ⟨"vfmadd231sd", 3, .f64, .f64, false, true⟩,
  ⟨"roundss_00", 1, .f32, .f32, true, false⟩, ⟨"roundss_01", 1, .f32, .f32, true, false⟩,
  ⟨"roundss_02", 1, .f32, .f32, true, false⟩, ⟨"roundss_03", 1, .f32, .f32, true, false⟩,
  ⟨"roundss_04", 1, .f32, .f32, true, false⟩, ⟨"roundss_05", 1, .f32, .f32, true, false⟩,
  ⟨"roundss_06", 1, .f32, .f32, true, false⟩, ⟨"roundss_07", 1, .f32, .f32, true, false⟩,
  ⟨"roundss_08", 1, .f32, .f32, true, false⟩, ⟨"roundss_09", 1, .f32, .f32, true, false⟩,
  ⟨"roundss_0a", 1, .f32, .f32, true, false⟩, ⟨"roundss_0b", 1, .f32, .f32, true, false⟩,
  ⟨"roundss_0c", 1, .f32, .f32, true, false⟩, ⟨"roundss_0d", 1, .f32, .f32, true, false⟩,
  ⟨"roundss_0e", 1, .f32, .f32, true, false⟩, ⟨"roundss_0f", 1, .f32, .f32, true, false⟩,
  ⟨"roundss_14", 1, .f32, .f32, true, false⟩, ⟨"roundss_37", 1, .f32, .f32, true, false⟩,
  ⟨"roundss_f4", 1, .f32, .f32, true, false⟩, ⟨"roundss_8b", 1, .f32, .f32, true, false⟩,
  ⟨"roundsd_00", 1, .f64, .f64, true, false⟩, ⟨"roundsd_01", 1, .f64, .f64, true, false⟩,
  ⟨"roundsd_02", 1, .f64, .f64, true, false⟩, ⟨"roundsd_03", 1, .f64, .f64, true, false⟩,
  ⟨"roundsd_04", 1, .f64, .f64, true, false⟩, ⟨"roundsd_05", 1, .f64, .f64, true, false⟩,
  ⟨"roundsd_06", 1, .f64, .f64, true, false⟩, ⟨"roundsd_07", 1, .f64, .f64, true, false⟩,
  ⟨"roundsd_08", 1, .f64, .f64, true, false⟩, ⟨"roundsd_09", 1, .f64, .f64, true, false⟩,
  ⟨"roundsd_0a", 1, .f64, .f64, true, false⟩, ⟨"roundsd_0b", 1, .f64, .f64, true, false⟩,
  ⟨"roundsd_0c", 1, .f64, .f64, true, false⟩, ⟨"roundsd_0d", 1, .f64, .f64, true, false⟩,
  ⟨"roundsd_0e", 1, .f64, .f64, true, false⟩, ⟨"roundsd_0f", 1, .f64, .f64, true, false⟩,
  ⟨"roundsd_14", 1, .f64, .f64, true, false⟩, ⟨"roundsd_37", 1, .f64, .f64, true, false⟩,
  ⟨"roundsd_f4", 1, .f64, .f64, true, false⟩, ⟨"roundsd_8b", 1, .f64, .f64, true, false⟩,
  ⟨"cvtss2si32", 1, .f32, .i32, true, false⟩, ⟨"cvtss2si64", 1, .f32, .i64, true, false⟩,
  ⟨"cvtsd2si32", 1, .f64, .i32, true, false⟩, ⟨"cvtsd2si64", 1, .f64, .i64, true, false⟩
]

def findOp? (name : String) : Option OpInfo := opTable.find? (·.name == name)

end HardwareFloatTest
