import HardwareFloatTest.Hw
import HardwareFloatTest.Ops

/-!
# Models and expectations

A *model* predicts the outcome of a driver command.  A prediction states
only what the model is able to check (its oracle contract, see
`tests/ORACLES.md`): `none` fields are not compared.
-/
namespace HardwareFloatTest

structure Expect where
  /-- Expected result bits (or destination contents, for a fault: for
  `comis*`/`ucomis*` this is RFLAGS masked to `0x8D5`), truncated to the
  result kind's width. -/
  result : Option UInt64
  /-- Expected sticky flags (MXCSR bits 0–5). -/
  flags : Option UInt8
  /-- Whether a fault (trap) is expected. -/
  fault : Bool := false
deriving Repr, Inhabited, BEq

def Expect.toString (e : Expect) : String :=
  let r := match e.result with | some r => toHex r.toNat | none => "*"
  let f := match e.flags with | some f => toHex f.toNat 2 | none => "*"
  s!"{if e.fault then "FAULT " else ""}result={r} flags={f}"

instance : ToString Expect := ⟨Expect.toString⟩

/-- A model: `none` means the model does not cover this command. -/
abbrev Model := OpInfo → HwCmd → Option Expect

/-- A model as registered with the hardware harness. -/
structure ModelEntry where
  model : Model
  /-- Commands the model supplies itself (for example known-answer cases),
  for an op in one MXCSR setting.  They run in addition to the corpus and
  the random inputs. -/
  extraCmds : OpInfo → UInt32 → Array HwCmd := fun _ _ => #[]

def widthMask (k : Kind) : UInt64 :=
  if k.width = 64 then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< k.width.toUInt64) - 1

/-- The RFLAGS value (OF SF ZF AF PF CF all set) that the `comis*`/`ucomis*`
stubs load before the instruction: on a trap the driver reports RFLAGS, and
an unwritten destination still holds this. -/
def rflagsPreload : UInt64 := 0x8D5

/-- The register the driver reports as the destination of a faulting op. -/
def Kind.destReg : Kind → String
  | .f32 | .f64 => "xmm0" | .i32 | .i64 => "rax" | .rflags => "rflags"

/-- Does the hardware outcome agree with the expectation?  Driver errors
(`.err`) are infrastructure failures and are handled by the harness before
any comparison; they never agree. -/
def agrees (op : OpInfo) (e : Expect) (o : HwOut) : Bool :=
  let m := widthMask op.dst
  match o with
  | .ok r mx =>
    !e.fault && (e.result.all fun x => (x &&& m) == (r &&& m)) &&
      (e.flags.all fun f => f.toUInt32 == (mx &&& 0x3F))
  | .fault g d mx =>
    e.fault && g == op.dst.destReg && (e.result.all fun x => (x &&& m) == (d &&& m)) &&
      (e.flags.all fun f => f.toUInt32 == (mx &&& 0x3F))
  | .err _ => false

/-! ## Bit-level helpers on raw encodings, used by models and fault injection -/

structure RawFmt where
  mk ::
  e : Nat
  p : Nat
deriving Inhabited

def RawFmt.ofKind : Kind → Option RawFmt
  | .f32 => some ⟨8, 24⟩
  | .f64 => some ⟨11, 53⟩
  | _ => none

def RawFmt.width (f : RawFmt) : Nat := f.e + f.p
def RawFmt.expField (f : RawFmt) (x : UInt64) : Nat := (x.toNat >>> (f.p - 1)) % 2 ^ f.e
def RawFmt.fracField (f : RawFmt) (x : UInt64) : Nat := x.toNat % 2 ^ (f.p - 1)
def RawFmt.signBit (f : RawFmt) : UInt64 := (1 : UInt64) <<< (f.width - 1).toUInt64
def RawFmt.isNaN (f : RawFmt) (x : UInt64) : Bool :=
  f.expField x == 2 ^ f.e - 1 && f.fracField x != 0
def RawFmt.isZero (f : RawFmt) (x : UInt64) : Bool :=
  f.expField x == 0 && f.fracField x == 0
def RawFmt.isFiniteNonzero (f : RawFmt) (x : UInt64) : Bool :=
  f.expField x != 2 ^ f.e - 1 && !f.isZero x
def RawFmt.isInfinite (f : RawFmt) (x : UInt64) : Bool :=
  f.expField x == 2 ^ f.e - 1 && f.fracField x == 0
def RawFmt.quietBit (f : RawFmt) : UInt64 := (1 : UInt64) <<< (f.p - 2).toUInt64
def RawFmt.isSubnormal (f : RawFmt) (x : UInt64) : Bool :=
  f.expField x == 0 && f.fracField x != 0

end HardwareFloatTest
