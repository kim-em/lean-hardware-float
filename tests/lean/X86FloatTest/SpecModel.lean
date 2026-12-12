import X86Float
import X86FloatTest.Model

/-!
# Specification model

Predicts every driver command from `X86Float.Spec`, in the masked
environments without FTZ/DAZ (the four rounding-control settings).
Contract: result bits including NaN payloads, all six flags, rflags for
comparisons, the integer indefinite value.
-/
namespace X86FloatTest
open X86Float

def rmOfMxcsr? (mx : UInt32) : Option RoundingMode :=
  if (mx &&& 0xFFC0 &&& ~~~(0x6000 : UInt32)) != 0x1F80 then none else
  match (mx >>> 13) &&& 3 with
  | 0 => some .nearestEven
  | 1 => some .down
  | 2 => some .up
  | _ => some .towardZero

def B32 := Format.binary32
def B64 := Format.binary64

def b32 (x : UInt64) : Bits B32 := BitVec.ofNat _ x.toNat
def b64 (x : UInt64) : Bits B64 := BitVec.ofNat _ x.toNat

def outB {f : Format} (r : Bits f × Flags) : Expect :=
  { result := some r.1.toNat.toUInt64, flags := some r.2.toNat.toUInt8 }

def outBV {w : Nat} (r : BitVec w × Flags) : Expect :=
  { result := some r.1.toNat.toUInt64, flags := some r.2.toNat.toUInt8 }

def outCmp (r : Spec.Cmp × Flags) : Expect :=
  { result := some r.1.rflags.toUInt64, flags := some r.2.toNat.toUInt8 }

def int32Of (x : UInt64) : Int := (BitVec.ofNat 32 x.toNat).toInt
def int64Of (x : UInt64) : Int := (BitVec.ofNat 64 x.toNat).toInt

/-- The operations of one implementation (specification or reference). -/
structure Impl where
  add : (f : Format) → RoundingMode → Bits f → Bits f → Bits f × Flags
  sub : (f : Format) → RoundingMode → Bits f → Bits f → Bits f × Flags
  mul : (f : Format) → RoundingMode → Bits f → Bits f → Bits f × Flags
  div : (f : Format) → RoundingMode → Bits f → Bits f → Bits f × Flags
  sqrt : (f : Format) → RoundingMode → Bits f → Bits f × Flags
  fma : (f : Format) → RoundingMode → Bits f → Bits f → Bits f → Bits f × Flags
  /-- The FMA3 instruction forms, with Intel operands `(a, b, c)`. -/
  fmadd132 : (f : Format) → RoundingMode → Bits f → Bits f → Bits f → Bits f × Flags
  fmadd213 : (f : Format) → RoundingMode → Bits f → Bits f → Bits f → Bits f × Flags
  fmadd231 : (f : Format) → RoundingMode → Bits f → Bits f → Bits f → Bits f × Flags
  min : (f : Format) → Bits f → Bits f → Bits f × Flags
  max : (f : Format) → Bits f → Bits f → Bits f × Flags
  ucomi : (f : Format) → Bits f → Bits f → Spec.Cmp × Flags
  comi : (f : Format) → Bits f → Bits f → Spec.Cmp × Flags
  convert : (src dst : Format) → RoundingMode → Bits src → Bits dst × Flags
  ofInt : (f : Format) → RoundingMode → Int → Bits f × Flags
  cvtt : (f : Format) → (w : Nat) → Bits f → BitVec w × Flags

def specImpl : Impl := ⟨Spec.add, Spec.sub, Spec.mul, Spec.div, Spec.sqrt, Spec.fma,
  Spec.fmadd132, Spec.fmadd213, Spec.fmadd231, Spec.min,
  Spec.max, Spec.ucomi, Spec.comi, Spec.convert, Spec.ofInt, Spec.cvtt⟩

def refImpl : Impl := ⟨Ref.add, Ref.sub, Ref.mul, Ref.div, Ref.sqrt, Ref.fma,
  Ref.fmadd132, Ref.fmadd213, Ref.fmadd231, Ref.min,
  Ref.max, Ref.ucomi, Ref.comi, Ref.convert, Ref.ofInt, Ref.cvtt⟩

/-- The FMA3 forms through the public API (`F32.fmadd132With`, ...,
`F64.fmadd231With`) for binary32 and binary64, the specification's forms
otherwise.  In round to nearest the result bits are those of the
default-rounding wrappers `F32.fmadd132`, ..., so both are checked. -/
def apiFmadd (form : Nat) (f : Format) (rm : RoundingMode) (a b c : Bits f) : Bits f × Flags :=
  let near := rm == .nearestEven
  let out {w : Nat} (r : BitVec w × Flags) (plain : BitVec w) : Bits f × Flags :=
    (BitVec.ofNat _ (if near then plain else r.1).toNat, r.2)
  if f = B32 then
    let (a, b, c) := (BitVec.ofNat 32 a.toNat, BitVec.ofNat 32 b.toNat, BitVec.ofNat 32 c.toNat)
    match form with
    | 132 => out (F32.fmadd132With rm a b c) (F32.fmadd132 a b c)
    | 213 => out (F32.fmadd213With rm a b c) (F32.fmadd213 a b c)
    | _ => out (F32.fmadd231With rm a b c) (F32.fmadd231 a b c)
  else if f = B64 then
    let (a, b, c) := (BitVec.ofNat 64 a.toNat, BitVec.ofNat 64 b.toNat, BitVec.ofNat 64 c.toNat)
    match form with
    | 132 => out (F64.fmadd132With rm a b c) (F64.fmadd132 a b c)
    | 213 => out (F64.fmadd213With rm a b c) (F64.fmadd213 a b c)
    | _ => out (F64.fmadd231With rm a b c) (F64.fmadd231 a b c)
  else
    match form with
    | 132 => Spec.fmadd132 f rm a b c
    | 213 => Spec.fmadd213 f rm a b c
    | _ => Spec.fmadd231 f rm a b c

/-- The specification with the FMA3 forms through the public API. -/
def apiImpl : Impl :=
  { specImpl with fmadd132 := apiFmadd 132, fmadd213 := apiFmadd 213, fmadd231 := apiFmadd 231 }

/-- `I` with the FMA3 forms computed by the generic `I.fma` on permuted
operands (rather than by `I`'s instruction-form wrappers), so that the
generic path is checked against the instructions too. -/
def Impl.genericFma (I : Impl) : Impl :=
  { I with
    fmadd132 := fun f rm a b c => I.fma f rm a c b
    fmadd213 := fun f rm a b c => I.fma f rm b a c
    fmadd231 := fun f rm a b c => I.fma f rm b c a }

/-- The model of `I` for a processor vendor.  `vendor = some v`: FMA
`0 × ∞ + qNaN` follows `v` (`Spec.fmaVendor`; for `specImpl` this is
literally `Spec.fmaVendor`, by `Spec.fmaVendor_amd`).  `vendor = none`:
the flags of exactly that case are not compared (oracles whose vendor
convention is unknown). -/
def specModelWith (vendor : Option Vendor) (I : Impl := specImpl) : Model := fun op c => do
  let rm ← rmOfMxcsr? c.mxcsr
  let (a, b, cc) := (c.a, c.b, c.c)
  let e : Expect ← match op.name with
    | "addss" => some (outB (I.add B32 rm (b32 a) (b32 b)))
    | "addsd" => some (outB (I.add B64 rm (b64 a) (b64 b)))
    | "subss" => some (outB (I.sub B32 rm (b32 a) (b32 b)))
    | "subsd" => some (outB (I.sub B64 rm (b64 a) (b64 b)))
    | "mulss" => some (outB (I.mul B32 rm (b32 a) (b32 b)))
    | "mulsd" => some (outB (I.mul B64 rm (b64 a) (b64 b)))
    | "divss" => some (outB (I.div B32 rm (b32 a) (b32 b)))
    | "divsd" => some (outB (I.div B64 rm (b64 a) (b64 b)))
    | "sqrtss" => some (outB (I.sqrt B32 rm (b32 a)))
    | "sqrtsd" => some (outB (I.sqrt B64 rm (b64 a)))
    | "minss" => some (outB (I.min B32 (b32 a) (b32 b)))
    | "minsd" => some (outB (I.min B64 (b64 a) (b64 b)))
    | "maxss" => some (outB (I.max B32 (b32 a) (b32 b)))
    | "maxsd" => some (outB (I.max B64 (b64 a) (b64 b)))
    | "ucomiss" => some (outCmp (I.ucomi B32 (b32 a) (b32 b)))
    | "ucomisd" => some (outCmp (I.ucomi B64 (b64 a) (b64 b)))
    | "comiss" => some (outCmp (I.comi B32 (b32 a) (b32 b)))
    | "comisd" => some (outCmp (I.comi B64 (b64 a) (b64 b)))
    | "cvtss2sd" => some (outB (I.convert B32 B64 rm (b32 a)))
    | "cvtsd2ss" => some (outB (I.convert B64 B32 rm (b64 a)))
    | "cvtsi2ss32" => some (outB (I.ofInt B32 rm (int32Of a)))
    | "cvtsi2ss64" => some (outB (I.ofInt B32 rm (int64Of a)))
    | "cvtsi2sd32" => some (outB (I.ofInt B64 rm (int32Of a)))
    | "cvtsi2sd64" => some (outB (I.ofInt B64 rm (int64Of a)))
    | "cvttss2si32" => some (outBV (I.cvtt B32 32 (b32 a)))
    | "cvttss2si64" => some (outBV (I.cvtt B32 64 (b32 a)))
    | "cvttsd2si32" => some (outBV (I.cvtt B64 32 (b64 a)))
    | "cvttsd2si64" => some (outBV (I.cvtt B64 64 (b64 a)))
    | "vfmadd132ss" => some (outB (I.fmadd132 B32 rm (b32 a) (b32 b) (b32 cc)))
    | "vfmadd213ss" => some (outB (I.fmadd213 B32 rm (b32 a) (b32 b) (b32 cc)))
    | "vfmadd231ss" => some (outB (I.fmadd231 B32 rm (b32 a) (b32 b) (b32 cc)))
    | "vfmadd132sd" => some (outB (I.fmadd132 B64 rm (b64 a) (b64 b) (b64 cc)))
    | "vfmadd213sd" => some (outB (I.fmadd213 B64 rm (b64 a) (b64 b) (b64 cc)))
    | "vfmadd231sd" => some (outB (I.fmadd231 B64 rm (b64 a) (b64 b) (b64 cc)))
    | _ => none
  -- Decision 1 (vendor difference): AMD does not raise invalid for
  -- `0 × ∞ + qNaN` (`Vendor.fmaZeroInfQNaNInvalid`).  Recognising that case
  -- needs the multiplicands and the addend, so the operand roles of each
  -- form are spelled out here (for this adjustment only).
  if op.fma then
    let (x, y, z) := match (op.name.drop 6).toString with
      | "132ss" | "132sd" => (a, cc, b)
      | "213ss" | "213sd" => (b, a, cc)
      | _ => (b, cc, a)
    let f := (RawFmt.ofKind op.src).get!
    let zi := (f.isZero x && f.isInfinite y) || (f.isInfinite x && f.isZero y)
    if zi && f.isNaN z && (z &&& f.quietBit) != 0 then
      match vendor with
      | none => return { e with flags := none }
      | some v =>
        if !v.fmaZeroInfQNaNInvalid then
          return { e with flags := e.flags.map (· &&& ~~~(0x01 : UInt8)) }
  return e

def specModel (v : Vendor) : Model := specModelWith (some v)

def refModel (v : Vendor) : Model := specModelWith (some v) refImpl

/-- The FMA3 forms through the public API (`F32.fmadd132With`, `F32.fmadd132`, ...). -/
def apiFmaModel (v : Vendor) : Model := fun op c => if op.fma then specModelWith (some v) apiImpl op c else none

/-- The FMA3 forms by the generic `Spec.fma` on permuted operands. -/
def genericFmaModel (v : Vendor) : Model := fun op c =>
  if op.fma then specModelWith (some v) specImpl.genericFma op c else none

end X86FloatTest

namespace X86FloatTest
open X86Float

/-- Translate an environment outcome into an expectation; on a fault the
destination must hold its prior contents `prior`. -/
def outEnv {α : Type} (toBits : α → UInt64) (prior : Option UInt64) : Outcome α → Expect
  | .ok r fl => { result := some (toBits r), flags := some fl.toNat.toUInt8 }
  | .fault fl => { result := prior, flags := some fl.toNat.toUInt8, fault := true }

def bitsU {f : Format} (r : Bits f) : UInt64 := r.toNat.toUInt64

/-- A `BitVec` result as `UInt64`. -/
def bvU {w : Nat} (r : BitVec w) : UInt64 := r.toNat.toUInt64

/-- On a vendor that does not raise invalid for `0 × ∞ + qNaN` (zeros
counted after DAZ), the outcome of that case of an FMA3 command, by the
generic `EnvOps.fmaVendor`; `none` otherwise. -/
def fmaVendorCase? (v : Vendor) (env : Env) (op : OpInfo) (c : HwCmd) : Option Expect := do
  if !op.fma || v.fmaZeroInfQNaNInvalid then none
  let (a, b, cc) := (c.a, c.b, c.c)
  let (x, y, z) := match (op.name.drop 6).toString with
    | "132ss" | "132sd" => (a, cc, b)
    | "213ss" | "213sd" => (b, a, cc)
    | _ => (b, cc, a)
  let f ← RawFmt.ofKind op.src
  let zero (u : UInt64) := f.isZero u || (env.daz && f.isSubnormal u)
  let zi := (zero x && f.isInfinite y) || (f.isInfinite x && zero y)
  if !(zi && f.isNaN z && (z &&& f.quietBit) != 0) then none
  if op.src == .f32 then
    some (outEnv bitsU (some a) (EnvOps.fmaVendor B32 v env (b32 x) (b32 y) (b32 z)))
  else
    some (outEnv bitsU (some a) (EnvOps.fmaVendor B64 v env (b64 x) (b64 y) (b64 z)))

/-- The environment model: every MXCSR setting (rounding control, FTZ, DAZ,
masks), via `X86Float.EnvOps`; the FMA3 forms through the API's
instruction-form wrappers (`F32.fmadd132Env`, ...), which are Intel's: on
a vendor that differs (`fmaVendorCase?`) that case uses
`EnvOps.fmaVendor`. -/
def envModel (v : Vendor) : Model := fun op c => do
  let env := Env.ofMXCSR (c.mxcsr &&& ~~~(0x3F : UInt32)).toNat
  if let some e := fmaVendorCase? v env op c then return e
  let (a, b, cc) := (c.a, c.b, c.c)
  let pa := some a  -- binary ops and FMA: the destination is xmm0 = a
  let pb := some b  -- unary ops: the destination is preloaded with b
  -- comis*/ucomis*: the destination is RFLAGS, preloaded by the stub with
  -- all six flags set; the driver reports it on a trap
  let pf := some rflagsPreload
  let e : Expect ← match op.name with
    | "addss" => some (outEnv bitsU pa (EnvOps.add B32 env (b32 a) (b32 b)))
    | "addsd" => some (outEnv bitsU pa (EnvOps.add B64 env (b64 a) (b64 b)))
    | "subss" => some (outEnv bitsU pa (EnvOps.sub B32 env (b32 a) (b32 b)))
    | "subsd" => some (outEnv bitsU pa (EnvOps.sub B64 env (b64 a) (b64 b)))
    | "mulss" => some (outEnv bitsU pa (EnvOps.mul B32 env (b32 a) (b32 b)))
    | "mulsd" => some (outEnv bitsU pa (EnvOps.mul B64 env (b64 a) (b64 b)))
    | "divss" => some (outEnv bitsU pa (EnvOps.div B32 env (b32 a) (b32 b)))
    | "divsd" => some (outEnv bitsU pa (EnvOps.div B64 env (b64 a) (b64 b)))
    | "sqrtss" => some (outEnv bitsU pb (EnvOps.sqrt B32 env (b32 a)))
    | "sqrtsd" => some (outEnv bitsU pb (EnvOps.sqrt B64 env (b64 a)))
    | "minss" => some (outEnv bitsU pa (EnvOps.min B32 env (b32 a) (b32 b)))
    | "minsd" => some (outEnv bitsU pa (EnvOps.min B64 env (b64 a) (b64 b)))
    | "maxss" => some (outEnv bitsU pa (EnvOps.max B32 env (b32 a) (b32 b)))
    | "maxsd" => some (outEnv bitsU pa (EnvOps.max B64 env (b64 a) (b64 b)))
    | "ucomiss" => some (outEnv (·.rflags.toUInt64) pf (EnvOps.ucomi B32 env (b32 a) (b32 b)))
    | "ucomisd" => some (outEnv (·.rflags.toUInt64) pf (EnvOps.ucomi B64 env (b64 a) (b64 b)))
    | "comiss" => some (outEnv (·.rflags.toUInt64) pf (EnvOps.comi B32 env (b32 a) (b32 b)))
    | "comisd" => some (outEnv (·.rflags.toUInt64) pf (EnvOps.comi B64 env (b64 a) (b64 b)))
    | "cvtss2sd" => some (outEnv bitsU pb (EnvOps.convert B32 B64 env (b32 a)))
    | "cvtsd2ss" => some (outEnv bitsU pb (EnvOps.convert B64 B32 env (b64 a)))
    | "cvtsi2ss32" => some (outEnv bitsU pb (EnvOps.ofInt B32 env (int32Of a)))
    | "cvtsi2ss64" => some (outEnv bitsU pb (EnvOps.ofInt B32 env (int64Of a)))
    | "cvtsi2sd32" => some (outEnv bitsU pb (EnvOps.ofInt B64 env (int32Of a)))
    | "cvtsi2sd64" => some (outEnv bitsU pb (EnvOps.ofInt B64 env (int64Of a)))
    | "cvttss2si32" => some (outEnv (fun r => r.toNat.toUInt64) pb (EnvOps.cvtt B32 env 32 (b32 a)))
    | "cvttss2si64" => some (outEnv (fun r => r.toNat.toUInt64) pb (EnvOps.cvtt B32 env 64 (b32 a)))
    | "cvttsd2si32" => some (outEnv (fun r => r.toNat.toUInt64) pb (EnvOps.cvtt B64 env 32 (b64 a)))
    | "cvttsd2si64" => some (outEnv (fun r => r.toNat.toUInt64) pb (EnvOps.cvtt B64 env 64 (b64 a)))
    | "vfmadd132ss" => some (outEnv bvU pa (F32.fmadd132Env env (b32 a) (b32 b) (b32 cc)))
    | "vfmadd213ss" => some (outEnv bvU pa (F32.fmadd213Env env (b32 a) (b32 b) (b32 cc)))
    | "vfmadd231ss" => some (outEnv bvU pa (F32.fmadd231Env env (b32 a) (b32 b) (b32 cc)))
    | "vfmadd132sd" => some (outEnv bvU pa (F64.fmadd132Env env (b64 a) (b64 b) (b64 cc)))
    | "vfmadd213sd" => some (outEnv bvU pa (F64.fmadd213Env env (b64 a) (b64 b) (b64 cc)))
    | "vfmadd231sd" => some (outEnv bvU pa (F64.fmadd231Env env (b64 a) (b64 b) (b64 cc)))
    | _ => none
  return e

end X86FloatTest
