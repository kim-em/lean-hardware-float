import X86Float
import HardwareFloatTest.Model

open IEEEFloat

/-!
# Specification model

Predicts every driver command from the specification at `x86Policy`, in the masked
environments without FTZ/DAZ (the four rounding-control settings).
Contract: result bits including NaN payloads, all six flags, rflags for
comparisons, the integer indefinite value.
-/
namespace HardwareFloatTest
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
  { result := some r.1.toNat.toUInt64, flags := some (IEEEFloat.Flags.toNat r.2).toUInt8 }

def outBV {w : Nat} (r : BitVec w × Flags) : Expect :=
  { result := some r.1.toNat.toUInt64, flags := some (IEEEFloat.Flags.toNat r.2).toUInt8 }

def outCmp (r : Spec.Cmp × Flags) : Expect :=
  { result := some (X86Float.SSE.rflags r.1).toUInt64, flags := some (IEEEFloat.Flags.toNat r.2).toUInt8 }

def v32 (x : UInt64) : F32 := ⟨x.toUInt32⟩
def v64 (x : UInt64) : F64 := ⟨x⟩
def fU32 (r : F32) : UInt64 := r.bits.toUInt64
def fU64 (r : F64) : UInt64 := r.bits
def w32 (r : F32 × Flags) : BitVec 32 × Flags := (r.1.toBits, r.2)
def w64 (r : F64 × Flags) : BitVec 64 × Flags := (r.1.toBits, r.2)

def int32Of (x : UInt64) : Int := (BitVec.ofNat 32 x.toNat).toInt
def int64Of (x : UInt64) : Int := (BitVec.ofNat 64 x.toNat).toInt

/-- `roundss_NN`/`roundsd_NN` (immediate `0xNN`): whether binary64, and the
immediate. -/
def roundName? (n : String) : Option (Bool × UInt8) :=
  let w := if n.startsWith "roundsd_" then some true
    else if n.startsWith "roundss_" then some false else none
  match w with
  | none => none
  | some d =>
    let hex (c : Char) : Option Nat :=
      if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    match (n.drop 8).toString.toList with
    | [h, l] => do let h ← hex h; let l ← hex l; return (d, (16 * h + l).toUInt8)
    | _ => none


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
  /-- `roundss`/`roundsd` with an immediate, the mode standing for `MXCSR.RC`. -/
  round : (f : Format) → RoundingMode → UInt8 → Bits f → Bits f × Flags
  /-- `cvtss2si`/`cvtsd2si`, rounding in the mode. -/
  cvt : (f : Format) → RoundingMode → (w : Nat) → Bits f → BitVec w × Flags

def specImpl : Impl := ⟨Spec.add x86Policy, Spec.sub x86Policy, Spec.mul x86Policy,
  Spec.div x86Policy, Spec.sqrt x86Policy, Spec.fma x86Policy,
  SSE.fmadd132, SSE.fmadd213, SSE.fmadd231, SSE.min, SSE.max,
  fun f => Spec.compare x86Policy f false, fun f => Spec.compare x86Policy f true,
  fun src dst rm => Spec.convert x86Policy rm src dst, Spec.ofInt x86Policy,
  fun f => Spec.toInt x86Policy f .towardZero true, SSE.round,
  fun f rm w => Spec.toInt x86Policy f rm true w⟩

/-- The reference implementation (`IEEEFloat.Ref` at `x86Policy`), with the
comparisons, `min` and `max` on `Ref.cmp`, and rounding to an integral value
on the generic kernel `IEEEFloat.Fast.roundIntegralN`. -/
def refImpl : Impl := ⟨Ref.add x86Policy, Ref.sub x86Policy, Ref.mul x86Policy,
  Ref.div x86Policy, Ref.sqrt x86Policy, Ref.fma x86Policy,
  fun f rm a b c => Ref.fma x86Policy f rm a c b,
  fun f rm a b c => Ref.fma x86Policy f rm b a c,
  fun f rm a b c => Ref.fma x86Policy f rm b c a,
  fun f a b => (if Ref.cmp f a b == .lt then a else b,
    { invalid := a.isNaN || b.isNaN, denormal := SSE.cmpDenormal f a b }),
  fun f a b => (if Ref.cmp f a b == .gt then a else b,
    { invalid := a.isNaN || b.isNaN, denormal := SSE.cmpDenormal f a b }),
  fun f a b => (Ref.cmp f a b, { invalid := a.isSNaN || b.isSNaN, denormal := SSE.cmpDenormal f a b }),
  fun f a b => (Ref.cmp f a b, { invalid := a.isNaN || b.isNaN, denormal := SSE.cmpDenormal f a b }),
  fun src dst rm => Ref.convert x86Policy rm src dst, Ref.ofInt x86Policy,
  fun f => Ref.toInt x86Policy f .towardZero true,
  fun f rc imm => IEEEFloat.Fast.roundIntegralN x86Policy f (SSE.roundMode imm rc) (SSE.roundExact imm),
  fun f rm w => Ref.toInt x86Policy f rm true w⟩

/-- The FMA3 forms through the public API (`F32.fmadd132With`, ...,
`F64.fmadd231With`) for binary32 and binary64, the specification's forms
otherwise.  In round to nearest the result bits are those of the
default-rounding wrappers `F32.fmadd132`, ..., so both are checked. -/
def apiFmadd (form : Nat) (f : Format) (rm : RoundingMode) (a b c : Bits f) : Bits f × Flags :=
  let near := rm == .nearestEven
  let out {w : Nat} (r : BitVec w × Flags) (plain : BitVec w) : Bits f × Flags :=
    (BitVec.ofNat _ (if near then plain else r.1).toNat, r.2)
  if f = B32 then
    let (a, b, c) := (v32 a.toNat.toUInt64, v32 b.toNat.toUInt64, v32 c.toNat.toUInt64)
    match form with
    | 132 => out (w32 (F32.fmadd132With rm a b c)) (F32.fmadd132 a b c).toBits
    | 213 => out (w32 (F32.fmadd213With rm a b c)) (F32.fmadd213 a b c).toBits
    | _ => out (w32 (F32.fmadd231With rm a b c)) (F32.fmadd231 a b c).toBits
  else if f = B64 then
    let (a, b, c) := (v64 a.toNat.toUInt64, v64 b.toNat.toUInt64, v64 c.toNat.toUInt64)
    match form with
    | 132 => out (w64 (F64.fmadd132With rm a b c)) (F64.fmadd132 a b c).toBits
    | 213 => out (w64 (F64.fmadd213With rm a b c)) (F64.fmadd213 a b c).toBits
    | _ => out (w64 (F64.fmadd231With rm a b c)) (F64.fmadd231 a b c).toBits
  else
    match form with
    | 132 => SSE.fmadd132 f rm a b c
    | 213 => SSE.fmadd213 f rm a b c
    | _ => SSE.fmadd231 f rm a b c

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

/-- The fast implementation (`X86Float.Fast`) for binary32 and binary64,
with the reference for other formats. -/
def fastConsts? (f : Format) : Option Fast.Consts :=
  if f = B64 then some Fast.C64 else if f = B32 then some Fast.C32 else none

def toB {f : Format} (r : UInt64 × Flags) : Bits f × Flags := (BitVec.ofNat _ r.1.toNat, r.2)
def toU {f : Format} (a : Bits f) : UInt64 := a.toNat.toUInt64

/-- The FMA3 forms through the fast instruction-form wrappers
(`Fast.F32.fmadd132With`, ...) for binary32 and binary64, the reference's
otherwise. -/
def fastFmadd (form : Nat) (f : Format) (rm : RoundingMode) (a b c : Bits f) : Bits f × Flags :=
  let out {w : Nat} (r : BitVec w × Flags) : Bits f × Flags := (BitVec.ofNat _ r.1.toNat, r.2)
  if f = B32 then
    let (a, b, c) := (v32 a.toNat.toUInt64, v32 b.toNat.toUInt64, v32 c.toNat.toUInt64)
    match form with
    | 132 => out (w32 (Fast.F32.fmadd132With rm a b c))
    | 213 => out (w32 (Fast.F32.fmadd213With rm a b c))
    | _ => out (w32 (Fast.F32.fmadd231With rm a b c))
  else if f = B64 then
    let (a, b, c) := (v64 a.toNat.toUInt64, v64 b.toNat.toUInt64, v64 c.toNat.toUInt64)
    match form with
    | 132 => out (w64 (Fast.F64.fmadd132With rm a b c))
    | 213 => out (w64 (Fast.F64.fmadd213With rm a b c))
    | _ => out (w64 (Fast.F64.fmadd231With rm a b c))
  else
    match form with
    | 132 => SSE.fmadd132 f rm a b c
    | 213 => SSE.fmadd213 f rm a b c
    | _ => SSE.fmadd231 f rm a b c

def w64x {f : Format} (r : F64 × Flags) : Bits f × Flags := (BitVec.ofNat _ r.1.bits.toNat, r.2)
def w32x {f : Format} (r : F32 × Flags) : Bits f × Flags := (BitVec.ofNat _ r.1.bits.toNat, r.2)

def fastImpl : Impl where
  add f rm a b := match fastConsts? f with
    | some C => toB (Fast.addS f C rm (toU a) (toU b)) | none => Ref.add x86Policy f rm a b
  sub f rm a b := match fastConsts? f with
    | some C => toB (Fast.subS f C rm (toU a) (toU b)) | none => Ref.sub x86Policy f rm a b
  mul f rm a b := match fastConsts? f with
    | some C => toB (Fast.mulS f C rm (toU a) (toU b)) | none => Ref.mul x86Policy f rm a b
  div f rm a b := match fastConsts? f with
    | some C => toB (Fast.divS f C rm (toU a) (toU b)) | none => Ref.div x86Policy f rm a b
  sqrt f rm a := match fastConsts? f with
    | some C => toB (Fast.sqrtS f C rm (toU a)) | none => Ref.sqrt x86Policy f rm a
  fma f rm x y z := match fastConsts? f with
    | some C => toB (Fast.fmaU f C rm (toU x) (toU y) (toU z)) | none => Ref.fma x86Policy f rm x y z
  fmadd132 := fastFmadd 132
  fmadd213 := fastFmadd 213
  fmadd231 := fastFmadd 231
  min f a b := match fastConsts? f with
    | some C =>
      (if Fast.cmpU C (toU a) (toU b) == .lt then a else b,
        Fast.cmpFlags C (Fast.isNaNU C (toU a) || Fast.isNaNU C (toU b)) (toU a) (toU b))
    | none => SSE.min f a b
  max f a b := match fastConsts? f with
    | some C =>
      (if Fast.cmpU C (toU a) (toU b) == .gt then a else b,
        Fast.cmpFlags C (Fast.isNaNU C (toU a) || Fast.isNaNU C (toU b)) (toU a) (toU b))
    | none => SSE.max f a b
  ucomi f a b := match fastConsts? f with
    | some C => (Fast.cmpU C (toU a) (toU b),
        Fast.cmpFlags C (Fast.isSNaNU C (toU a) || Fast.isSNaNU C (toU b)) (toU a) (toU b))
    | none => Spec.compare x86Policy f false a b
  comi f a b := match fastConsts? f with
    | some C => (Fast.cmpU C (toU a) (toU b),
        Fast.cmpFlags C (Fast.isNaNU C (toU a) || Fast.isNaNU C (toU b)) (toU a) (toU b))
    | none => Spec.compare x86Policy f true a b
  convert src dst rm a := match fastConsts? src, fastConsts? dst with
    | some Cs, some Cd => toB (Fast.convertU src dst Cs Cd rm (toU a))
    | _, _ => Ref.convert x86Policy rm src dst a
  ofInt f rm n := match fastConsts? f with
    | some C => toB (Fast.ofIntU f C rm n) | none => Ref.ofInt x86Policy f rm n
  cvtt f w a := match fastConsts? f with
    | some C =>
      if 1 ≤ w ∧ w ≤ 64 then
        let r := Fast.cvttW C w (toU a)
        (BitVec.ofNat w r.1.toNat, r.2)
      else Ref.toInt x86Policy f .towardZero true w a
    | none => Ref.toInt x86Policy f .towardZero true w a
  round f rc imm a :=
    if f = B64 then w64x (Fast.F64.roundsdWith rc imm (v64 (toU a)))
    else if f = B32 then w32x (Fast.F32.roundssWith rc imm (v32 (toU a)))
    else SSE.round f rc imm a
  cvt f rm w a := match fastConsts? f with
    | some C =>
      if 1 ≤ w ∧ w ≤ 64 then
        let r := X86Float.Fast.cvtW C rm w (toU a)
        (BitVec.ofNat w r.1.toNat, r.2)
      else Ref.toInt x86Policy f rm true w a
    | none => Ref.toInt x86Policy f rm true w a

/-- The model of `I`. -/
def specModelWith (I : Impl := specImpl) : Model := fun op c => do
  let rm ← rmOfMxcsr? c.mxcsr
  let (a, b, cc) := (c.a, c.b, c.c)
  match op.name with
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
    | "cvtss2si32" => some (outBV (I.cvt B32 rm 32 (b32 a)))
    | "cvtss2si64" => some (outBV (I.cvt B32 rm 64 (b32 a)))
    | "cvtsd2si32" => some (outBV (I.cvt B64 rm 32 (b64 a)))
    | "cvtsd2si64" => some (outBV (I.cvt B64 rm 64 (b64 a)))
    | n => match roundName? n with
      | some (true, imm) => some (outB (I.round B64 rm imm (b64 a)))
      | some (false, imm) => some (outB (I.round B32 rm imm (b32 a)))
      | none => none

def specModel : Model := specModelWith

def refModel : Model := specModelWith refImpl

/-- The FMA3 forms through the public API (`F32.fmadd132With`, `F32.fmadd132`, ...). -/
def apiFmaModel : Model := fun op c => if op.fma then specModelWith apiImpl op c else none

/-- The FMA3 forms by the generic `Spec.fma` on permuted operands. -/
def genericFmaModel : Model := fun op c =>
  if op.fma then specModelWith specImpl.genericFma op c else none

end HardwareFloatTest

namespace HardwareFloatTest
open X86Float

/-- Translate an environment outcome into an expectation; on a fault the
destination must hold its prior contents `prior`. -/
def outEnv {α : Type} (toBits : α → UInt64) (prior : Option UInt64) : Outcome α → Expect
  | .ok r fl => { result := some (toBits r), flags := some (IEEEFloat.Flags.toNat fl).toUInt8 }
  | .fault fl => { result := prior, flags := some (IEEEFloat.Flags.toNat fl).toUInt8, fault := true }

def bitsU {f : Format} (r : Bits f) : UInt64 := r.toNat.toUInt64

/-- A `BitVec` result as `UInt64`. -/
def bvU {w : Nat} (r : BitVec w) : UInt64 := r.toNat.toUInt64

/-- The environment model: every MXCSR setting (rounding control, FTZ, DAZ,
masks), via `X86Float.EnvOps`; the FMA3 forms through the API's
instruction-form wrappers (`F32.fmadd132Env`, ...). -/
def envModel : Model := fun op c => do
  let env := Env.ofMXCSR (c.mxcsr &&& ~~~(0x3F : UInt32)).toNat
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
    | "ucomiss" => some (outEnv (fun c => (X86Float.SSE.rflags c).toUInt64) pf (EnvOps.ucomi B32 env (b32 a) (b32 b)))
    | "ucomisd" => some (outEnv (fun c => (X86Float.SSE.rflags c).toUInt64) pf (EnvOps.ucomi B64 env (b64 a) (b64 b)))
    | "comiss" => some (outEnv (fun c => (X86Float.SSE.rflags c).toUInt64) pf (EnvOps.comi B32 env (b32 a) (b32 b)))
    | "comisd" => some (outEnv (fun c => (X86Float.SSE.rflags c).toUInt64) pf (EnvOps.comi B64 env (b64 a) (b64 b)))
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
    | "vfmadd132ss" => some (outEnv fU32 pa (F32.fmadd132Env env (v32 a) (v32 b) (v32 cc)))
    | "vfmadd213ss" => some (outEnv fU32 pa (F32.fmadd213Env env (v32 a) (v32 b) (v32 cc)))
    | "vfmadd231ss" => some (outEnv fU32 pa (F32.fmadd231Env env (v32 a) (v32 b) (v32 cc)))
    | "vfmadd132sd" => some (outEnv fU64 pa (F64.fmadd132Env env (v64 a) (v64 b) (v64 cc)))
    | "vfmadd213sd" => some (outEnv fU64 pa (F64.fmadd213Env env (v64 a) (v64 b) (v64 cc)))
    | "vfmadd231sd" => some (outEnv fU64 pa (F64.fmadd231Env env (v64 a) (v64 b) (v64 cc)))
    | n => match roundName? n with
      | some (true, imm) => some (outEnv bitsU pb (EnvOps.round B64 env imm (b64 a)))
      | some (false, imm) => some (outEnv bitsU pb (EnvOps.round B32 env imm (b32 a)))
      | none => match n with
        | "cvtss2si32" => some (outEnv (fun r => r.toNat.toUInt64) pb (EnvOps.cvt B32 env 32 (b32 a)))
        | "cvtss2si64" => some (outEnv (fun r => r.toNat.toUInt64) pb (EnvOps.cvt B32 env 64 (b32 a)))
        | "cvtsd2si32" => some (outEnv (fun r => r.toNat.toUInt64) pb (EnvOps.cvt B64 env 32 (b64 a)))
        | "cvtsd2si64" => some (outEnv (fun r => r.toNat.toUInt64) pb (EnvOps.cvt B64 env 64 (b64 a)))
        | _ => none
  return e

def fastModel : Model := specModelWith fastImpl

/-- The environment model through the public API (`F32.addEnv`, ...,
`X86Float/APIEnv.lean`), which runs the fast environment operations
(`X86Float/Fast/Env.lean`). -/
def apiEnvModel : Model := fun op c => do
  let env := Env.ofMXCSR (c.mxcsr &&& ~~~(0x3F : UInt32)).toNat
  let (a, b, cc) := (c.a, c.b, c.c)
  let pa := some a
  let pb := some b
  let pf := some rflagsPreload
  let e : Expect ← match op.name with
    | "addss" => some (outEnv fU32 pa (F32.addEnv env (v32 a) (v32 b)))
    | "addsd" => some (outEnv fU64 pa (F64.addEnv env (v64 a) (v64 b)))
    | "subss" => some (outEnv fU32 pa (F32.subEnv env (v32 a) (v32 b)))
    | "subsd" => some (outEnv fU64 pa (F64.subEnv env (v64 a) (v64 b)))
    | "mulss" => some (outEnv fU32 pa (F32.mulEnv env (v32 a) (v32 b)))
    | "mulsd" => some (outEnv fU64 pa (F64.mulEnv env (v64 a) (v64 b)))
    | "divss" => some (outEnv fU32 pa (F32.divEnv env (v32 a) (v32 b)))
    | "divsd" => some (outEnv fU64 pa (F64.divEnv env (v64 a) (v64 b)))
    | "sqrtss" => some (outEnv fU32 pb (F32.sqrtEnv env (v32 a)))
    | "sqrtsd" => some (outEnv fU64 pb (F64.sqrtEnv env (v64 a)))
    | "minss" => some (outEnv fU32 pa (F32.minEnv env (v32 a) (v32 b)))
    | "minsd" => some (outEnv fU64 pa (F64.minEnv env (v64 a) (v64 b)))
    | "maxss" => some (outEnv fU32 pa (F32.maxEnv env (v32 a) (v32 b)))
    | "maxsd" => some (outEnv fU64 pa (F64.maxEnv env (v64 a) (v64 b)))
    | "ucomiss" => some (outEnv (fun c => (X86Float.SSE.rflags c).toUInt64) pf (F32.ucomiEnv env (v32 a) (v32 b)))
    | "ucomisd" => some (outEnv (fun c => (X86Float.SSE.rflags c).toUInt64) pf (F64.ucomiEnv env (v64 a) (v64 b)))
    | "comiss" => some (outEnv (fun c => (X86Float.SSE.rflags c).toUInt64) pf (F32.comiEnv env (v32 a) (v32 b)))
    | "comisd" => some (outEnv (fun c => (X86Float.SSE.rflags c).toUInt64) pf (F64.comiEnv env (v64 a) (v64 b)))
    | "cvtss2sd" => some (outEnv fU64 pb (F32.toF64Env env (v32 a)))
    | "cvtsd2ss" => some (outEnv fU32 pb (F64.toF32Env env (v64 a)))
    | "cvtsi2ss32" => some (outEnv fU32 pb (F32.ofInt32Env env a.toUInt32.toInt32))
    | "cvtsi2ss64" => some (outEnv fU32 pb (F32.ofInt64Env env a.toInt64))
    | "cvtsi2sd32" => some (outEnv fU64 pb (F64.ofInt32Env env a.toUInt32.toInt32))
    | "cvtsi2sd64" => some (outEnv fU64 pb (F64.ofInt64Env env a.toInt64))
    | "cvttss2si32" => some (outEnv (fun r => r.toUInt32.toUInt64) pb (F32.cvtt32Env env (v32 a)))
    | "cvttss2si64" => some (outEnv (fun r => r.toUInt64) pb (F32.cvtt64Env env (v32 a)))
    | "cvttsd2si32" => some (outEnv (fun r => r.toUInt32.toUInt64) pb (F64.cvtt32Env env (v64 a)))
    | "cvttsd2si64" => some (outEnv (fun r => r.toUInt64) pb (F64.cvtt64Env env (v64 a)))
    | "vfmadd132ss" => some (outEnv fU32 pa (F32.fmadd132Env env (v32 a) (v32 b) (v32 cc)))
    | "vfmadd213ss" => some (outEnv fU32 pa (F32.fmadd213Env env (v32 a) (v32 b) (v32 cc)))
    | "vfmadd231ss" => some (outEnv fU32 pa (F32.fmadd231Env env (v32 a) (v32 b) (v32 cc)))
    | "vfmadd132sd" => some (outEnv fU64 pa (F64.fmadd132Env env (v64 a) (v64 b) (v64 cc)))
    | "vfmadd213sd" => some (outEnv fU64 pa (F64.fmadd213Env env (v64 a) (v64 b) (v64 cc)))
    | "vfmadd231sd" => some (outEnv fU64 pa (F64.fmadd231Env env (v64 a) (v64 b) (v64 cc)))
    | n => match roundName? n with
      | some (true, imm) => some (outEnv fU64 pb (F64.roundsdEnv env imm (v64 a)))
      | some (false, imm) => some (outEnv fU32 pb (F32.roundssEnv env imm (v32 a)))
      | none => match n with
        | "cvtss2si32" => some (outEnv (fun r => r.toUInt32.toUInt64) pb (F32.cvt32Env env (v32 a)))
        | "cvtss2si64" => some (outEnv (fun r => r.toUInt64) pb (F32.cvt64Env env (v32 a)))
        | "cvtsd2si32" => some (outEnv (fun r => r.toUInt32.toUInt64) pb (F64.cvt32Env env (v64 a)))
        | "cvtsd2si64" => some (outEnv (fun r => r.toUInt64) pb (F64.cvt64Env env (v64 a)))
        | _ => none
  return e

/-- An expectation no hardware reply meets: the model of an API whose
forms disagree. -/
def inconsistent : Expect := { result := some 0, flags := some 0xFF }

/-- The `With` result `w` as an expectation, checked against the value-only
form `v` (in round to nearest) and the `Env` form `e` (under the masked
MXCSR of the command): `inconsistent` when they disagree. -/
def apiAgree {α : Type} (toU : α → UInt64) (rm : RoundingMode) (w : α × Flags) (v : α)
    (e : Outcome α) : Expect :=
  let x : Expect := { result := some (toU w.1), flags := some (IEEEFloat.Flags.toNat w.2).toUInt8 }
  if rm == .nearestEven && toU v != toU w.1 then inconsistent
  else if outEnv toU none e != x then inconsistent
  else x

/-- `roundss`/`roundsd` and `cvtss2si`/`cvtsd2si` through the public API:
the `F32.roundssWith`/`F64.roundsdWith` and `cvt32With`/`cvt64With` forms,
checked against the value-only forms (`roundss`, `cvt32`, ...) in round to
nearest and the `…Env` forms, as compiled for a consumer. -/
def apiRoundModel : Model := fun op c => do
  let rm ← rmOfMxcsr? c.mxcsr
  let env := Env.ofMXCSR (c.mxcsr &&& ~~~(0x3F : UInt32)).toNat
  let i32U (r : Int32) : UInt64 := r.toUInt32.toUInt64
  let i64U (r : Int64) : UInt64 := r.toUInt64
  match roundName? op.name with
  | some (true, imm) =>
    let a := v64 c.a
    some (apiAgree fU64 rm (F64.roundsdWith rm imm a) (F64.roundsd imm a) (F64.roundsdEnv env imm a))
  | some (false, imm) =>
    let a := v32 c.a
    some (apiAgree fU32 rm (F32.roundssWith rm imm a) (F32.roundss imm a) (F32.roundssEnv env imm a))
  | none => match op.name with
    | "cvtss2si32" => let a := v32 c.a; some (apiAgree i32U rm (F32.cvt32With rm a) (F32.cvt32 a) (F32.cvt32Env env a))
    | "cvtss2si64" => let a := v32 c.a; some (apiAgree i64U rm (F32.cvt64With rm a) (F32.cvt64 a) (F32.cvt64Env env a))
    | "cvtsd2si32" => let a := v64 c.a; some (apiAgree i32U rm (F64.cvt32With rm a) (F64.cvt32 a) (F64.cvt32Env env a))
    | "cvtsd2si64" => let a := v64 c.a; some (apiAgree i64U rm (F64.cvt64With rm a) (F64.cvt64 a) (F64.cvt64Env env a))
    | _ => none

end HardwareFloatTest
