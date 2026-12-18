/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import HardwareFloatTest.TestFloat

open IEEEFloat

/-!
# Berkeley TestFloat against the A64 specification (`testfloat --arch a64`)

The A64 function table of the TestFloat harness (`HardwareFloatTest.TestFloat`):
the generator's vectors, made with tininess detected *before* rounding
(`-tininessbefore`, the A64 rule with `FPCR.AH = 0`), checked against the
A64 specification `AArch64Float.Spec` (or, with `--model ref`, the reference
implementation `AArch64Float.Ref`) under the FPCR with `RMode` set to the
generator's rounding mode and every other control clear (no flushing, no
default NaN, IEEE half precision):

| TestFloat | A64 |
|---|---|
| `f16/f32/f64_add sub mul div sqrt` | `fadd fsub fmul fdiv fsqrt` |
| `…_mulAdd a b c` (`a·b + c`) | `fmadd` with `Vn = a`, `Vm = b`, `Va = c` |
| `…_eq le lt` (signalling: `le lt`) | `fcmpe` for `le lt`, `fcmp` for `eq`, read as predicates |
| `…_eq_signaling le_quiet lt_quiet` | `fcmpe` for `eq_signaling`, `fcmp` for the quiet ones |
| `fX_to_fY` | `fcvt` |
| `i32 i64 ui32 ui64` to `fX` | `scvtf` from `W`, `scvtf` from `X`, `ucvtf` from `W`, `ucvtf` from `X`, on the generator's bits |
| `fX_to_i32 … ui64` with `-exact` | `fcvtzs fcvtzu` (`-rminMag`), `fcvtns fcvtnu` (`-rnear_even`), `fcvtas fcvtau` (`-rnear_maxMag`), `fcvtms fcvtmu` (`-rmin`), `fcvtps fcvtpu` (`-rmax`), to `W`/`X` |

Arithmetic and `scvtf`/`ucvtf` run in the four FPCR rounding modes
(`near_even minMag min max`; FPCR cannot select `near_maxMag` or `odd`),
the float-to-integer conversions in the mode of each instruction.

Contract: result bits compared exactly; when TestFloat's result is a NaN
only a NaN is required (SoftFloat's payloads are its own); when TestFloat
signals invalid on a conversion to integer, our conversion must signal
invalid too and its saturated integer is not compared (it is checked
against hardware); the flags invalid, divide-by-zero, overflow, underflow
and inexact are compared exactly.  Unlike the x86 run, nothing is exempt:
`±0 × ±∞ + qNaN` raises invalid in SoftFloat and on A64 alike.  `IDC` is
never raised with `FZ` clear; TestFloat has no `fnmul`, `fmsub`,
`fnmadd`, `fnmsub`, `fmin`/`fmax`, `fminnm`/`fmaxnm`, `bfcvt`, flushing,
`DN` or `AHP` (`tests/ORACLES.md`).
-/
namespace HardwareFloatTest.TestFloat

open AArch64Float

/-- The FPCR `RMode` of a rounding mode (`none`: FPCR cannot select it). -/
def rmodeOf? : IEEEFloat.RoundingMode → Option RMode
  | .nearestEven => some .rn | .up => some .rp | .down => some .rm | .towardZero => some .rz
  | _ => none

/-- FPCR = `RMode` only. -/
def a64Env (rm : IEEEFloat.RoundingMode) : Env := { Env.default with rmode := (rmodeOf? rm).getD .rn }

/-- The implementation under test. -/
structure A64Impl where
  fadd : (f : IEEEFloat.Format) → Env → IEEEFloat.Bits f → IEEEFloat.Bits f → IEEEFloat.Bits f × IEEEFloat.Flags
  fsub : (f : IEEEFloat.Format) → Env → IEEEFloat.Bits f → IEEEFloat.Bits f → IEEEFloat.Bits f × IEEEFloat.Flags
  fmul : (f : IEEEFloat.Format) → Env → IEEEFloat.Bits f → IEEEFloat.Bits f → IEEEFloat.Bits f × IEEEFloat.Flags
  fdiv : (f : IEEEFloat.Format) → Env → IEEEFloat.Bits f → IEEEFloat.Bits f → IEEEFloat.Bits f × IEEEFloat.Flags
  fsqrt : (f : IEEEFloat.Format) → Env → IEEEFloat.Bits f → IEEEFloat.Bits f × IEEEFloat.Flags
  fmadd : (f : IEEEFloat.Format) → Env → IEEEFloat.Bits f → IEEEFloat.Bits f → IEEEFloat.Bits f →
    IEEEFloat.Bits f × IEEEFloat.Flags
  fcmp : (f : IEEEFloat.Format) → Env → IEEEFloat.Bits f → IEEEFloat.Bits f → BitVec 4 × IEEEFloat.Flags
  fcmpe : (f : IEEEFloat.Format) → Env → IEEEFloat.Bits f → IEEEFloat.Bits f → BitVec 4 × IEEEFloat.Flags
  fcvt : Env → (src dst : IEEEFloat.Format) → IEEEFloat.Bits src → IEEEFloat.Bits dst × IEEEFloat.Flags
  /-- `scvtf` (`signed`) or `ucvtf` from a `W` (`w = 32`) or `X` (`w = 64`)
  register holding the given bits. -/
  cvtf : (f : IEEEFloat.Format) → Env → (signed : Bool) → (w : Nat) → BitVec w →
    IEEEFloat.Bits f × IEEEFloat.Flags
  toFixed : (f : IEEEFloat.Format) → Env → IEEEFloat.RoundingMode → Bool → (w : Nat) →
    IEEEFloat.Bits f → BitVec w × IEEEFloat.Flags

def specImpl : A64Impl where
  fadd := Spec.fadd
  fsub := Spec.fsub
  fmul := Spec.fmul
  fdiv := Spec.fdiv
  fsqrt := Spec.fsqrt
  fmadd := Spec.fmadd
  fcmp := Spec.fcmp
  fcmpe := Spec.fcmpe
  fcvt := Spec.fcvt
  cvtf f env signed _ x := if signed then Spec.scvtf f env x else Spec.ucvtf f env x
  toFixed := Spec.toFixed

def refImpl : A64Impl where
  fadd := Ref.fadd
  fsub := Ref.fsub
  fmul := Ref.fmul
  fdiv := Ref.fdiv
  fsqrt := Ref.fsqrt
  fmadd := Ref.fmadd
  fcmp := Ref.fcmp
  fcmpe := Ref.fcmpe
  fcvt := Ref.fcvt
  cvtf f env signed _ x := if signed then Ref.scvtf f env x else Ref.ucvtf f env x
  toFixed := Ref.toFixed

/-- The A64 predicate of an `NZCV` result. -/
def nzcvPred (pred : String) (r : BitVec 4 × IEEEFloat.Flags) : Bool × IEEEFloat.Flags :=
  let c := r.1
  (match pred with
   | "eq" => c == 0b0110
   | "lt" => c == 0b1000
   | _ => c == 0b1000 || c == 0b0110, r.2)

/-- The A64 conversion to integer: no value when it signals invalid (the
saturated integer is compared against hardware only). -/
def toFixedOurs (impl : A64Impl) (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode)
    (signed : Bool) (w : Nat) (a : IEEEFloat.Bits f) : Ours :=
  let (r, fl) := impl.toFixed f Env.default rm signed w a
  ⟨if fl.invalid then none else some r.toNat, (IEEEFloat.Flags.toNat fl)⟩

def funcsForA64 (impl : A64Impl) (f : IEEEFloat.Format) (n : String) : List Func :=
  let F := Arg.float f n
  let e := a64Env
  [ { name := s!"{n}_add", args := [F, F], res := F,
      eval := fun rm v => outF (impl.fadd f (e rm) (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_sub", args := [F, F], res := F,
      eval := fun rm v => outF (impl.fsub f (e rm) (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_mul", args := [F, F], res := F,
      eval := fun rm v => outF (impl.fmul f (e rm) (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_div", args := [F, F], res := F,
      eval := fun rm v => outF (impl.fdiv f (e rm) (bits f v[0]!) (bits f v[1]!)) },
    { name := s!"{n}_sqrt", args := [F], res := F,
      eval := fun rm v => outF (impl.fsqrt f (e rm) (bits f v[0]!)) },
    { name := s!"{n}_mulAdd", args := [F, F, F], res := F,
      eval := fun rm v => outF (impl.fmadd f (e rm) (bits f v[0]!) (bits f v[1]!) (bits f v[2]!)) },
    { name := s!"{n}_eq", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (nzcvPred "eq" (impl.fcmp f Env.default (bits f v[0]!) (bits f v[1]!))) },
    { name := s!"{n}_le", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (nzcvPred "le" (impl.fcmpe f Env.default (bits f v[0]!) (bits f v[1]!))) },
    { name := s!"{n}_lt", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (nzcvPred "lt" (impl.fcmpe f Env.default (bits f v[0]!) (bits f v[1]!))) },
    { name := s!"{n}_eq_signaling", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (nzcvPred "eq" (impl.fcmpe f Env.default (bits f v[0]!) (bits f v[1]!))) },
    { name := s!"{n}_le_quiet", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (nzcvPred "le" (impl.fcmp f Env.default (bits f v[0]!) (bits f v[1]!))) },
    { name := s!"{n}_lt_quiet", args := [F, F], res := .bool, rounding := false,
      eval := fun _ v => outB (nzcvPred "lt" (impl.fcmp f Env.default (bits f v[0]!) (bits f v[1]!))) } ] ++
  (formats.filter (·.2 != n)).map (fun (g, m) =>
    { name := s!"{n}_to_{m}", args := [F], res := .float g m,
      eval := fun rm v => outF (impl.fcvt (e rm) f g (bits f v[0]!)) }) ++
  ints.map (fun (s, w, m) =>
    { name := s!"{m}_to_{n}", args := [.int s w], res := F,
      -- the source's own width and signedness: `i32` is `scvtf` from `W`,
      -- `ui64` is `ucvtf` from `X`, on the generator's bits
      eval := fun rm v => outF (impl.cvtf f (e rm) s w (BitVec.ofNat w v[0]!)) }) ++
  ints.map (fun (s, w, m) =>
    { name := s!"{n}_to_{m}", args := [F], res := .int s w, toInt := true,
      eval := fun rm v => toFixedOurs impl f rm s w (bits f v[0]!) })

def funcsA64 (impl : A64Impl) : List Func := formats.flatMap fun (f, n) => funcsForA64 impl f n

end HardwareFloatTest.TestFloat
