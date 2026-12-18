/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import HardwareFloatTest.A64HwModels
import HardwareFloatTest.Sweep

open IEEEFloat

/-!
# Exhaustive A64 sweeps against hardware

`a64sweep` runs one A64 instruction on every input of a range, with the
driver's binary `sweep` command (unary: `a` = the index) or `sweep2`
(operand pairs of half precision: `a` = the low 16 bits of the index, `b` =
the next 16), and compares the whole destination and the FPSR flags of each
record with a model.  PLAN.md requires all 2^32 inputs of the
binary32 unary instructions `fsqrt`, `fcvt` to double and to half,
`fcvtzs`/`fcvtzu` (32 and 64 bits), `scvtf`/`ucvtf` (32-bit source), and
every unary input and every operand pair of the native half instructions,
in every rounding mode.

Models:
* `api`: the compiled public API (`AArch64Float.F16`/`F32`/`F64`; the
  `@[csimp]` hooks run the fast implementation): the `…With` forms in the
  FPCR rounding mode when no other FPCR bit is set, and under FPCR = 0 also
  the default-environment projection, which must agree; the `…Env` forms
  otherwise;
* `ref`: the reference implementation (`AArch64Float.Ref.EnvOps`);
* `spec`: the specification (slow; for small ranges).
The FPSR starts at 0 and no trap is enabled, so a trap is a mismatch.
-/

namespace HardwareFloatTest.A64.Sweep

open IEEEFloat AArch64Float HardwareFloatTest

/-- A model: operands `a`, `b` ↦ (destination, FPSR cumulative flags). -/
abbrev Model2 := UInt64 → UInt64 → UInt64 × UInt32

/-- The FPSR cumulative-flag bits of `fl` (`IOC` 0, `DZC` 1, `OFC` 2,
`UFC` 3, `IXC` 4, `IDC` 7). -/
@[inline] def flagsU (fl : Flags) : UInt32 :=
  (if fl.invalid then 1 else 0) ||| (if fl.divByZero then 2 else 0) |||
  (if fl.overflow then 4 else 0) ||| (if fl.underflow then 8 else 0) |||
  (if fl.precision then 0x10 else 0) ||| (if fl.denormal then 0x80 else 0)

/-- A result as the driver's destination register. -/
class Word (α : Type) where
  word : α → UInt64

instance : Word F16 := ⟨(·.bits.toUInt64)⟩
instance : Word BF16 := ⟨(·.bits.toUInt64)⟩
instance : Word F32 := ⟨(·.bits.toUInt64)⟩
instance : Word F64 := ⟨(·.bits)⟩
instance : Word Int32 := ⟨(·.toUInt32.toUInt64)⟩
instance : Word Int64 := ⟨(·.toUInt64)⟩
instance : Word UInt32 := ⟨(·.toUInt64)⟩
instance : Word UInt64 := ⟨id⟩
instance {w : Nat} : Word (BitVec w) := ⟨(·.toNat.toUInt64)⟩

@[inline] def o {α : Type} [Word α] (r : α × Flags) : UInt64 × UInt32 := (Word.word r.1, flagsU r.2)

/-- The `api` model of one instruction.  When FPCR sets at most a rounding
mode, the `…With` form `w` in that mode, and under FPCR = 0 the projection
`d` must agree with it (otherwise an impossible flag word is returned, so
the record mismatches); with any other FPCR bit set, the `…Env` form `e`
(no trap is enabled, so a trap mismatches). -/
@[inline] def api {α : Type} [Word α] [BEq α] (env : Env) (dflt : Bool)
    (w : RoundingMode → α × Flags) (e : Unit → Outcome α) (d : Unit → α) : UInt64 × UInt32 :=
  if !env.fz && !env.fz16 && !env.dn && !env.ahp then
    let r := w env.mode
    if dflt && d () != r.1 then (Word.word r.1, 0xFFFFFFFF) else o r
  else match e () with
    | .ok r fl => (Word.word r, flagsU fl)
    | .trap _ fl => (0xA5A5A5A5A5A5A5A5, flagsU fl ||| 0x80000000)

def h (x : UInt64) : F16 := ⟨x.toUInt16⟩
def s (x : UInt64) : F32 := ⟨x.toUInt32⟩
def d (x : UInt64) : F64 := ⟨x⟩
def i32 (x : UInt64) : Int32 := x.toUInt32.toInt32
def u32 (x : UInt64) : UInt32 := x.toUInt32

/-- The `api` model of a half-precision instruction (two operands, or one). -/
def apiH (env : Env) (dflt : Bool) : String → Option Model2
  | "fadd_h" => some fun a b => api env dflt (fun rm => F16.addWith rm (h a) (h b)) (fun _ => F16.addEnv env (h a) (h b)) fun _ => F16.add (h a) (h b)
  | "fsub_h" => some fun a b => api env dflt (fun rm => F16.subWith rm (h a) (h b)) (fun _ => F16.subEnv env (h a) (h b)) fun _ => F16.sub (h a) (h b)
  | "fmul_h" => some fun a b => api env dflt (fun rm => F16.mulWith rm (h a) (h b)) (fun _ => F16.mulEnv env (h a) (h b)) fun _ => F16.mul (h a) (h b)
  | "fdiv_h" => some fun a b => api env dflt (fun rm => F16.divWith rm (h a) (h b)) (fun _ => F16.divEnv env (h a) (h b)) fun _ => F16.div (h a) (h b)
  | "fnmul_h" => some fun a b => api env dflt (fun rm => F16.nmulWith rm (h a) (h b)) (fun _ => F16.nmulEnv env (h a) (h b)) fun _ => F16.nmul (h a) (h b)
  | "fmin_h" => some fun a b => api env dflt (fun _ => F16.minWith (h a) (h b)) (fun _ => F16.minEnv env (h a) (h b)) fun _ => F16.min (h a) (h b)
  | "fmax_h" => some fun a b => api env dflt (fun _ => F16.maxWith (h a) (h b)) (fun _ => F16.maxEnv env (h a) (h b)) fun _ => F16.max (h a) (h b)
  | "fminnm_h" => some fun a b => api env dflt (fun _ => F16.minnmWith (h a) (h b)) (fun _ => F16.minnmEnv env (h a) (h b)) fun _ => F16.minnm (h a) (h b)
  | "fmaxnm_h" => some fun a b => api env dflt (fun _ => F16.maxnmWith (h a) (h b)) (fun _ => F16.maxnmEnv env (h a) (h b)) fun _ => F16.maxnm (h a) (h b)
  | "fcmp_h" => some fun a b => api env dflt (fun _ => F16.cmpWith (h a) (h b)) (fun _ => F16.cmpEnv env (h a) (h b)) fun _ => F16.cmp (h a) (h b)
  | "fcmpe_h" => some fun a b => api env dflt (fun _ => F16.cmpeWith (h a) (h b)) (fun _ => F16.cmpeEnv env (h a) (h b)) fun _ => F16.cmpe (h a) (h b)
  | "fsqrt_h" => some fun a _ => api env dflt (fun rm => F16.sqrtWith rm (h a)) (fun _ => F16.sqrtEnv env (h a)) fun _ => F16.sqrt (h a)
  | "fneg_h" => some fun a _ => (Word.word (h a).neg, 0)
  | "fabs_h" => some fun a _ => (Word.word (h a).abs, 0)
  | "fcvt_h2s" => some fun a _ => api env dflt (fun _ => F16.toF32With (h a)) (fun _ => F16.toF32Env env (h a)) fun _ => F16.toF32 (h a)
  | "fcvt_h2d" => some fun a _ => api env dflt (fun _ => F16.toF64With (h a)) (fun _ => F16.toF64Env env (h a)) fun _ => F16.toF64 (h a)
  | "fcvtzs_h2w" => some fun a _ => api env dflt (fun _ => F16.cvtzs32With (h a)) (fun _ => F16.cvtzs32Env env (h a)) fun _ => F16.cvtzs32 (h a)
  | "fcvtzs_h2x" => some fun a _ => api env dflt (fun _ => F16.cvtzs64With (h a)) (fun _ => F16.cvtzs64Env env (h a)) fun _ => F16.cvtzs64 (h a)
  | "fcvtzu_h2w" => some fun a _ => api env dflt (fun _ => F16.cvtzu32With (h a)) (fun _ => F16.cvtzu32Env env (h a)) fun _ => F16.cvtzu32 (h a)
  | "fcvtzu_h2x" => some fun a _ => api env dflt (fun _ => F16.cvtzu64With (h a)) (fun _ => F16.cvtzu64Env env (h a)) fun _ => F16.cvtzu64 (h a)
  | "fcvtns_h2w" => some fun a _ => api env dflt (fun _ => F16.cvtns32With (h a)) (fun _ => F16.cvtns32Env env (h a)) fun _ => F16.cvtns32 (h a)
  | "fcvtns_h2x" => some fun a _ => api env dflt (fun _ => F16.cvtns64With (h a)) (fun _ => F16.cvtns64Env env (h a)) fun _ => F16.cvtns64 (h a)
  | "fcvtnu_h2w" => some fun a _ => api env dflt (fun _ => F16.cvtnu32With (h a)) (fun _ => F16.cvtnu32Env env (h a)) fun _ => F16.cvtnu32 (h a)
  | "fcvtnu_h2x" => some fun a _ => api env dflt (fun _ => F16.cvtnu64With (h a)) (fun _ => F16.cvtnu64Env env (h a)) fun _ => F16.cvtnu64 (h a)
  | "fcvtas_h2w" => some fun a _ => api env dflt (fun _ => F16.cvtas32With (h a)) (fun _ => F16.cvtas32Env env (h a)) fun _ => F16.cvtas32 (h a)
  | "fcvtas_h2x" => some fun a _ => api env dflt (fun _ => F16.cvtas64With (h a)) (fun _ => F16.cvtas64Env env (h a)) fun _ => F16.cvtas64 (h a)
  | "fcvtau_h2w" => some fun a _ => api env dflt (fun _ => F16.cvtau32With (h a)) (fun _ => F16.cvtau32Env env (h a)) fun _ => F16.cvtau32 (h a)
  | "fcvtau_h2x" => some fun a _ => api env dflt (fun _ => F16.cvtau64With (h a)) (fun _ => F16.cvtau64Env env (h a)) fun _ => F16.cvtau64 (h a)
  | "fcvtms_h2w" => some fun a _ => api env dflt (fun _ => F16.cvtms32With (h a)) (fun _ => F16.cvtms32Env env (h a)) fun _ => F16.cvtms32 (h a)
  | "fcvtms_h2x" => some fun a _ => api env dflt (fun _ => F16.cvtms64With (h a)) (fun _ => F16.cvtms64Env env (h a)) fun _ => F16.cvtms64 (h a)
  | "fcvtmu_h2w" => some fun a _ => api env dflt (fun _ => F16.cvtmu32With (h a)) (fun _ => F16.cvtmu32Env env (h a)) fun _ => F16.cvtmu32 (h a)
  | "fcvtmu_h2x" => some fun a _ => api env dflt (fun _ => F16.cvtmu64With (h a)) (fun _ => F16.cvtmu64Env env (h a)) fun _ => F16.cvtmu64 (h a)
  | "fcvtps_h2w" => some fun a _ => api env dflt (fun _ => F16.cvtps32With (h a)) (fun _ => F16.cvtps32Env env (h a)) fun _ => F16.cvtps32 (h a)
  | "fcvtps_h2x" => some fun a _ => api env dflt (fun _ => F16.cvtps64With (h a)) (fun _ => F16.cvtps64Env env (h a)) fun _ => F16.cvtps64 (h a)
  | "fcvtpu_h2w" => some fun a _ => api env dflt (fun _ => F16.cvtpu32With (h a)) (fun _ => F16.cvtpu32Env env (h a)) fun _ => F16.cvtpu32 (h a)
  | "fcvtpu_h2x" => some fun a _ => api env dflt (fun _ => F16.cvtpu64With (h a)) (fun _ => F16.cvtpu64Env env (h a)) fun _ => F16.cvtpu64 (h a)
  | _ => none

/-- The `api` model of a single-precision unary instruction. -/
def apiS (env : Env) (dflt : Bool) : String → Option Model2
  | "fsqrt_s" => some fun a _ => api env dflt (fun rm => F32.sqrtWith rm (s a)) (fun _ => F32.sqrtEnv env (s a)) fun _ => F32.sqrt (s a)
  | "fneg_s" => some fun a _ => (Word.word (s a).neg, 0)
  | "fabs_s" => some fun a _ => (Word.word (s a).abs, 0)
  | "fcvt_s2d" => some fun a _ => api env dflt (fun _ => F32.toF64With (s a)) (fun _ => F32.toF64Env env (s a)) fun _ => F32.toF64 (s a)
  | "fcvt_s2h" => some fun a _ => api env dflt (fun rm => F32.toF16With rm (s a)) (fun _ => F32.toF16Env env (s a)) fun _ => F32.toF16 (s a)
  | "bfcvt" => some fun a _ => api env dflt (fun rm => F32.toBF16With rm (s a)) (fun _ => F32.toBF16Env env (s a)) fun _ => F32.toBF16 (s a)
  | "fcvtzs_s2w" => some fun a _ => api env dflt (fun _ => F32.cvtzs32With (s a)) (fun _ => F32.cvtzs32Env env (s a)) fun _ => F32.cvtzs32 (s a)
  | "fcvtzs_s2x" => some fun a _ => api env dflt (fun _ => F32.cvtzs64With (s a)) (fun _ => F32.cvtzs64Env env (s a)) fun _ => F32.cvtzs64 (s a)
  | "fcvtzu_s2w" => some fun a _ => api env dflt (fun _ => F32.cvtzu32With (s a)) (fun _ => F32.cvtzu32Env env (s a)) fun _ => F32.cvtzu32 (s a)
  | "fcvtzu_s2x" => some fun a _ => api env dflt (fun _ => F32.cvtzu64With (s a)) (fun _ => F32.cvtzu64Env env (s a)) fun _ => F32.cvtzu64 (s a)
  | "fcvtns_s2w" => some fun a _ => api env dflt (fun _ => F32.cvtns32With (s a)) (fun _ => F32.cvtns32Env env (s a)) fun _ => F32.cvtns32 (s a)
  | "fcvtms_s2w" => some fun a _ => api env dflt (fun _ => F32.cvtms32With (s a)) (fun _ => F32.cvtms32Env env (s a)) fun _ => F32.cvtms32 (s a)
  | "fcvtps_s2w" => some fun a _ => api env dflt (fun _ => F32.cvtps32With (s a)) (fun _ => F32.cvtps32Env env (s a)) fun _ => F32.cvtps32 (s a)
  | "fcvtas_s2w" => some fun a _ => api env dflt (fun _ => F32.cvtas32With (s a)) (fun _ => F32.cvtas32Env env (s a)) fun _ => F32.cvtas32 (s a)
  | "scvtf_w2s" => some fun a _ => api env dflt (fun rm => F32.ofInt32With rm (i32 a)) (fun _ => F32.ofInt32Env env (i32 a)) fun _ => F32.ofInt32 (i32 a)
  | "ucvtf_w2s" => some fun a _ => api env dflt (fun rm => F32.ofUInt32With rm (u32 a)) (fun _ => F32.ofUInt32Env env (u32 a)) fun _ => F32.ofUInt32 (u32 a)
  | "scvtf_w2h" => some fun a _ => api env dflt (fun rm => F16.ofInt32With rm (i32 a)) (fun _ => F16.ofInt32Env env (i32 a)) fun _ => F16.ofInt32 (i32 a)
  | "ucvtf_w2h" => some fun a _ => api env dflt (fun rm => F16.ofUInt32With rm (u32 a)) (fun _ => F16.ofUInt32Env env (u32 a)) fun _ => F16.ofUInt32 (u32 a)
  | "scvtf_w2d" => some fun a _ => api env dflt (fun _ => F64.ofInt32With (i32 a)) (fun _ => F64.ofInt32Env env (i32 a)) fun _ => F64.ofInt32 (i32 a)
  | "ucvtf_w2d" => some fun a _ => api env dflt (fun _ => F64.ofUInt32With (u32 a)) (fun _ => F64.ofUInt32Env env (u32 a)) fun _ => F64.ofUInt32 (u32 a)
  | _ => none

/-- A model from a driver-command model (`refReply`, `HardwareFloatTest.A64.model`). -/
def ofReply (m : String → Nat → Nat → Nat → Nat → Nat → Option Reply) (op : String) (fpcr : Nat) :
    Model2 := fun a b =>
  match m op fpcr a.toNat b.toNat 0 0 with
  | some (.ok r f) => (r.toUInt64, f.toUInt32)
  | some (.trap _ f) => (0xA5A5A5A5A5A5A5A5, f.toUInt32 ||| 0x80000000)
  | none => (0, 0xFFFFFFFF)

/-- The model `name` of op `op` under FPCR `fpcr`. -/
def model? (name op : String) (fpcr : Nat) : Option Model2 :=
  let env := Env.ofFPCR (BitVec.ofNat 64 fpcr)
  let dflt := fpcr == 0
  match name with
  | "api" => (apiH env dflt op).orElse fun _ => apiS env dflt op
  | "ref" => some (ofReply (fun op fpcr a b c fi => refReply op fpcr a b c fi) op fpcr)
  | "spec" => some (ofReply (fun op fpcr a b c fi => model op fpcr a b c fi) op fpcr)
  | _ => none

/-- A fault variant (`HardwareFloatTest.FaultKind`) applied to a model, as
`a64hwdiff` applies it (`faultOperands`, `applyFault`). -/
def faulted (k : FaultKind) (op : String) (fpcr : Nat) (m : Model2) : Model2 :=
  if k == .none then m else fun a b =>
    let (a', b') := faultOperands k op a.toNat b.toNat
    let (r, f) := m a'.toUInt64 b'.toUInt64
    match applyFault k op fpcr (.ok r.toNat f.toNat) with
    | .ok r' f' => (r'.toUInt64, f'.toUInt32)
    | .trap .. => (r, f)

/-- Sweep `[start, start + count)` with one driver process; `pair`: the
driver's `sweep2` (half operand pairs). -/
def sweepRange (driver : System.FilePath) (op : String) (pair : Bool) (fpcr : Nat) (model : Model2)
    (start count : Nat) (maxReport : Nat) : IO SweepResult := do
  let child ← IO.Process.spawn { cmd := driver.toString, stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  let pre := 0xA5A5A5A5A5A5A5A5
  stdin.putStr s!"{if pair then "sweep2" else "sweep"} {op} {toHex fpcr} {toHex start} {toHex count} {toHex pre}\n"
  stdin.flush
  let _ := stdin
  -- the reply header: `S <count>`, or a single U/E line
  let mut header := ""
  let mut pending := ByteArray.empty
  let mut res : SweepResult := {}
  repeat
    let chunk ← child.stdout.read 65536
    if chunk.isEmpty then break
    pending := pending ++ chunk
    match (List.range pending.size).find? (pending.get! · == 10) with
    | some nl =>
      header := String.fromUTF8! (pending.extract 0 nl)
      pending := pending.extract (nl + 1) pending.size
      break
    | none => pure ()
  if header != s!"S {toHex count}" then
    -- the driver may be blocked writing records nobody reads: stop it first
    child.kill
    let _ ← child.wait
    return { res with log := #[s!"ERROR: driver replied {header.quote} to the sweep request"] }
  let mut i := 0
  while i < count do
    -- never more records than advertised; any excess is trailing output
    let nrec := min (pending.size / 16) (count - i)
    for k in [0:nrec] do
      let r := readU64 pending (16 * k)
      let out := readU32 pending (16 * k + 8)
      let status := readU32 pending (16 * k + 12)
      let x := (start + i).toUInt64
      let (a, b) := if pair then (x &&& 0xFFFF, (x >>> 16) &&& 0xFFFF) else (x, 0)
      let (er, efl) := model a b
      if status != 0 || er != r || efl != (out &&& 0x9F) then
        res := { res with failures := res.failures + 1 }
        if res.log.size < maxReport then
          res := { res with log := res.log.push s!"MISMATCH [{op} {toHex fpcr} {toHex a.toNat} {toHex b.toNat} 0]: \
            hardware {if status != 0 then "TRAP " else ""}{toHex r.toNat} fpsr={toHex out.toNat}, \
            model {toHex er.toNat} fpsr={toHex efl.toNat}" }
      i := i + 1
    res := { res with checked := res.checked + nrec }
    pending := pending.extract (16 * nrec) pending.size
    if i ≥ count then break
    let chunk ← child.stdout.read (16 * 65536)
    if chunk.isEmpty then break
    pending := pending ++ chunk
  -- after the advertised records, the driver must send nothing more
  let mut trailing := pending.size
  if i ≥ count then
    repeat
      let chunk ← child.stdout.read 65536
      if chunk.isEmpty then break
      trailing := trailing + chunk.size
  if trailing != 0 then
    res := { res with log := res.log.push s!"ERROR: {trailing} trailing bytes after the {count} records" }
  let code ← child.wait
  if i < count || code != 0 then
    res := { res with log := res.log.push s!"ERROR: driver exited {code} after {i} of {count} records" }
    if code != 0 && i ≥ count then res := { res with checked := 0 }
  return res

end HardwareFloatTest.A64.Sweep
