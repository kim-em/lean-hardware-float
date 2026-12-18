/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Ref.Ops
public import IEEEFloat.Fast.Add
public import IEEEFloat.Fast.Cmp
public import IEEEFloat.Fast.Mul
public import IEEEFloat.Fast.Div
public import IEEEFloat.Fast.Sqrt
public import IEEEFloat.Fast.Fma
public import IEEEFloat.Fast.Conv
public import IEEEFloat.Fast.ToInt

@[expose] public section

/-!
# The A64 fast implementation

`AArch64Float.Fast.faddU f env rm ua ub` and the rest: the A64 instructions
of `AArch64Float.Spec` on encodings held in `UInt64` words, under the FPCR
`env` and in rounding mode `rm` (the FPCR mode `env.mode` for an
instruction, any mode for a `…With` operation).  They run the core's
policy-generic `UInt64` kernels (`IEEEFloat.Fast.addUP`, …) at
`aarch64Policy env`, for the formats those kernels handle
(`IEEEFloat.Fast.Good f`: binary16, binary32, binary64, bfloat16).  A NaN
operand that input flushing leaves alone is processed on the word
(`withNaN2`); the kernels send the other operands they do not cover to the
reference implementation (`IEEEFloat.Ref`, `AArch64Float.Ref`).

`Fast.faddU_spec` … state each equal to the specification on the word of an
encoding (`toU a`): `outB f (faddU f env rm (toU a) (toU b)) =
IEEEFloat.Spec.add (aarch64Policy env) f rm a b`.  The fast twin of the
public API (`AArch64Float/Fast/API.lean`) calls them on the `bits` of the
value types, and `AArch64Float/Fast/Csimp.lean` makes the API run it.
-/

namespace AArch64Float

open IEEEFloat

namespace Fast
open IEEEFloat.Fast

variable (f : Format) (env : Env)

/-- The `UInt64` image of an encoding. -/
@[inline] def toU {f : Format} (a : Bits f) : UInt64 := a.toNat.toUInt64

/-- A `UInt64` word as an encoding of `f` (its low `f.width` bits). -/
@[inline] def ofU (u : UInt64) : Bits f := BitVec.ofNat f.width u.toNat

/-- A word result as an encoding result. -/
@[inline] def outB (r : UInt64 × Flags) : Bits f × Flags := (ofU f r.1, r.2)

/-- An encoding result as a word result. -/
@[inline] def inU (r : Bits f × Flags) : UInt64 × Flags := (toU r.1, r.2)

private theorem ofU_toU (hf : IEEEFloat.Fast.Good f) (a : Bits f) : ofU f (toU a) = a := by
  simp only [ofU, toU, IEEEFloat.Fast.toU_toNat hf, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem outB_inU (hf : IEEEFloat.Fast.Good f) (r : Bits f × Flags) : outB f (inU f r) = r := by
  simp only [outB, inU, ofU_toU f hf]

/-- `aarch64Policy env`, written out so that its fields reduce when the fast
operations are inlined (`a64P_eq`). -/
@[inline] def a64P (env : Env) : Policy where
  nan := nanRules env.dn
  fmaZeroInfQNaN := true
  tininess := .beforeRounding
  denormalOperand := false
  flushInput := fun f => if f = Format.binary16 then (bif env.fz16 then some {} else none)
    else bif env.fz then some { denormal := true } else none
  flushOutput := fun f => if f = Format.binary16 then (bif env.fz16 then some { underflow := true } else none)
    else bif env.fz then some { underflow := true } else none
  exactTinyUnderflow := env.ufe
  convertHook := fun rm src dst a => bif env.ahp then ahpHook env rm src dst a else none
  intInvalid := saturate

theorem a64P_eq (env : Env) : a64P env = aarch64Policy env := rfl

/-- `a64P env`, not inlined: the policy that the operations pass to a kernel
called off their word path.  A call of it is not shared with the reads of
`a64P env`'s fields on the word path, so it runs only on that path (and is
a closed term for a constant `env`). -/
@[noinline] def a64PN (env : Env) : Policy := a64P env

/-! ## Flushing and the fast-path guards on words

The FPCR bit that flushes a format, read directly, so that a word path
builds no `Option Flags`: `keepU` is `unflushedU (a64P env)`, `flushOutU`
is `(a64P env).flushOutput`, and `guard1`, `guard2`, `guard3`,
`sqrtGuardU` are the core's guards at `a64P env`. -/

/-- The FPCR bit that flushes format `f`: `FZ16` for binary16, `FZ` otherwise. -/
@[inline] def flushBit (env : Env) (f : Format) : Bool :=
  if f = Format.binary16 then env.fz16 else env.fz

private theorem flushInput_isNone (env : Env) (f : Format) :
    ((a64P env).flushInput f).isNone = !flushBit env f := by
  unfold a64P flushBit; simp only; split <;> cases env.fz16 <;> cases env.fz <;> rfl

/-- Input flushing leaves a finite operand with biased exponent `be` alone. -/
@[inline] def keepU (env : Env) (f : Format) (be : UInt64) : Bool := !flushBit env f || be != 0

theorem keepU_eq (env : Env) (f : Format) (be : UInt64) :
    keepU env f be = IEEEFloat.Fast.unflushedU (a64P env) f be := by
  simp only [keepU, IEEEFloat.Fast.unflushedU, flushInput_isNone]

/-- The output flush of `a64P env`, as a constant. -/
def underflowOut : Option Flags := some { underflow := true }

/-- Output flushing of format `f`. -/
@[inline] def flushOutU (env : Env) (f : Format) : Option Flags :=
  bif flushBit env f then underflowOut else none

theorem flushOutU_eq (env : Env) (f : Format) : flushOutU env f = (a64P env).flushOutput f := by
  unfold flushOutU flushBit a64P underflowOut; simp only; split <;> cases env.fz16 <;> cases env.fz <;> rfl

@[inline] def guard1 (env : Env) (f : Format) (C : IEEEFloat.Fast.Consts) (ua : UInt64) : Bool :=
  let bea := IEEEFloat.Fast.bexpU C ua
  IEEEFloat.Fast.finNZ C bea (IEEEFloat.Fast.fracU C ua) && keepU env f bea

@[inline] def guard2 (env : Env) (f : Format) (C : IEEEFloat.Fast.Consts) (ua ub : UInt64) : Bool :=
  let bea := IEEEFloat.Fast.bexpU C ua
  let beb := IEEEFloat.Fast.bexpU C ub
  IEEEFloat.Fast.finNZ C bea (IEEEFloat.Fast.fracU C ua) &&
    IEEEFloat.Fast.finNZ C beb (IEEEFloat.Fast.fracU C ub) && (keepU env f bea && keepU env f beb)

@[inline] def guard3 (env : Env) (f : Format) (C : IEEEFloat.Fast.Consts) (ux uy uz : UInt64) : Bool :=
  let bx := IEEEFloat.Fast.bexpU C ux
  let by_ := IEEEFloat.Fast.bexpU C uy
  let bz := IEEEFloat.Fast.bexpU C uz
  IEEEFloat.Fast.finNZ C bx (IEEEFloat.Fast.fracU C ux) &&
    IEEEFloat.Fast.finNZ C by_ (IEEEFloat.Fast.fracU C uy) &&
    IEEEFloat.Fast.finNZ C bz (IEEEFloat.Fast.fracU C uz) &&
    (keepU env f bx && keepU env f by_ && keepU env f bz)

@[inline] def sqrtGuardU (env : Env) (f : Format) (C : IEEEFloat.Fast.Consts) (ua : UInt64) : Bool :=
  guard1 env f C ua && !IEEEFloat.Fast.signU C ua && IEEEFloat.Fast.sqrtExpOk C ua

private theorem guard1_eq (env : Env) (f : Format) (C : IEEEFloat.Fast.Consts) (ua : UInt64) :
    guard1 env f C ua = IEEEFloat.Fast.fastGuard1 (a64P env) f C ua := by
  simp only [guard1, IEEEFloat.Fast.fastGuard1, keepU_eq]
private theorem guard2_eq (env : Env) (f : Format) (C : IEEEFloat.Fast.Consts) (ua ub : UInt64) :
    guard2 env f C ua ub = IEEEFloat.Fast.fastGuard2 (a64P env) f C ua ub := by
  simp only [guard2, IEEEFloat.Fast.fastGuard2, keepU_eq]
private theorem guard3_eq (env : Env) (f : Format) (C : IEEEFloat.Fast.Consts) (ux uy uz : UInt64) :
    guard3 env f C ux uy uz = IEEEFloat.Fast.fastGuard3 (a64P env) f C ux uy uz := by
  simp only [guard3, IEEEFloat.Fast.fastGuard3, keepU_eq]
theorem sqrtGuardU_eq (env : Env) (f : Format) (C : IEEEFloat.Fast.Consts) (ua : UInt64) :
    sqrtGuardU env f C ua = IEEEFloat.Fast.sqrtGuard (a64P env) f C ua := by
  simp only [sqrtGuardU, IEEEFloat.Fast.sqrtGuard, guard1_eq]

/-! ## NaN operands

`FPProcessNaNs` on words: when an operand is a NaN and input flushing
leaves the operands alone, the result is the policy's NaN choice
(`selectNaN`: the first signalling NaN, else the first quiet NaN, quieted or
the default NaN under `DN`), computed without decoding. -/

/-- `processNaN`: quieted in `UInt64`, or the default NaN. -/
@[inline] def procN (dn : Bool) (u : UInt64) : UInt64 :=
  bif dn then toU (AArch64Float.defaultNaN f) else IEEEFloat.Fast.quietU (IEEEFloat.Fast.Consts.of f) u

private theorem procN_eq (hf : IEEEFloat.Fast.Good f) (dn : Bool) (a : Bits f) :
    ofU f (procN f dn (toU a)) = processNaN dn a := by
  cases dn
  · exact IEEEFloat.Fast.quietU_toBits hf a
  · exact ofU_toU f hf _

/-- The NaN choice of one operand. -/
@[inline] def nanPick1 (dn : Bool) (u : UInt64) : UInt64 × Flags :=
  if IEEEFloat.Fast.isSNaNU (IEEEFloat.Fast.Consts.of f) u then (procN f dn u, { invalid := true })
  else (procN f dn u, {})

/-- The NaN choice of two operands, `a` first. -/
@[inline] def nanPick2 (dn : Bool) (ua ub : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if IEEEFloat.Fast.isSNaNU C ua then (procN f dn ua, { invalid := true })
  else if IEEEFloat.Fast.isSNaNU C ub then (procN f dn ub, { invalid := true })
  else if IEEEFloat.Fast.isNaNU C ua then (procN f dn ua, {})
  else (procN f dn ub, {})

/-- The NaN choice of `fma x y z`: in the order `z`, `x`, `y` (`Va`, `Vn`, `Vm`). -/
@[inline] def nanPick3 (dn : Bool) (ux uy uz : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if IEEEFloat.Fast.isSNaNU C uz then (procN f dn uz, { invalid := true })
  else if IEEEFloat.Fast.isSNaNU C ux then (procN f dn ux, { invalid := true })
  else if IEEEFloat.Fast.isSNaNU C uy then (procN f dn uy, { invalid := true })
  else if IEEEFloat.Fast.isNaNU C uz then (procN f dn uz, {})
  else if IEEEFloat.Fast.isNaNU C ux then (procN f dn ux, {})
  else (procN f dn uy, {})

private theorem nanPick1_eq (hf : IEEEFloat.Fast.Good f) (dn : Bool) (a : Bits f) (h : a.isNaN = true) :
    some (outB f (nanPick1 f dn (toU a))) = selectNaN dn [a] := by
  have hs := IEEEFloat.Fast.isSNaNU_eq hf a
  simp only [toU] at hs ⊢
  simp only [nanPick1, hs, selectNaN, List.find?]
  cases a.isSNaN <;> simp [h, outB, ← procN_eq f hf, toU]

private theorem nanPick2_eq (hf : IEEEFloat.Fast.Good f) (dn : Bool) (a b : Bits f)
    (h : (a.isNaN || b.isNaN) = true) :
    some (outB f (nanPick2 f dn (toU a) (toU b))) = selectNaN dn [a, b] := by
  have hsa := IEEEFloat.Fast.isSNaNU_eq hf a
  have hsb := IEEEFloat.Fast.isSNaNU_eq hf b
  have hna := IEEEFloat.Fast.isNaNU_eq hf a
  simp only [toU] at hsa hsb hna ⊢
  simp only [nanPick2, hsa, hsb, hna, selectNaN, List.find?]
  cases hsa' : a.isSNaN <;> cases hsb' : b.isSNaN <;> cases hna' : a.isNaN <;> cases hnb : b.isNaN <;>
    simp_all [outB, ← procN_eq f hf, toU]

private theorem nanPick3_eq (hf : IEEEFloat.Fast.Good f) (dn : Bool) (x y z : Bits f)
    (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    some (outB f (nanPick3 f dn (toU x) (toU y) (toU z))) = selectNaN dn [z, x, y] := by
  have hsx := IEEEFloat.Fast.isSNaNU_eq hf x
  have hsy := IEEEFloat.Fast.isSNaNU_eq hf y
  have hsz := IEEEFloat.Fast.isSNaNU_eq hf z
  have hnx := IEEEFloat.Fast.isNaNU_eq hf x
  have hnz := IEEEFloat.Fast.isNaNU_eq hf z
  simp only [toU] at hsx hsy hsz hnx hnz ⊢
  simp only [nanPick3, hsx, hsy, hsz, hnx, hnz, selectNaN, List.find?]
  cases hsx' : x.isSNaN <;> cases hsy' : y.isSNaN <;> cases hsz' : z.isSNaN <;>
    cases hnx' : x.isNaN <;> cases hny : y.isNaN <;> cases hnz' : z.isNaN <;>
    simp_all [outB, ← procN_eq f hf, toU]

/-- Input flushing leaves the operand alone. -/
abbrev Keep (a : Bits f) : Prop := (aarch64Policy env).flushInput f = none ∨ a.isSubnormal = false

/-- The NaN path of a one-operand operation, else `k ()`. -/
@[inline] def withNaN1 (C : IEEEFloat.Fast.Consts) (u : UInt64) (k : Unit → UInt64 × Flags) :
    UInt64 × Flags :=
  if IEEEFloat.Fast.isNaNU C u && keepU env f (IEEEFloat.Fast.bexpU C u) then
    nanPick1 f env.dn u
  else k ()

/-- The NaN path of a two-operand operation, else `k ()`. -/
@[inline] def withNaN2 (C : IEEEFloat.Fast.Consts) (ua ub : UInt64) (k : Unit → UInt64 × Flags) :
    UInt64 × Flags :=
  if (IEEEFloat.Fast.isNaNU C ua || IEEEFloat.Fast.isNaNU C ub) &&
      keepU env f (IEEEFloat.Fast.bexpU C ua) &&
      keepU env f (IEEEFloat.Fast.bexpU C ub) then
    nanPick2 f env.dn ua ub
  else k ()

/-- The NaN path of `fma x y z` (not for `0 · ∞ + qNaN`, which is invalid), else `k ()`. -/
@[inline] def withNaN3 (C : IEEEFloat.Fast.Consts) (ux uy uz : UInt64) (k : Unit → UInt64 × Flags) :
    UInt64 × Flags :=
  if (IEEEFloat.Fast.isNaNU C ux || IEEEFloat.Fast.isNaNU C uy || IEEEFloat.Fast.isNaNU C uz) &&
      !((IEEEFloat.Fast.isZeroU C ux && IEEEFloat.Fast.isInfU C uy) ||
        (IEEEFloat.Fast.isInfU C ux && IEEEFloat.Fast.isZeroU C uy)) &&
      keepU env f (IEEEFloat.Fast.bexpU C ux) &&
      keepU env f (IEEEFloat.Fast.bexpU C uy) &&
      keepU env f (IEEEFloat.Fast.bexpU C uz) then
    nanPick3 f env.dn ux uy uz
  else k ()

private theorem withNaN1_eq (hf : IEEEFloat.Fast.Good f) (a : Bits f) (r : Bits f × Flags)
    (k : Unit → UInt64 × Flags) (hk : outB f (k ()) = r)
    (hr : ∀ r', Keep f env a → (aarch64Policy env).nan.nan1 a = some r' → r = r') :
    outB f (withNaN1 f env (IEEEFloat.Fast.Consts.of f) (toU a) k) = r := by
  unfold withNaN1; simp only [keepU_eq]; split
  · rename_i hg
    simp only [Bool.and_eq_true, toU] at hg
    rw [IEEEFloat.Fast.isNaNU_eq hf] at hg
    have hk := IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf a hg.2
    exact (hr _ hk (nanPick1_eq f hf env.dn a hg.1).symm).symm
  · exact hk

private theorem withNaN2_eq (hf : IEEEFloat.Fast.Good f) (a b : Bits f) (r : Bits f × Flags)
    (k : Unit → UInt64 × Flags) (hk : outB f (k ()) = r)
    (hr : ∀ r', Keep f env a → Keep f env b → (aarch64Policy env).nan.nan2 a b = some r' → r = r') :
    outB f (withNaN2 f env (IEEEFloat.Fast.Consts.of f) (toU a) (toU b) k) = r := by
  unfold withNaN2; simp only [keepU_eq]; split
  · rename_i hg
    simp only [Bool.and_eq_true, toU] at hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    rw [IEEEFloat.Fast.isNaNU_eq hf, IEEEFloat.Fast.isNaNU_eq hf] at h1
    exact (hr _ (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf a h2)
      (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf b h3)
      (nanPick2_eq f hf env.dn a b h1).symm).symm
  · exact hk

private theorem withNaN3_eq (hf : IEEEFloat.Fast.Good f) (x y z : Bits f) (r : Bits f × Flags)
    (k : Unit → UInt64 × Flags) (hk : outB f (k ()) = r)
    (hr : ∀ r', Keep f env x → Keep f env y → Keep f env z →
      (((decode x).isZero && (decode y).isInf) || ((decode x).isInf && (decode y).isZero)) = false →
      (aarch64Policy env).nan.nan3 x y z = some r' → r = r') :
    outB f (withNaN3 f env (IEEEFloat.Fast.Consts.of f) (toU x) (toU y) (toU z) k) = r := by
  unfold withNaN3; simp only [keepU_eq]; split
  · rename_i hg
    simp only [Bool.and_eq_true, toU, Bool.not_eq_true'] at hg
    obtain ⟨⟨⟨⟨h1, h0⟩, h2⟩, h3⟩, h4⟩ := hg
    rw [IEEEFloat.Fast.isNaNU_eq hf, IEEEFloat.Fast.isNaNU_eq hf, IEEEFloat.Fast.isNaNU_eq hf] at h1
    rw [IEEEFloat.Fast.isZeroU_eq hf, IEEEFloat.Fast.isZeroU_eq hf, IEEEFloat.Fast.isInfU_eq hf,
      IEEEFloat.Fast.isInfU_eq hf] at h0
    exact (hr _ (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf x h2)
      (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf y h3)
      (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf z h4) h0
      (nanPick3_eq f hf env.dn x y z h1).symm).symm
  · exact hk

/-! ## Arithmetic, in rounding mode `rm`

Each operation runs the kernel's word path when the kernel's fast-path guard
holds; otherwise the NaN path, else the reference operation at `a64PN env`,
as the kernel's fallback does.  The word path and the NaN path read only
fields of `a64P env`, which reduce when they are inlined, so the policy
record is built (`a64PN`) only for the reference. -/

/-- `fadd`: the word path of `addUP`, the NaN path, else `Ref.add`. -/
@[inline] def faddU (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if guard2 env f C ua ub then
    IEEEFloat.Fast.addFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
      (flushOutU env f) (a64P env).denormalOperand rm ua ub false
  else withNaN2 f env C ua ub fun _ => inU f (IEEEFloat.Ref.add (a64PN env) f rm (ofU f ua) (ofU f ub))
/-- `fsub`. -/
@[inline] def fsubU (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if guard2 env f C ua ub then
    IEEEFloat.Fast.addFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
      (flushOutU env f) (a64P env).denormalOperand rm ua ub true
  else withNaN2 f env C ua ub fun _ => inU f (IEEEFloat.Ref.sub (a64PN env) f rm (ofU f ua) (ofU f ub))
/-- `fmul`. -/
@[inline] def fmulU (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if guard2 env f C ua ub then
    IEEEFloat.Fast.mulFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
      (flushOutU env f) (a64P env).denormalOperand rm ua ub
  else withNaN2 f env C ua ub fun _ => inU f (IEEEFloat.Ref.mul (a64PN env) f rm (ofU f ua) (ofU f ub))
/-- `fdiv`. -/
@[inline] def fdivU (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if guard2 env f C ua ub then
    IEEEFloat.Fast.divFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
      (flushOutU env f) (a64P env).denormalOperand rm ua ub
  else withNaN2 f env C ua ub fun _ => inU f (IEEEFloat.Ref.div (a64PN env) f rm (ofU f ua) (ofU f ub))
/-- `fsqrt`: a negative finite nonzero operand gives the default NaN. -/
@[inline] def fsqrtU (rm : RoundingMode) (u : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if guard1 env f C u && IEEEFloat.Fast.signU C u then
    (toU (AArch64Float.defaultNaN f), { invalid := true })
  else if sqrtGuardU env f C u then
    IEEEFloat.Fast.sqrtFinW C (a64P env).denormalOperand rm u
  else withNaN1 f env C u fun _ => inU f (IEEEFloat.Ref.sqrt (a64PN env) f rm (ofU f u))
/-- `fmadd n m a` = `Va + Vn · Vm`. -/
@[inline] def fmaddU (rm : RoundingMode) (un um ua : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if guard3 env f C un um ua then
    IEEEFloat.Fast.fmaFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
      (flushOutU env f) (a64P env).denormalOperand rm un um ua
  else withNaN3 f env C un um ua fun _ =>
    inU f (IEEEFloat.Ref.fma (a64PN env) f rm (ofU f un) (ofU f um) (ofU f ua))

theorem faddU_spec (hf : IEEEFloat.Fast.Good f) (rm : RoundingMode) (a b : Bits f) :
    outB f (faddU f env rm (toU a) (toU b)) = IEEEFloat.Spec.add (aarch64Policy env) f rm a b := by
  rw [← IEEEFloat.Ref.add_eq_spec]
  have key := IEEEFloat.Fast.addUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf rm a b false
  unfold faddU; simp only [guard2_eq, flushOutU_eq]; split
  · rename_i hg
    simp only [toU] at hg
    unfold IEEEFloat.Fast.addUP at key; rw [ite_eq_left hg] at key; exact key
  · rename_i hg
    simp only [toU] at hg
    exact withNaN2_eq f env hf a b _ _ (by unfold IEEEFloat.Fast.addUP at key; rw [ite_eq_right hg] at key; exact key)
      (fun r' ha hb h => by simp only [IEEEFloat.Ref.add, IEEEFloat.Fast.unpack2_keep _ _ a b ha hb, h])

theorem fsubU_spec (hf : IEEEFloat.Fast.Good f) (rm : RoundingMode) (a b : Bits f) :
    outB f (fsubU f env rm (toU a) (toU b)) = IEEEFloat.Spec.sub (aarch64Policy env) f rm a b := by
  rw [← IEEEFloat.Ref.sub_eq_spec]
  have key := IEEEFloat.Fast.addUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf rm a b true
  unfold fsubU; simp only [guard2_eq, flushOutU_eq]; split
  · rename_i hg
    simp only [toU] at hg
    unfold IEEEFloat.Fast.addUP at key; rw [ite_eq_left hg] at key; exact key
  · rename_i hg
    simp only [toU] at hg
    exact withNaN2_eq f env hf a b _ _ (by unfold IEEEFloat.Fast.addUP at key; rw [ite_eq_right hg] at key; exact key)
      (fun r' ha hb h => by simp only [IEEEFloat.Ref.sub, IEEEFloat.Fast.unpack2_keep _ _ a b ha hb, h])

theorem fmulU_spec (hf : IEEEFloat.Fast.Good f) (rm : RoundingMode) (a b : Bits f) :
    outB f (fmulU f env rm (toU a) (toU b)) = IEEEFloat.Spec.mul (aarch64Policy env) f rm a b := by
  rw [← IEEEFloat.Ref.mul_eq_spec]
  have key := IEEEFloat.Fast.mulUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf rm a b
  unfold fmulU; simp only [guard2_eq, flushOutU_eq]; split
  · rename_i hg
    simp only [toU] at hg
    unfold IEEEFloat.Fast.mulUP at key; rw [ite_eq_left hg] at key; exact key
  · rename_i hg
    simp only [toU] at hg
    exact withNaN2_eq f env hf a b _ _ (by unfold IEEEFloat.Fast.mulUP at key; rw [ite_eq_right hg] at key; exact key)
      (fun r' ha hb h => by simp only [IEEEFloat.Ref.mul, IEEEFloat.Fast.unpack2_keep _ _ a b ha hb, h])

theorem fdivU_spec (hf : IEEEFloat.Fast.Good f) (rm : RoundingMode) (a b : Bits f) :
    outB f (fdivU f env rm (toU a) (toU b)) = IEEEFloat.Spec.div (aarch64Policy env) f rm a b := by
  rw [← IEEEFloat.Ref.div_eq_spec _ _ _ (nan2_none_right env)]
  have key := IEEEFloat.Fast.divUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf rm a b
  unfold fdivU; simp only [guard2_eq, flushOutU_eq]; split
  · rename_i hg
    simp only [toU] at hg
    unfold IEEEFloat.Fast.divUP at key; rw [ite_eq_left hg] at key; exact key
  · rename_i hg
    simp only [toU] at hg
    exact withNaN2_eq f env hf a b _ _ (by unfold IEEEFloat.Fast.divUP at key; rw [ite_eq_right hg] at key; exact key)
      (fun r' ha hb h => by simp only [IEEEFloat.Ref.div, IEEEFloat.Fast.unpack2_keep _ _ a b ha hb, h])

theorem fsqrtU_spec (hf : IEEEFloat.Fast.Good f) (rm : RoundingMode) (a : Bits f) :
    outB f (fsqrtU f env rm (toU a)) = IEEEFloat.Spec.sqrt (aarch64Policy env) f rm a := by
  rw [← IEEEFloat.Ref.sqrt_eq_spec _ _ _ (nan1_none env)]
  have key := IEEEFloat.Fast.sqrtUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf rm a
  unfold fsqrtU; simp only [guard1_eq, sqrtGuardU_eq]; split
  · rename_i hg
    simp only [IEEEFloat.Fast.fastGuard1, Bool.and_eq_true, toU] at hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    obtain ⟨hd, -, hz⟩ := IEEEFloat.Fast.finNZ_spec hf a h1
    rw [IEEEFloat.Fast.signU_eq hf] at h3
    simp only [IEEEFloat.Ref.sqrt]
    rw [IEEEFloat.Fast.unpack1_keep (aarch64Policy env) _ a
      (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf a h2)]
    rw [(aarch64Policy_nan_lawful env).nan1_none a (IEEEFloat.Fast.isNaN_of_finite hd)]
    simp only [hd, IEEEFloat.Fast.isZero_finite_nz hz, Value.sign, h3, outB, ofU_toU f hf]
    rfl
  split
  · rename_i hg
    simp only [toU] at hg
    unfold IEEEFloat.Fast.sqrtUP at key; rw [ite_eq_left hg] at key; exact key
  · rename_i hg
    simp only [toU] at hg
    exact withNaN1_eq f env hf a _ _
      (by unfold IEEEFloat.Fast.sqrtUP at key; rw [ite_eq_right hg] at key; exact key)
      (fun r' ha h => by simp only [IEEEFloat.Ref.sqrt, IEEEFloat.Fast.unpack1_keep _ _ a ha, h])

theorem fmaddU_spec (hf : IEEEFloat.Fast.Good f) (rm : RoundingMode) (n m a : Bits f) :
    outB f (fmaddU f env rm (toU n) (toU m) (toU a)) = IEEEFloat.Spec.fma (aarch64Policy env) f rm n m a := by
  rw [← IEEEFloat.Ref.fma_eq_spec]
  have key := IEEEFloat.Fast.fmaUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf rm n m a
  unfold fmaddU; simp only [guard3_eq, flushOutU_eq]; split
  · rename_i hg
    simp only [toU] at hg
    unfold IEEEFloat.Fast.fmaUP at key; rw [ite_eq_left hg] at key; exact key
  · rename_i hg
    simp only [toU] at hg
    exact withNaN3_eq f env hf n m a _ _
      (by unfold IEEEFloat.Fast.fmaUP at key; rw [ite_eq_right hg] at key; exact key)
      (fun r' hx hy hz h0 h => by
        simp only [IEEEFloat.Ref.fma, IEEEFloat.Fast.unpack3_keep _ _ n m a hx hy hz, h, h0,
          Bool.and_false, Bool.false_and, Bool.cond_false])

/-! ## min and max -/

/-- `FPMin`/`FPMax` (`max`): on finite operands that input flushing leaves
alone, the integer comparison of the encodings (`cmpU`), then a selected zero
gets the sign rule of `Ref.minMaxCore` and a selected nonzero value the
policy's rounding (`roundCoreWith`, exact except for the tininess of a
subnormal); otherwise the reference. -/
@[inline] def minMaxU (max : Bool) (ua ub : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  let bea := IEEEFloat.Fast.bexpU C ua
  let beb := IEEEFloat.Fast.bexpU C ub
  if bea != C.maxBE && beb != C.maxBE &&
      (keepU env f bea && keepU env f beb) then
    let c := IEEEFloat.Fast.cmpU C ua ub
    let r := if (bif max then c == .gt else c == .lt) then ua else ub
    if IEEEFloat.Fast.isZeroU C r then
      (if (bif max then IEEEFloat.Fast.signU C ua && IEEEFloat.Fast.signU C ub
          else IEEEFloat.Fast.signU C ua || IEEEFloat.Fast.signU C ub) then C.signBit else 0, {})
    else
    IEEEFloat.Fast.roundCoreWith C (a64P env).tininess (a64P env).exactTinyUnderflow
      (flushOutU env f) env.mode (IEEEFloat.Fast.signU C r)
      (IEEEFloat.Fast.sigU C (IEEEFloat.Fast.bexpU C r) (IEEEFloat.Fast.fracU C r))
      (IEEEFloat.Fast.qexpU C (IEEEFloat.Fast.bexpU C r))
  else inU f (Ref.minMax f env max (ofU f ua) (ofU f ub))

/-- The selected operand's rounding, on the fast path. -/
theorem minMaxU_sel (hf : IEEEFloat.Fast.Good f) (a : Bits f)
    (h : IEEEFloat.Fast.finNZ (IEEEFloat.Fast.Consts.of f)
      (IEEEFloat.Fast.bexpU (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64)
      (IEEEFloat.Fast.fracU (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64) = true) :
    (decode a).isInf = false ∧ (decode a).isZero = false ∧ (decode a).sig ≠ 0 ∧
    outB f (IEEEFloat.Fast.roundCoreWith (IEEEFloat.Fast.Consts.of f) (a64P env).tininess
        (a64P env).exactTinyUnderflow ((a64P env).flushOutput f) env.mode
        (IEEEFloat.Fast.signU (IEEEFloat.Fast.Consts.of f) (toU a))
        (IEEEFloat.Fast.sigU (IEEEFloat.Fast.Consts.of f) (IEEEFloat.Fast.bexpU (IEEEFloat.Fast.Consts.of f) (toU a))
          (IEEEFloat.Fast.fracU (IEEEFloat.Fast.Consts.of f) (toU a)))
        (IEEEFloat.Fast.qexpU (IEEEFloat.Fast.Consts.of f) (IEEEFloat.Fast.bexpU (IEEEFloat.Fast.Consts.of f) (toU a)))) =
      IEEEFloat.Ref.roundBitsP (aarch64Policy env) f env.mode (decode a).sign (decode a).sig 1 (decode a).qexp := by
  obtain ⟨hd, -, hz⟩ := IEEEFloat.Fast.finNZ_spec hf a h
  refine ⟨by rw [hd]; rfl, by rw [hd]; exact IEEEFloat.Fast.isZero_finite_nz hz, ?_, ?_⟩
  · rw [hd]; simp only [Value.sig]; have := Nat.two_pow_pos f.fracBits; split <;> lia
  simp only [outB, ofU, toU]
  rw [IEEEFloat.Fast.signU_eq hf, ← IEEEFloat.Ref.decode_sign a]
  exact IEEEFloat.Fast.roundCoreWith_fin (a64P env) hf env.mode _ a hd hz

/-- A finite operand of `minMaxU`'s word path, selected: a zero gets the
sign rule, a nonzero value its rounding. -/
theorem minMaxU_pick (hf : IEEEFloat.Fast.Good f) (max : Bool) (a b r : Bits f)
    (hr : r.bexp ≠ f.maxBExp) :
    outB f (if IEEEFloat.Fast.isZeroU (IEEEFloat.Fast.Consts.of f) (toU r) then
        (if (bif max then IEEEFloat.Fast.signU (IEEEFloat.Fast.Consts.of f) (toU a) &&
            IEEEFloat.Fast.signU (IEEEFloat.Fast.Consts.of f) (toU b)
          else IEEEFloat.Fast.signU (IEEEFloat.Fast.Consts.of f) (toU a) ||
            IEEEFloat.Fast.signU (IEEEFloat.Fast.Consts.of f) (toU b))
          then (IEEEFloat.Fast.Consts.of f).signBit else 0, {})
      else
      IEEEFloat.Fast.roundCoreWith (IEEEFloat.Fast.Consts.of f) (a64P env).tininess
        (a64P env).exactTinyUnderflow ((a64P env).flushOutput f) env.mode
        (IEEEFloat.Fast.signU (IEEEFloat.Fast.Consts.of f) (toU r))
        (IEEEFloat.Fast.sigU (IEEEFloat.Fast.Consts.of f) (IEEEFloat.Fast.bexpU (IEEEFloat.Fast.Consts.of f) (toU r))
          (IEEEFloat.Fast.fracU (IEEEFloat.Fast.Consts.of f) (toU r)))
        (IEEEFloat.Fast.qexpU (IEEEFloat.Fast.Consts.of f) (IEEEFloat.Fast.bexpU (IEEEFloat.Fast.Consts.of f) (toU r)))) =
    (let x := decode r
     if x.isInf then (r, {})
     else if x.isZero then
       (IEEEFloat.Spec.zero f (bif max then a.sign && b.sign else a.sign || b.sign), {})
     else if x.sig = 0 then (encode (Value.zero x.sign : Value f), {})
     else IEEEFloat.Ref.roundBitsP (aarch64Policy env) f env.mode x.sign x.sig 1 x.qexp) := by
  have hd := IEEEFloat.Fast.decode_finite hr
  have hinf : (decode r).isInf = false := by rw [hd]; rfl
  have hz := IEEEFloat.Fast.isZeroU_eq hf r
  simp only [toU] at hz ⊢
  simp only [hinf, Bool.false_eq_true, ite_false, hz]
  by_cases h0 : (decode r).isZero = true
  · simp only [h0, ite_true, IEEEFloat.Fast.signU_eq hf, outB, ofU, IEEEFloat.Fast.zero_bits hf,
      IEEEFloat.Spec.zero]
  · have h0' : (decode r).isZero = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ite_false]
    have hnz : IEEEFloat.Fast.finNZ (IEEEFloat.Fast.Consts.of f)
        (IEEEFloat.Fast.bexpU (IEEEFloat.Fast.Consts.of f) r.toNat.toUInt64)
        (IEEEFloat.Fast.fracU (IEEEFloat.Fast.Consts.of f) r.toNat.toUInt64) = true := by
      rw [← hz] at h0'
      have hm := IEEEFloat.Fast.maxBE_eq hf r
      simp only [IEEEFloat.Fast.isZeroU, Bool.and_eq_false_iff] at h0'
      simp only [IEEEFloat.Fast.finNZ, hm, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
      refine ⟨by simpa using hr, ?_⟩
      rcases h0' with h | h <;> simp_all
    obtain ⟨-, -, h00, he⟩ := minMaxU_sel f env hf r hnz
    simp only [h00, ite_false]; exact he

theorem minMaxU_spec (hf : IEEEFloat.Fast.Good f) (max : Bool) (a b : Bits f) :
    outB f (minMaxU f env max (toU a) (toU b)) = Spec.minMax f env max a b := by
  rw [← Ref.minMax_eq_spec]
  unfold minMaxU
  simp only [keepU_eq, flushOutU_eq]
  split
  · rename_i hg
    have hg' := hg
    simp only [Bool.and_eq_true, toU] at hg'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hg'
    rw [IEEEFloat.Fast.maxBE_eq hf] at h1 h2
    have hma : a.bexp ≠ f.maxBExp := by simpa using h1
    have hmb : b.bexp ≠ f.maxBExp := by simpa using h2
    have hda := IEEEFloat.Fast.decode_finite hma
    have hdb := IEEEFloat.Fast.decode_finite hmb
    simp only [Ref.minMax]
    rw [IEEEFloat.Fast.unpack2_keep (aarch64Policy env) _ a b
      (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf a h3)
      (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf b h4)]
    rw [(aarch64Policy_nan_lawful env).nan2_none a b (IEEEFloat.Fast.isNaN_of_finite hda)
      (IEEEFloat.Fast.isNaN_of_finite hdb)]
    simp only [Ref.minMaxCore]
    have hc : IEEEFloat.Fast.cmpU (IEEEFloat.Fast.Consts.of f) (toU a) (toU b) = IEEEFloat.Ref.cmp f a b :=
      IEEEFloat.Fast.cmpU_eq hf a b
    rw [hc]
    by_cases hs : (bif max then IEEEFloat.Ref.cmp f a b == .gt else IEEEFloat.Ref.cmp f a b == .lt) = true
    · rw [ite_eq_left hs, ite_eq_left hs]; exact minMaxU_pick f env hf max a b a hma
    · rw [ite_eq_right hs, ite_eq_right hs]; exact minMaxU_pick f env hf max a b b hmb
  · rw [ofU_toU f hf, ofU_toU f hf, outB_inU f hf]

/-- `FPMinNum`/`FPMaxNum`: an operand that is a quiet NaN goes to the
reference (a lone one becomes `+∞` or `−∞`), the others to `minMaxU`. -/
@[inline] def minMaxNumU (max : Bool) (ua ub : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if IEEEFloat.Fast.isQNaNU C ua || IEEEFloat.Fast.isQNaNU C ub then
    inU f (Ref.minMaxNum f env max (ofU f ua) (ofU f ub))
  else minMaxU f env max ua ub

theorem minMaxNumU_spec (hf : IEEEFloat.Fast.Good f) (max : Bool) (a b : Bits f) :
    outB f (minMaxNumU f env max (toU a) (toU b)) = Spec.minMaxNum f env max a b := by
  unfold minMaxNumU
  have hqa : IEEEFloat.Fast.isQNaNU (IEEEFloat.Fast.Consts.of f) (toU a) = (decode a).isQNaN :=
    IEEEFloat.Fast.isQNaNU_eq hf a
  have hqb : IEEEFloat.Fast.isQNaNU (IEEEFloat.Fast.Consts.of f) (toU b) = (decode b).isQNaN :=
    IEEEFloat.Fast.isQNaNU_eq hf b
  simp only [hqa, hqb]
  split
  · rw [ofU_toU f hf, ofU_toU f hf, outB_inU f hf]
    simp only [Ref.minMaxNum, Spec.minMaxNum, Ref.minMax_eq_spec]
  · rename_i h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    have ha : a.isQNaN = false := h.1
    have hb : b.isQNaN = false := h.2
    rw [minMaxU_spec f env hf]
    simp only [Spec.minMaxNum, ha, hb, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false]

/-! ## Comparisons -/

/-- `FPCompare`: when input flushing leaves both operands alone, the
integer comparison of the encodings and the invalid rule in `UInt64`. -/
@[inline] def fpCompareU (signalNaNs : Bool) (ua ub : UInt64) : BitVec 4 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if !flushBit env f ||
      (!IEEEFloat.Fast.isSubU C ua && !IEEEFloat.Fast.isSubU C ub) then
    (Spec.nzcv (IEEEFloat.Fast.cmpU C ua ub),
      { invalid := if signalNaNs then IEEEFloat.Fast.isNaNU C ua || IEEEFloat.Fast.isNaNU C ub
          else IEEEFloat.Fast.isSNaNU C ua || IEEEFloat.Fast.isSNaNU C ub })
  else Ref.fpCompare f env signalNaNs (ofU f ua) (ofU f ub)

theorem fpCompareU_spec (hf : IEEEFloat.Fast.Good f) (signalNaNs : Bool) (a b : Bits f) :
    fpCompareU f env signalNaNs (toU a) (toU b) = Spec.fpCompare f env signalNaNs a b := by
  rw [← Ref.fpCompare_eq_spec]
  unfold fpCompareU
  simp only [← flushInput_isNone]
  split
  · rename_i hg
    have keep : ∀ x : Bits f, ((a64P env).flushInput f).isNone = true ∨
        IEEEFloat.Fast.isSubU (IEEEFloat.Fast.Consts.of f) (toU x) = false →
        (aarch64Policy env).flushInput f = none ∨ x.isSubnormal = false := by
      intro x hx
      rcases hx with hx | hx
      · left; exact Option.isNone_iff_eq_none.1 hx
      · right; rw [← IEEEFloat.Fast.isSubU_eq hf]; exact hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hg
    have ka : (aarch64Policy env).flushInput f = none ∨ a.isSubnormal = false := by
      rcases hg with h | h
      · exact keep a (Or.inl h)
      · exact keep a (Or.inr h.1)
    have kb : (aarch64Policy env).flushInput f = none ∨ b.isSubnormal = false := by
      rcases hg with h | h
      · exact keep b (Or.inl h)
      · exact keep b (Or.inr h.2)
    unfold Ref.fpCompare
    rw [IEEEFloat.Fast.unpack2_keep _ _ a b ka kb]
    simp only [toU, IEEEFloat.Fast.cmpU_eq hf, IEEEFloat.Fast.isNaNU_eq hf,
      IEEEFloat.Fast.isSNaNU_eq hf, IEEEFloat.Spec.cmpFlags]
    cases signalNaNs <;> rfl
  · rw [ofU_toU f hf, ofU_toU f hf]

/-- The IEEE predicates, read from `fcmp` (quiet) and `fcmpe` (signalling). -/
@[inline] def eqU (ua ub : UInt64) : Bool × Flags :=
  let r := fpCompareU f env false ua ub; (r.1 == 0b0110, r.2)
@[inline] def ltU (ua ub : UInt64) : Bool × Flags :=
  let r := fpCompareU f env true ua ub; (r.1 == 0b1000, r.2)
@[inline] def leU (ua ub : UInt64) : Bool × Flags :=
  let r := fpCompareU f env true ua ub; (r.1 == 0b1000 || r.1 == 0b0110, r.2)
@[inline] def unorderedU (ua ub : UInt64) : Bool × Flags :=
  let r := fpCompareU f env false ua ub; (r.1 == 0b0011, r.2)

theorem eqU_spec (hf : IEEEFloat.Fast.Good f) (a b : Bits f) :
    eqU f env (toU a) (toU b) = IEEEFloat.Spec.eq (aarch64Policy env) f a b := by
  rw [eq_fcmp]; simp only [eqU, fpCompareU_spec f env hf, Spec.fcmp]
theorem ltU_spec (hf : IEEEFloat.Fast.Good f) (a b : Bits f) :
    ltU f env (toU a) (toU b) = IEEEFloat.Spec.lt (aarch64Policy env) f a b := by
  rw [lt_fcmpe]; simp only [ltU, fpCompareU_spec f env hf, Spec.fcmpe]
theorem leU_spec (hf : IEEEFloat.Fast.Good f) (a b : Bits f) :
    leU f env (toU a) (toU b) = IEEEFloat.Spec.le (aarch64Policy env) f a b := by
  rw [le_fcmpe]; simp only [leU, fpCompareU_spec f env hf, Spec.fcmpe]
theorem unorderedU_spec (hf : IEEEFloat.Fast.Good f) (a b : Bits f) :
    unorderedU f env (toU a) (toU b) = IEEEFloat.Spec.unordered (aarch64Policy env) f a b := by
  rw [unordered_fcmp]; simp only [unorderedU, fpCompareU_spec f env hf, Spec.fcmp]

/-! ## Conversions -/

/-- The AHP hook takes no operand of the word path of a conversion from
`src` to `dst`: `AHP` is clear, or the conversion is not to binary16 from
another format (from binary16 the hook takes only the top exponent, which
the word path excludes). -/
@[inline] def ahpOff (src dst : Format) : Bool :=
  !env.ahp || !(decide (dst = Format.binary16) && !decide (src = Format.binary16))
/-- Conversion under `env`: the word path of `convertUP` at `a64P env`, else
`Ref.convert` at `P ()` (`a64P env`, built only there). -/
@[inline] def cvtU (P : Unit → Policy) (rm : RoundingMode) (src dst : Format) (u : UInt64) :
    UInt64 × Flags :=
  let Cs := IEEEFloat.Fast.Consts.of src
  let Cd := IEEEFloat.Fast.Consts.of dst
  if guard1 env src Cs u && ahpOff env src dst then
    IEEEFloat.Fast.convertFinW Cs Cd (a64P env).tininess (a64P env).exactTinyUnderflow
      (flushOutU env dst) (a64P env).denormalOperand rm u
  else inU dst (IEEEFloat.Ref.convert (P ()) rm src dst (ofU src u))
/-- `fcvtPolicy env`, not inlined. -/
@[noinline] def fcvtPN (env : Env) : Policy := a64P { env with fz16 := false }
/-- `fcvt` in mode `rm`, at `fcvtPolicy env` (`FZ16` ignored). -/
@[inline] def fcvtU (rm : RoundingMode) (src dst : Format) (u : UInt64) : UInt64 × Flags :=
  cvtU { env with fz16 := false } (fun _ => fcvtPN env) rm src dst u
/-- `bfcvt` in mode `rm`. -/
@[inline] def bfcvtU (rm : RoundingMode) (u : UInt64) : UInt64 × Flags :=
  cvtU env (fun _ => a64PN env) rm Format.binary32 Format.bfloat16 u
/-- `scvtf`/`ucvtf` of an integer in mode `rm`: a magnitude below `2^64`
directly, a larger one (from 128-bit integers) through the core's sticky
compression to 63 bits (`IEEEFloat.Fast.ofIntWP`). -/
@[inline] def ofIntU (rm : RoundingMode) (n : Int) : UInt64 × Flags :=
  if IEEEFloat.Fast.ofIntGuard n then
    IEEEFloat.Fast.ofMagW (IEEEFloat.Fast.Consts.of f) (a64P env).tininess (a64P env).exactTinyUnderflow
      (flushOutU env f) rm (decide (n < 0)) n.natAbs.toUInt64
  else IEEEFloat.Fast.ofIntWP (a64P env) (IEEEFloat.Fast.Consts.of f) rm f n
/-- `FPToFixed` to a `w`-bit integer in mode `rm`, in the low bits of a word:
the word path of `toIntUP`, which rounds the magnitude once for the range
check and the result, else `Ref.toInt`. -/
@[inline] def toFixedU (rm : RoundingMode) (signed : Bool) (w : Nat) (u : UInt64) : UInt64 × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  let be := IEEEFloat.Fast.bexpU C u
  let s := IEEEFloat.Fast.sigU C be (IEEEFloat.Fast.fracU C u)
  let q := IEEEFloat.Fast.qexpU C be
  let neg := IEEEFloat.Fast.signU C u
  let r := IEEEFloat.Fast.shiftRoundInt rm neg s (-q)
  if decide (1 ≤ w) && decide (w ≤ 64) && be != C.maxBE &&
      (keepU env f be || IEEEFloat.Fast.fracU C u == 0) &&
      (s == 0 || (decide (((IEEEFloat.Fast.log2U s).toNat : Int) + q < 64) &&
        r.1 ≤ IEEEFloat.Fast.toIntLim signed w neg)) then
    if s == 0 then (0, {}) else (IEEEFloat.Fast.toIntPat w neg r.1, { precision := r.2 })
  else
    let r := IEEEFloat.Ref.toInt (a64PN env) f rm signed w (ofU f u)
    (r.1.toNat.toUInt64, r.2)

theorem toFixedU_eq (rm : RoundingMode) (signed : Bool) (w : Nat) (u : UInt64) :
    toFixedU f env rm signed w u =
      IEEEFloat.Fast.toIntUP (a64P env) f (IEEEFloat.Fast.Consts.of f) rm signed w u := by
  simp only [toFixedU, IEEEFloat.Fast.toIntUP, IEEEFloat.Fast.toIntGuard, IEEEFloat.Fast.toIntInRange,
    IEEEFloat.Fast.toIntFinW, keepU_eq, a64PN]
  split <;> rfl

theorem cvtU_eq (P : Unit → Policy) (hP : P () = aarch64Policy env) {src dst : Format}
    (hs : IEEEFloat.Fast.Good src) (hd : IEEEFloat.Fast.Good dst) (rm : RoundingMode) (a : Bits src) :
    outB dst (cvtU env P rm src dst (toU a)) = IEEEFloat.Ref.convert (aarch64Policy env) rm src dst a := by
  unfold cvtU; simp only; split
  · rename_i hg
    have key := IEEEFloat.Fast.convertUP_eq (a64P env) hs hd rm a
    simp only [Bool.and_eq_true] at hg
    obtain ⟨h1, h2⟩ := hg
    have hcg : IEEEFloat.Fast.convertGuard (a64P env) src dst (IEEEFloat.Fast.Consts.of src) rm
        a.toNat.toUInt64 = true := by
      have h1' := h1
      rw [guard1_eq] at h1'
      simp only [toU] at h1'
      simp only [IEEEFloat.Fast.convertGuard, h1', Bool.true_and]
      rw [show BitVec.ofNat src.width a.toNat.toUInt64.toNat = a from ofU_toU src hs a]
      simp only [a64P]
      cases hah : env.ahp
      · rfl
      · simp only [ahpOff, hah, Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq] at h2
        simp only [Bool.cond_true, ahpHook]
        rw [ite_eq_right (by rintro ⟨h3, h4⟩; rcases h2 with h2 | h2 <;> contradiction)]
        rw [ite_eq_right]
        · rfl
        rintro ⟨rfl, -, hb⟩
        simp only [guard1, IEEEFloat.Fast.finNZ, Bool.and_eq_true, toU] at h1
        have hm := IEEEFloat.Fast.maxBE_eq hs a
        rw [h1.1.1] at hm
        simp only [hb] at hm
        exact absurd hm (by decide)
    unfold IEEEFloat.Fast.convertUP at key; rw [ite_eq_left hcg] at key
    rw [flushOutU_eq]; exact key
  · rw [hP, ofU_toU src hs, outB_inU dst hd]

theorem fcvtU_spec {src dst : Format} (hs : IEEEFloat.Fast.Good src) (hd : IEEEFloat.Fast.Good dst)
    (rm : RoundingMode) (a : Bits src) :
    outB dst (fcvtU env rm src dst (toU a)) = IEEEFloat.Spec.convert (fcvtPolicy env) rm src dst a := by
  rw [← IEEEFloat.Ref.convert_eq_spec]
  exact cvtU_eq { env with fz16 := false } (fun _ => fcvtPN env) rfl hs hd rm a

theorem bfcvtU_spec (rm : RoundingMode) (a : Bits Format.binary32) :
    outB Format.bfloat16 (bfcvtU env rm (toU a)) =
      IEEEFloat.Spec.convert (aarch64Policy env) rm Format.binary32 Format.bfloat16 a := by
  rw [← IEEEFloat.Ref.convert_eq_spec]
  exact cvtU_eq env (fun _ => a64PN env) rfl IEEEFloat.Fast.good_binary32 IEEEFloat.Fast.good_bfloat16 rm a

theorem ofIntU_spec (hf : IEEEFloat.Fast.Good f) (rm : RoundingMode) (n : Int) :
    outB f (ofIntU f env rm n) = IEEEFloat.Spec.ofInt (aarch64Policy env) f rm n := by
  rw [← IEEEFloat.Ref.ofInt_eq_spec]
  unfold ofIntU; rw [flushOutU_eq]; split
  · rename_i h
    have := IEEEFloat.Fast.ofIntUP_eq (a64P env) hf rm n
    unfold IEEEFloat.Fast.ofIntUP at this
    rw [ite_eq_left h] at this
    exact this
  · exact IEEEFloat.Fast.ofIntWP_eq (a64P env) hf rm n

theorem toFixedU_spec (hf : IEEEFloat.Fast.Good f) (rm : RoundingMode) (signed : Bool) (w : Nat)
    (a : Bits f) :
    toFixedU f env rm signed w (toU a) =
      ((Spec.toFixed f env rm signed w a).1.toNat.toUInt64, (Spec.toFixed f env rm signed w a).2) := by
  rw [toFixed_eq_ref, toFixedU_eq]
  exact IEEEFloat.Fast.toIntUP_eq (a64P env) hf rm signed w a

end Fast

end AArch64Float
