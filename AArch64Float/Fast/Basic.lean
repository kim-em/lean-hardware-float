/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Ref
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

`AArch64Float.Fast.fadd f env a b` and the rest: every A64 instruction of
`AArch64Float.Spec`, with the specification's signature, computed by the
core's policy-generic `UInt64` kernels (`IEEEFloat.Fast.addUP`, …) at
`aarch64Policy env` for the formats the kernels handle (`Fast.Good f`:
binary16, binary32, binary64, bfloat16), and by the reference
implementation (`AArch64Float.Ref`) for other formats.  Each kernel takes
its fast path on finite nonzero operands that input flushing leaves alone
and calls the reference implementation otherwise, so every operand is
covered.

`Fast.fadd_eq_ref` … prove each instruction equal to the reference
implementation, hence to the specification (`Fast.fadd_eq_spec :
@Fast.fadd = @Spec.fadd`, …); `Fast.EnvOps.*` are the trapped-exception
forms.  `AArch64Float/Csimp.lean` makes the public API run this
implementation.
-/

namespace AArch64Float

open IEEEFloat

namespace Fast
open IEEEFloat.Fast

variable (f : Format) (env : Env)

/-- The `UInt64` image of an encoding. -/
@[inline] def toU {f : Format} (a : Bits f) : UInt64 := a.toNat.toUInt64

/-- A `UInt64` result as an encoding: `BitVec.ofNat`, through the
fixed-width conversions for the widths 64, 32 and 16. -/
@[inline] def out (r : UInt64 × Flags) : Bits f × Flags :=
  (if h : f.width = 64 then BitVec.cast h.symm r.1.toBitVec
    else if h : f.width = 32 then BitVec.cast h.symm r.1.toUInt32.toBitVec
    else if h : f.width = 16 then BitVec.cast h.symm r.1.toUInt16.toBitVec
    else BitVec.ofNat f.width r.1.toNat, r.2)

theorem out_eq (r : UInt64 × Flags) : out f r = (BitVec.ofNat f.width r.1.toNat, r.2) := by
  unfold out
  simp only [Prod.mk.injEq, and_true]
  split
  · rename_i h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_cast, BitVec.toNat_ofNat, h]
    simp [Nat.mod_eq_of_lt r.1.toNat_lt]
  split
  · rename_i h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_cast, BitVec.toNat_ofNat, h]; simp
  split
  · rename_i h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_cast, BitVec.toNat_ofNat, h]; simp
  rfl

/-- A `UInt64` as a `w`-bit vector (`BitVec.ofNat`), through the
fixed-width conversions for the widths 64 and 32. -/
@[inline] def outW (w : Nat) (u : UInt64) : BitVec w :=
  if h : w = 64 then BitVec.cast h.symm u.toBitVec
  else if h : w = 32 then BitVec.cast h.symm u.toUInt32.toBitVec
  else BitVec.ofNat w u.toNat

theorem outW_eq (w : Nat) (u : UInt64) : outW w u = BitVec.ofNat w u.toNat := by
  unfold outW
  split
  · rename_i h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_cast, BitVec.toNat_ofNat, h]
    simp [Nat.mod_eq_of_lt u.toNat_lt]
  split
  · rename_i h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_cast, BitVec.toNat_ofNat, h]; simp
  rfl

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

/-! ## NaN operands

`FPProcessNaNs` on the `UInt64` images: when an operand is a NaN and input
flushing leaves the operands alone, the result is the policy's NaN choice
(`selectNaN`: the first signalling NaN, else the first quiet NaN, quieted or
the default NaN under `DN`), computed without decoding. -/

/-- `processNaN`: quieted in `UInt64`, or the default NaN. -/
@[inline] def procN (dn : Bool) (a : Bits f) : Bits f :=
  bif dn then AArch64Float.defaultNaN f
  else (out f (IEEEFloat.Fast.quietU (IEEEFloat.Fast.Consts.of f) (toU a), {})).1

theorem procN_eq (hf : IEEEFloat.Fast.Good f) (dn : Bool) (a : Bits f) :
    procN f dn a = processNaN dn a := by
  cases dn
  · simp only [procN, processNaN, Bool.cond_false, out_eq, toU]
    exact IEEEFloat.Fast.quietU_toBits hf a
  · rfl

/-- The NaN choice of one operand. -/
@[inline] def nanPick1 (dn : Bool) (a : Bits f) : Bits f × Flags :=
  if IEEEFloat.Fast.isSNaNU (IEEEFloat.Fast.Consts.of f) (toU a) then (procN f dn a, { invalid := true })
  else (procN f dn a, {})

/-- The NaN choice of two operands, `a` first. -/
@[inline] def nanPick2 (dn : Bool) (a b : Bits f) : Bits f × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if IEEEFloat.Fast.isSNaNU C (toU a) then (procN f dn a, { invalid := true })
  else if IEEEFloat.Fast.isSNaNU C (toU b) then (procN f dn b, { invalid := true })
  else if IEEEFloat.Fast.isNaNU C (toU a) then (procN f dn a, {})
  else (procN f dn b, {})

/-- The NaN choice of `fma x y z`: in the order `z`, `x`, `y` (`Va`, `Vn`, `Vm`). -/
@[inline] def nanPick3 (dn : Bool) (x y z : Bits f) : Bits f × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if IEEEFloat.Fast.isSNaNU C (toU z) then (procN f dn z, { invalid := true })
  else if IEEEFloat.Fast.isSNaNU C (toU x) then (procN f dn x, { invalid := true })
  else if IEEEFloat.Fast.isSNaNU C (toU y) then (procN f dn y, { invalid := true })
  else if IEEEFloat.Fast.isNaNU C (toU z) then (procN f dn z, {})
  else if IEEEFloat.Fast.isNaNU C (toU x) then (procN f dn x, {})
  else (procN f dn y, {})

theorem nanPick1_eq (hf : IEEEFloat.Fast.Good f) (dn : Bool) (a : Bits f) (h : a.isNaN = true) :
    some (nanPick1 f dn a) = selectNaN dn [a] := by
  simp only [nanPick1, toU, IEEEFloat.Fast.isSNaNU_eq hf, selectNaN, List.find?, procN_eq f hf]
  cases hs : a.isSNaN <;> simp [h]

theorem nanPick2_eq (hf : IEEEFloat.Fast.Good f) (dn : Bool) (a b : Bits f)
    (h : (a.isNaN || b.isNaN) = true) :
    some (nanPick2 f dn a b) = selectNaN dn [a, b] := by
  simp only [nanPick2, toU, IEEEFloat.Fast.isSNaNU_eq hf, IEEEFloat.Fast.isNaNU_eq hf, selectNaN,
    List.find?, procN_eq f hf]
  cases hsa : a.isSNaN <;> cases hsb : b.isSNaN <;> cases hna : a.isNaN <;> cases hnb : b.isNaN <;>
    simp_all

theorem nanPick3_eq (hf : IEEEFloat.Fast.Good f) (dn : Bool) (x y z : Bits f)
    (h : (x.isNaN || y.isNaN || z.isNaN) = true) :
    some (nanPick3 f dn x y z) = selectNaN dn [z, x, y] := by
  simp only [nanPick3, toU, IEEEFloat.Fast.isSNaNU_eq hf, IEEEFloat.Fast.isNaNU_eq hf, selectNaN,
    List.find?, procN_eq f hf]
  cases hsx : x.isSNaN <;> cases hsy : y.isSNaN <;> cases hsz : z.isSNaN <;>
    cases hnx : x.isNaN <;> cases hny : y.isNaN <;> cases hnz : z.isNaN <;> simp_all

/-- Input flushing leaves the operand alone. -/
abbrev Keep (a : Bits f) : Prop := (aarch64Policy env).flushInput f = none ∨ a.isSubnormal = false

/-- The NaN path of a one-operand operation, else `k ()`. -/
@[inline] def withNaN1 (a : Bits f) (k : Unit → Bits f × Flags) : Bits f × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if IEEEFloat.Fast.isNaNU C (toU a) &&
      IEEEFloat.Fast.unflushedU (a64P env) f (IEEEFloat.Fast.bexpU C (toU a)) then
    nanPick1 f env.dn a
  else k ()

/-- The NaN path of a two-operand operation, else `k ()`. -/
@[inline] def withNaN2 (a b : Bits f) (k : Unit → Bits f × Flags) : Bits f × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  if (IEEEFloat.Fast.isNaNU C (toU a) || IEEEFloat.Fast.isNaNU C (toU b)) &&
      IEEEFloat.Fast.unflushedU (a64P env) f (IEEEFloat.Fast.bexpU C (toU a)) &&
      IEEEFloat.Fast.unflushedU (a64P env) f (IEEEFloat.Fast.bexpU C (toU b)) then
    nanPick2 f env.dn a b
  else k ()

/-- The NaN path of `fma x y z` (not for `0 · ∞ + qNaN`, which is invalid), else `k ()`. -/
@[inline] def withNaN3 (x y z : Bits f) (k : Unit → Bits f × Flags) : Bits f × Flags :=
  let C := IEEEFloat.Fast.Consts.of f
  let ux := toU x
  let uy := toU y
  let uz := toU z
  if (IEEEFloat.Fast.isNaNU C ux || IEEEFloat.Fast.isNaNU C uy || IEEEFloat.Fast.isNaNU C uz) &&
      !((IEEEFloat.Fast.isZeroU C ux && IEEEFloat.Fast.isInfU C uy) ||
        (IEEEFloat.Fast.isInfU C ux && IEEEFloat.Fast.isZeroU C uy)) &&
      IEEEFloat.Fast.unflushedU (a64P env) f (IEEEFloat.Fast.bexpU C ux) &&
      IEEEFloat.Fast.unflushedU (a64P env) f (IEEEFloat.Fast.bexpU C uy) &&
      IEEEFloat.Fast.unflushedU (a64P env) f (IEEEFloat.Fast.bexpU C uz) then
    nanPick3 f env.dn x y z
  else k ()

theorem withNaN1_eq (hf : IEEEFloat.Fast.Good f) (a : Bits f) (r : Bits f × Flags)
    (k : Unit → Bits f × Flags) (hk : k () = r)
    (hr : ∀ r', Keep f env a → (aarch64Policy env).nan.nan1 a = some r' → r = r') :
    withNaN1 f env a k = r := by
  unfold withNaN1; simp only; split
  · rename_i hg
    simp only [Bool.and_eq_true, toU] at hg
    rw [IEEEFloat.Fast.isNaNU_eq hf] at hg
    have hk := IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf a hg.2
    exact (hr _ hk (nanPick1_eq f hf env.dn a hg.1).symm).symm
  · exact hk

theorem withNaN2_eq (hf : IEEEFloat.Fast.Good f) (a b : Bits f) (r : Bits f × Flags)
    (k : Unit → Bits f × Flags) (hk : k () = r)
    (hr : ∀ r', Keep f env a → Keep f env b → (aarch64Policy env).nan.nan2 a b = some r' → r = r') :
    withNaN2 f env a b k = r := by
  unfold withNaN2; simp only; split
  · rename_i hg
    simp only [Bool.and_eq_true, toU] at hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    rw [IEEEFloat.Fast.isNaNU_eq hf, IEEEFloat.Fast.isNaNU_eq hf] at h1
    exact (hr _ (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf a h2)
      (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf b h3)
      (nanPick2_eq f hf env.dn a b h1).symm).symm
  · exact hk

theorem withNaN3_eq (hf : IEEEFloat.Fast.Good f) (x y z : Bits f) (r : Bits f × Flags)
    (k : Unit → Bits f × Flags) (hk : k () = r)
    (hr : ∀ r', Keep f env x → Keep f env y → Keep f env z →
      (((decode x).isZero && (decode y).isInf) || ((decode x).isInf && (decode y).isZero)) = false →
      (aarch64Policy env).nan.nan3 x y z = some r' → r = r') :
    withNaN3 f env x y z k = r := by
  unfold withNaN3; simp only; split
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

/-! ## Arithmetic -/

/-- `fadd`. -/
@[inline] def fadd (a b : Bits f) : Bits f × Flags :=
  if IEEEFloat.Fast.Good f then
    let C := IEEEFloat.Fast.Consts.of f
    if IEEEFloat.Fast.fastGuard2 (a64P env) f C (toU a) (toU b) then
      out f (IEEEFloat.Fast.addFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
        ((a64P env).flushOutput f) (a64P env).denormalOperand env.mode (toU a) (toU b) false)
    else withNaN2 f env a b (fun _ => Ref.fadd f env a b)
  else Ref.fadd f env a b

/-- `fsub`. -/
@[inline] def fsub (a b : Bits f) : Bits f × Flags :=
  if IEEEFloat.Fast.Good f then
    let C := IEEEFloat.Fast.Consts.of f
    if IEEEFloat.Fast.fastGuard2 (a64P env) f C (toU a) (toU b) then
      out f (IEEEFloat.Fast.addFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
        ((a64P env).flushOutput f) (a64P env).denormalOperand env.mode (toU a) (toU b) true)
    else withNaN2 f env a b (fun _ => Ref.fsub f env a b)
  else Ref.fsub f env a b

theorem fadd_eq_ref (a b : Bits f) : fadd f env a b = Ref.fadd f env a b := by
  unfold fadd
  split
  · rename_i hf
    simp only
    split
    · rename_i hg
      have := IEEEFloat.Fast.addUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf env.mode a b false
      unfold IEEEFloat.Fast.addUP at this
      rw [ite_eq_left (show IEEEFloat.Fast.fastGuard2 (a64P env) f (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = true from hg)] at this
      rw [out_eq]; exact this
    · exact withNaN2_eq f env hf a b _ _ rfl (fun r' ha hb h => by
        simp only [Ref.fadd, IEEEFloat.Ref.add, IEEEFloat.Fast.unpack2_keep _ _ a b ha hb, h])
  · rfl

theorem fsub_eq_ref (a b : Bits f) : fsub f env a b = Ref.fsub f env a b := by
  unfold fsub
  split
  · rename_i hf
    simp only
    split
    · rename_i hg
      have := IEEEFloat.Fast.addUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf env.mode a b true
      unfold IEEEFloat.Fast.addUP at this
      rw [ite_eq_left (show IEEEFloat.Fast.fastGuard2 (a64P env) f (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = true from hg)] at this
      rw [out_eq]; exact this
    · exact withNaN2_eq f env hf a b _ _ rfl (fun r' ha hb h => by
        simp only [Ref.fsub, IEEEFloat.Ref.sub, IEEEFloat.Fast.unpack2_keep _ _ a b ha hb, h])
  · rfl

/-- `fmul`. -/
@[inline] def fmul (a b : Bits f) : Bits f × Flags :=
  if IEEEFloat.Fast.Good f then
    let C := IEEEFloat.Fast.Consts.of f
    if IEEEFloat.Fast.fastGuard2 (a64P env) f C (toU a) (toU b) then
      out f (IEEEFloat.Fast.mulFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
        ((a64P env).flushOutput f) (a64P env).denormalOperand env.mode (toU a) (toU b))
    else withNaN2 f env a b (fun _ => Ref.fmul f env a b)
  else Ref.fmul f env a b

/-- `fdiv`. -/
@[inline] def fdiv (a b : Bits f) : Bits f × Flags :=
  if IEEEFloat.Fast.Good f then
    let C := IEEEFloat.Fast.Consts.of f
    if IEEEFloat.Fast.fastGuard2 (a64P env) f C (toU a) (toU b) then
      out f (IEEEFloat.Fast.divFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
        ((a64P env).flushOutput f) (a64P env).denormalOperand env.mode (toU a) (toU b))
    else withNaN2 f env a b (fun _ => Ref.fdiv f env a b)
  else Ref.fdiv f env a b

/-- `fsqrt`. -/
@[inline] def fsqrt (a : Bits f) : Bits f × Flags :=
  if IEEEFloat.Fast.Good f then
    let C := IEEEFloat.Fast.Consts.of f
    if IEEEFloat.Fast.sqrtGuard (a64P env) f C (toU a) then
      out f (IEEEFloat.Fast.sqrtFinW C (a64P env).denormalOperand env.mode (toU a))
    else if IEEEFloat.Fast.fastGuard1 (a64P env) f C (toU a) && IEEEFloat.Fast.signU C (toU a) then
      (AArch64Float.defaultNaN f, { invalid := true })
    else withNaN1 f env a (fun _ => Ref.fsqrt f env a)
  else Ref.fsqrt f env a

/-- `fmadd n m a` = `Va + Vn · Vm`. -/
@[inline] def fmadd (n m a : Bits f) : Bits f × Flags :=
  if IEEEFloat.Fast.Good f then
    let C := IEEEFloat.Fast.Consts.of f
    if IEEEFloat.Fast.fastGuard3 (a64P env) f C (toU n) (toU m) (toU a) then
      out f (IEEEFloat.Fast.fmaFinW C (a64P env).tininess (a64P env).exactTinyUnderflow
        ((a64P env).flushOutput f) (a64P env).denormalOperand env.mode (toU n) (toU m) (toU a))
    else withNaN3 f env n m a (fun _ => Ref.fmadd f env n m a)
  else Ref.fmadd f env n m a

theorem fmul_eq_ref (a b : Bits f) : fmul f env a b = Ref.fmul f env a b := by
  unfold fmul; split
  · rename_i hf
    simp only
    split
    · rename_i hg
      have := IEEEFloat.Fast.mulUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf env.mode a b
      unfold IEEEFloat.Fast.mulUP at this
      rw [ite_eq_left (show IEEEFloat.Fast.fastGuard2 (a64P env) f (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = true from hg)] at this
      rw [out_eq]; exact this
    · exact withNaN2_eq f env hf a b _ _ rfl (fun r' ha hb h => by
        simp only [Ref.fmul, IEEEFloat.Ref.mul, IEEEFloat.Fast.unpack2_keep _ _ a b ha hb, h])
  · rfl

theorem fdiv_eq_ref (a b : Bits f) : fdiv f env a b = Ref.fdiv f env a b := by
  unfold fdiv; split
  · rename_i hf
    simp only
    split
    · rename_i hg
      have := IEEEFloat.Fast.divUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf env.mode a b
      unfold IEEEFloat.Fast.divUP at this
      rw [ite_eq_left (show IEEEFloat.Fast.fastGuard2 (a64P env) f (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = true from hg)] at this
      rw [out_eq]; exact this
    · exact withNaN2_eq f env hf a b _ _ rfl (fun r' ha hb h => by
        simp only [Ref.fdiv, IEEEFloat.Ref.div, IEEEFloat.Fast.unpack2_keep _ _ a b ha hb, h])
  · rfl

theorem fsqrt_eq_ref (a : Bits f) : fsqrt f env a = Ref.fsqrt f env a := by
  unfold fsqrt; split
  · rename_i hf
    simp only
    split
    · rename_i hg
      have := IEEEFloat.Fast.sqrtUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf env.mode a
      unfold IEEEFloat.Fast.sqrtUP at this
      rw [ite_eq_left (show IEEEFloat.Fast.sqrtGuard (a64P env) f (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64 = true from hg)] at this
      rw [out_eq]; exact this
    split
    · rename_i hg
      simp only [IEEEFloat.Fast.fastGuard1, Bool.and_eq_true, toU] at hg
      obtain ⟨⟨h1, h2⟩, h3⟩ := hg
      obtain ⟨hd, -, hz⟩ := IEEEFloat.Fast.finNZ_spec hf a h1
      rw [IEEEFloat.Fast.signU_eq hf] at h3
      simp only [Ref.fsqrt, IEEEFloat.Ref.sqrt]
      rw [IEEEFloat.Fast.unpack1_keep (aarch64Policy env) _ a
        (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf a h2)]
      rw [(aarch64Policy_nan_lawful env).nan1_none a (IEEEFloat.Fast.isNaN_of_finite hd)]
      simp only [hd, IEEEFloat.Fast.isZero_finite_nz hz, Value.sign, h3]
      rfl
    · exact withNaN1_eq f env hf a _ _ rfl (fun r' ha h => by
        simp only [Ref.fsqrt, IEEEFloat.Ref.sqrt, IEEEFloat.Fast.unpack1_keep _ _ a ha, h])
  · rfl

theorem fmadd_eq_ref (n m a : Bits f) : fmadd f env n m a = Ref.fmadd f env n m a := by
  unfold fmadd; split
  · rename_i hf
    simp only
    split
    · rename_i hg
      have := IEEEFloat.Fast.fmaUP_eq (a64P env) (aarch64Policy_nan_lawful env) hf env.mode n m a
      unfold IEEEFloat.Fast.fmaUP at this
      rw [ite_eq_left (show IEEEFloat.Fast.fastGuard3 (a64P env) f (IEEEFloat.Fast.Consts.of f) n.toNat.toUInt64 m.toNat.toUInt64
        a.toNat.toUInt64 = true from hg)] at this
      rw [out_eq]; exact this
    · exact withNaN3_eq f env hf n m a _ _ rfl (fun r' hx hy hz h0 h => by
        simp only [Ref.fmadd, IEEEFloat.Ref.fma, IEEEFloat.Fast.unpack3_keep _ _ n m a hx hy hz, h, h0,
          Bool.and_false, Bool.false_and, Bool.cond_false])
  · rfl

/-- `fneg`: the sign bit. -/
@[inline] def fneg (a : Bits f) : Bits f := Ref.fneg f a
/-- `fabs`: the sign bit. -/
@[inline] def fabs (a : Bits f) : Bits f := Ref.fabs f a

/-- `fnmul`: the product rounded, then negated. -/
@[inline] def fnmul (a b : Bits f) : Bits f × Flags :=
  let r := fmul f env a b
  (fneg f r.1, r.2)
/-- `fmsub`: `Vn` negated first. -/
@[inline] def fmsub (n m a : Bits f) : Bits f × Flags := fmadd f env (fneg f n) m a
/-- `fnmadd`: `Va` and `Vn` negated first. -/
@[inline] def fnmadd (n m a : Bits f) : Bits f × Flags := fmadd f env (fneg f n) m (fneg f a)
/-- `fnmsub`: `Va` negated first. -/
@[inline] def fnmsub (n m a : Bits f) : Bits f × Flags := fmadd f env n m (fneg f a)

theorem fnmul_eq_ref (a b : Bits f) : fnmul f env a b = Ref.fnmul f env a b := by
  simp only [fnmul, Ref.fnmul, fmul_eq_ref, fneg, Ref.fneg]
theorem fmsub_eq_ref (n m a : Bits f) : fmsub f env n m a = Ref.fmsub f env n m a := by
  simp only [fmsub, Ref.fmsub, fmadd_eq_ref, fneg]
theorem fnmadd_eq_ref (n m a : Bits f) : fnmadd f env n m a = Ref.fnmadd f env n m a := by
  simp only [fnmadd, Ref.fnmadd, fmadd_eq_ref, fneg]
theorem fnmsub_eq_ref (n m a : Bits f) : fnmsub f env n m a = Ref.fnmsub f env n m a := by
  simp only [fnmsub, Ref.fnmsub, fmadd_eq_ref, fneg]

/-! ## min and max -/

/-- `FPMin`/`FPMax` (`max`): on finite nonzero operands that input flushing
leaves alone, the integer comparison of the encodings (`cmpU`) and the
policy's rounding of the selected operand (`roundCoreWith`, exact except for
the tininess of a subnormal); otherwise the reference. -/
@[inline] def minMax (max : Bool) (a b : Bits f) : Bits f × Flags :=
  if IEEEFloat.Fast.Good f then
    let C := IEEEFloat.Fast.Consts.of f
    if IEEEFloat.Fast.fastGuard2 (a64P env) f C (toU a) (toU b) then
      let c := IEEEFloat.Fast.cmpU C (toU a) (toU b)
      let r := if (bif max then c == .gt else c == .lt) then toU a else toU b
      out f (IEEEFloat.Fast.roundCoreWith C (a64P env).tininess (a64P env).exactTinyUnderflow
        ((a64P env).flushOutput f) env.mode (IEEEFloat.Fast.signU C r)
        (IEEEFloat.Fast.sigU C (IEEEFloat.Fast.bexpU C r) (IEEEFloat.Fast.fracU C r))
        (IEEEFloat.Fast.qexpU C (IEEEFloat.Fast.bexpU C r)))
    else Ref.minMax f env max a b
  else Ref.minMax f env max a b

/-- The selected operand's rounding, on the fast path. -/
theorem minMax_sel (hf : IEEEFloat.Fast.Good f) (a : Bits f)
    (h : IEEEFloat.Fast.finNZ (IEEEFloat.Fast.Consts.of f)
      (IEEEFloat.Fast.bexpU (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64)
      (IEEEFloat.Fast.fracU (IEEEFloat.Fast.Consts.of f) a.toNat.toUInt64) = true) :
    (decode a).isInf = false ∧ (decode a).isZero = false ∧ (decode a).sig ≠ 0 ∧
    out f (IEEEFloat.Fast.roundCoreWith (IEEEFloat.Fast.Consts.of f) (a64P env).tininess
        (a64P env).exactTinyUnderflow ((a64P env).flushOutput f) env.mode
        (IEEEFloat.Fast.signU (IEEEFloat.Fast.Consts.of f) (toU a))
        (IEEEFloat.Fast.sigU (IEEEFloat.Fast.Consts.of f) (IEEEFloat.Fast.bexpU (IEEEFloat.Fast.Consts.of f) (toU a))
          (IEEEFloat.Fast.fracU (IEEEFloat.Fast.Consts.of f) (toU a)))
        (IEEEFloat.Fast.qexpU (IEEEFloat.Fast.Consts.of f) (IEEEFloat.Fast.bexpU (IEEEFloat.Fast.Consts.of f) (toU a)))) =
      IEEEFloat.Ref.roundBitsP (aarch64Policy env) f env.mode (decode a).sign (decode a).sig 1 (decode a).qexp := by
  obtain ⟨hd, -, hz⟩ := IEEEFloat.Fast.finNZ_spec hf a h
  refine ⟨by rw [hd]; rfl, by rw [hd]; exact IEEEFloat.Fast.isZero_finite_nz hz, ?_, ?_⟩
  · rw [hd]; simp only [Value.sig]; have := Nat.two_pow_pos f.fracBits; split <;> lia
  rw [out_eq]; simp only [toU]
  rw [IEEEFloat.Fast.signU_eq hf, ← IEEEFloat.Ref.decode_sign a]
  exact IEEEFloat.Fast.roundCoreWith_fin (a64P env) hf env.mode _ a hd hz

theorem minMax_eq_ref (max : Bool) (a b : Bits f) : minMax f env max a b = Ref.minMax f env max a b := by
  unfold minMax
  split
  · rename_i hf
    simp only
    split
    · rename_i hg
      have hg' := hg
      simp only [IEEEFloat.Fast.fastGuard2, Bool.and_eq_true] at hg'
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hg'
      obtain ⟨hda, -, -⟩ := IEEEFloat.Fast.finNZ_spec hf a h1
      obtain ⟨hdb, -, -⟩ := IEEEFloat.Fast.finNZ_spec hf b h2
      simp only [Ref.minMax]
      rw [IEEEFloat.Fast.unpack2_keep (aarch64Policy env) _ a b
        (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf a h3)
        (IEEEFloat.Fast.keep_of_unflushed (aarch64Policy env) hf b h4)]
      rw [(aarch64Policy_nan_lawful env).nan2_none a b (IEEEFloat.Fast.isNaN_of_finite hda)
        (IEEEFloat.Fast.isNaN_of_finite hdb)]
      simp only [Ref.minMaxCore]
      have hc : IEEEFloat.Fast.cmpU (IEEEFloat.Fast.Consts.of f) (toU a) (toU b) = Ref.cmp f a b :=
        IEEEFloat.Fast.cmpU_eq hf a b
      rw [hc]
      by_cases hs : (bif max then Ref.cmp f a b == .gt else Ref.cmp f a b == .lt) = true
      · rw [ite_eq_left hs, ite_eq_left hs]
        obtain ⟨hi, hz, h0, he⟩ := minMax_sel f env hf a h1
        simp only [hi, hz, h0, Bool.false_eq_true, ite_false]; exact he
      · rw [ite_eq_right hs, ite_eq_right hs]
        obtain ⟨hi, hz, h0, he⟩ := minMax_sel f env hf b h2
        simp only [hi, hz, h0, Bool.false_eq_true, ite_false]; exact he
    · rfl
  · rfl

@[inline] def fmin (a b : Bits f) : Bits f × Flags := minMax f env false a b
@[inline] def fmax (a b : Bits f) : Bits f × Flags := minMax f env true a b

/-- `FPMinNum`/`FPMaxNum`: a lone quiet NaN becomes `+∞` (min) or `−∞`
(max), then `FPMin`/`FPMax`. -/
@[inline] def minMaxNum (max : Bool) (a b : Bits f) : Bits f × Flags :=
  let a' := if a.isQNaN && !b.isQNaN then IEEEFloat.Spec.inf f max else a
  let b' := if !a.isQNaN && b.isQNaN then IEEEFloat.Spec.inf f max else b
  minMax f env max a' b'

@[inline] def fminnm (a b : Bits f) : Bits f × Flags := minMaxNum f env false a b
@[inline] def fmaxnm (a b : Bits f) : Bits f × Flags := minMaxNum f env true a b

theorem fmin_eq_ref (a b : Bits f) : fmin f env a b = Ref.fmin f env a b := minMax_eq_ref ..
theorem fmax_eq_ref (a b : Bits f) : fmax f env a b = Ref.fmax f env a b := minMax_eq_ref ..
theorem fminnm_eq_ref (a b : Bits f) : fminnm f env a b = Ref.fminnm f env a b := by
  simp only [fminnm, Ref.fminnm, minMaxNum, Ref.minMaxNum, minMax_eq_ref]
theorem fmaxnm_eq_ref (a b : Bits f) : fmaxnm f env a b = Ref.fmaxnm f env a b := by
  simp only [fmaxnm, Ref.fmaxnm, minMaxNum, Ref.minMaxNum, minMax_eq_ref]

/-! ## Comparisons -/

/-- `FPCompare`: when input flushing leaves both operands alone, the
integer comparison of the encodings and the invalid rule in `UInt64`. -/
@[inline] def compare (signalNaNs : Bool) (a b : Bits f) : BitVec 4 × Flags :=
  if IEEEFloat.Fast.Good f then
    let C := IEEEFloat.Fast.Consts.of f
    if ((a64P env).flushInput f).isNone ||
        (!IEEEFloat.Fast.isSubU C (toU a) && !IEEEFloat.Fast.isSubU C (toU b)) then
      (Spec.nzcv (IEEEFloat.Fast.cmpU C (toU a) (toU b)),
        { invalid := if signalNaNs then IEEEFloat.Fast.isNaNU C (toU a) || IEEEFloat.Fast.isNaNU C (toU b)
            else IEEEFloat.Fast.isSNaNU C (toU a) || IEEEFloat.Fast.isSNaNU C (toU b) })
    else Ref.compare f env signalNaNs a b
  else Ref.compare f env signalNaNs a b

theorem compare_eq_ref (signalNaNs : Bool) (a b : Bits f) :
    compare f env signalNaNs a b = Ref.compare f env signalNaNs a b := by
  unfold compare
  split
  · rename_i hf
    simp only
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
      unfold Ref.compare
      rw [IEEEFloat.Fast.unpack2_keep _ _ a b ka kb]
      simp only [toU, IEEEFloat.Fast.cmpU_eq hf, IEEEFloat.Fast.isNaNU_eq hf,
        IEEEFloat.Fast.isSNaNU_eq hf, IEEEFloat.Spec.cmpFlags]
      cases signalNaNs <;> rfl
    · rfl
  · rfl

@[inline] def fcmp (a b : Bits f) : BitVec 4 × Flags := compare f env false a b
@[inline] def fcmpe (a b : Bits f) : BitVec 4 × Flags := compare f env true a b

theorem fcmp_eq_ref (a b : Bits f) : fcmp f env a b = Ref.fcmp f env a b := compare_eq_ref ..
theorem fcmpe_eq_ref (a b : Bits f) : fcmpe f env a b = Ref.fcmpe f env a b := compare_eq_ref ..

@[inline] def eq (a b : Bits f) : Bool × Flags := let r := fcmp f env a b; (r.1 == 0b0110, r.2)
@[inline] def lt (a b : Bits f) : Bool × Flags := let r := fcmpe f env a b; (r.1 == 0b1000, r.2)
@[inline] def le (a b : Bits f) : Bool × Flags :=
  let r := fcmpe f env a b; (r.1 == 0b1000 || r.1 == 0b0110, r.2)
@[inline] def unordered (a b : Bits f) : Bool × Flags := let r := fcmp f env a b; (r.1 == 0b0011, r.2)

theorem eq_eq_ref (a b : Bits f) : eq f env a b = Ref.eq f env a b := by
  simp only [eq, Ref.eq, fcmp_eq_ref]
theorem lt_eq_ref (a b : Bits f) : lt f env a b = Ref.lt f env a b := by
  simp only [lt, Ref.lt, fcmpe_eq_ref]
theorem le_eq_ref (a b : Bits f) : le f env a b = Ref.le f env a b := by
  simp only [le, Ref.le, fcmpe_eq_ref]
theorem unordered_eq_ref (a b : Bits f) : unordered f env a b = Ref.unordered f env a b := by
  simp only [unordered, Ref.unordered, fcmp_eq_ref]

/-! ## Conversions -/

/-- `fcvt`, at `fcvtPolicy env` (`FZ16` ignored). -/
@[inline] def fcvt (src dst : Format) (a : Bits src) : Bits dst × Flags :=
  if IEEEFloat.Fast.Good src ∧ IEEEFloat.Fast.Good dst then
    let Cs := IEEEFloat.Fast.Consts.of src
    if IEEEFloat.Fast.convertGuard (a64P { env with fz16 := false }) src dst Cs env.mode (toU a) then
      out dst (IEEEFloat.Fast.convertFinW Cs (IEEEFloat.Fast.Consts.of dst) (a64P { env with fz16 := false }).tininess (a64P { env with fz16 := false }).exactTinyUnderflow
        ((a64P { env with fz16 := false }).flushOutput dst) (a64P { env with fz16 := false }).denormalOperand env.mode (toU a))
    else Ref.fcvt env src dst a
  else Ref.fcvt env src dst a
/-- `bfcvt`. -/
@[inline] def bfcvt (a : Bits Format.binary32) : Bits Format.bfloat16 × Flags :=
  let Cs := IEEEFloat.Fast.Consts.of Format.binary32
  if IEEEFloat.Fast.convertGuard (a64P env) Format.binary32 Format.bfloat16 Cs env.mode (toU a) then
    out Format.bfloat16 (IEEEFloat.Fast.convertFinW Cs (IEEEFloat.Fast.Consts.of Format.bfloat16) (a64P env).tininess
      (a64P env).exactTinyUnderflow ((a64P env).flushOutput Format.bfloat16) (a64P env).denormalOperand env.mode (toU a))
  else Ref.bfcvt env a
/-- `scvtf`/`ucvtf` of an integer: a magnitude below `2^64` directly, a
larger one (from 128-bit integers) through the core's sticky compression to
63 bits (`IEEEFloat.Fast.ofIntWP`). -/
@[inline] def ofInt (n : Int) : Bits f × Flags :=
  if IEEEFloat.Fast.Good f then
    if IEEEFloat.Fast.ofIntGuard n then
      out f (IEEEFloat.Fast.ofMagW (IEEEFloat.Fast.Consts.of f) (a64P env).tininess (a64P env).exactTinyUnderflow ((a64P env).flushOutput f)
        env.mode (decide (n < 0)) n.natAbs.toUInt64)
    else out f (IEEEFloat.Fast.ofIntWP (a64P env) (IEEEFloat.Fast.Consts.of f) env.mode f n)
  else IEEEFloat.Ref.ofInt (aarch64Policy env) f env.mode n
/-- `scvtf` from a `w`-bit register. -/
@[inline] def scvtf {w : Nat} (x : BitVec w) : Bits f × Flags := ofInt f env x.toInt
/-- `ucvtf` from a `w`-bit register. -/
@[inline] def ucvtf {w : Nat} (x : BitVec w) : Bits f × Flags := ofInt f env (x.toNat : Int)
/-- `ofInt` for a format known to satisfy `IEEEFloat.Fast.Good` (binary16,
binary32, binary64): the fast kernels with no `Good f` test, so compiled
code has no reference fallback (`ofInt_eq_good`).  The fixed-format API
(`Fast.F64` and the rest, `AArch64Float/FastAPI.lean`) calls this. -/
@[inline] def ofIntGood (n : Int) : Bits f × Flags :=
  if IEEEFloat.Fast.ofIntGuard n then
    out f (IEEEFloat.Fast.ofMagW (IEEEFloat.Fast.Consts.of f) (a64P env).tininess (a64P env).exactTinyUnderflow ((a64P env).flushOutput f)
      env.mode (decide (n < 0)) n.natAbs.toUInt64)
  else out f (IEEEFloat.Fast.ofIntWP (a64P env) (IEEEFloat.Fast.Consts.of f) env.mode f n)
/-- `scvtf` for a format satisfying `Good`. -/
@[inline] def scvtfGood {w : Nat} (x : BitVec w) : Bits f × Flags := ofIntGood f env x.toInt
/-- `ucvtf` for a format satisfying `Good`. -/
@[inline] def ucvtfGood {w : Nat} (x : BitVec w) : Bits f × Flags := ofIntGood f env (x.toNat : Int)
/-- `FPToFixed` to a `w`-bit integer in mode `rm`. -/
@[inline] def toFixed (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) : BitVec w × Flags :=
  if IEEEFloat.Fast.Good f ∧ w ≤ 64 then
    if IEEEFloat.Fast.toIntGuard (a64P env) f (IEEEFloat.Fast.Consts.of f) rm signed w (toU a) then
      let r := IEEEFloat.Fast.toIntFinW (IEEEFloat.Fast.Consts.of f) rm w (toU a)
      (outW w r.1, r.2)
    else Ref.toFixed f env rm signed w a
  else Ref.toFixed f env rm signed w a

theorem fcvt_eq_ref (src dst : Format) (a : Bits src) : fcvt env src dst a = Ref.fcvt env src dst a := by
  unfold fcvt; split
  · rename_i h
    simp only
    split
    · rename_i hg
      have := IEEEFloat.Fast.convertUP_eq (a64P { env with fz16 := false }) h.1 h.2 env.mode a
      unfold IEEEFloat.Fast.convertUP at this
      rw [ite_eq_left (show IEEEFloat.Fast.convertGuard (a64P { env with fz16 := false }) src dst (IEEEFloat.Fast.Consts.of src) env.mode a.toNat.toUInt64 = true
        from hg)] at this
      rw [out_eq]; exact this
    · rfl
  · rfl
theorem bfcvt_eq_ref (a : Bits Format.binary32) : bfcvt env a = Ref.bfcvt env a := by
  unfold bfcvt; simp only; split
  · rename_i hg
    have := IEEEFloat.Fast.convertUP_eq (a64P env) IEEEFloat.Fast.good_binary32 IEEEFloat.Fast.good_bfloat16 env.mode a
    unfold IEEEFloat.Fast.convertUP at this
    rw [ite_eq_left (show IEEEFloat.Fast.convertGuard (a64P env) Format.binary32 Format.bfloat16
      (IEEEFloat.Fast.Consts.of Format.binary32) env.mode a.toNat.toUInt64 = true from hg)] at this
    rw [out_eq]; exact this
  · rfl
theorem ofInt_eq_ref (n : Int) : ofInt f env n = IEEEFloat.Ref.ofInt (aarch64Policy env) f env.mode n := by
  unfold ofInt; split
  · rename_i hg
    split
    · rename_i h
      have := IEEEFloat.Fast.ofIntUP_eq (a64P env) hg env.mode n
      unfold IEEEFloat.Fast.ofIntUP at this
      rw [ite_eq_left h] at this
      rw [out_eq]; exact this
    · rw [out_eq]; exact IEEEFloat.Fast.ofIntWP_eq (a64P env) hg env.mode n
  · rfl
theorem ofInt_eq_good (hg : IEEEFloat.Fast.Good f) (n : Int) : ofInt f env n = ofIntGood f env n := by
  unfold ofInt ofIntGood; rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
theorem scvtf_eq_ref {w : Nat} (x : BitVec w) : scvtf f env x = Ref.scvtf f env x := ofInt_eq_ref ..
theorem ucvtf_eq_ref {w : Nat} (x : BitVec w) : ucvtf f env x = Ref.ucvtf f env x := ofInt_eq_ref ..
theorem toFixed_eq_ref (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    toFixed f env rm signed w a = Ref.toFixed f env rm signed w a := by
  unfold toFixed; split
  · rename_i h
    split
    · rename_i hg
      have := IEEEFloat.Fast.toIntUP_eq (a64P env) h.1 rm signed w a
      unfold IEEEFloat.Fast.toIntUP at this
      rw [ite_eq_left (show IEEEFloat.Fast.toIntGuard (a64P env) f (IEEEFloat.Fast.Consts.of f) rm signed w a.toNat.toUInt64 = true
        from hg)] at this
      simp only [toU, outW_eq]
      rw [this]
      have hl : (Ref.toFixed f env rm signed w a).1.toNat < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) h.2)
      have e : (IEEEFloat.Ref.toInt (a64P env) f rm signed w a) = Ref.toFixed f env rm signed w a := rfl
      rw [e, Nat.toUInt64_eq]
      have h2 : (UInt64.ofNat (Ref.toFixed f env rm signed w a).1.toNat).toNat =
          (Ref.toFixed f env rm signed w a).1.toNat := by
        simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl]
      rw [h2]; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rfl
  · rfl

/-! ## As functions: equal to the specification -/

theorem fadd_eq_spec : @fadd = @Spec.fadd := by funext; rw [fadd_eq_ref, Ref.fadd_eq_spec]
theorem fsub_eq_spec : @fsub = @Spec.fsub := by funext; rw [fsub_eq_ref, Ref.fsub_eq_spec]
theorem fmul_eq_spec : @fmul = @Spec.fmul := by funext; rw [fmul_eq_ref, Ref.fmul_eq_spec]
theorem fdiv_eq_spec : @fdiv = @Spec.fdiv := by funext; rw [fdiv_eq_ref, Ref.fdiv_eq_spec]
theorem fsqrt_eq_spec : @fsqrt = @Spec.fsqrt := by funext; rw [fsqrt_eq_ref, Ref.fsqrt_eq_spec]
theorem fneg_eq_spec : @fneg = @Spec.fneg := rfl
theorem fabs_eq_spec : @fabs = @Spec.fabs := rfl
theorem fnmul_eq_spec : @fnmul = @Spec.fnmul := by funext; rw [fnmul_eq_ref, Ref.fnmul_eq_spec]
theorem fmadd_eq_spec : @fmadd = @Spec.fmadd := by funext; rw [fmadd_eq_ref, Ref.fmadd_eq_spec]
theorem fmsub_eq_spec : @fmsub = @Spec.fmsub := by funext; rw [fmsub_eq_ref, Ref.fmsub_eq_spec]
theorem fnmadd_eq_spec : @fnmadd = @Spec.fnmadd := by funext; rw [fnmadd_eq_ref, Ref.fnmadd_eq_spec]
theorem fnmsub_eq_spec : @fnmsub = @Spec.fnmsub := by funext; rw [fnmsub_eq_ref, Ref.fnmsub_eq_spec]
theorem fmin_eq_spec : @fmin = @Spec.fmin := by funext; rw [fmin_eq_ref, Ref.fmin_eq_spec]
theorem fmax_eq_spec : @fmax = @Spec.fmax := by funext; rw [fmax_eq_ref, Ref.fmax_eq_spec]
theorem fminnm_eq_spec : @fminnm = @Spec.fminnm := by funext; rw [fminnm_eq_ref, Ref.fminnm_eq_spec]
theorem fmaxnm_eq_spec : @fmaxnm = @Spec.fmaxnm := by funext; rw [fmaxnm_eq_ref, Ref.fmaxnm_eq_spec]
theorem fcmp_eq_spec : @fcmp = @Spec.fcmp := by funext; rw [fcmp_eq_ref, Ref.fcmp_eq_spec]
theorem fcmpe_eq_spec : @fcmpe = @Spec.fcmpe := by funext; rw [fcmpe_eq_ref, Ref.fcmpe_eq_spec]
theorem eq_eq_spec : @eq = @Spec.eq := by funext; rw [eq_eq_ref, Ref.eq_eq_spec]
theorem lt_eq_spec : @lt = @Spec.lt := by funext; rw [lt_eq_ref, Ref.lt_eq_spec]
theorem le_eq_spec : @le = @Spec.le := by funext; rw [le_eq_ref, Ref.le_eq_spec]
theorem unordered_eq_spec : @unordered = @Spec.unordered := by funext; rw [unordered_eq_ref, Ref.unordered_eq_spec]
theorem fcvt_eq_spec : @fcvt = @Spec.fcvt := by funext; rw [fcvt_eq_ref, Ref.fcvt_eq_spec]
theorem bfcvt_eq_spec : @bfcvt = @Spec.bfcvt := by funext; rw [bfcvt_eq_ref, Ref.bfcvt_eq_spec]
theorem scvtf_eq_spec : @scvtf = @Spec.scvtf := by funext; rw [scvtf_eq_ref, Ref.scvtf_eq_spec]
theorem ucvtf_eq_spec : @ucvtf = @Spec.ucvtf := by funext; rw [ucvtf_eq_ref, Ref.ucvtf_eq_spec]
theorem toFixed_eq_spec : @toFixed = @Spec.toFixed := by funext; rw [toFixed_eq_ref, Ref.toFixed_eq_spec]

/-! The fixed-format `scvtf`/`ucvtf` of the generated fast API. -/
theorem scvtfGood_binary16 (env : Env) {w : Nat} (x : BitVec w) :
    scvtfGood Format.binary16 env x = Spec.scvtf Format.binary16 env x := by
  rw [← scvtf_eq_spec]; exact (ofInt_eq_good _ env IEEEFloat.Fast.good_binary16 _).symm
theorem ucvtfGood_binary16 (env : Env) {w : Nat} (x : BitVec w) :
    ucvtfGood Format.binary16 env x = Spec.ucvtf Format.binary16 env x := by
  rw [← ucvtf_eq_spec]; exact (ofInt_eq_good _ env IEEEFloat.Fast.good_binary16 _).symm
theorem scvtfGood_binary32 (env : Env) {w : Nat} (x : BitVec w) :
    scvtfGood Format.binary32 env x = Spec.scvtf Format.binary32 env x := by
  rw [← scvtf_eq_spec]; exact (ofInt_eq_good _ env IEEEFloat.Fast.good_binary32 _).symm
theorem ucvtfGood_binary32 (env : Env) {w : Nat} (x : BitVec w) :
    ucvtfGood Format.binary32 env x = Spec.ucvtf Format.binary32 env x := by
  rw [← ucvtf_eq_spec]; exact (ofInt_eq_good _ env IEEEFloat.Fast.good_binary32 _).symm
theorem scvtfGood_binary64 (env : Env) {w : Nat} (x : BitVec w) :
    scvtfGood Format.binary64 env x = Spec.scvtf Format.binary64 env x := by
  rw [← scvtf_eq_spec]; exact (ofInt_eq_good _ env IEEEFloat.Fast.good_binary64 _).symm
theorem ucvtfGood_binary64 (env : Env) {w : Nat} (x : BitVec w) :
    ucvtfGood Format.binary64 env x = Spec.ucvtf Format.binary64 env x := by
  rw [← ucvtf_eq_spec]; exact (ofInt_eq_good _ env IEEEFloat.Fast.good_binary64 _).symm

end Fast

/-! ## Trapped exceptions -/

namespace Fast.EnvOps

open AArch64Float.EnvOps (flushes)

variable (impl : TrapImpl) (f : Format) (env : Env)

@[inline] def fadd (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fadd f env a b)
@[inline] def fsub (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fsub f env a b)
@[inline] def fmul (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmul f env a b)
@[inline] def fdiv (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fdiv f env a b)
@[inline] def fnmul (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fnmul f env a b)
@[inline] def fmin (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmin f env a b)
@[inline] def fmax (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmax f env a b)
@[inline] def fminnm (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fminnm f env a b)
@[inline] def fmaxnm (a b : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmaxnm f env a b)
@[inline] def fsqrt (a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fsqrt f env a)
@[inline] def fmadd (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmadd f env n m a)
@[inline] def fmsub (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fmsub f env n m a)
@[inline] def fnmadd (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fnmadd f env n m a)
@[inline] def fnmsub (n m a : Bits f) : Outcome (Bits f) :=
  finish impl env (flushes (aarch64Policy env) f) (Fast.fnmsub f env n m a)
@[inline] def fneg (a : Bits f) : Outcome (Bits f) := .ok (Fast.fneg f a) {}
@[inline] def fabs (a : Bits f) : Outcome (Bits f) := .ok (Fast.fabs f a) {}
@[inline] def fcmp (a b : Bits f) : Outcome (BitVec 4) := finish impl env false (Fast.fcmp f env a b)
@[inline] def fcmpe (a b : Bits f) : Outcome (BitVec 4) := finish impl env false (Fast.fcmpe f env a b)
@[inline] def fcvt (src dst : Format) (a : Bits src) : Outcome (Bits dst) :=
  finish impl env (flushes (fcvtPolicy env) dst) (Fast.fcvt env src dst a)
@[inline] def bfcvt (a : Bits Format.binary32) : Outcome (Bits Format.bfloat16) :=
  finish impl env (flushes (aarch64Policy env) Format.bfloat16) (Fast.bfcvt env a)
@[inline] def scvtf {w : Nat} (x : BitVec w) : Outcome (Bits f) := finish impl env false (Fast.scvtf f env x)
@[inline] def ucvtf {w : Nat} (x : BitVec w) : Outcome (Bits f) := finish impl env false (Fast.ucvtf f env x)
@[inline] def toFixed (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) : Outcome (BitVec w) :=
  finish impl env false (Fast.toFixed f env rm signed w a)

theorem fadd_eq_spec : @fadd = @AArch64Float.EnvOps.fadd := by
  funext; simp only [fadd, AArch64Float.EnvOps.fadd, Fast.fadd_eq_spec]
theorem fsub_eq_spec : @fsub = @AArch64Float.EnvOps.fsub := by
  funext; simp only [fsub, AArch64Float.EnvOps.fsub, Fast.fsub_eq_spec]
theorem fmul_eq_spec : @fmul = @AArch64Float.EnvOps.fmul := by
  funext; simp only [fmul, AArch64Float.EnvOps.fmul, Fast.fmul_eq_spec]
theorem fdiv_eq_spec : @fdiv = @AArch64Float.EnvOps.fdiv := by
  funext; simp only [fdiv, AArch64Float.EnvOps.fdiv, Fast.fdiv_eq_spec]
theorem fnmul_eq_spec : @fnmul = @AArch64Float.EnvOps.fnmul := by
  funext; simp only [fnmul, AArch64Float.EnvOps.fnmul, Fast.fnmul_eq_spec]
theorem fmin_eq_spec : @fmin = @AArch64Float.EnvOps.fmin := by
  funext; simp only [fmin, AArch64Float.EnvOps.fmin, Fast.fmin_eq_spec]
theorem fmax_eq_spec : @fmax = @AArch64Float.EnvOps.fmax := by
  funext; simp only [fmax, AArch64Float.EnvOps.fmax, Fast.fmax_eq_spec]
theorem fminnm_eq_spec : @fminnm = @AArch64Float.EnvOps.fminnm := by
  funext; simp only [fminnm, AArch64Float.EnvOps.fminnm, Fast.fminnm_eq_spec]
theorem fmaxnm_eq_spec : @fmaxnm = @AArch64Float.EnvOps.fmaxnm := by
  funext; simp only [fmaxnm, AArch64Float.EnvOps.fmaxnm, Fast.fmaxnm_eq_spec]
theorem fsqrt_eq_spec : @fsqrt = @AArch64Float.EnvOps.fsqrt := by
  funext; simp only [fsqrt, AArch64Float.EnvOps.fsqrt, Fast.fsqrt_eq_spec]
theorem fmadd_eq_spec : @fmadd = @AArch64Float.EnvOps.fmadd := by
  funext; simp only [fmadd, AArch64Float.EnvOps.fmadd, Fast.fmadd_eq_spec]
theorem fmsub_eq_spec : @fmsub = @AArch64Float.EnvOps.fmsub := by
  funext; simp only [fmsub, AArch64Float.EnvOps.fmsub, Fast.fmsub_eq_spec]
theorem fnmadd_eq_spec : @fnmadd = @AArch64Float.EnvOps.fnmadd := by
  funext; simp only [fnmadd, AArch64Float.EnvOps.fnmadd, Fast.fnmadd_eq_spec]
theorem fnmsub_eq_spec : @fnmsub = @AArch64Float.EnvOps.fnmsub := by
  funext; simp only [fnmsub, AArch64Float.EnvOps.fnmsub, Fast.fnmsub_eq_spec]
theorem fcmp_eq_spec : @fcmp = @AArch64Float.EnvOps.fcmp := by
  funext; simp only [fcmp, AArch64Float.EnvOps.fcmp, Fast.fcmp_eq_spec]
theorem fcmpe_eq_spec : @fcmpe = @AArch64Float.EnvOps.fcmpe := by
  funext; simp only [fcmpe, AArch64Float.EnvOps.fcmpe, Fast.fcmpe_eq_spec]
theorem scvtf_eq_spec : @scvtf = @AArch64Float.EnvOps.scvtf := by
  funext; simp only [scvtf, AArch64Float.EnvOps.scvtf, Fast.scvtf_eq_spec]
theorem ucvtf_eq_spec : @ucvtf = @AArch64Float.EnvOps.ucvtf := by
  funext; simp only [ucvtf, AArch64Float.EnvOps.ucvtf, Fast.ucvtf_eq_spec]
theorem toFixed_eq_spec : @toFixed = @AArch64Float.EnvOps.toFixed := by
  funext; simp only [toFixed, AArch64Float.EnvOps.toFixed, Fast.toFixed_eq_spec]
theorem fcvt_eq_spec : @fcvt = @AArch64Float.EnvOps.fcvt := by
  funext; simp only [fcvt, AArch64Float.EnvOps.fcvt, Fast.fcvt_eq_spec]
theorem bfcvt_eq_spec : @bfcvt = @AArch64Float.EnvOps.bfcvt := by
  funext; simp only [bfcvt, AArch64Float.EnvOps.bfcvt, Fast.bfcvt_eq_spec]
theorem fneg_eq_spec : @fneg = @AArch64Float.EnvOps.fneg := rfl
theorem fabs_eq_spec : @fabs = @AArch64Float.EnvOps.fabs := rfl

end Fast.EnvOps

end AArch64Float
