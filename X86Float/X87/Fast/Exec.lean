/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Fast.PCSqrt
public import X86Float.X87.Fast.Store
public import X86Float.X87.Exec.Basic

open IEEEFloat

@[expose] public section

/-!
# Fast x87 instructions under the full control word

The instructions of `X86Float/X87/Exec/Basic.lean` resolve the masked
result of an operation (`resolve`) with two inputs that the masked
operation does not compute: whether the exact result is tiny at the
precision control, and its rounding after the bias adjustment of an
unmasked overflow or underflow (`rebiasResult`).  Both are rational in the
specification.  Here:

* `resolveF` is `resolve` with the two inputs as thunks, forced only when
  the underflow or overflow exception is unmasked and no higher exception
  is taken (`resolveF_eq`);
* `exInW` is the rounding input `(neg, c, j)` of the exact result on two
  finite nonzero registers (`opInP` of `Fast/PC.lean`): `(-1)^neg · c · 2^j`
  is the round-to-odd compression of the exact result, at least 66 bits or
  exact (`exInW_spec`);
* `tinyW` decides tininess from it by its exponent (`tinyA`), and
  `rebiasW` rounds it after a shift of the exponent by `∓24576` (`rndXA`,
  the rounding of every precision control), both integer code;
* the other operands (a zero, infinite, NaN or unsupported one, or a
  memory operand that is not normal) take the specification (`tinyRef`,
  `rebiasRef`), and so does a store of such a register (`storeTinyRef`);
  tininess at `emin - 1` takes the reference test `tinySlow`.

The masked results are the fast operations of `Fast/PC.lean` and
`Fast/Arith.lean`.
-/

namespace X86Float
namespace X87
namespace Fast

open IEEEFloat.Fast IEEEFloat.Ref

/-! ## Resolution with forced inputs -/

/-- `resolve` with the tininess and the bias-adjusted result as thunks. -/
@[inline] def resolveF {α : Type} (cw : BitVec 16) (sw : SW) (r : α × Status) (deWrites : Bool)
    (tiny : Unit → Bool) (rebias : Unit → Option (Bool → α × Status)) : Step α :=
  let m := masksOf cw
  let fl := r.2.flags
  let out (d : Option α) (raised : Flags) (c1 : Bool) : Step α := ⟨d, sw.raise cw raised c1, d.isSome⟩
  if fl.invalid && !m.invalid then out none { invalid := true } false
  else if fl.divByZero && !m.divByZero then out none { divByZero := true } false
  else if fl.denormal && !m.denormal then
    if deWrites then out (some r.1) { denormal := true } r.2.c1 else out none { denormal := true } false
  else if fl.overflow && !m.overflow then
    match rebias () with
    | some g =>
      let r' := g true
      out (some r'.1) ({ denormal := fl.denormal, overflow := true } ||| r'.2.flags) r'.2.c1
    | none => out none { overflow := true } false
  else if !m.underflow && tiny () then
    match rebias () with
    | some g =>
      let r' := g false
      out (some r'.1) ({ denormal := fl.denormal, underflow := true } ||| r'.2.flags) r'.2.c1
    | none => out none { underflow := true } false
  else out (some r.1) fl r.2.c1

theorem resolveF_eq {α : Type} (cw : BitVec 16) (sw : SW) (r : α × Status) (deWrites : Bool)
    (tiny : Bool) (rebias : Option (Bool → α × Status)) :
    resolveF cw sw r deWrites (fun _ => tiny) (fun _ => rebias) = resolve cw sw r deWrites tiny rebias := by
  unfold resolveF resolve
  simp only []
  cases (masksOf cw).underflow <;> cases tiny <;> rfl

/-- Bias-adjusted results with their values mapped. -/
@[inline] def mapR {α β : Type} (f : α → β) (o : Option (Bool → α × Status)) :
    Option (Bool → β × Status) :=
  o.map fun g ovf => (f (g ovf).1, (g ovf).2)

theorem resolve_map {α β : Type} (f : α → β) (cw : BitVec 16) (sw : SW) (r : α × Status)
    (deWrites tiny : Bool) (rebias : Option (Bool → α × Status)) :
    resolve cw sw (f r.1, r.2) deWrites tiny (mapR f rebias) =
      (resolve cw sw r deWrites tiny rebias).map f := by
  unfold resolve mapR Step.map
  simp only []
  split
  · rfl
  split
  · rfl
  split
  · split <;> rfl
  split
  · cases rebias <;> rfl
  split
  · cases rebias <;> rfl
  · rfl

/-! ## The rounding input of the exact result -/

/-- The rounding input of the exact result on two finite nonzero
registers; `none` otherwise (and when the checked division declines). -/
@[inline] def exInW (op : ArithOp) (x y : Ext) : Option (Bool × U128 × Int) :=
  match finW x, finW y with
  | some (s1, e1, m1, _), some (s2, e2, m2, _) => opInP op s1 e1 m1 s2 e2 m2
  | _, _ => none

section
variable {a b : Bits fmt} {s1 s2 : Bool} {e1 e2 : Nat} {m1 m2 : UInt64}

theorem FinOp.isFinite (h : FinOp a s1 e1 m1) : (decode a).isFinite = true := by
  obtain ⟨be, fr, hd, -⟩ := h.fin
  rw [hd]; rfl

private theorem addIn_fin (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2) :
    IsIn ((decode a).rat + (decode b).rat) (addInP s1 e1 m1 s2 e2 m2) :=
  addInP_spec (s1 := s1) (s2 := s2) (decode a) (decode b) ha.sig ha.qexp
    (by rw [decode_sign]; exact ha.sign)
    hb.sig hb.qexp (by rw [decode_sign]; exact hb.sign) ha.e1 hb.e1 ha.m1 hb.m1

private theorem subIn_fin (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2) :
    IsIn ((decode a).rat - (decode b).rat) (addInP s1 e1 m1 (!s2) e2 m2) := by
  obtain ⟨be2, fr2, hd2, -⟩ := hb.fin
  have hy0 := hd2 ▸ hb.sig
  have hyq0 := hd2 ▸ hb.qexp
  have hy : (Value.finite (!s2) be2 fr2 : Value fmt).sig = m2.toNat := hy0
  have hyq : (Value.finite (!s2) be2 fr2 : Value fmt).qexp = (e2 : Int) - 16446 := hyq0
  have hin := addInP_spec (s1 := s1) (s2 := !s2) (decode a) (Value.finite (!s2) be2 fr2) ha.sig ha.qexp
    (by rw [decode_sign]; exact ha.sign) hy hyq rfl ha.e1 hb.e1 ha.m1 hb.m1
  rw [rat_finite_not, ← Rat.sub_eq_add_neg] at hin
  rw [hd2]; exact hin

/-- **The rounding input of the exact result** of an arithmetic
instruction on finite nonzero operands. -/
theorem opInP_spec (op : ArithOp) (ha : FinOp a s1 e1 m1) (hb : FinOp b s2 e2 m2) (d1 d2 : Bool)
    (i : Bool × U128 × Int) (h : opInP op s1 e1 m1 s2 e2 m2 = some i) :
    ∃ q, arithExact op (some (a, d1)) (some (b, d2)) = some q ∧ IsIn q i := by
  have hza := ha.isZero
  have hzb := hb.isZero
  unfold arithExact
  simp only [ha.isFinite, hb.isFinite, Bool.and_self, ite_true]
  cases op <;> simp only [opInP, Option.some.injEq] at h
  · subst h; exact ⟨_, rfl, addIn_fin ha hb⟩
  · subst h; exact ⟨_, rfl, subIn_fin ha hb⟩
  · subst h; exact ⟨_, rfl, subIn_fin hb ha⟩
  · subst h; exact ⟨_, rfl, mulInP_spec ha hb⟩
  · simp only [hzb, Bool.false_eq_true, ite_false]; exact ⟨_, rfl, divInP_spec ha hb i h⟩
  · simp only [hza, Bool.false_eq_true, ite_false]; exact ⟨_, rfl, divInP_spec hb ha i h⟩

end

theorem exInW_spec (op : ArithOp) (x y : Ext) (i : Bool × U128 × Int) (h : exInW op x y = some i) :
    ∃ q, arithExact op (reg x.toBits) (reg y.toBits) = some q ∧ IsIn q i := by
  unfold exInW at h
  split at h
  · rename_i s1 e1 m1 d1 s2 e2 m2 d2 hx hy
    obtain ⟨a, ra, na⟩ := finW_spec x hx
    obtain ⟨b, rb, nb⟩ := finW_spec y hy
    rw [ra, rb]; exact opInP_spec op na nb d1 d2 i h
  · simp at h

/-! ## Tininess and the bias-adjusted result -/

/-- Is the exact result tiny, by the specification: the fallback. -/
@[noinline] def tinyRef (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : Operand) : Bool :=
  match arithExact op dst src with
  | some q => pcTiny pc rm q
  | none => false

/-- The bias-adjusted results by the specification: the fallback. -/
@[noinline] def rebiasRef (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : Operand) :
    Option (Bool → F80 × Status) :=
  (arithExact op dst src).map (rebiasResult pc rm)

/-- Is the exact result on two registers tiny at precision control `pc`? -/
@[inline] def tinyW (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Ext) (slow : Unit → Bool) :
    Bool :=
  match exInW op x y with
  | some (neg, c, j) => tinyA pc.fmt rm neg c j
  | none => slow ()

/-- The exponent shift of the bias adjustment. -/
@[inline] def rebiasShift (ovf : Bool) : Int := if ovf then -24576 else 24576

/-- The bias-adjusted results on two registers. -/
@[inline] def rebiasW (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Ext)
    (slow : Unit → Option (Bool → Ext × Status)) : Option (Bool → Ext × Status) :=
  match exInW op x y with
  | some (neg, c, j) =>
    if c.hi == 0 && c.lo == 0 then slow () else
    some fun ovf =>
      match rndXA pc rm neg c (j + rebiasShift ovf) with
      | some r => r
      | none => unsR
  | none => slow ()

/-- `rebiasRef` on words: the fallback. -/
@[noinline] def rebiasRefW (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : Operand) :
    Option (Bool → Ext × Status) :=
  mapR Ext.ofBits (rebiasRef op pc rm dst src)

private theorem tinyRef_some (op : ArithOp) (pc : Precision) (rm : RoundingMode) (dst src : Operand) (q : Rat)
    (h : arithExact op dst src = some q) : tinyRef op pc rm dst src = pcTiny pc rm q := by
  unfold tinyRef; rw [h]

theorem tinyW_eq (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Ext) (slow : Unit → Bool)
    (h : slow () = tinyRef op pc rm (reg x.toBits) (reg y.toBits)) : tinyW op pc rm x y slow = slow () := by
  unfold tinyW
  split
  · rename_i neg c j hi
    obtain ⟨q, hq, n, d, k, hd, hqv, hc, hbig⟩ := exInW_spec op x y _ hi
    rw [h, tinyRef_some op pc rm _ _ q hq, pcTiny_eq, hqv]
    exact tinyA_correct pc.fmt (pc_p_le pc).1 (pc_p_le pc).2 rm neg c j n d k hd hc hbig
  · rfl

private theorem rndXA_some (pc : Precision) (rm : RoundingMode) (neg : Bool) (c : U128) (j : Int)
    (hc : 0 < c.toNat) : ∃ r, rndXA pc rm neg c j = some r := by
  have hz : (c.hi == 0 && c.lo == 0) = false := by rw [U128.isZero_eq]; simp; lia
  cases pc <;> simp only [rndXA, rndXP, rndX] <;> split <;> simp [hz]

theorem rebiasW_eq (op : ArithOp) (pc : Precision) (rm : RoundingMode) (x y : Ext)
    (slow : Unit → Option (Bool → Ext × Status))
    (h : slow () = rebiasRefW op pc rm (reg x.toBits) (reg y.toBits)) :
    rebiasW op pc rm x y slow = slow () := by
  unfold rebiasW
  split
  · rename_i neg c j hi
    split
    · rfl
    rename_i hz
    have hc0 : 0 < c.toNat := by rw [U128.isZero_eq] at hz; simp at hz; lia
    obtain ⟨q, hq, n, d, k, hd, hqv, hc, hbig⟩ := exInW_spec op x y _ hi
    rw [h]; unfold rebiasRefW rebiasRef mapR; rw [hq]
    simp only [Option.map_some, Option.some.injEq]
    funext ovf
    obtain ⟨r, hr⟩ := rndXA_some pc rm neg c (j + rebiasShift ovf) hc0
    simp only at hr hc hbig hqv
    rw [hr]
    have hk : k + rebiasShift ovf - (j + rebiasShift ovf) = k - j := by lia
    have := rndXA_correct pc rm neg c (j + rebiasShift ovf) n d (k + rebiasShift ovf) hd
      (by rw [hk]; exact hc) (by rw [hk]; exact hbig) r hr
    rw [this, rebiasResult_eq, hqv, Rat.mul_assoc _ _ (2 ^ (if ovf = true then _ else _)),
      ← RatPow.two_zpow_add]
    have he : (if ovf = true then -(rebiasExp : Int) else (rebiasExp : Int)) = rebiasShift ovf := by
      unfold rebiasShift rebiasExp; cases ovf <;> rfl
    rw [he]; rfl
  · rfl

/-! ## Stores -/

/-- `storeTiny` by the specification: the fallback. -/
@[noinline] def storeTinyRef (dst : Format) (rm : RoundingMode) (x : Ext) : Bool :=
  X87.storeTiny dst rm x.toBits

/-- Is a store's operand nonzero, finite and tiny at `dst` (at most 64
bits): by `tinyA` on its exact value for a finite nonzero register. -/
@[inline] def storeTinyW (dst : Format) (rm : RoundingMode) (x : Ext) : Bool :=
  match finW x with
  | some (s, e, m, _) => tinyA dst rm s ⟨0, m⟩ ((e : Int) - 16446)
  | none => storeTinyRef dst rm x

/-- `storeTiny` on an operand. -/
def storeTinyOp (dst : Format) (rm : RoundingMode) (o : Operand) : Bool :=
  match o with
  | some (b, _) => (decode b).isFinite && decide ((decode b).rat ≠ 0) && isTiny dst rm (decode b).rat
  | none => false

/-- `storeTiny` through its operand; the kernel does not unfold the match on
`XBits.operand x` of a symbolic `x` (as `Ref.fstTo_fun`). -/
private theorem storeTiny_fun (dst : Format) (rm : RoundingMode) :
    X87.storeTiny dst rm = fun x => storeTinyOp dst rm (XBits.operand x) := by
  delta X87.storeTiny
  funext x
  generalize XBits.operand x = o
  cases o with
  | none => rfl
  | some p => obtain ⟨b, d⟩ := p; rfl

theorem storeTiny_of_reg {dst : Format} {rm : RoundingMode} {x : F80} {b : Bits fmt} {d : Bool}
    (h : reg x = some (b, d)) :
    X87.storeTiny dst rm x =
      ((decode b).isFinite && decide ((decode b).rat ≠ 0) && isTiny dst rm (decode b).rat) := by
  rw [congrFun (storeTiny_fun dst rm) x]
  rw [show XBits.operand x = reg x from rfl, h]
  rfl

theorem storeTinyW_eq_spec (dst : Format) (hp1 : 1 ≤ dst.p) (hp2 : dst.p ≤ 64) (rm : RoundingMode) (x : Ext) :
    storeTinyW dst rm x = X87.storeTiny dst rm x.toBits := by
  unfold storeTinyW
  split
  · rename_i s e m d hx
    obtain ⟨a, ra, na⟩ := finW_spec x hx
    have hc : (⟨0, m⟩ : U128).toNat = m.toNat := by rw [U128.toNat_mk]; simp
    have hv : (decode a).rat = Value.signRat s * ((m.toNat : Rat) / ((1 : Nat) : Rat)) * 2 ^ ((e : Int) - 16446) := by
      rw [signRat_div_one, rat_eq, na.sig, na.qexp, decode_sign, na.sign]
    rw [storeTiny_of_reg ra, na.isFinite, Bool.true_and, hv]
    exact tinyA_correct dst hp1 hp2 rm s _ _ m.toNat 1 ((e : Int) - 16446) Nat.one_pos
      (by rw [hc]; exact (rtoAt_one_zero _ _).symm) (Or.inr (exact_one_zero _ _))
  · rfl

/-! ## The instructions -/

section Exec
variable (env : Env)

private theorem execArith_spec (op : ArithOp) (dst src : Operand) :
    X87.execArith env op dst src = (env.ready?).map fun pc =>
      resolve env.cw env.sw (X87.arithPC op pc env.mode dst src) false
        (tinyRef op pc env.mode dst src) (rebiasRef op pc env.mode dst src) := by
  unfold X87.execArith
  congr 1

theorem resolve_map_none {α β : Type} (f : α → β) (cw : BitVec 16) (sw : SW) (r : α × Status)
    (deWrites tiny : Bool) :
    resolve cw sw (f r.1, r.2) deWrites tiny none = (resolve cw sw r deWrites tiny none).map f :=
  resolve_map f cw sw r deWrites tiny none

theorem resolve_lift (cw : BitVec 16) (sw : SW) (r : F80 × Status) (tiny : Bool)
    (rebias : Option (Bool → F80 × Status)) :
    resolve cw sw (Ext.lift r) false tiny (mapR Ext.ofBits rebias) =
      (resolve cw sw r false tiny rebias).map Ext.ofBits :=
  resolve_map Ext.ofBits cw sw r false tiny rebias

/-- A register form. -/
def execArithReg (op : ArithOp) (dst src : Ext) : Option (Step Ext) :=
  (env.ready?).map fun pc =>
    let rm := env.mode
    resolveF env.cw env.sw (Fast.arithRegPC op pc rm dst src) false
      (fun _ => tinyW op pc rm dst src (fun _ => tinyRef op pc rm (reg dst.toBits) (reg src.toBits)))
      (fun _ => rebiasW op pc rm dst src (fun _ => rebiasRefW op pc rm (reg dst.toBits) (reg src.toBits)))

theorem execArithReg_eq_spec (op : ArithOp) (dst src : Ext) :
    execArithReg env op dst src =
      (X87.execArithReg env op dst.toBits src.toBits).map (Step.map Ext.ofBits) := by
  unfold X87.execArithReg; rw [execArith_spec, Option.map_map]; unfold execArithReg
  congr 1; funext pc
  simp only [Function.comp]
  rw [tinyW_eq op pc env.mode dst src _ rfl, rebiasW_eq op pc env.mode dst src _ rfl,
    arithRegPC_eq_spec, resolveF_eq]
  exact resolve_lift _ _ _ _ _

/-- `op m32fp`. -/
def execArithM32 (op : ArithOp) (st0 : Ext) (m : F32) : Option (Step Ext) :=
  (env.ready?).map fun pc =>
    let rm := env.mode
    let be := bexp32W m
    resolveF env.cw env.sw (Fast.arithM32PC op pc rm st0 m) false
      (fun _ => if be != 0 && be != 255 then
          tinyW op pc rm st0 (Fast.fld32 m).1 (fun _ => tinyRef op pc rm (reg st0.toBits) (mem32 m.toBits))
        else tinyRef op pc rm (reg st0.toBits) (mem32 m.toBits))
      (fun _ => if be != 0 && be != 255 then
          rebiasW op pc rm st0 (Fast.fld32 m).1 (fun _ => rebiasRefW op pc rm (reg st0.toBits) (mem32 m.toBits))
        else rebiasRefW op pc rm (reg st0.toBits) (mem32 m.toBits))

theorem execArithM32_eq_spec (op : ArithOp) (st0 : Ext) (m : F32) :
    execArithM32 env op st0 m =
      (X87.execArithM32 env op st0.toBits m.toBits).map (Step.map Ext.ofBits) := by
  unfold X87.execArithM32; rw [execArith_spec, Option.map_map]; unfold execArithM32
  congr 1; funext pc
  have ht : (if (bexp32W m != 0 && bexp32W m != 255) = true then
      tinyW op pc env.mode st0 (Fast.fld32 m).1
        (fun _ => tinyRef op pc env.mode (reg st0.toBits) (mem32 m.toBits))
      else tinyRef op pc env.mode (reg st0.toBits) (mem32 m.toBits)) =
        tinyRef op pc env.mode (reg st0.toBits) (mem32 m.toBits) := by
    split
    · rename_i hc
      replace hc := bexp32W_ne m hc
      exact tinyW_eq _ _ _ _ _ _ (by rw [reg_fld32 m hc.1 hc.2])
    · rfl
  have hr : (if (bexp32W m != 0 && bexp32W m != 255) = true then
      rebiasW op pc env.mode st0 (Fast.fld32 m).1
        (fun _ => rebiasRefW op pc env.mode (reg st0.toBits) (mem32 m.toBits))
      else rebiasRefW op pc env.mode (reg st0.toBits) (mem32 m.toBits)) =
        rebiasRefW op pc env.mode (reg st0.toBits) (mem32 m.toBits) := by
    split
    · rename_i hc
      replace hc := bexp32W_ne m hc
      exact rebiasW_eq _ _ _ _ _ _ (by rw [reg_fld32 m hc.1 hc.2])
    · rfl
  simp only [Function.comp, ht, hr, arithM32PC_eq_spec, resolveF_eq]
  exact resolve_lift _ _ _ _ _

/-- `op m64fp`. -/
def execArithM64 (op : ArithOp) (st0 : Ext) (m : F64) : Option (Step Ext) :=
  (env.ready?).map fun pc =>
    let rm := env.mode
    let be := bexp64W m
    resolveF env.cw env.sw (Fast.arithM64PC op pc rm st0 m) false
      (fun _ => if be != 0 && be != 2047 then
          tinyW op pc rm st0 (Fast.fld64 m).1 (fun _ => tinyRef op pc rm (reg st0.toBits) (mem64 m.toBits))
        else tinyRef op pc rm (reg st0.toBits) (mem64 m.toBits))
      (fun _ => if be != 0 && be != 2047 then
          rebiasW op pc rm st0 (Fast.fld64 m).1 (fun _ => rebiasRefW op pc rm (reg st0.toBits) (mem64 m.toBits))
        else rebiasRefW op pc rm (reg st0.toBits) (mem64 m.toBits))

theorem execArithM64_eq_spec (op : ArithOp) (st0 : Ext) (m : F64) :
    execArithM64 env op st0 m =
      (X87.execArithM64 env op st0.toBits m.toBits).map (Step.map Ext.ofBits) := by
  unfold X87.execArithM64; rw [execArith_spec, Option.map_map]; unfold execArithM64
  congr 1; funext pc
  have ht : (if (bexp64W m != 0 && bexp64W m != 2047) = true then
      tinyW op pc env.mode st0 (Fast.fld64 m).1
        (fun _ => tinyRef op pc env.mode (reg st0.toBits) (mem64 m.toBits))
      else tinyRef op pc env.mode (reg st0.toBits) (mem64 m.toBits)) =
        tinyRef op pc env.mode (reg st0.toBits) (mem64 m.toBits) := by
    split
    · rename_i hc
      replace hc := bexp64W_ne m hc
      exact tinyW_eq _ _ _ _ _ _ (by rw [reg_fld64 m hc.1 hc.2])
    · rfl
  have hr : (if (bexp64W m != 0 && bexp64W m != 2047) = true then
      rebiasW op pc env.mode st0 (Fast.fld64 m).1
        (fun _ => rebiasRefW op pc env.mode (reg st0.toBits) (mem64 m.toBits))
      else rebiasRefW op pc env.mode (reg st0.toBits) (mem64 m.toBits)) =
        rebiasRefW op pc env.mode (reg st0.toBits) (mem64 m.toBits) := by
    split
    · rename_i hc
      replace hc := bexp64W_ne m hc
      exact rebiasW_eq _ _ _ _ _ _ (by rw [reg_fld64 m hc.1 hc.2])
    · rfl
  simp only [Function.comp, ht, hr, arithM64PC_eq_spec, resolveF_eq]
  exact resolve_lift _ _ _ _ _

/-- `fiop m16int`, `m32int`. -/
def execArithInt (op : ArithOp) (w : Nat) (st0 : Ext) (n : BitVec w) : Option (Step Ext) :=
  (env.ready?).map fun pc =>
    let rm := env.mode
    resolveF env.cw env.sw (Fast.arithIntPC op pc rm w st0 n) false
      (fun _ => tinyW op pc rm st0 (Fast.fild w n).1 (fun _ => tinyRef op pc rm (reg st0.toBits) (memInt w n)))
      (fun _ => rebiasW op pc rm st0 (Fast.fild w n).1
        (fun _ => rebiasRefW op pc rm (reg st0.toBits) (memInt w n)))

theorem execArithInt_eq_spec (op : ArithOp) (w : Nat) (st0 : Ext) (n : BitVec w) :
    execArithInt env op w st0 n =
      (X87.execArithInt env op w st0.toBits n).map (Step.map Ext.ofBits) := by
  unfold X87.execArithInt; rw [execArith_spec, Option.map_map]; unfold execArithInt
  congr 1; funext pc
  simp only [Function.comp]
  rw [tinyW_eq op pc env.mode st0 (Fast.fild w n).1
      (fun _ => tinyRef op pc env.mode (reg st0.toBits) (memInt w n)) (by simp only [reg_fild]),
    rebiasW_eq op pc env.mode st0 (Fast.fild w n).1
      (fun _ => rebiasRefW op pc env.mode (reg st0.toBits) (memInt w n)) (by simp only [reg_fild]),
    arithIntPC_eq_spec, resolveF_eq]
  exact resolve_lift _ _ _ _ _

/-- `fst`/`fstp m32fp`. -/
def execFst32 (x : Ext) : Option (Step F32) :=
  (env.ready?).map fun _ =>
    resolveF env.cw env.sw (Fast.fst32 env.mode x) false (fun _ => storeTinyW Format.binary32 env.mode x)
      (fun _ => none)

theorem execFst32_eq_spec (x : Ext) :
    execFst32 env x = (X87.execFst32 env x.toBits).map (Step.map F32.ofBits) := by
  unfold execFst32 X87.execFst32
  rw [Option.map_map]
  congr 1; funext pc
  rw [storeTinyW_eq_spec _ (by decide) (by decide), Fast.fst32_eq_ref, Ref.fst32_eq_spec, resolveF_eq,
    resolve_map_none, Function.comp_apply]

/-- `fst`/`fstp m64fp`. -/
def execFst64 (x : Ext) : Option (Step F64) :=
  (env.ready?).map fun _ =>
    resolveF env.cw env.sw (Fast.fst64 env.mode x) false (fun _ => storeTinyW Format.binary64 env.mode x)
      (fun _ => none)

theorem execFst64_eq_spec (x : Ext) :
    execFst64 env x = (X87.execFst64 env x.toBits).map (Step.map F64.ofBits) := by
  unfold execFst64 X87.execFst64
  rw [Option.map_map]
  congr 1; funext pc
  rw [storeTinyW_eq_spec _ (by decide) (by decide), Fast.fst64_eq_ref, Ref.fst64_eq_spec, resolveF_eq,
    resolve_map_none, Function.comp_apply]

/-- `storeTiny` at binary32 and binary64 by `storeTinyW`, else the specification. -/
def storeTiny (dst : Format) (rm : RoundingMode) (x : Ext) : Bool :=
  if dst == Format.binary32 || dst == Format.binary64 then storeTinyW dst rm x else storeTinyRef dst rm x

theorem storeTiny_eq_spec (dst : Format) (rm : RoundingMode) (x : Ext) :
    storeTiny dst rm x = X87.storeTiny dst rm x.toBits := by
  unfold storeTiny
  split
  · rename_i h
    have : dst = Format.binary32 ∨ dst = Format.binary64 := by simpa using h
    rcases this with rfl | rfl <;> exact storeTinyW_eq_spec _ (by decide) (by decide) rm x
  · rfl

end Exec

end Fast
end X87
end X86Float
