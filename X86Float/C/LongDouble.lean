/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C.Basic
public import X86Float.Fast.C
public import X86Float.Consumer.X87
public import IEEEFloat.Fast.Cmp

open IEEEFloat

@[expose] public section

/-!
# The C view of `long double` on x86-64

C's `long double` on x86-64 is the x87 80-bit format (`X87.F80`, a
`BitVec 80`; in memory it takes 16 bytes, of which bytes 10 to 15 are
padding).  The operations are those of `C.Double`, in the default
environment (control word `0x037F`: round to nearest, precision control
extended, every exception masked).

* **Each operation is the x87 instruction where one exists**: `+ - * /` are
  `fadd`, `fsub`, `fmul`, `fdiv` on registers (`X87.arithReg`), `sqrtl` is
  `fsqrt`, `-x` is `fchs`, `fabsl` is `fabs`, the comparisons are
  `fucomi`/`fcomi` (`X87.cmpPred`), `(float)` and `(double)` are
  `fstp m32fp`/`m64fp`, and back `fld m32fp`/`m64fp`, `(int32_t)` and
  `(int64_t)` from integers are `fild`, and the Annex F truncating
  conversions to `int32_t` and `int64_t` are `fisttp`.  The operations that
  read their operands' values are written as functions of
  `XBits.operand` (`liftBin`, `liftUn`, `liftTri`, `storeOp`,
  `toIntAnnexFOp`), the form proofs can use, and proved equal to the
  instructions (`add_eq_fadd`, `sub_eq_fsub`, `mul_eq_fmul`, `div_eq_fdiv`,
  `sqrt_eq_fsqrt`, `fma_eq_x87`, `toFloat_eq_fst32`, `toDouble_eq_fst64`,
  `toInt32AnnexF_eq_fisttp`, `toInt64AnnexF_eq_fisttp`).
* **The proved sequence where compilers use one**: `(long double)` of a
  `uint32_t` zero-extends and uses `fild m64int`, and of a `uint64_t` is
  `Consumer.u64ToF80With` (equal to `ofInt`, `u64ToF80With_eq`).
* **The specification otherwise**: `fmal` is `X87.fma` (C11 7.12.13.1
  requires one rounding; there is no instruction), `fminl`/`fmaxl` are the
  architecture-neutral `C.fmin`/`C.fmax` on the operands' values, the
  ordinary-C conversions to integers are the specification forms
  (`X87.toInt32?` …), the Annex F unsigned conversions are
  `C.toUIntAnnexF`, and the 128-bit conversions are `X87.ofInt128With`,
  `X87.ofUInt128With` and `X87.toInt128?`, `X87.toUInt128?`.

**Pseudo-denormals** are finite values: every operation reads one as its
value, the value of the canonical normal with biased exponent 1, as the
hardware does.  So `fpclassify` of a pseudo-denormal is `normal`.  The
sign-bit operations `-x`, `fabsl` and `copysignl` change only the sign bit,
of every encoding (IEEE 754-2019 §5.5.1), so they keep a pseudo-denormal.

**Unsupported encodings** (unnormals, pseudo-infinities, pseudo-NaNs) are
outside the C contract.  No operation on canonical values or
pseudo-denormals produces one (the computing operations return canonical
encodings, and `-x`, `fabsl` and `copysignl` keep the class).  On them the
functions return the hardware result: the instruction's result where the
operation is an instruction (the QNaN floating-point indefinite with
invalid for arithmetic, the destination's default NaN for `(float)` and
`(double)`, the integer indefinite for `fisttp`, unordered for the
comparisons), and on the same reading otherwise.  The classification
macros follow the comparisons: an unsupported encoding compares unordered
with itself, so `isnan` is true and `fpclassify` is `FP_NAN`, and it is
neither infinite nor finite.  `fminl`/`fmaxl` of an unsupported operand
give the indefinite, as the arithmetic instructions do.  Whether a C
implementation treats these encodings as trap representations (C11
6.2.6.1) is not decided here.

**Precision.** The default control word sets precision control to
extended, so the arithmetic rounds to the 64-bit significand of the
format.  Other control words are modelled by the `X87.exec…` functions
(`X86Float/X87/Exec.lean`).
-/

namespace X86Float
namespace C
namespace LongDouble

open X87

abbrev T := F80

/-- The value an operation reads from an operand: `XBits.operand` without
its denormal-operand mark; `none` for an unsupported encoding. -/
def value? (x : T) : Option (Bits X87.fmt) := x.operand.map Prod.fst

/-- Is the encoding one the C contract covers (not unsupported)? -/
def supported (x : T) : Bool := x.operand.isSome

/-! ## Arithmetic

Each operation is written as a function of the operands' values
(`XBits.operand`), and proved equal to the x87 instruction below
(`add_eq_fadd` and the others).  The kernel cannot evaluate an x87
instruction on a variable operand, so this form is the one proofs use. -/

/-- The x87 result of a binary operation on operand values, in the default
environment: `fadd`, `fsub`, `fmul`, `fdiv` under `x87Policy`, and the
architecture-neutral `fmin`/`fmax`. -/
def BinOp.eval87 : IEEEFloat.C.BinOp → Bits X87.fmt → Bits X87.fmt → Bits X87.fmt
  | .add, a, b => (IEEEFloat.Spec.add x87Policy X87.fmt .nearestEven a b).1
  | .sub, a, b => (IEEEFloat.Spec.sub x87Policy X87.fmt .nearestEven a b).1
  | .mul, a, b => (IEEEFloat.Spec.mul x87Policy X87.fmt .nearestEven a b).1
  | .div, a, b => (IEEEFloat.Spec.div x87Policy X87.fmt .nearestEven a b).1
  | .fmin, a, b => IEEEFloat.C.fmin a b
  | .fmax, a, b => IEEEFloat.C.fmax a b

/-- A binary operation on two operand values; the QNaN floating-point
indefinite if an operand is unsupported (as the arithmetic instructions
give). -/
def liftBin (g : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt) :
    Option (Bits X87.fmt × Bool) → Option (Bits X87.fmt × Bool) → T
  | some (a, _), some (b, _) => ofCanon (g a b)
  | none, _ => indefinite
  | some _, none => indefinite

/-- `a + b` (`fadd`, `add_eq_fadd`). -/
def add (a b : T) : T := liftBin (BinOp.eval87 .add) a.operand b.operand
/-- `a - b` (`fsub`). -/
def sub (a b : T) : T := liftBin (BinOp.eval87 .sub) a.operand b.operand
/-- `a * b` (`fmul`). -/
def mul (a b : T) : T := liftBin (BinOp.eval87 .mul) a.operand b.operand
/-- `a / b` (`fdiv`). -/
def div (a b : T) : T := liftBin (BinOp.eval87 .div) a.operand b.operand
/-- `fminl`: `C.fmin` on the operands' values. -/
def fmin (a b : T) : T := liftBin (BinOp.eval87 .fmin) a.operand b.operand
/-- `fmaxl`: `C.fmax` on the operands' values. -/
def fmax (a b : T) : T := liftBin (BinOp.eval87 .fmax) a.operand b.operand

/-- A unary operation on an operand value; the indefinite if it is
unsupported. -/
def liftUn (g : Bits X87.fmt → Bits X87.fmt) : Option (Bits X87.fmt × Bool) → T
  | some (a, _) => ofCanon (g a)
  | none => indefinite

/-- A ternary operation on three operand values. -/
def liftTri (g : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt → Bits X87.fmt) :
    Option (Bits X87.fmt × Bool) → Option (Bits X87.fmt × Bool) → Option (Bits X87.fmt × Bool) → T
  | some (a, _), some (b, _), some (c, _) => ofCanon (g a b c)
  | none, _, _ => indefinite
  | some _, none, _ => indefinite
  | some _, some _, none => indefinite

/-- `sqrtl` (`fsqrt`, `sqrt_eq_fsqrt`). -/
def sqrt (a : T) : T :=
  liftUn (fun b => (IEEEFloat.Spec.sqrt x87Policy X87.fmt .nearestEven b).1) a.operand

/-- `fmal`: the library's correctly rounded `X87.fma` (`fma_eq_x87`). -/
def fma (x y z : T) : T :=
  liftTri (fun a b c => (IEEEFloat.Spec.fma x87Policy X87.fmt .nearestEven a b c).1)
    x.operand y.operand z.operand

/-- `-a` (`fchs`). -/
def neg (a : T) : T := (fchs a).1
/-- `fabsl` (`fabs`). -/
def fabs (a : T) : T := (X87.fabs a).1

/-- `copysignl(x, y)`: `x` with the sign bit of `y`, on every encoding
(`C.copysign` on the `J`-dropped encodings, keeping `x`'s `J` bit). -/
def copysign (x y : T) : T := XBits.insertJ x.jbit (IEEEFloat.C.copysign x.dropJ y.dropJ)

/-! ## Classification -/

/-- `signbit`: the sign bit, of every encoding. -/
def signbit (a : T) : Bool := XBits.sign a

/-- The classification of an operand value; an unsupported encoding is
classified as the comparisons see it, a NaN. -/
def fpclassifyOp : Option (Bits X87.fmt × Bool) → FpCategory
  | some (a, _) => C.fpclassify a
  | none => .nan

def fpclassify (a : T) : FpCategory := fpclassifyOp a.operand
def isnan (a : T) : Bool := fpclassify a == .nan
def isinf (a : T) : Bool := fpclassify a == .infinite
def isfinite (a : T) : Bool := fpclassify a == .zero || fpclassify a == .subnormal ||
  fpclassify a == .normal

/-! ## Comparisons -/

/-- `==`, `!=`, `<`, `<=`, `>`, `>=` (IEEE predicates; `!=` is true for NaNs). -/
def eq (a b : T) : Bool := cmpPred .eq a b
def ne (a b : T) : Bool := !cmpPred .eq a b
def lt (a b : T) : Bool := cmpPred .lt a b
def le (a b : T) : Bool := cmpPred .le a b
def gt (a b : T) : Bool := cmpPred .lt b a
def ge (a b : T) : Bool := cmpPred .le b a

/-! ## Conversions between floating types -/

/-- A store to `dst` of an operand value, rounding to nearest; the
destination's default NaN for an unsupported encoding. -/
def storeOp (dst : Format) : Option (Bits X87.fmt × Bool) → Bits dst
  | some (b, _) => (IEEEFloat.Spec.convert x86Policy .nearestEven X87.fmt dst b).1
  | none => NaN.default dst

/-- `(float) x` (`fstp m32fp`, `toFloat_eq_fst32`). -/
def toFloat (a : T) : IEEEFloat.F32 := .ofBits (storeOp Format.binary32 a.operand)
/-- `(double) x` (`fstp m64fp`, `toDouble_eq_fst64`). -/
def toDouble (a : T) : IEEEFloat.F64 := .ofBits (storeOp Format.binary64 a.operand)
/-- `(long double) f` (`fld m32fp`): exact. -/
def ofFloat (a : IEEEFloat.F32) : T := (fld32 a.toBits).1
/-- `(long double) d` (`fld m64fp`): exact. -/
def ofDouble (a : IEEEFloat.F64) : T := (fld64 a.toBits).1

/-! ## Integer to `long double` -/

/-- `(long double) n` for `int32_t` (`fild m32int`): exact. -/
def ofInt32 (n : BitVec 32) : T := (fild 32 n).1
/-- `(long double) n` for `int64_t` (`fild m64int`): exact. -/
def ofInt64 (n : BitVec 64) : T := (fild 64 n).1
/-- `(long double) n` for `uint32_t`: zero-extended, then `fild m64int`. -/
def ofUInt32 (n : BitVec 32) : T := (fild 64 (n.zeroExtend 64)).1
/-- `(long double) n` for `uint64_t`: the sequence `Consumer.u64ToF80With`. -/
def ofUInt64 (n : BitVec 64) : T := (Consumer.u64ToF80With .nearestEven n).1
/-- `(long double) n` for `__int128`: rounded to nearest even
(`X87.ofInt128With`); every 128-bit integer is far below `LDBL_MAX`. -/
def ofInt128 (n : BitVec 128) : T := (X87.ofInt128With .nearestEven n).1
/-- `(long double) n` for `unsigned __int128`. -/
def ofUInt128 (n : BitVec 128) : T := (X87.ofUInt128With .nearestEven n).1

/-! ## `long double` to integer -/

/-- Ordinary C (6.3.1.4): truncation; `none` (undefined behaviour) for a
NaN, an infinity, an unsupported encoding or an out-of-range value. -/
def toInt32? (a : T) : Option Int32 := X87.toInt32? a
def toInt64? (a : T) : Option Int64 := X87.toInt64? a
def toUInt32? (a : T) : Option UInt32 := X87.toUInt32? a
def toUInt64? (a : T) : Option UInt64 := X87.toUInt64? a
/-- To `__int128` and `unsigned __int128`, as `BitVec 128`. -/
def toInt128? (a : T) : Option (BitVec 128) := X87.toInt128? a
def toUInt128? (a : T) : Option (BitVec 128) := X87.toUInt128? a

/-- Annex F (F.4) conversion to a `w`-bit signed integer, truncating
(`fisttp`, `toInt32AnnexF_eq_fisttp`): the integer indefinite with invalid
for a NaN, an infinity, an out-of-range value or an unsupported encoding. -/
def toIntAnnexFOp (w : Nat) : Option (Bits X87.fmt × Bool) → BitVec w × Flags
  | some (a, _) => IEEEFloat.Spec.toInt x87Policy X87.fmt .towardZero true w a
  | none => (X86Float.intIndefinite w, { invalid := true })

/-- Annex F (F.4) `(int32_t) x` (`fisttp m32int`). -/
def toInt32AnnexF (a : T) : BitVec 32 × Flags := toIntAnnexFOp 32 a.operand
/-- Annex F (F.4) `(int64_t) x` (`fisttp m64int`). -/
def toInt64AnnexF (a : T) : BitVec 64 × Flags := toIntAnnexFOp 64 a.operand

/-- Annex F (F.4) conversion to a `w`-bit unsigned integer
(`C.toUIntAnnexF` on the operand's value); an unsupported encoding raises
invalid with the unspecified value all ones. -/
def toUIntAnnexFOp (w : Nat) : Option (Bits X87.fmt × Bool) → BitVec w × Flags
  | some (a, _) => C.toUIntAnnexF w a
  | none => (BitVec.allOnes w, { invalid := true })

def toUInt32AnnexF (a : T) : BitVec 32 × Flags := toUIntAnnexFOp 32 a.operand
def toUInt64AnnexF (a : T) : BitVec 64 × Flags := toUIntAnnexFOp 64 a.operand

/-! ## The NaN relation -/

/-- Is the encoding a (canonical) NaN of the format? -/
def isNaNEnc (x : T) : Bool := x.isCanonical && Bits.isNaN x.dropJ

/-- Is the encoding unsupported? -/
def isUnsupported (x : T) : Bool := x.operand.isNone

/-- The payload-agnostic NaN relation on `long double`: bit-equal, or both
NaNs (whatever their signs, payloads and kinds), or both unsupported.  An
unsupported encoding is related to no other encoding. -/
def NaNRel (x y : T) : Prop :=
  x = y ∨ (isNaNEnc x = true ∧ isNaNEnc y = true) ∨
    (isUnsupported x = true ∧ isUnsupported y = true)

instance (x y : T) : Decidable (NaNRel x y) := inferInstanceAs (Decidable (_ ∨ _))

/-! ## The operations are the x87 instructions -/

private theorem liftBin_eq_arith2 (g : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt)
    (op : Bits X87.fmt → Bits X87.fmt → Bits X87.fmt × Flags) (ex : Rat → Rat → Rat)
    (hg : ∀ a b, g a b = (op a b).1) (o1 o2 : Option (Bits X87.fmt × Bool)) :
    liftBin g o1 o2 = (arith2 op ex o1 o2).1 := by
  rcases o1 with _ | ⟨a, da⟩
  · rfl
  rcases o2 with _ | ⟨b, db⟩
  · rfl
  rw [Consumer.arith2_some]
  show ofCanon (g a b) = ofCanon (op a b).1
  rw [hg]

theorem add_eq_fadd (x y : T) : add x y = (arithReg .add .nearestEven x y).1 := by
  rw [show arithReg .add .nearestEven x y =
    arith2 (IEEEFloat.Spec.add x87Policy X87.fmt .nearestEven) (· + ·) x.operand y.operand from rfl]
  exact liftBin_eq_arith2 _ _ _ (fun _ _ => rfl) _ _
theorem sub_eq_fsub (x y : T) : sub x y = (arithReg .sub .nearestEven x y).1 := by
  rw [show arithReg .sub .nearestEven x y =
    arith2 (IEEEFloat.Spec.sub x87Policy X87.fmt .nearestEven) (· - ·) x.operand y.operand from rfl]
  exact liftBin_eq_arith2 _ _ _ (fun _ _ => rfl) _ _
theorem mul_eq_fmul (x y : T) : mul x y = (arithReg .mul .nearestEven x y).1 := by
  rw [show arithReg .mul .nearestEven x y =
    arith2 (IEEEFloat.Spec.mul x87Policy X87.fmt .nearestEven) (· * ·) x.operand y.operand from rfl]
  exact liftBin_eq_arith2 _ _ _ (fun _ _ => rfl) _ _
theorem div_eq_fdiv (x y : T) : div x y = (arithReg .div .nearestEven x y).1 := by
  rw [show arithReg .div .nearestEven x y =
    arith2 (IEEEFloat.Spec.div x87Policy X87.fmt .nearestEven) (· / ·) x.operand y.operand from rfl]
  exact liftBin_eq_arith2 _ _ _ (fun _ _ => rfl) _ _

theorem sqrt_eq_fsqrt (x : T) : sqrt x = (fsqrt .nearestEven x).1 := by
  rw [show fsqrt .nearestEven x = X87.sqrt .nearestEven x.operand from rfl,
    show sqrt x = liftUn (fun b => (IEEEFloat.Spec.sqrt x87Policy X87.fmt .nearestEven b).1)
      x.operand from rfl]
  rcases x.operand with _ | ⟨a, da⟩ <;> rfl

/-- `X87.fma` as a function of the operands (its own match, so that the
kernel compares it with `X87.fma` structurally). -/
def fmaOp (rm : RoundingMode) (o1 o2 o3 : Operand) : F80 × Status :=
  X87.fma.match_1 (fun _ _ _ => F80 × Status) o1 o2 o3
    (fun a da b db c dc =>
      let r := IEEEFloat.Spec.fma x87Policy fmt rm a b c
      let fl := markDE (da || db || dc) [a, b, c] r.2
      let c1 := roundedUp ((decode a).rat * (decode b).rat + (decode c).rat) (decode r.1) fl
      (ofCanon r.1, { flags := fl, c1 := c1 }))
    (fun _ _ _ => unsupportedResult)

theorem fma_eq_fmaOp (rm : RoundingMode) (x y z : T) :
    X87.fma rm x y z = fmaOp rm (reg x) (reg y) (reg z) := rfl

theorem fma_eq_x87 (x y z : T) : fma x y z = (X87.fma .nearestEven x y z).1 := by
  rw [show fma x y z = liftTri (fun a b c => (IEEEFloat.Spec.fma x87Policy X87.fmt .nearestEven a b c).1)
      x.operand y.operand z.operand from rfl, fma_eq_fmaOp,
    show reg x = x.operand from rfl, show reg y = y.operand from rfl, show reg z = z.operand from rfl]
  rcases x.operand with _ | ⟨a, da⟩
  · rfl
  rcases y.operand with _ | ⟨b, db⟩
  · rfl
  rcases z.operand with _ | ⟨c, dc⟩ <;> rfl

theorem toFloat_eq_fst32 (x : T) : (toFloat x).toBits = (fst32 .nearestEven x).1 := by
  rw [show fst32 .nearestEven x = fstOp Format.binary32 .nearestEven x.operand from rfl,
    toFloat]
  erw [IEEEFloat.F32.toBits_ofBits]
  rcases x.operand with _ | ⟨a, da⟩
  · rfl
  · exact (convert_store_fst _ _ _ _).symm

theorem toDouble_eq_fst64 (x : T) : (toDouble x).toBits = (fst64 .nearestEven x).1 := by
  rw [show fst64 .nearestEven x = fstOp Format.binary64 .nearestEven x.operand from rfl,
    toDouble]
  erw [IEEEFloat.F64.toBits_ofBits]
  rcases x.operand with _ | ⟨a, da⟩
  · rfl
  · exact (convert_store_fst _ _ _ _).symm

private theorem toIntAnnexFOp_eq (w : Nat) (x : T) :
    toIntAnnexFOp w x.operand = ((fisttp w x).1, (fisttp w x).2.flags) := by
  rw [fisttp_eq, fist_eq_fistOp]
  rcases x.operand with _ | ⟨a, da⟩
  · rfl
  · exact Prod.ext rfl rfl

theorem toInt32AnnexF_eq_fisttp (x : T) :
    toInt32AnnexF x = ((fisttp 32 x).1, (fisttp 32 x).2.flags) := toIntAnnexFOp_eq 32 x
theorem toInt64AnnexF_eq_fisttp (x : T) :
    toInt64AnnexF x = ((fisttp 64 x).1, (fisttp 64 x).2.flags) := toIntAnnexFOp_eq 64 x

/-! ## The compiled operations

The arithmetic and the stores above are written over the specification;
these `@[csimp]` hooks compile them as the x87 instructions they equal,
whose own hooks (visible here through `X86Float.X87.Env`) run the fast
kernels. -/

/-- The value of a result (`.1`, behind a definition, so that the kernel
compares the compiled forms below without evaluating the operation). -/
def valOf {α : Type} (p : α × Status) : α := p.1
/-- The value and flags of a result. -/
def valFlags {α : Type} (p : α × Status) : α × Flags := (p.1, p.2.flags)

theorem valOf_eq {α : Type} (p : α × Status) : valOf p = p.1 := rfl
theorem valFlags_eq {α : Type} (p : α × Status) : valFlags p = (p.1, p.2.flags) := rfl

def addFast (x y : T) : T := valOf (arithReg .add .nearestEven x y)
def subFast (x y : T) : T := valOf (arithReg .sub .nearestEven x y)
def mulFast (x y : T) : T := valOf (arithReg .mul .nearestEven x y)
def divFast (x y : T) : T := valOf (arithReg .div .nearestEven x y)
def sqrtFast (x : T) : T := valOf (fsqrt .nearestEven x)
def fmaFast (x y z : T) : T := valOf (X87.fma .nearestEven x y z)
def toFloatFast (x : T) : IEEEFloat.F32 := .ofBits (valOf (fst32 .nearestEven x))
def toDoubleFast (x : T) : IEEEFloat.F64 := .ofBits (valOf (fst64 .nearestEven x))
def toInt32AnnexFFast (x : T) : BitVec 32 × Flags := valFlags (fisttp 32 x)
def toInt64AnnexFFast (x : T) : BitVec 64 × Flags := valFlags (fisttp 64 x)

@[csimp] theorem add_eq_addFast : @add = @addFast := funext fun x => funext fun y => by
  rw [add_eq_fadd, show addFast x y = valOf (arithReg .add .nearestEven x y) from rfl, valOf_eq]
@[csimp] theorem sub_eq_subFast : @sub = @subFast := funext fun x => funext fun y => by
  rw [sub_eq_fsub, show subFast x y = valOf (arithReg .sub .nearestEven x y) from rfl, valOf_eq]
@[csimp] theorem mul_eq_mulFast : @mul = @mulFast := funext fun x => funext fun y => by
  rw [mul_eq_fmul, show mulFast x y = valOf (arithReg .mul .nearestEven x y) from rfl, valOf_eq]
@[csimp] theorem div_eq_divFast : @div = @divFast := funext fun x => funext fun y => by
  rw [div_eq_fdiv, show divFast x y = valOf (arithReg .div .nearestEven x y) from rfl, valOf_eq]
@[csimp] theorem sqrt_eq_sqrtFast : @sqrt = @sqrtFast := funext fun x => by
  rw [sqrt_eq_fsqrt, show sqrtFast x = valOf (fsqrt .nearestEven x) from rfl, valOf_eq]
@[csimp] theorem fma_eq_fmaFast : @fma = @fmaFast := funext fun x => funext fun y => funext fun z => by
  rw [fma_eq_x87, show fmaFast x y z = valOf (X87.fma .nearestEven x y z) from rfl, valOf_eq]
@[csimp] theorem toFloat_eq_toFloatFast : @toFloat = @toFloatFast := funext fun x => by
  apply IEEEFloat.F32.ext
  rw [toFloat_eq_fst32, toFloatFast, IEEEFloat.F32.toBits_ofBits, valOf_eq]
@[csimp] theorem toDouble_eq_toDoubleFast : @toDouble = @toDoubleFast := funext fun x => by
  apply IEEEFloat.F64.ext
  rw [toDouble_eq_fst64, toDoubleFast, IEEEFloat.F64.toBits_ofBits, valOf_eq]
@[csimp] theorem toInt32AnnexF_eq_fast : @toInt32AnnexF = @toInt32AnnexFFast := funext fun x => by
  rw [toInt32AnnexF_eq_fisttp, show toInt32AnnexFFast x = valFlags (fisttp 32 x) from rfl, valFlags_eq]
@[csimp] theorem toInt64AnnexF_eq_fast : @toInt64AnnexF = @toInt64AnnexFFast := funext fun x => by
  rw [toInt64AnnexF_eq_fisttp, show toInt64AnnexFFast x = valFlags (fisttp 64 x) from rfl, valFlags_eq]

/-! ## The unsigned Annex F conversions and `fminl`/`fmaxl`, compiled

`C.toUIntAnnexF` and `C.fmin`/`C.fmax` have no instruction; these hooks
compile them as integer kernels on the words (the conversion) and on the
encodings' sign-magnitude keys (the comparison in `fminl`/`fmaxl`). -/

section
open X87.Fast IEEEFloat.Fast

/-- `C.toUIntAnnexF` of a supported finite operand `(-1)^neg · lo · 2^q`. -/
def toUIntAnnexFFin (w : Nat) (neg : Bool) (lo : UInt64) (q : Int) : BitVec w × Flags :=
  if lo == 0 then (BitVec.ofNat w 0, {})
  else match toIntMag .towardZero neg lo q with
    | none => (BitVec.allOnes w, { invalid := true })
    | some (t, inex, _) =>
      if t ≤ toIntLim false w neg then (BitVec.ofNat w t.toNat, { precision := inex })
      else (BitVec.allOnes w, { invalid := true })

/-- `toUIntAnnexFOp w x.operand` on the words, for `1 ≤ w ≤ 64`. -/
@[inline] def toUIntAnnexFWord (w : Nat) (x : T) : BitVec w × Flags :=
  let hi := hiOf x
  let lo := loOf x
  let be := beU hi
  if be != 0 && !jU lo then (BitVec.allOnes w, { invalid := true })
  else if be == 0x7FFF then (BitVec.allOnes w, { invalid := true })
  else toUIntAnnexFFin w (sgnU hi) lo (((max be.toNat 1 : Nat) : Int) - 16446)

theorem precision_isIntI (v : Value X87.fmt) :
    ((((IEEEFloat.Ref.roundIntI X87.fmt .towardZero v : Int) : Rat)) != v.rat) =
      !IEEEFloat.Ref.isIntI X87.fmt v := by
  have := IEEEFloat.Ref.isIntI_iff X87.fmt .towardZero v
  cases h : IEEEFloat.Ref.isIntI X87.fmt v <;> simp_all

theorem toUIntAnnexFFin_eq (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (b : Bits X87.fmt)
    (s : Bool) (be fr : Nat) (lo : UInt64) (q : Int) (hd : decode b = .finite s be fr)
    (hsig : (Value.finite s be fr : Value X87.fmt).sig = lo.toNat)
    (hq : (Value.finite s be fr : Value X87.fmt).qexp = q) :
    toUIntAnnexFFin w s lo q = C.toUIntAnnexF w b := by
  unfold C.toUIntAnnexF
  rw [← Spec.toIntRound?_towardZero, ← IEEEFloat.Ref.toIntRoundI?_eq]
  unfold IEEEFloat.Ref.toIntRoundI?
  rw [hd]
  simp only
  have hP := precision_isIntI (Value.finite s be fr)
  rw [X87.Fast.roundIntI_fin, isIntI_fin, hsig, hq] at hP
  rw [X87.Fast.roundIntI_fin, hsig, hq]
  have hlim := toIntLim_toNat false w s h1 h2
  have hrg := toInt_range_iff false w s
  simp only [Bool.cond_false, Bool.false_eq_true, ite_false] at hrg hlim
  unfold toUIntAnnexFFin
  by_cases h0 : lo.toNat = 0
  · rw [ite_eq_left (by rw [beq_zero, h0]; rfl), h0, magRef_zero]
    have hin := (hrg 0 h1).2 (Nat.zero_le _)
    have e0 : (if s then -((0 : Nat) : Int) else ((0 : Nat) : Int)) = 0 := by cases s <;> rfl
    rw [h0, magRef_zero, e0] at hP
    rw [e0] at hin ⊢
    rw [ite_eq_left hin]
    simp only
    rw [hP]
    have hz : (IEEEFloat.Ref.scale 0 1 q).1 % (IEEEFloat.Ref.scale 0 1 q).2 = 0 := by unfold IEEEFloat.Ref.scale; split <;> simp
    simp only [hz, beq_self_eq_true, Bool.not_true]
    rfl
  rw [ite_eq_right (by rw [beq_zero]; simpa using h0)]
  have hspec := toIntMag_spec .towardZero s lo q (Nat.pos_of_ne_zero h0)
  revert hspec
  cases toIntMag .towardZero s lo q with
  | none =>
    intro hspec
    simp only at hspec
    simp only
    rw [ite_eq_right]
    rw [hrg _ h1]
    have : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
    cases s <;> simp <;> lia
  | some r =>
    obtain ⟨t, inex, up⟩ := r
    intro hspec
    obtain ⟨ht, hinex, -⟩ := hspec
    simp only
    simp only [UInt64.le_iff_toNat_le]
    rw [hlim, ht]
    by_cases hin : magRef .towardZero s lo.toNat q ≤ (if s then 0 else 2 ^ w - 1)
    · rw [ite_eq_left hin, ite_eq_left ((hrg _ h1).2 hin)]
      have hinex' : (!((IEEEFloat.Ref.scale lo.toNat 1 q).1 % (IEEEFloat.Ref.scale lo.toNat 1 q).2 == 0)) = inex := by
        rw [hinex]; rfl
      simp only
      rw [hP, hinex']
      cases s <;> simp at hin ⊢ <;> simp [hin]
    · rw [ite_eq_right hin, ite_eq_right (fun h => hin ((hrg _ h1).1 h))]

theorem toUIntAnnexFOp_none (w : Nat) :
    toUIntAnnexFOp w none = (BitVec.allOnes w, { invalid := true }) := rfl
theorem toUIntAnnexFOp_some (w : Nat) (a : Bits X87.fmt) (d : Bool) :
    toUIntAnnexFOp w (some (a, d)) = C.toUIntAnnexF w a := rfl

/-- `C.toUIntAnnexF` of an infinity or a NaN (stated for every format, where
the kernel need not evaluate the decoding). -/
theorem toUIntAnnexF_of_decode {f : Format} (w : Nat) (b : Bits f) (v : Value f)
    (hv : decode b = v) (hnf : v.isFinite = false) :
    C.toUIntAnnexF w b = (BitVec.allOnes w, { invalid := true }) := by
  unfold C.toUIntAnnexF Spec.toInt?
  rw [hv]
  cases v with
  | finite => simp [Value.isFinite] at hnf
  | inf => rfl
  | nan => rfl

theorem toUIntAnnexFWord_eq (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (x : T) :
    toUIntAnnexFWord w x = toUIntAnnexFOp w x.operand := by
  unfold toUIntAnnexFWord
  simp only
  by_cases hu : unsupported x
  · rw [ite_eq_left ((unsupported_iff x).2 hu), operand_none x hu, toUIntAnnexFOp_none]
  rw [ite_eq_right (fun h => hu ((unsupported_iff x).1 h)), operand_some x hu, toUIntAnnexFOp_some]
  by_cases hmx : x.dropJ.bexp = 32767
  · rw [ite_eq_left (by rw [beU_beq, hmx]; rfl), opBits_max x hmx]
    have hv := decode_dropJ x
    rw [ite_eq_left hmx] at hv
    rw [toUIntAnnexF_of_decode w _ _ hv (by split <;> rfl)]
  rw [ite_eq_right (by rw [beU_beq]; simpa using hmx)]
  have hdec := decode_opBits_finite x hu hmx
  have hsig := sig_opBits x hu hmx
  have hq := qexp_opBits x hu hmx
  rw [hdec] at hsig hq
  rw [beU_toNat, sgnU_eq]
  exact toUIntAnnexFFin_eq w h1 h2 (opBits x) _ _ _ _ _ hdec hsig hq

def toUInt32AnnexFFast (x : T) : BitVec 32 × Flags := toUIntAnnexFWord 32 x
def toUInt64AnnexFFast (x : T) : BitVec 64 × Flags := toUIntAnnexFWord 64 x

@[csimp] theorem toUInt32AnnexF_eq_fast : @toUInt32AnnexF = @toUInt32AnnexFFast := funext fun x =>
  (toUIntAnnexFWord_eq 32 (by decide) (by decide) x).symm
@[csimp] theorem toUInt64AnnexF_eq_fast : @toUInt64AnnexF = @toUInt64AnnexFFast := funext fun x =>
  (toUIntAnnexFWord_eq 64 (by decide) (by decide) x).symm

/-- `C.fmin` with the comparison on the encodings' keys. -/
@[inline] def fminKey (a b : Bits X87.fmt) : Bits X87.fmt :=
  if a.isNaN && b.isNaN then Bits.quiet a
  else if a.isNaN then b
  else if b.isNaN then a
  else if a.isZero && b.isZero then a ||| b
  else if IEEEFloat.Fast.cmpKeyB a b == .gt then b else a

/-- `C.fmax` with the comparison on the encodings' keys. -/
@[inline] def fmaxKey (a b : Bits X87.fmt) : Bits X87.fmt :=
  if a.isNaN && b.isNaN then Bits.quiet a
  else if a.isNaN then b
  else if b.isNaN then a
  else if a.isZero && b.isZero then a &&& b
  else if IEEEFloat.Fast.cmpKeyB a b == .lt then b else a

theorem fminKey_eq : fminKey = IEEEFloat.C.fmin := by
  funext a b
  unfold fminKey IEEEFloat.C.fmin
  rw [IEEEFloat.Fast.cmpKeyB_eq (by decide), IEEEFloat.Ref.cmp_eq_spec]

theorem fmaxKey_eq : fmaxKey = IEEEFloat.C.fmax := by
  funext a b
  unfold fmaxKey IEEEFloat.C.fmax
  rw [IEEEFloat.Fast.cmpKeyB_eq (by decide), IEEEFloat.Ref.cmp_eq_spec]

/-- `fmin` with the key comparison, for operands that are not two normals. -/
def fminKeyed (x y : T) : T := liftBin fminKey x.operand y.operand
/-- `fmax` with the key comparison, for operands that are not two normals. -/
def fmaxKeyed (x y : T) : T := liftBin fmaxKey x.operand y.operand

theorem fmin_eq_keyed (x y : T) : fmin x y = fminKeyed x y := by
  unfold fmin fminKeyed
  rw [fminKey_eq]; rfl

theorem fmax_eq_keyed (x y : T) : fmax x y = fmaxKeyed x y := by
  unfold fmax fmaxKeyed
  rw [fmaxKey_eq]; rfl

/-- A register `normW` reads as normal is canonical. -/
theorem normW_isCanonical (x : T) {s : Bool} {e : Nat} {m : UInt64}
    (h : normW x = some (s, e, m)) : x.isCanonical = true := by
  unfold normW at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨h0, -⟩, hj⟩ := hc
    have hb := beU_toNat x
    have h0' : x.dropJ.bexp ≠ 0 := by
      intro h'; apply h0; apply UInt16.toNat_inj.1; rw [hb, h']; rfl
    rw [XBits.isCanonical_iff_jbit, ← jU_eq, hj]
    unfold XBits.bexp
    simp [h0']
  · simp at h

/-- `fminl` on two normal registers: the comparison of their fields, the
result one of the two words.  Any other pair takes `fminKeyed`. -/
def fminFast (x y : T) : T :=
  match normW x, normW y with
  | some (s1, e1, m1), some (s2, e2, m2) => if X87.Fast.cmpW s1 e1 m1 s2 e2 m2 == .gt then y else x
  | _, _ => fminKeyed x y

/-- `fmaxl` on two normal registers, as `fminFast`. -/
def fmaxFast (x y : T) : T :=
  match normW x, normW y with
  | some (s1, e1, m1), some (s2, e2, m2) => if X87.Fast.cmpW s1 e1 m1 s2 e2 m2 == .lt then y else x
  | _, _ => fmaxKeyed x y

@[csimp] theorem fmin_eq_fminFast : @fmin = @fminFast := by
  funext x y
  rw [fmin_eq_keyed]
  unfold fminFast
  split
  · rename_i s1 e1 m1 s2 e2 m2 hx hy
    obtain ⟨rx, nx⟩ := normW_spec x hx
    obtain ⟨ry, ny⟩ := normW_spec y hy
    show liftBin fminKey (reg x) (reg y) = _
    rw [rx, ry]
    simp only [liftBin]
    rw [fminKey_eq]
    unfold IEEEFloat.C.fmin
    simp only [nx.isNaN, ny.isNaN, Bits.isZero, nx.isZero, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ite_false]
    rw [X87.Fast.cmp_norm nx ny]
    split
    · exact XBits.ofCanon_dropJ_of_isCanonical (normW_isCanonical y hy)
    · exact XBits.ofCanon_dropJ_of_isCanonical (normW_isCanonical x hx)
  · rfl

@[csimp] theorem fmax_eq_fmaxFast : @fmax = @fmaxFast := by
  funext x y
  rw [fmax_eq_keyed]
  unfold fmaxFast
  split
  · rename_i s1 e1 m1 s2 e2 m2 hx hy
    obtain ⟨rx, nx⟩ := normW_spec x hx
    obtain ⟨ry, ny⟩ := normW_spec y hy
    show liftBin fmaxKey (reg x) (reg y) = _
    rw [rx, ry]
    simp only [liftBin]
    rw [fmaxKey_eq]
    unfold IEEEFloat.C.fmax
    simp only [nx.isNaN, ny.isNaN, Bits.isZero, nx.isZero, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ite_false]
    rw [X87.Fast.cmp_norm nx ny]
    split
    · exact XBits.ofCanon_dropJ_of_isCanonical (normW_isCanonical y hy)
    · exact XBits.ofCanon_dropJ_of_isCanonical (normW_isCanonical x hx)
  · rfl

end

end LongDouble
end C
end X86Float
