/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import VersoManual
import X86Float
import AArch64Float

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0
set_option linter.verso.markup.emph false

#doc (Manual) "Floating point, bit for bit, on x86 and Arm" =>
%%%
authors := ["Kim Morrison"]
shortTitle := "lean-hardware-float"
%%%

An x86 or Arm floating point instruction produces a
bit pattern and updates the sticky flags, or traps on an unmasked exception.
The results depend only on its inputs, the
control register and the initial values of the sticky flags. IEEE 754 leaves a few choices
to the implementation. x86 and Arm make them differently, so the same C
program can produce different bits on the two.

[lean-hardware-float](https://github.com/kim-em/lean-hardware-float) is a bit-exact
Lean 4 specification of IEEE 754 binary floating point on both architectures. On x86-64 it
models the scalar SSE, SSE2 and FMA3 instructions for arithmetic, square
root, min and max, comparison and conversion, with MXCSR. On AArch64 it
models the same groups of A64 scalar instructions, with FPCR and FPSR.
Estimates and round-to-integral are out of scope on both. The library specifies result
bits, NaN payloads, zero signs and the flags each instruction raises. It
also covers C's `long double` on both: the x87 80-bit format under the
x86-64 System V ABI, and binary128 on AArch64 Linux.

# Structure of the library
%%%
tag := "layers"
%%%

Arithmetic is defined once, over {name}`Rat`. Each architecture supplies a
{name IEEEFloat.Policy}`Policy` with its NaN rules, its tininess rule and its flushing rules, among
other choices. A few operations, such as min and max, are written
separately for each architecture. Each architecture also has a reference
implementation in integer arithmetic, proved equal to the specification.
Proved `@[csimp]` lemmas make the compiled API run faster code. `#eval` and
compiled programs are quick, and proofs still see the specification.

Above these sit two more layers. One defines C's `double` and `float`
operations on each architecture and proves that their results are ones C11
Annex F permits. The other proves that the instruction sequences compilers
emit for them, like `fabs` as an `andpd` with a mask on x86, compute the same
results.

```
                  IEEEFloat  (architecture-neutral core)
  formats, encodings, rounding over Rat (tininess before or after),
  generic operations over a Policy, literals and printing, theory,
  the target-independent C contract (IEEEFloat.C.*Permitted)
                /                                  \
  X86Float  (x86Policy)              AArch64Float  (aarch64Policy env)
  SSE/FMA3, MXCSR,                   A64 FP, FPCR/FPSR, traps,
  x87 80-bit, control word           binary128 long double
  Ref, Fast + @[csimp]               Ref, Fast + @[csimp]
                |                                  |
  X86Float.C  (Annex F view)         AArch64Float.C  (Annex F view)
  permitted-result theorems          permitted-result theorems
                |                                  |
  X86Float.Consumer                  AArch64Float.Consumer
  instruction sequences              scvtf/fcvtzs/fminnm
    = C operations                     = C operations
```

Values are bit patterns. On both architectures a double is an
{name}`IEEEFloat.F64` and a float an {name}`IEEEFloat.F32`, structures
around the bits as a `UInt64` or `UInt32`, written `⟨0x3FF0000000000000⟩`.
binary16 and bfloat16 values are {name}`IEEEFloat.F16` and
{name}`IEEEFloat.BF16`, around a `UInt16`. An x87 `long double` is an
{name}`X86Float.X87.Ext`, a `UInt64` significand and a `UInt16` sign and
exponent, and a binary128 `long double` is an {name}`IEEEFloat.F128`, two
`UInt64` halves.
The flags are IEEE 754's five plus a sixth, {name IEEEFloat.Flags.denormal}`denormal`. x86
calls inexact {name IEEEFloat.Flags.precision}`precision`. On A64 the five are `IOC DZC OFC UFC IXC`. The
sixth flag is x86 `DE` or A64 `IDC`, and the two are raised by different
rules. The A64 model fixes `FPCR.AH = FIZ = NEP = 0`. It describes a
trapping instruction by the set of outcomes it may have.

Each operation comes in up to three forms. {name X86Float.F64.add}`F64.add`
runs in the default environment, round to nearest even with exceptions
masked, and returns the result alone. {name X86Float.F64.addWith}`F64.addWith`
takes a rounding mode and returns the result with the flags it raised.
{name X86Float.F64.addEnv}`F64.addEnv` takes the whole control register,
MXCSR on x86 or FPCR on A64, and returns an outcome, which may be a trap.

# Worked examples
%%%
tag := "differences"
%%%

The first four examples are cases where x86 and A64 disagree, evaluated
with both specifications. The last is an A64 conversion.

*Zero divided by zero.* Both raise invalid and return the default NaN. The
default NaN is negative on x86 and positive on A64.

```lean (name := out1)
#eval X86Float.F64.divWith .nearestEven ⟨0⟩ ⟨0⟩
#eval AArch64Float.F64.divWith .nearestEven ⟨0⟩ ⟨0⟩
```
```leanOutput out1
(IEEEFloat.F64.ofBits 0xfff8000000000000#64,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out1
(IEEEFloat.F64.ofBits 0x7ff8000000000000#64,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard X86Float.F64.div ⟨0⟩ ⟨0⟩ == ⟨0xFFF8000000000000⟩
#guard AArch64Float.F64.div ⟨0⟩ ⟨0⟩ == ⟨0x7FF8000000000000⟩
#guard X86Float.F64.divWith .nearestEven ⟨0⟩ ⟨0⟩ ==
  (⟨0xFFF8000000000000⟩, { invalid := true })
#guard AArch64Float.F64.divWith .nearestEven ⟨0⟩ ⟨0⟩ ==
  (⟨0x7FF8000000000000⟩, { invalid := true })
```

*Casting a NaN to `int`.* Under Annex F, x86 `cvttsd2si` returns the
"integer indefinite" value `INT_MIN`, here an {name}`Int32`. A64 `fcvtzs`
saturates a NaN to 0. Both raise invalid.

```lean (name := out2)
#eval X86Float.C.Double.toInt32AnnexF ⟨0x7FF8000000000000⟩
#eval AArch64Float.C.Double.toInt32AnnexF ⟨0x7FF8000000000000⟩
```
```leanOutput out2
(-2147483648,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out2
(0,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard X86Float.C.Double.toInt32AnnexF ⟨0x7FF8000000000000⟩ ==
  (Int32.minValue, { invalid := true })
#guard AArch64Float.C.Double.toInt32AnnexF ⟨0x7FF8000000000000⟩ ==
  (0, { invalid := true })
```

*`fma(0, ∞, qNaN)`.* On x86 the result is the quiet NaN addend with its
payload kept, and invalid is not raised. This follows the Intel SDM, Vol. 1
Table 14-17, and the AMD EPYC 9R14 agrees. A64 raises invalid and returns its default
NaN, so the payload is lost. I picked the addend `0x7FF8000000000001`
because `0x7FF8000000000000` is the A64 default NaN. With that addend the
result bits would coincide, and only the flags would differ. On x86,
`fma x y z` is `x*y + z`. On A64, `madd n m a` is `a + n*m`.

```lean (name := out3)
#eval X86Float.F64.fmaWith .nearestEven
  ⟨0⟩ ⟨0x7FF0000000000000⟩ ⟨0x7FF8000000000001⟩
#eval AArch64Float.F64.maddWith .nearestEven
  ⟨0⟩ ⟨0x7FF0000000000000⟩ ⟨0x7FF8000000000001⟩
```
```leanOutput out3
(IEEEFloat.F64.ofBits 0x7ff8000000000001#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out3
(IEEEFloat.F64.ofBits 0x7ff8000000000000#64,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard X86Float.F64.fmaWith .nearestEven
  ⟨0⟩ ⟨0x7FF0000000000000⟩ ⟨0x7FF8000000000001⟩ ==
    (⟨0x7FF8000000000001⟩, {})
#guard AArch64Float.F64.maddWith .nearestEven
  ⟨0⟩ ⟨0x7FF0000000000000⟩ ⟨0x7FF8000000000001⟩ ==
    (⟨0x7FF8000000000000⟩, { invalid := true })
```

*Tininess, before or after rounding.* Convert the double $`2^{-126} - 2^{-152}`
(`0x380FFFFFF8000000`) to single precision. It rounds up to the smallest
normal, $`2^{-126}` (`0x00800000`). x86 detects tininess _after_ rounding, so the
result isn't tiny and only inexact is raised. A64 detects tininess _before_
rounding, so it raises underflow as well. This is the hardware check quoted
in §2 and §18 of `docs/SPEC.md`.

```lean (name := out4)
#eval X86Float.F64.toF32With .nearestEven ⟨0x380FFFFFF8000000⟩
#eval AArch64Float.F64.toF32With .nearestEven ⟨0x380FFFFFF8000000⟩
```
```leanOutput out4
(IEEEFloat.F32.ofBits 0x00800000#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
```
```leanOutput out4
(IEEEFloat.F32.ofBits 0x00800000#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := true, precision := true })
```
```lean -show
#guard X86Float.F64.toF32With .nearestEven ⟨0x380FFFFFF8000000⟩ ==
  (⟨0x00800000⟩, { precision := true })
#guard AArch64Float.F64.toF32With .nearestEven ⟨0x380FFFFFF8000000⟩ ==
  (⟨0x00800000⟩, { underflow := true, precision := true })
```

*bfloat16 on Arm.* `bfcvt` converts a single to bfloat16. It uses the
rounding mode, `FZ` and `DN` from the FPCR. It ignores `FZ16` and `AHP`,
which only control half precision. The single subnormal $`2^{-133}`
(`0x00010000`) converts exactly to the bfloat16 subnormal `0x0001`. Setting
`FZ16` and `AHP` doesn't change the result. With `FZ` set, the input is
flushed to zero and input denormal is raised. `AArch64Float/Theory/BFCvt.lean`
proves these facts for all inputs. See §20 of `docs/SPEC.md`.

```lean (name := outBF)
#eval AArch64Float.F32.toBF16Env { fz16 := true, ahp := true } ⟨0x00010000⟩
#eval AArch64Float.F32.toBF16Env { fz := true } ⟨0x00010000⟩
```
```leanOutput outBF
AArch64Float.Outcome.ok
  (IEEEFloat.BF16.ofBits 0x0001#16)
  { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false }
```
```leanOutput outBF
AArch64Float.Outcome.ok
  (IEEEFloat.BF16.ofBits 0x0000#16)
  { invalid := false, denormal := true, divByZero := false, overflow := false, underflow := false, precision := false }
```
```lean -show
#guard AArch64Float.F32.toBF16Env { fz16 := true, ahp := true } ⟨0x00010000⟩ == .ok ⟨0x0001⟩ {}
#guard AArch64Float.F32.toBF16Env { fz := true } ⟨0x00010000⟩ == .ok ⟨0x0000⟩ { denormal := true }
```

*Alternative half precision on Arm.* Convert $`2^{17}` (`0x48000000`) to
half precision. IEEE half overflows to infinity, `0x7C00`, and raises
overflow and inexact. Setting `AHP` in the FPCR selects the alternative
half format, which has no infinities. Its largest value is
$`2^{17} - 2^{6}`, `0x7FFF`. The conversion saturates to it and raises
invalid only. {name}`AArch64Float.fcvt_ahp_overflow` proves this for every
finite input whose rounding reaches $`2^{17}`.

```lean (name := outAHP)
#eval AArch64Float.F32.toF16With .nearestEven ⟨0x48000000⟩
#eval AArch64Float.F32.toF16Env { ahp := true } ⟨0x48000000⟩
```
```leanOutput outAHP
(IEEEFloat.F16.ofBits 0x7c00#16,
 { invalid := false, denormal := false, divByZero := false, overflow := true, underflow := false, precision := true })
```
```leanOutput outAHP
AArch64Float.Outcome.ok
  (IEEEFloat.F16.ofBits 0x7fff#16)
  { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false }
```
```lean -show
#guard AArch64Float.F32.toF16With .nearestEven ⟨0x48000000⟩ ==
  (⟨0x7C00⟩, { overflow := true, precision := true })
#guard AArch64Float.F32.toF16Env { ahp := true } ⟨0x48000000⟩ == .ok ⟨0x7FFF⟩ { invalid := true }
```

The FPCR controls only some instructions. {name}`AArch64Float.fadd_agree`
shows that `fadd` reads the rounding mode, `DN`, `UFE` and the flush bit of
its format, and nothing else. The hardware tests run all 64 combinations of
the rounding mode, `FZ`, `FZ16`, `DN` and `AHP` on a Graviton4.

# Main theorems
%%%
tag := "theorems"
%%%

{name}`X86Float.F64.add` and the other operations are ordinary computable
Lean functions, so `decide +kernel` can evaluate them. Here is
`0.1 + 0.2 = 0.30000000000000004` on x86, and a proof that A64 gives the
same bits:

```lean
example : X86Float.F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩ =
    ⟨0x3FD3333333333334⟩ := by
  decide +kernel

example : AArch64Float.F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩ =
    X86Float.F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩ := by
  decide +kernel
```

For all doubles `a` and `b`, the bits each architecture computes for C's
`a + b` are a result that C11 Annex F allows. A C semantics such as
lean-c-frontend can rely on this. The reference result is the sum rounded to nearest, ties to even, in the
default environment.
{name X86Float.C.Double.BinPermitted}`BinPermitted` `.add` requires exactly
the reference bits, zero sign included. If the reference is a NaN, any
quiet NaN is allowed. If an operand is a signalling NaN, anything is
allowed. The x86 theorem covers the other
basic operations as well:

```lean (name := outC)
open X86Float X86Float.C.Double IEEEFloat.C in
#check x86_permitted
```
```leanOutput outC
X86Float.C.Double.x86_permitted (a b c : T) :
  BinPermitted BinOp.add a b (F64.add a b) ∧
    BinPermitted BinOp.sub a b (F64.sub a b) ∧
      BinPermitted BinOp.mul a b (F64.mul a b) ∧
        BinPermitted BinOp.div a b (F64.div a b) ∧
          UnPermitted UnOp.sqrt a (F64.sqrt a) ∧
            C.Double.FmaPermitted a b c (F64.fma a b c) ∧
              UnPermitted UnOp.neg a (IEEEFloat.F64.neg a) ∧
                UnPermitted UnOp.fabs a (IEEEFloat.F64.abs a) ∧ ToFloatPermitted a (F64.toF32 a)
```

{name}`AArch64Float.C.Double.a64_permitted` is the same theorem for A64,
with `fmin` and `fmax` added.

```lean -show
example (a b : IEEEFloat.F64) :
    AArch64Float.C.Double.BinPermitted .add a b (AArch64Float.C.Double.add a b) :=
  (AArch64Float.C.Double.a64_permitted a b a).1
```

Here are the statements of a few more. The integer reference
implementations equal the specifications. Proved `@[csimp]` lemmas make the
compiled API run the fast implementation on both architectures.
{name}`AArch64Float.F64.add_eq_fast` is the A64 lemma for `F64.add`, and
{name}`AArch64Float.Fast.faddU_spec` proves the fast addition, on the
`UInt64` words of the encodings, equal to the specification.

```lean (name := out5)
#check @IEEEFloat.Ref.add_eq_spec
#check @AArch64Float.Ref.fadd_eq_spec
#check @X86Float.F64.add_eq_fast
#check @AArch64Float.F64.add_eq_fast
#check @AArch64Float.Fast.faddU_spec
```
```leanOutput out5
IEEEFloat.Ref.add_eq_spec : ∀ (P : IEEEFloat.Policy) (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode)
  (a b : IEEEFloat.Bits f), IEEEFloat.Ref.add P f rm a b = IEEEFloat.Spec.add P f rm a b
```
```leanOutput out5
AArch64Float.Ref.fadd_eq_spec : ∀ (f : IEEEFloat.Format) (env : AArch64Float.Env) (a b : IEEEFloat.Bits f),
  AArch64Float.Ref.fadd f env a b = AArch64Float.Spec.fadd f env a b
```
```leanOutput out5
X86Float.F64.add_eq_fast : X86Float.F64.add = X86Float.Fast.F64.add
```
```leanOutput out5
AArch64Float.F64.add_eq_fast : AArch64Float.F64.add = AArch64Float.Fast.F64.add
```
```leanOutput out5
AArch64Float.Fast.faddU_spec : ∀ (f : IEEEFloat.Format) (env : AArch64Float.Env),
  IEEEFloat.Fast.Good f →
    ∀ (rm : IEEEFloat.RoundingMode) (a b : IEEEFloat.Bits f),
      AArch64Float.Fast.outB f (AArch64Float.Fast.faddU f env rm (AArch64Float.Fast.toU a) (AArch64Float.Fast.toU b)) =
        IEEEFloat.Spec.add (AArch64Float.aarch64Policy env) f rm a b
```

If two lawful policies differ only in their NaN rules, they agree at any
well-formed format on non-NaN operands whose result isn't a NaN:

```lean (name := out6)
#check @IEEEFloat.Spec.add_indep
```
```leanOutput out6
@IEEEFloat.Spec.add_indep : ∀ {f : IEEEFloat.Format} {rm : IEEEFloat.RoundingMode} {P Q : IEEEFloat.Policy},
  P.EqExceptNaN Q →
    P.nan.Lawful →
      Q.nan.Lawful →
        f.WF →
          ∀ (a b : IEEEFloat.Bits f),
            a.isNaN = false →
              b.isNaN = false →
                (IEEEFloat.Spec.add P f rm a b).fst.isNaN = false →
                  IEEEFloat.Spec.add Q f rm a b = IEEEFloat.Spec.add P f rm a b
```

`cvttsd2si` and `fcvtzs` agree with C's `(int)` cast wherever that cast is
defined. There, `fcvtzs` also doesn't raise invalid:

```lean (name := out7)
#check @X86Float.F64.cvtt32_of_toInt32?
#check @AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32?
```
```leanOutput out7
@X86Float.F64.cvtt32_of_toInt32? : ∀ {a : IEEEFloat.F64} {n : Int32},
  X86Float.F64.toInt32? a = some n → X86Float.F64.cvtt32 a = n
```
```leanOutput out7
@AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32? : ∀ {a : AArch64Float.C.Double.T} {i : Int32},
  IEEEFloat.C.Double.toInt32? a = some i →
    (AArch64Float.C.Double.toInt32AnnexF a).fst = i ∧ (AArch64Float.C.Double.toInt32AnnexF a).snd.invalid = false
```

{name}`X86Float.F64.cmpPred` compares two doubles under any of the twelve
predicates of IEEE 754 §5.11, given as an argument. A NaN operand makes the
operands unordered. The ordered predicates are then false and the others are
true. {name}`X86Float.F64.cmpPred_eq_spec` proves the x86 version equal to
the specification, and {name}`AArch64Float.F64.cmpPred_eq_spec` does the
same for A64.

```lean (name := outCmp)
#eval X86Float.F64.cmpPred .lt ⟨0x7FF8000000000000⟩ ⟨0⟩
#eval X86Float.F64.cmpPred .ult ⟨0x7FF8000000000000⟩ ⟨0⟩
```
```leanOutput outCmp
false
```
```leanOutput outCmp
true
```
```lean -show
#guard X86Float.F64.cmpPred .lt ⟨0x7FF8000000000000⟩ ⟨0⟩ == false
#guard X86Float.F64.cmpPred .ult ⟨0x7FF8000000000000⟩ ⟨0⟩ == true
#guard AArch64Float.F64.cmpPred .ult ⟨0x7FF8000000000000⟩ ⟨0⟩ == true
```

Some others have statements too long to print here. Hover over a name to
see its statement.

- {name}`X86Float.add_x86_indep` and {name}`AArch64Float.fadd_indep` are the
  x86 and A64 instances of {name}`IEEEFloat.Spec.add_indep`.
- {name}`X86Float.C.Double.annexF_permitted` says the core C contract
  permits the x86 results of `copysign` and the four Annex F conversions to
  integers. {name}`AArch64Float.C.Double.annexF_permitted` says the same
  for A64.
- {name}`AArch64Float.Consumer.Double.zero_div_zero` is the A64 `0.0/0.0`
  from above, as a theorem.

```lean -show
example := @X86Float.add_x86_indep
example := @AArch64Float.fadd_indep
example := @X86Float.C.Double.annexF_permitted
example := @AArch64Float.C.Double.annexF_permitted
example := @AArch64Float.Consumer.Double.zero_div_zero
```

# Parsing and printing C literals
%%%
tag := "literals"
%%%

The library parses C floating constants in decimal and hex, with the `f`
suffix for `float`. It rounds exactly and reports the IEEE flags of the
conversion. It prints shortest round-tripping decimal and exact hex.

```lean (name := out8)
#eval X86Float.F64.ofCLiteral? "0.1"
#eval X86Float.F64.ofCLiteral? "0x1.999999999999ap-4"
#eval X86Float.F32.ofCLiteral? "0.1f"
#eval X86Float.F64.ofCLiteral? "1e400"
#eval toString (IEEEFloat.F64.ofBits 0x3FD3333333333334#64)
#eval IEEEFloat.Literal.toHexString .binary64 0x3FD3333333333334#64
```
```leanOutput out8
Except.ok (IEEEFloat.F64.ofBits 0x3fb999999999999a#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
```
```leanOutput out8
Except.ok (IEEEFloat.F64.ofBits 0x3fb999999999999a#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out8
Except.ok (IEEEFloat.F32.ofBits 0x3dcccccd#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
```
```leanOutput out8
Except.ok (IEEEFloat.F64.ofBits 0x7ff0000000000000#64,
 { invalid := false, denormal := false, divByZero := false, overflow := true, underflow := false, precision := true })
```
```leanOutput out8
"3.0000000000000004e-1"
```
```leanOutput out8
"0x1.3333333333334p-2"
```
```lean -show
#guard (X86Float.F64.ofCLiteral? "0.1").toOption ==
  some (⟨0x3FB999999999999A⟩, { precision := true })
#guard (X86Float.F64.ofCLiteral? "0x1.999999999999ap-4").toOption ==
  some (⟨0x3FB999999999999A⟩, {})
#guard (X86Float.F32.ofCLiteral? "0.1f").toOption ==
  some (⟨0x3DCCCCCD⟩, { precision := true })
#guard (X86Float.F64.ofCLiteral? "1e400").toOption ==
  some (⟨0x7FF0000000000000⟩, { overflow := true, precision := true })
#guard toString (IEEEFloat.F64.ofBits 0x3FD3333333333334#64) == "3.0000000000000004e-1"
#guard IEEEFloat.Literal.toHexString .binary64
  0x3FD3333333333334#64 == "0x1.3333333333334p-2"
```

Parsing `"0.1"` is inexact, and parsing its exact hex spelling isn't.
`1e400` overflows to +∞.

The parser is proved, and it is fast. `tests/lit-bench-baseline.txt`
records the per-call worst cases on an AMD EPYC 9R14, measured end to end
from the string. The limit is 1 ms. A 1000-digit decimal next to a rounding
midpoint takes about 110 µs. Shortest printing takes about 165 µs.

# C's long double
%%%
tag := "long-double"
%%%

C's `long double` is a different format on each architecture. Under the
System V x86-64 ABI it is the x87 80-bit format, whose 64-bit significand
stores its integer bit explicitly. On AArch64 Linux it is IEEE 754
binary128, with a 113-bit significand. (MSVC's x86-64 `long double` is
binary64.) Here is `0.1 + 0.2` in `double` and in each `long double`,
from the C literals, printed as the shortest decimal that reads back to the
same bits:

```lean
def x87Lit (s : String) : X86Float.X87.Ext :=
  match X86Float.X87.Ext.ofCLiteral? s with
  | .ok (x, _) => x
  | .error _ => default

def f128Lit (s : String) : IEEEFloat.F128 :=
  match AArch64Float.F128.ofCLiteral? s with
  | .ok (x, _) => x
  | .error _ => default
```
```lean (name := outLD)
#eval toString (X86Float.F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩)
#eval toString (X86Float.X87.Ext.add (x87Lit "0.1L") (x87Lit "0.2L"))
#eval toString (AArch64Float.F128.add (f128Lit "0.1L") (f128Lit "0.2L"))
```
```leanOutput outLD
"3.0000000000000004e-1"
```
```leanOutput outLD
"3e-1"
```
```leanOutput outLD
"3.0000000000000000000000000000000004e-1"
```
```lean -show
#guard toString (X86Float.X87.Ext.add (x87Lit "0.1L") (x87Lit "0.2L")) == "3e-1"
#guard toString (AArch64Float.F128.add (f128Lit "0.1L") (f128Lit "0.2L")) ==
  "3.0000000000000000000000000000000004e-1"
```

*x87.* The x87 operations are in {name}`X86Float.X87.Ext`. They follow the
Intel SDM, except where AMD and Intel hardware both disagree with it, such
as `C1` after `fcomi`, which the hardware leaves unchanged and the SDM
says is cleared; there the model follows the hardware (`docs/SPEC.md`
§25 and §27). An x87 register holds 64 significand bits, so a C compiler that
keeps a `double` computation on the x87 stack rounds twice: once to 64 bits
in the register, and again to 53 when it stores the result. Add $`1` and
$`2^{-53} + 2^{-105}` (`0x3CA0000000000001`). The exact sum is just above
the midpoint of $`1` and the next double, so SSE's `addsd` rounds it up.
The x87 first rounds it to $`1 + 2^{-53}`, which is the midpoint itself,
and storing it as a double then rounds to even, down to $`1`. The control
word's precision-control field makes the x87 round each result to 53 bits
instead, which gives the `addsd` bits.
{name X86Float.X87.Ext.addEnv}`Ext.addEnv` takes the control and status
words, and `0x027F` is the default control word with precision control set
to double.

```lean (name := outX87PC)
open X86Float in
#eval F64.add ⟨0x3FF0000000000000⟩ ⟨0x3CA0000000000001⟩
open X86Float in
#eval X87.Ext.toF64 (X87.Ext.add (X87.Ext.ofF64 ⟨0x3FF0000000000000⟩)
  (X87.Ext.ofF64 ⟨0x3CA0000000000001⟩))
open X86Float in
#eval ((X87.Ext.addEnv { cw := 0x027F } (X87.Ext.ofF64 ⟨0x3FF0000000000000⟩)
  (X87.Ext.ofF64 ⟨0x3CA0000000000001⟩)).bind (·.dest)).map X87.Ext.toF64
```
```leanOutput outX87PC
IEEEFloat.F64.ofBits 0x3ff0000000000001#64
```
```leanOutput outX87PC
IEEEFloat.F64.ofBits 0x3ff0000000000000#64
```
```leanOutput outX87PC
some (IEEEFloat.F64.ofBits 0x3ff0000000000001#64)
```
```lean -show
open X86Float in
#guard X87.Ext.toF64 (X87.Ext.add (X87.Ext.ofF64 ⟨0x3FF0000000000000⟩)
  (X87.Ext.ofF64 ⟨0x3CA0000000000001⟩)) == ⟨0x3FF0000000000000⟩
open X86Float in
#guard ((X87.Ext.addEnv { cw := 0x027F } (X87.Ext.ofF64 ⟨0x3FF0000000000000⟩)
  (X87.Ext.ofF64 ⟨0x3CA0000000000001⟩)).bind (·.dest)).map X87.Ext.toF64 ==
    some (F64.add ⟨0x3FF0000000000000⟩ ⟨0x3CA0000000000001⟩)
```

Because the integer bit is stored, the format has encodings that no IEEE
format has, where the integer bit disagrees with the exponent. The SDM calls
most of them unsupported. An arithmetic instruction given one raises invalid
and returns the "real indefinite", a negative quiet NaN. Here is an
unnormal, a nonzero exponent with the integer bit clear:

```lean (name := outX87U)
open X86Float in
#eval X87.Ext.cls (X87.Ext.ofBits 0x40000000000000000000#80)
open X86Float in
#eval (X87.Ext.addWith .nearestEven (X87.Ext.ofBits 0x40000000000000000000#80)
  (x87Lit "1.0L")).1
```
```leanOutput outX87U
IEEEFloat.XClass.unnormal
```
```leanOutput outX87U
X86Float.X87.Ext.ofBits 0xffffc000000000000000#80
```
```lean -show
open X86Float in
#guard (X87.Ext.addWith .nearestEven (X87.Ext.ofBits 0x40000000000000000000#80)
  (x87Lit "1.0L")) == (X87.Ext.indefinite, { flags := { invalid := true } })
```

The library models the x87 conversions, arithmetic, comparisons,
literals and printing, and the whole control word: precision control,
rounding control and unmasked exceptions, with the status word's `C1`,
`ES` and `B` bits. The arithmetic and the control-word rules are checked
against AMD and Intel hardware. {name}`X86Float.C.LongDouble.x87_permitted`
says the results of C's `long double` operations are ones the C contract
permits.

*binary128.* No A64 instruction operates on binary128. C compiled for
AArch64 Linux calls the runtime's soft-float routines (`__addtf3`,
`__multf3`, `__extenddftf2` and the like) and libm's `sqrtl` and `fmal`.
`AArch64Float.F128` specifies what those routines compute; the Lean
implementation is its own integer code and calls none of them. The Arm ARM
says nothing about the routines, so the model follows IEEE 754 where it
gives a rule, and elsewhere the choices observed by running the routines
as black boxes on a Graviton4: the NaN rules, tininess before rounding, and
saturation on the operand's side for an invalid conversion to an integer.
Their default NaN is not A64's: `0.0L / 0.0L` sets every fraction bit, while `sqrtl` of
a negative number gives A64's default NaN.

```lean (name := outQ)
open AArch64Float in
#eval F128.div (F128.ofF64 ⟨0⟩) (F128.ofF64 ⟨0⟩)
open AArch64Float in
#eval F128.sqrt (F128.ofF64 ⟨0xBFF0000000000000⟩)
```
```leanOutput outQ
IEEEFloat.F128.ofBits 0x7fffffffffffffffffffffffffffffff#128
```
```leanOutput outQ
IEEEFloat.F128.ofBits 0x7fff8000000000000000000000000000#128
```
```lean -show
open AArch64Float in
#guard F128.div (F128.ofF64 ⟨0⟩) (F128.ofF64 ⟨0⟩) ==
  IEEEFloat.F128.ofBits 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF#128
open AArch64Float in
#guard F128.sqrt (F128.ofF64 ⟨0xBFF0000000000000⟩) ==
  IEEEFloat.F128.ofBits 0x7FFF8000000000000000000000000000#128
```

{name}`AArch64Float.F128.f128Policy_eq` states the binary128 policy as
A64's with these NaN rules and the routines' saturating conversions to
integers. So {name}`AArch64Float.F128.addWith_eq_fadd` and its siblings
prove that `F128.addWith env.mode a b` is A64's `fadd` at binary128 in the
FPCR that keeps only `env`'s rounding mode, when neither operand nor the
result is a NaN. The routines read only the
rounding mode from the FPCR, so binary128 has `…With` forms and no
`…Env` forms. {name}`AArch64Float.C.LongDouble.permitted` is the C
contract theorem.

# Lean's Float and Float32
%%%
tag := "core-float"
%%%

Lean core defines {name}`Float` and {name}`Float32` through logical models,
{name}`Float.Model` and {name}`Float32.Model`. The models round to nearest, ties to even, and have a
single canonical NaN each. Every well-formed format of this library maps to one of core's through
{name IEEEFloat.Format.toCore}`Format.toCore`. For those formats
{name IEEEFloat.decode}`decode` is defined by core's unpacking, except on a
NaN, which keeps its sign and payload. Core's model has no room for them.
Compiled code still reads the bit fields directly, which a `@[csimp]` lemma
proves gives the same result. The library relates core's operations to the x86 and
A64 specifications at their default control registers. Arithmetic, square root, `fma`, negation and
absolute value agree once every NaN is replaced by the canonical NaN.
{name IEEEFloat.Core.canon}`Core.canon` does that replacement. Comparisons
and classification agree exactly. Conversions to 32- and 64-bit integers match A64 on
every input, and x86 when the result is in range. The narrower ones
saturate, as the specification's saturating conversion does.
{name}`IEEEFloat.Core.float64_ofScientific` proves that
{name}`Float.ofScientific`, which Lean uses for decimal literals, is the
library's correctly rounded decimal conversion.

Here is the x86 theorem for addition, {name}`X86Float.F64.float_add`:

```lean
open IEEEFloat X86Float.F64 in
example (a b : Float) :
    (a + b).toBits.toBitVec =
      Core.canon (f := .binary64)
        (add ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  float_add a b
```

Core's `0.0 / 0.0` is the canonical NaN, which is positive. The x86
specification gives its negative default NaN. The two agree after
canonicalisation.

```lean (name := outCore2)
#eval (0.0 / 0.0 : Float).toBits.toBitVec.toHex
#eval (X86Float.F64.div ⟨0⟩ ⟨0⟩).toBits.toHex
open IEEEFloat in
#eval (Core.canon (f := .binary64) (X86Float.F64.div ⟨0⟩ ⟨0⟩).toBits).toHex
```
```leanOutput outCore2
"7ff8000000000000"
```
```leanOutput outCore2
"fff8000000000000"
```
```leanOutput outCore2
"7ff8000000000000"
```
```lean -show
#guard (0.0 / 0.0 : Float).toBits.toBitVec == 0x7FF8000000000000#64
#guard X86Float.F64.div ⟨0⟩ ⟨0⟩ == ⟨0xFFF8000000000000⟩
#guard IEEEFloat.Core.canon (f := .binary64) (X86Float.F64.div ⟨0⟩ ⟨0⟩).toBits ==
  0x7FF8000000000000#64
```

# Performance
%%%
tag := "fast"
%%%

Because of the `@[csimp]` lemmas, the compiled API runs integer code in
place of the {name}`Rat` specification. In the default environment, the binary32 and
binary64 add, sub, mul, div and sqrt of both architectures, x86 `fma` and
its three `fmadd` forms, and A64 `madd`, compile to Lean core's
{name}`Float` and {name}`Float32`, which run on the host FPU. So do the
conversions from 32- and 64-bit integers, and the A64 conversions to them.
The 128-bit conversions stay in integer code.
A NaN operand goes to the integer code before the host sees it. When the
host's result is a NaN, the integer code runs too, because core's NaN
carries none of the architecture's payload rules. The `@[csimp]` lemmas
that do this are proved from the theorems about core's `Float` in the
previous section.

This relies on the calling thread's FPU control bits being in their
default state: MXCSR `0x1F80` on x86-64, FPCR 0 on AArch64. The Lean
runtime never changes them, and core's `Float` makes the same assumption.
A program that changes them, for example in C code called through FFI,
should use the `…With` or `…Env` forms, which never use the host FPU. The
native path can also set the host's sticky status bits, which C code
reading them through FFI would see; the library never reads them.

```lean
example : (X86Float.F64.addWith .nearestEven ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩).1 =
    X86Float.F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩ := by
  decide +kernel
```

On an AMD EPYC 9R14, x86 {name X86Float.F64.add}`F64.add` takes about
6 ns per call, and {name X86Float.F64.addWith}`F64.addWith`, which runs in
integer code, about 95 ns. On a Graviton4, A64
{name AArch64Float.F64.add}`F64.add` takes about 3.3 ns. CI holds add, mul,
div, sqrt and fma above $`10^{6}` calls per second against baselines
recorded in `tests/`: the x86 job checks binary32 and binary64, binary16 and
bfloat16, and the x87 format, and the AArch64 job checks binary16, binary32
and binary64. binary128 runs at about $`0.6 \cdot 10^{6}`
to $`0.9 \cdot 10^{6}` calls per second.

# Testing against hardware and oracles
%%%
tag := "testing"
%%%

The proofs relate the code to the specification. To check the
specification itself, I test it against hardware and against several
independent oracles. `tests/ORACLES.md`
says exactly which parts of an outcome each oracle compares. The budgets
below are those of each script's `ci` mode, which `ci.yml` runs.

- *x86 hardware*: `tests/hw`, on an AMD EPYC 9R14. Each command runs one real
  instruction with MXCSR set explicitly. It compares result bits, NaN
  payloads and all six flags, and checks faults when exceptions are
  unmasked. It covers the 34 scalar instructions in the harness's table,
  including six `vfmadd` forms, which are skipped on a CPU without FMA3.
  The fast model sees $`2.5 \cdot 10^{6}` random inputs per instruction in
  each of the four rounding-control settings, so $`10^{7}` per
  instruction. `Ref` sees $`2 \cdot 10^{5}` and `Spec` $`2 \cdot 10^{4}`
  per setting. The environment model runs in 15 MXCSR settings: each
  rounding control, FTZ, DAZ, each exception unmasked, and some
  combinations. There is also a fixed corpus and constructed
  rounding-boundary cases. The nightly workflow runs larger budgets on
  GitHub-hosted runners, which can be AMD or Intel machines; each job's log
  gives the vendor and model.
- *x87 hardware*: `tests/hw/x87`, on AMD and Intel. The conversions,
  arithmetic, comparisons and consumer sequences see
  $`2.5 \cdot 10^{6}` random inputs per instruction in each rounding
  mode. The control-word harness, `x87execdiff`, runs each instruction in
  its table under 156 control words, covering each precision control and
  the unmasked exceptions.
- *AArch64 hardware*: `tests/hw/a64`, on an AWS Graviton4. It covers every
  A64 scalar instruction in scope at H, S and D. `Ref` sees $`10^{7}`
  random inputs per instruction with FPCR = 0 and $`2 \cdot 10^{5}` in
  each directed rounding mode, and 2000 in each of the 64 FPCR settings
  that need no trap support, where the API and `Spec` see 500. No FPCR
  trap-enable bit sticks on the Graviton4, so the script skips its trap
  grid there, and the trap outcomes are checked against the Arm ARM's
  rules in `lake -d tests test` instead. There are also 89 known answers
  derived by hand from the Arm ARM.
- *binary128*: the Lean implementation against the routines that C calls
  on AArch64 Linux, on a Graviton4, through `tests/f128`, and against the
  x86-64 `__float128` routines for non-NaN results.
- *Berkeley TestFloat*: `add sub mul div sqrt mulAdd`, conversions and
  comparisons at binary16, binary32 and binary64. The x86 runs use tininess
  after rounding. Conversions to integer run toward zero and comparisons
  run once. Everything else runs in all six rounding modes, including
  round-to-odd. The A64 runs use tininess before rounding. Arithmetic runs
  in the four FPCR rounding modes. Conversions to integer use each
  instruction's own rounding.
- *Reference libraries*: softfloat-lean-code and FloatLib, in x86 and A64
  forms.
- *binary16 and bfloat16*: the x86 API against the `tests/half` oracle,
  in all six modes.
- *glibc*: `strtod`, `strtof` and `strtold` check literal parsing in four
  rounding modes. `printf` checks shortest decimal printing. Hex output is
  read back.
- *`lake -d tests test`*: this needs no external tools. It checks tiny formats
  exhaustively against a brute-force oracle under both policies. It checks
  the compiled API against `Ref` in all six modes. It checks the bit
  examples of `docs/SPEC.md`, the C view against the C contract, `bfcvt`
  against its oracle, Lean's `Float` and `Float32` against both
  models, and the decoding against an independent field reading. That is
  more than 47 million checks.

There are also exhaustive sweep scripts, too long for CI. They are set up
to run every $`2^{32}` input of the binary32 unary instructions on both
architectures and of `bfcvt`, and every $`2^{32}` operand pair of the
binary16 and bfloat16 arithmetic and comparisons. They ran in GitHub's
nightly workflow until they were moved out of it, and some slices were run
by hand on a local machine afterwards. Every shard that ran passed, but
the plan is not complete: two slices of the binary16 and bfloat16 sweeps
and one of the A64 sweeps never finished, and the code under the sweeps has
changed since they ran. `STATUS.md` records each run and its commit.

To check that the harnesses aren't vacuous, fault injection breaks the
models on purpose and checks that the harnesses report failures. The faults
are an ulp off, a wrong NaN payload, a flipped flag, a flipped zero sign and
swapped operands. `tests/fault-matrix*.txt` lists the combinations tested.

The repository's [README](https://github.com/kim-em/lean-hardware-float#readme)
explains how to use the library, and
[`docs/SPEC.md`](https://github.com/kim-em/lean-hardware-float/blob/main/docs/SPEC.md)
gives the specification of every operation.
