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

An x86 or Arm floating point instruction that completes produces exactly one
bit pattern and one set of sticky flags. These depend only on its inputs, the
control register and the flags it starts with. IEEE 754 leaves a few choices
to the implementation. x86 and Arm make them differently, so the same C
program can produce different bits on the two.

[lean-hardware-float](https://github.com/kim-em/lean-hardware-float) is a bit-exact
Lean 4 specification of IEEE 754 binary floating point on both. On x86-64 it
models the scalar SSE, SSE2 and FMA3 instructions for arithmetic, square
root, min and max, comparison and conversion, with MXCSR. On AArch64 it
models the same groups of A64 scalar instructions, with FPCR and FPSR.
Estimates and round-to-integral are out of scope on both. It specifies result
bits, NaN payloads, zero signs and all the sticky flags. It depends only on
Lean core and `Std`.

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
compiled programs are quick, and proofs still see the specification. On top
sit a C11 Annex F view and the facts that verified assembly and verified C
need.

```
                  IEEEFloat  (architecture-neutral core)
  formats, encodings, rounding over Rat (tininess before or after),
  generic operations over a Policy, literals and printing, theory,
  the target-independent C contract (IEEEFloat.C.*Permitted)
                /                                  \
  X86Float  (x86Policy)              AArch64Float  (aarch64Policy env)
  SSE/FMA3, MXCSR,                   A64 FP, FPCR/FPSR, traps,
  Ref, Fast + @[csimp]               Ref + @[csimp]
                |                                  |
  X86Float.C  (Annex F view)         AArch64Float.C  (Annex F view)
  permitted-result theorems          permitted-result theorems
                |                                  |
  X86Float.Consumer                  AArch64Float.Consumer
  instruction sequences              scvtf/fcvtzs/fminnm
    = C operations                     = C operations
```

Values are raw bit patterns. A double is a `BitVec 64` and a float is a
`BitVec 32`. The flags are IEEE 754's five plus a sixth, {name IEEEFloat.Flags.denormal}`denormal`. x86
calls inexact {name IEEEFloat.Flags.precision}`precision`. On A64 the five are `IOC DZC OFC UFC IXC`. The
sixth flag is x86 `DE` or A64 `IDC`, and the two are raised by different
rules. The A64 model fixes `FPCR.AH = FIZ = NEP = 0`. It describes a
trapping instruction by the set of outcomes it may have.

# Worked examples
%%%
tag := "differences"
%%%

The first four examples are cases where x86 and A64 disagree, evaluated
with both specifications. The last is an A64 conversion.

*Zero divided by zero.* Both raise invalid and return the default NaN. The
default NaN is negative on x86 and positive on A64.

```lean (name := out1)
#eval X86Float.F64.divWith .nearestEven 0#64 0#64
#eval AArch64Float.F64.divWith .default 0#64 0#64
```
```leanOutput out1
(0xfff8000000000000#64,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out1
(0x7ff8000000000000#64,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard X86Float.F64.div 0#64 0#64 == 0xFFF8000000000000#64
#guard AArch64Float.F64.div 0#64 0#64 == 0x7FF8000000000000#64
#guard X86Float.F64.divWith .nearestEven 0#64 0#64 ==
  (0xFFF8000000000000#64, { invalid := true })
#guard AArch64Float.F64.divWith .default 0#64 0#64 ==
  (0x7FF8000000000000#64, { invalid := true })
```

*Casting a NaN to `int`.* Under Annex F, x86 `cvttsd2si` returns the
"integer indefinite" value `INT_MIN`. A64 `fcvtzs` saturates a NaN to 0.
Both raise invalid.

```lean (name := out2)
#eval X86Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64
#eval AArch64Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64
```
```leanOutput out2
(0x80000000#32,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out2
(0x00000000#32,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard X86Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64 ==
  (0x80000000#32, { invalid := true })
#guard AArch64Float.C.Double.toInt32AnnexF 0x7FF8000000000000#64 ==
  (0#32, { invalid := true })
```

*`fma(0, ∞, qNaN)`.* On x86 the result is the quiet NaN addend with its
payload kept, and invalid is not raised. This follows the Intel SDM, Vol. 1
Table 14-17. AMD Zen 4 agrees. A64 raises invalid and returns its default
NaN, so the payload is lost. I picked the addend `0x7FF8000000000001`
because `0x7FF8000000000000` is the A64 default NaN. With that addend the
result bits would coincide, and only the flags would differ. On x86,
`fma x y z` is `x*y + z`. On A64, `madd n m a` is `a + n*m`.

```lean (name := out3)
#eval X86Float.F64.fmaWith .nearestEven
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64
#eval AArch64Float.F64.maddWith .default
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64
```
```leanOutput out3
(0x7ff8000000000001#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out3
(0x7ff8000000000000#64,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard X86Float.F64.fmaWith .nearestEven
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64 ==
    (0x7FF8000000000001#64, {})
#guard AArch64Float.F64.maddWith .default
  0#64 0x7FF0000000000000#64 0x7FF8000000000001#64 ==
    (0x7FF8000000000000#64, { invalid := true })
```

*Tininess, before or after rounding.* Convert the double $`2^{-126} - 2^{-152}`
(`0x380FFFFFF8000000`) to single precision. It rounds up to the smallest
normal, $`2^{-126}` (`0x00800000`). x86 detects tininess _after_ rounding, so the
result isn't tiny and only inexact is raised. A64 detects tininess _before_
rounding, so it raises underflow as well. This is the hardware check quoted
in §2 and §18 of `docs/SPEC.md`.

```lean (name := out4)
#eval X86Float.F64.toF32With .nearestEven 0x380FFFFFF8000000#64
#eval AArch64Float.F64.toF32With .default 0x380FFFFFF8000000#64
```
```leanOutput out4
(0x00800000#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
```
```leanOutput out4
(0x00800000#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := true, precision := true })
```
```lean -show
#guard X86Float.F64.toF32With .nearestEven 0x380FFFFFF8000000#64 ==
  (0x00800000#32, { precision := true })
#guard AArch64Float.F64.toF32With .default 0x380FFFFFF8000000#64 ==
  (0x00800000#32, { underflow := true, precision := true })
```

*bfloat16 on Arm.* `bfcvt` converts a single to bfloat16. It uses the
rounding mode, `FZ` and `DN` from the FPCR. It ignores `FZ16` and `AHP`,
which only control half precision. The single subnormal $`2^{-133}`
(`0x00010000`) converts exactly to the bfloat16 subnormal `0x0001`. Setting
`FZ16` and `AHP` doesn't change the result. With `FZ` set, the input is
flushed to zero and input denormal is raised. `AArch64Float/Theory/BFCvt.lean`
proves these facts for all inputs. See §20 of `docs/SPEC.md`.

```lean (name := outBF)
#eval AArch64Float.F32.toBF16With { fz16 := true, ahp := true } 0x00010000#32
#eval AArch64Float.F32.toBF16With { fz := true } 0x00010000#32
```
```leanOutput outBF
(0x0001#16,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput outBF
(0x0000#16,
 { invalid := false, denormal := true, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard AArch64Float.F32.toBF16With { fz16 := true, ahp := true } 0x00010000#32 == (0x0001#16, {})
#guard AArch64Float.F32.toBF16With { fz := true } 0x00010000#32 == (0x0000#16, { denormal := true })
```

*Alternative half precision on Arm.* Convert $`2^{17}` (`0x48000000`) to
half precision. IEEE half overflows to infinity, `0x7C00`, and raises
overflow and inexact. Setting `AHP` in the FPCR selects the alternative
half format, which has no infinities. Its largest value is
$`2^{17} - 2^{6}`, `0x7FFF`. The conversion saturates to it and raises
invalid only. {name}`AArch64Float.fcvt_ahp_overflow` proves this for every
finite input whose rounding reaches $`2^{17}`.

```lean (name := outAHP)
#eval AArch64Float.F32.toF16With .default 0x48000000#32
#eval AArch64Float.F32.toF16With { ahp := true } 0x48000000#32
```
```leanOutput outAHP
(0x7c00#16,
 { invalid := false, denormal := false, divByZero := false, overflow := true, underflow := false, precision := true })
```
```leanOutput outAHP
(0x7fff#16,
 { invalid := true, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```lean -show
#guard AArch64Float.F32.toF16With .default 0x48000000#32 ==
  (0x7C00#16, { overflow := true, precision := true })
#guard AArch64Float.F32.toF16With { ahp := true } 0x48000000#32 == (0x7FFF#16, { invalid := true })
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
example : X86Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 =
    0x3FD3333333333334#64 := by
  decide +kernel

example : AArch64Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 =
    X86Float.F64.add 0x3FB999999999999A#64 0x3FC999999999999A#64 := by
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
              UnPermitted UnOp.neg a (F64.neg a) ∧
                UnPermitted UnOp.fabs a (F64.abs a) ∧ ToFloatPermitted a (F64.toF32 a)
```

{name}`AArch64Float.C.Double.a64_permitted` is the same theorem for A64,
with `fmin` and `fmax` added.

```lean -show
example (a b : BitVec 64) :
    AArch64Float.C.Double.BinPermitted .add a b (AArch64Float.C.Double.add a b) :=
  (AArch64Float.C.Double.a64_permitted a b a).1
```

Here are the statements of a few more. The integer reference
implementations equal the specifications. Proved `@[csimp]` lemmas let the
compiled API run other code. On A64 that code is, for now, the reference
implementation itself.
Here are the statements of a few more. The integer reference implementations
are the specifications, and the compiled API runs other code, by proved
`@[csimp]` lemmas, through fast implementations proved equal to the
reference ones:

```lean (name := out5)
#check @X86Float.Ref.add_eq_spec
#check @AArch64Float.Ref.fadd_fn
#check @X86Float.F64.add_eq_fast
#check @AArch64Float.F64.add_eq_fast
#check @AArch64Float.Fast.fadd_eq_ref
```
```leanOutput out5
X86Float.Ref.add_eq_spec : X86Float.Ref.add = X86Float.Spec.add
```
```leanOutput out5
AArch64Float.Ref.fadd_fn : AArch64Float.Ref.fadd = AArch64Float.Spec.fadd
```
```leanOutput out5
X86Float.F64.add_eq_fast : X86Float.F64.add = X86Float.Fast.F64.add
```
```leanOutput out5
AArch64Float.F64.add_eq_fast : AArch64Float.F64.add = AArch64Float.FastAPI.F64.add
```
```leanOutput out5
AArch64Float.Fast.fadd_eq_ref : ∀ (f : IEEEFloat.Format) (env : AArch64Float.Env) (a b : IEEEFloat.Bits f),
  AArch64Float.Fast.fadd f env a b = AArch64Float.Ref.fadd f env a b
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
@X86Float.F64.cvtt32_of_toInt32? : ∀ {a : BitVec 64} {n : Int32},
  X86Float.F64.toInt32? a = some n → X86Float.F64.cvtt32 a = n.toBitVec
```
```leanOutput out7
@AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32? : ∀ {a : AArch64Float.C.Double.T} {i : Int32},
  AArch64Float.C.Double.toInt32? a = some i →
    (AArch64Float.C.Double.toInt32AnnexF a).fst = i.toBitVec ∧
      (AArch64Float.C.Double.toInt32AnnexF a).snd.invalid = false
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
#eval X86Float.Literal.toShortestDecimal .binary64 0x3FD3333333333334#64
#eval X86Float.Literal.toHexString .binary64 0x3FD3333333333334#64
```
```leanOutput out8
Except.ok (0x3fb999999999999a#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
```
```leanOutput out8
Except.ok (0x3fb999999999999a#64,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := false })
```
```leanOutput out8
Except.ok (0x3dcccccd#32,
 { invalid := false, denormal := false, divByZero := false, overflow := false, underflow := false, precision := true })
```
```leanOutput out8
Except.ok (0x7ff0000000000000#64,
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
  some (0x3FB999999999999A#64, { precision := true })
#guard (X86Float.F64.ofCLiteral? "0x1.999999999999ap-4").toOption ==
  some (0x3FB999999999999A#64, {})
#guard (X86Float.F32.ofCLiteral? "0.1f").toOption ==
  some (0x3DCCCCCD#32, { precision := true })
#guard (X86Float.F64.ofCLiteral? "1e400").toOption ==
  some (0x7FF0000000000000#64, { overflow := true, precision := true })
#guard X86Float.Literal.toShortestDecimal .binary64
  0x3FD3333333333334#64 == "3.0000000000000004e-1"
#guard X86Float.Literal.toHexString .binary64
  0x3FD3333333333334#64 == "0x1.3333333333334p-2"
```

Parsing `"0.1"` is inexact, and parsing its exact hex spelling isn't.
`1e400` overflows to +∞.

The parser is proved, and it is fast. `tests/lit-bench-baseline.txt`
records the per-call worst cases on an AMD EPYC 9R14, measured end to end
from the string. The limit is 1 ms. A 1000-digit decimal next to a rounding
midpoint takes about 110 µs. Shortest printing takes about 165 µs.

# Performance
%%%
tag := "fast"
%%%

Because of the `@[csimp]` lemmas, compiled code almost never runs the {name}`Rat`
specification. The exceptions are A64 `fcvt` with `AHP = 1` and the x86
unsigned Annex F conversions. `lake test` calls the compiled API from a
downstream `module` and measures it against the reference implementation.
On an AMD EPYC 9R14, x86 {name X86Float.F64.add}`F64.add` runs at about 2.5 million calls per
second. That is about 20 times the integer reference, which is itself proved
equal to the specification. The AArch64 API currently compiles to the reference
implementation. A fast A64 implementation is in progress.
Because of the `@[csimp]` lemmas, compiled code almost never runs the `Rat`
specification (the exceptions are A64 `fcvt` with `AHP = 1` and the x86
unsigned Annex F conversions). `lake test` measures the compiled API from a downstream
`module` against the reference implementation: on an AMD EPYC 9R14, x86
`F64.add` runs at about 2.5 million calls per second, about 20 times the
integer reference, which is itself proved equal to the specification. The
AArch64 API compiles to its own fast implementation: on a Graviton4, about
2.5 million `F64.add` calls per second and 6.6 million at binary32, with
every add, mul, div, sqrt and fma in each format above the target of a
million calls per second.

# Testing against hardware and oracles
%%%
tag := "testing"
%%%

The proofs relate the code to the specification. To check the
specification itself, I test it against hardware and against several
independent oracles. `tests/ORACLES.md`
says exactly which parts of an outcome each oracle compares.

- *x86 hardware*: `tests/hw`, on AMD EPYC. Each command runs one real
  instruction with MXCSR set explicitly. It compares result bits, NaN
  payloads and all six flags, and checks faults when exceptions are
  unmasked. It covers the 34 scalar instructions in the harness's table,
  including six `vfmadd` forms. These are skipped on a CPU without FMA3. The budgets below are per supported op and per
  rounding-control setting, and there are four settings. CI runs the fast
  model on $`2.5 \cdot 10^{6}` random inputs, so $`10^{7}` per op in
  total. It runs `Ref` on $`2 \cdot 10^{5}` and `Spec` on
  $`2 \cdot 10^{4}`. It also runs a fixed corpus and constructed
  rounding-boundary cases. Nightly runs `Ref` on $`10^{7}`, the fast model
  on $`2.5 \cdot 10^{7}` and `Spec` on $`10^{6}`. It also sweeps all $`2^{32}` inputs of `sqrtss`,
  `cvtss2sd`, both widths of `cvttss2si`, and `cvtsi2ss`.
- *AArch64 hardware*: `tests/hw/a64`, on an AWS Graviton4. It covers every
  A64 scalar op in scope at H, S and D. It ran $`10^{7}` random inputs per op
  with FPCR = 0 and found no mismatches. CI also runs $`2 \cdot 10^{5}` per op in each directed
  rounding mode. It runs $`2 \cdot 10^{4}` per op in each of the 13 non-trap FPCR
  settings. Nightly runs $`6 \cdot 10^{7}` per op. There are also 89 known answers
  derived by hand from the Arm ARM.
- *Berkeley TestFloat*: `add sub mul div sqrt mulAdd`, conversions and
  comparisons at binary16, binary32 and binary64. The x86 runs use tininess
  after rounding. Conversions to integer run toward zero and comparisons
  run once. Everything else runs in all six rounding modes, including
  round-to-odd. The A64 runs use tininess before rounding. Arithmetic runs
  in the four FPCR rounding modes. Conversions to integer use each
  instruction's own rounding.
- *Reference libraries*: softfloat-lean-code and FloatLib, in x86 and A64
  forms.
- *A64 `bfcvt`*: on Graviton4, all $`2^{32}` binary32 inputs in each of
  the four rounding modes, plus the zeros, subnormals, infinities and NaNs
  under `FZ`, `DN`, `FZ16` and `AHP`. There were no mismatches against an
  independent oracle transcribed from the Arm ARM. The same oracle checks
  every input in software each night.
- *binary16 and bfloat16*: sweeps of all $`2^{32}` operand pairs of
  `add sub mul div`, and of every binary32 source of the narrowing. They run
  in both formats and all six modes against the `tests/half` oracle. One
  slice runs each night, and coverage is complete every eight nights.
- *glibc*: `strtod` and `strtof` check literal parsing in four rounding
  modes. `printf` checks shortest decimal printing. Hex output is read back
  with `strtod` and `strtof`.
- *`lake test`*: this needs no external tools. It checks tiny formats
  exhaustively against a brute-force oracle under both policies. It checks
  the compiled API against `Ref` in all six modes. It checks the bit
  examples of `docs/SPEC.md`, the C view against the C contract, and `bfcvt`
  against its oracle. That is 22490099 checks in all.

To check that the harnesses aren't vacuous, fault injection breaks the
models on purpose and checks that the harnesses report failures. The faults
are an ulp off, a wrong NaN payload, a flipped flag, a flipped zero sign and
swapped operands. `tests/fault-matrix*.txt` lists the combinations tested.
And the harnesses aren't vacuous: fault injection breaks the models on
purpose (an ulp off, a wrong NaN payload, a flipped flag, a flipped zero sign,
swapped operands) and checks that the harnesses report failures, for the
combinations listed in `tests/fault-matrix*.txt`.

# Axioms
%%%
tag := "axioms"
%%%

Finally, what do these theorems rest on?

```lean (name := out9)
#print axioms X86Float.Ref.add_eq_spec
#print axioms AArch64Float.Ref.fadd_fn
#print axioms X86Float.F64.add_eq_fast
#print axioms AArch64Float.F64.add_eq_fast
#print axioms AArch64Float.Fast.fadd_eq_ref
#print axioms X86Float.C.Double.x86_permitted
#print axioms AArch64Float.C.Double.a64_permitted
#print axioms AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32?
```
```leanOutput out9
'X86Float.Ref.add_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'AArch64Float.Ref.fadd_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'X86Float.F64.add_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'AArch64Float.F64.add_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'AArch64Float.Fast.fadd_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'X86Float.C.Double.x86_permitted' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'AArch64Float.C.Double.a64_permitted' depends on axioms: [propext, Classical.choice, Quot.sound]
```
```leanOutput out9
'AArch64Float.Consumer.Double.toInt32AnnexF_of_toInt32?' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only Lean's three standard axioms: no `sorryAx`, and nothing specific to
the project. (On this toolchain a `native_decide` proof would show up here
as a fresh axiom, which the audit rejects.) The audit script,
`scripts/audit.sh`, checks this for every declaration of the three
libraries, scans the sources for
`sorry`, `axiom`, `extern`, `implemented_by`, `native_decide` and host
floats, and checks the compiled call graphs.

The repository's `README.md` explains how to use the library, and
`STATUS.md` says what's done.
