# lean-hardware-float

[![CI](https://github.com/kim-em/lean-hardware-float/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/kim-em/lean-hardware-float/actions/workflows/ci.yml)

Bit-exact IEEE 754 binary floating point in Lean 4, as x86-64 and AArch64
compute it. On x86-64 the library models the scalar SSE, SSE2 and FMA3
instructions with MXCSR, and the x87 80-bit format with its control word.
On AArch64 it models the A64 scalar floating-point instructions with FPCR
and FPSR, and binary128, which is C's `long double` on AArch64 Linux; the
x87 format is `long double` under the x86-64 System V ABI. Each operation
gives the result bits, NaN payloads and zero signs the hardware gives. The
`…With` forms also return the flags that one call raises, which a caller
ORs into its own sticky status. The `…Env` forms take the control register
and return the outcome, including a trap when an exception is unmasked. On
x86 that outcome is determined. On A64 the Arm ARM leaves some trap
behaviour to the implementation: `Outcome.Permitted` describes every
outcome it allows, and a `TrapImpl` argument picks one. binary128 has no
trap forms.

Every operation is specified over `Rat` and has an executable
implementation in integer arithmetic, proved equal to the specification.
On top of that sit a C11 Annex F view of `float`, `double` and
`long double` on both architectures, theorems about the instruction
sequences compilers emit, C literal parsing and printing, and theorems
relating Lean core's `Float` and `Float32` to both architectures. The
dependencies are Lean core and `Std`.

A guided tour with live Lean is at
<https://kim-em.github.io/lean-hardware-float/>. It runs the same
computations on x86 and AArch64 and shows where they differ.

## Using the library

Add it to your `lakefile.toml`:

```toml
[[require]]
name = "hardwarefloat"
git = "https://github.com/kim-em/lean-hardware-float"
rev = "v4.38.0-rc2-patch1"
```

This release is built and tested on Lean `v4.38.0-rc2`; use the same
toolchain in your `lean-toolchain`. Each release is tagged
`<toolchain>-patchN`, starting at `-patch1`; later releases on the same
toolchain are `-patch2`, `-patch3` and so on. For Lean `v4.38.0-rc1`, use
`v4.38.0-rc1-patch1`.

Then `import X86Float` for x86-64, `import AArch64Float` for AArch64, or
`import IEEEFloat` for the architecture-neutral core alone. Both
architecture libraries import the parts of the core they use. Every file
of the library is a `module`, so you can import it from `module` files
and from ordinary files. In a `module`, write `public import X86Float`,
and add `meta import X86Float` if you `#eval` or `#guard` the API.

## A first example

A value is a structure around its bit pattern: `IEEEFloat.F64` holds a
`UInt64`, and `⟨0x3FF0000000000000⟩` is 1.0. `F64.ofBits` takes a
`BitVec 64` instead.

```lean
import X86Float
open IEEEFloat X86Float

#eval F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩
  -- 0.1 + 0.2: IEEEFloat.F64.ofBits 0x3fd3333333333334#64
#eval toString (F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩)
  -- "3.0000000000000004e-1"
#eval F64.addWith .up ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩
  -- rounded up, with the flags: (F64.ofBits 0x3fd3333333333334#64, { precision := true, .. })
#eval F64.ofCLiteral? "0.1"
  -- C literal parsing with exact rounding: Except.ok (F64.ofBits 0x3fb999999999999a#64, { precision := true, .. })
#eval F64.cvtt32With ⟨0x7FF8000000000000⟩
  -- cvttsd2si of a NaN gives the integer indefinite and raises invalid:
  -- (-2147483648, { invalid := true, .. })
#eval C.Double.fmin F64.defaultNaN ⟨0x3FF0000000000000⟩
  -- C's fmin ignores a NaN: IEEEFloat.F64.ofBits 0x3ff0000000000000#64
```

The same on AArch64:

```lean
import AArch64Float
open IEEEFloat AArch64Float

#eval F32.add ⟨0x7FC00002⟩ ⟨0x7F800001⟩
  -- the signalling NaN wins and is quieted: IEEEFloat.F32.ofBits 0x7fc00001#32
#eval F32.minnmEnv { fz := true } ⟨0x7FC00000⟩ ⟨0x00000001⟩
  -- FPCR.FZ flushes the subnormal: ok +0 with { denormal := true, .. }
#eval F64.cvtnu32With ⟨0x41EFFFFFFFF00000⟩
  -- fcvtnu saturates: (4294967295, { invalid := true, .. })
#eval F32.toF16Env { ahp := true } ⟨0x7F800000⟩
  -- alternative half precision has no infinity: ok 0x7fff with { invalid := true, .. }
```

The values have `DecidableEq` (bitwise), `Hashable`, `Inhabited` (+0),
a `Repr` that reads back as `IEEEFloat.F64.ofBits 0x…#64`, and a `ToString`
that prints a finite value as the shortest decimal that reads back to the
same bits, and an infinity or NaN as `inf`, `-inf`, `qnan:0x…` or
`snan:0x…`. There are no
`+` or `<` instances: which `add` you mean depends on the architecture.

## Naming

Each operation comes in up to three forms. For x86 binary64 addition:

| Form | Type | Meaning |
|---|---|---|
| `F64.add a b` | `F64` | the default environment (MXCSR `0x1F80`, FPCR 0): round to nearest even, exceptions masked, the result alone |
| `F64.addWith rm a b` | `F64 × Flags` | rounding mode `rm : IEEEFloat.RoundingMode`, the result and the flags it raises; no other control-register bit applies, and it never traps |
| `F64.addEnv env a b` | `Outcome F64` | the whole control register (`X86Float.Env` is MXCSR, `AArch64Float.Env` is FPCR): flush modes, default NaN, masks and traps |

An operation that does not round, such as `min`, a comparison or a
truncating conversion, takes no `rm`: `F64.minWith a b`. Names follow
the instruction where the two architectures differ: x86 has `cvtt32`
(`cvttsd2si`), A64 has `cvtzs32` (`fcvtzs`), `cvtnu32` (`fcvtnu`) and
`madd` (`fmadd`, `a + n * m`). Theorems relating layers end in `_eq_spec`,
`_eq_ref` or `_eq_fast`.

x87 operations use the same scheme with the x87 status: `addWith rm`
returns `Ext × Status` (the flags and `C1`), and `addEnv env` takes the
control and status words (`X86Float.X87.Env`) and returns
`Option (X87.Step Ext)`. It is `none` when an unmasked exception is
pending, and when the control word's precision control is the reserved
value `PC = 01`. binary128 has
no `Env` form: the runtime routines read only the rounding mode, so a
caller holding an FPCR `env` writes `F128.addWith env.mode a b`.

## Where each format lives

| Format | Value type | x86-64 | AArch64 | C view |
|---|---|---|---|---|
| binary16 | `IEEEFloat.F16` | `X86Float.F16` | `AArch64Float.F16` | |
| bfloat16 | `IEEEFloat.BF16` | `X86Float.BF16` | `AArch64Float.F32.toBF16` (`bfcvt`) | |
| binary32 | `IEEEFloat.F32` | `X86Float.F32` | `AArch64Float.F32` | `float`: `X86Float.C.Single`, `AArch64Float.C.Single` |
| binary64 | `IEEEFloat.F64` | `X86Float.F64` | `AArch64Float.F64` | `double`: `X86Float.C.Double`, `AArch64Float.C.Double` |
| x87 80-bit | `X86Float.X87.Ext` | `X86Float.X87.Ext` | | `long double`, x86-64 System V: `X86Float.C.LongDouble` |
| binary128 | `IEEEFloat.F128` | | `AArch64Float.F128` | `long double`, AArch64 Linux: `AArch64Float.C.LongDouble` |

Integers are `Int32`, `Int64`, `UInt32` and `UInt64` (and `Int16` for
x87), and 128-bit integers are `BitVec 128`. The architecture-neutral
functions of a value type, such as `isNaN`, `sign`, `neg`, `abs` and
`toRat?`, are in `IEEEFloat.F64` and so on, and work with dot notation.

The specification of every operation, its NaN rules and its flags, with
bit examples, is [`docs/SPEC.md`](docs/SPEC.md).

## The host FPU

In compiled code, some default-environment binary32 and binary64
operations run on the host FPU, through core's `Float32` and `Float`:
`add`, `sub`, `mul`, `div` and `sqrt` on both architectures, x86 `fma`
and `fmadd132`/`213`/`231`, A64 `madd`, the conversions from 32- and
64-bit integers (`ofInt32`, `ofInt64`, `ofUInt32`, `ofUInt64`), and the A64
conversions to them (`cvtzs32`, `cvtzs64`, `cvtzu32`, `cvtzu64`). The
128-bit conversions and every other operation stay in integer code.
Proved `@[csimp]` lemmas make the native path give the same bits as the
specification, provided the calling thread's FPU control bits are in their
default state: MXCSR `0x1F80` on x86-64 (round to nearest, FTZ and DAZ
clear, every exception masked), FPCR 0 on AArch64. A NaN result never
comes from the host: a NaN operand goes straight to the integer
implementation, and a NaN result from the host is recomputed there, so
the architecture's NaN rules apply.

The Lean runtime never changes the control bits. If your program changes
them, for example in C code called over FFI, `F64.add` can return a
different result. Use `F64.addWith .nearestEven` or `F64.addEnv` instead:
the `…With` and `…Env` forms never use the host FPU. The native path can
set the host's sticky status bits (MXCSR bits 0 to 5, the FPSR cumulative
flags), so C code that reads them through FFI can see a change. The
library never reads them.

```lean
import X86Float

#eval (X86Float.F64.addWith .nearestEven ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩).1
  -- IEEEFloat.F64.ofBits 0x3fd3333333333334#64, the bits of F64.add, in integer code
```

## Sources

The rules come from IEEE 754-2019, then the architecture manual (the
Intel SDM for x86-64, read beside the AMD APM, and the Arm ARM, DDI 0487,
for AArch64), then C11 and its Annex F for the C views. The APM was
added as a source after the x86 rules were written, and the rules have
not yet been checked against it. Where
those say nothing, the rule is what the hardware does. Where the hardware
contradicts the SDM, the x87 specification follows the hardware only when
the AMD and Intel test machines agree with each other against the SDM,
and otherwise follows the SDM. For binary128 `long double`, which no manual
covers, it is what libgcc and glibc do when run as black boxes. Those
observed rules are a minority, and each is listed in
[`docs/SPEC.md`](docs/SPEC.md), *Sources, and what was observed*, with
the machine and library it was observed on (the CPU model and stepping,
and the kernel, glibc and GCC versions where they were recorded) and the
evidence. An observed rule is
claimed for the machines named there.

## How it is tested

The proofs relate the implementations to the specification. The
specification itself is tested against hardware and independent oracles;
[`tests/ORACLES.md`](tests/ORACLES.md) says what each one compares.

- **x86-64 hardware** (`tests/hw`, AMD EPYC 9R14): each of the 34 scalar
  SSE, SSE2 and FMA3 instructions in the harness runs on the CPU and is
  compared bit for bit, with all six flags and the trap outcome. In `ci`
  mode the fast implementation sees 2.5·10^6 random inputs per
  instruction in each of the four rounding modes, the reference
  implementation 2·10^5 and the specification 2·10^4, and the environment
  model runs in 15 MXCSR settings.
- **x87** (`tests/hw/x87`, AMD and Intel): conversions, arithmetic,
  comparisons and the consumer sequences, 2.5·10^6 random inputs per
  instruction in each rounding mode in `ci` mode. The control-word harness
  (`x87execdiff`) runs each instruction in its table under 156 control
  words, covering every precision control and the unmasked exceptions.
- **AArch64 hardware** (`tests/hw/a64`, AWS Graviton4): every A64 scalar
  instruction in scope at half, single and double precision. In `ci` mode
  the reference implementation sees 10^7 random inputs per instruction
  with FPCR 0, 2·10^5 in each directed rounding mode, and 2000 in each of
  the 64 FPCR settings that need no trap support. No FPCR trap-enable bit
  sticks on the Graviton4, so the script skips its trap grid there: the
  trap outcomes are checked against the Arm ARM's rules in
  `lake -d tests test`, not against hardware.
- **binary128**: the Lean implementation against the binary128 routines
  that compiled C calls on AArch64 Linux (libgcc and libm), run as black
  boxes on a Graviton4 (`tests/f128`).
- **Berkeley TestFloat**: arithmetic, conversions and comparisons at
  binary16, binary32 and binary64, with tininess after rounding (x86) and
  before rounding (A64).
- **binary16 and bfloat16**: against an independent oracle (`tests/half`).
- **Reference libraries**: softfloat-lean-code and FloatLib, in x86 and
  A64 forms.
- **glibc**: `strtod`, `strtof` and `strtold` for literal parsing, `printf`
  for printing.
- **`lake -d tests test`**, which needs no external tools: tiny formats
  exhaustively against a brute-force oracle, the compiled API against the
  reference implementation in all six rounding modes, the bit examples of
  `docs/SPEC.md`, the C view against the C contract, and core's `Float`
  against both architectures. It runs more than 47 million checks.

Fault injection breaks the models on purpose (an ulp off, a wrong NaN
payload, a flipped flag or zero sign, swapped operands) and checks that the
harnesses catch it.

## Running the tests

The tests are a separate Lake package in `tests/`, so depending on the
library builds none of them. Run every command from the repository root.

```bash
lake build                      # the libraries: IEEEFloat, X86Float, AArch64Float
lake -d tests test              # the tests that need no external tools
./scripts/audit.sh              # no sorry, axiom, extern or implemented_by; host floats only through the native path
make -C tests/hw && lake -d tests build hwdiff seqdiff && ./scripts/hw-tests.sh ci
                                # x86-64 hardware (on an x86-64 machine)
make -C tests/hw/a64 && lake -d tests build a64hwdiff && ./scripts/a64-hw-tests.sh ci
                                # AArch64 hardware (on an AArch64 Linux machine)
./scripts/fetch-testfloat.sh && lake -d tests build testfloat && ./scripts/testfloat-tests.sh ci
make -C tests/half && lake -d tests build halftest && ./scripts/half-tests.sh ci
./scripts/fetch-reflibs.sh && lake -d tests build refcheck && ./scripts/reflib-tests.sh ci
make -C tests/literals && lake -d tests build littest printtest
lake -d tests exe littest quick && lake -d tests exe printtest quick
./scripts/x87-hw-tests.sh ci && ./scripts/x87-arith-tests.sh ci   # x87 hardware
./scripts/f128-tests.sh quick x86                                 # binary128 non-NaN results
```

`.github/workflows/ci.yml` runs all of these, and the rest of the
scripts in `scripts/` cover the longer runs.

The tour is a [Verso](https://github.com/leanprover/verso) document,
`site/Demo.lean`, in its own Lake package, so Verso is never a dependency
of the library. Building it elaborates every Lean block and checks the
printed outputs against the page:

```bash
lake -d site exe demo-site --output _out    # _out/html-single/index.html
```

## Licence

Apache-2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
