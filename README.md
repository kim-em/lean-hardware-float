# lean-hardware-float

[![CI](https://github.com/kim-em/lean-hardware-float/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/kim-em/lean-hardware-float/actions/workflows/ci.yml)

Bit-exact IEEE 754 binary floating point, as performed by x86-64 scalar
SSE/SSE2 (and FMA3) instructions and by AArch64 (A64) scalar floating-point
instructions, in Lean 4: a specification over `Rat`,
executable reference and fast implementations proved equal to it, the theory
consumers need, and a C11 Annex F view.  See [`PLAN.md`](PLAN.md) for the
full design and [`STATUS.md`](STATUS.md) for progress.

A guided tour with live Lean is at
<https://kim-em.github.io/lean-hardware-float/>. It runs the same
computations on x86 and AArch64 and shows where they differ bit for bit.
It also covers the main theorems, C literals, Lean's own `Float`,
performance and testing.

It is meant to be the floating-point layer of x86-64 and AArch64
instruction semantics, such as Kraken's, and of a C semantics. On x86-64,
`addsd` and its relatives are these functions; on AArch64, `fadd` and its
relatives are. The library also relates Lean core's own `Float` and
`Float32` to both architectures, comparing results after mapping every NaN
to the canonical one (`docs/SPEC.md` §21). In compiled code, binary32 and
binary64 arithmetic in the default environment runs on the host FPU
through core's `Float32` and `Float`, behind proved `@[csimp]` lemmas that
give the same bits (§22). A NaN operand never reaches the host FPU: it
goes to the integer implementation. A NaN result from the host is thrown
away and recomputed there too, so the architecture's own NaN is returned.

## Lean toolchain

This repository pins `leanprover/lean4:v4.38.0-rc1` (see `lean-toolchain`)
and tracks every Lean release candidate and stable release. The policy
(PLAN.md, *Toolchains*) is that `lean-c-frontend`, `lean-verified-asm`,
`lean-verified-c-compiler`, Kraken and this library share one toolchain
and adopt each new one together; each repository's own `lean-toolchain` says
which toolchain it is on now, and during a bump they can differ for a while.
`scripts/consumer-tests.sh` builds lean-verified-asm with its own toolchain
against this checkout. Sharing the toolchain does not make this revision a
drop-in upgrade for them.
`decode` and `encode` are defined through core's `unpack` and `pack`, so
`unfold decode` does not give the field reading: use
`decode_eq_decodeFields` and `decodeFields` (and `encode_eq_encodeFields` and
`encodeFields`) for that. CI also builds the library on the latest stable Lean,
currently v4.37.0. Dependencies: Lean core and `Std` only.

## Using the library

Add it as a Lake dependency:

```toml
[[require]]
name = "hardwarefloat"
git = "https://github.com/kim-em/lean-hardware-float"
rev = "<commit>"
```

Then `import X86Float` for x86-64, `import AArch64Float` for AArch64, or
`import IEEEFloat` for the architecture-neutral core alone. Names in the
core are `IEEEFloat.*` (`IEEEFloat.Format`, `IEEEFloat.round`, …), and
the architecture layers are `X86Float.*` and `AArch64Float.*`.
The library uses the Lean module system with `@[expose]` definitions, so it
can be imported from both `module` files and ordinary files. In a `module`,
use `public import X86Float`, and add `meta import X86Float` to `#eval` or
`#guard` the API.
Values are `IEEEFloat.F16` (binary16), `BF16` (bfloat16), `F32` and `F64`,
structures around the bit pattern as a `UInt16`, `UInt32` or `UInt64`
(`⟨0x3FF0000000000000⟩`, or `F64.ofBits` of a `BitVec 64`), and `F128`
(binary128), the pattern as two `UInt64` halves (`F128.ofBits` of a
`BitVec 128`); integers are
`Int32`, `Int64`, `UInt32` and `UInt64`, and 128-bit integers `BitVec 128`.
An operation `op` runs in the default environment (MXCSR or FPCR at its
reset value), `opWith rm` rounds in `rm` and returns the flags too (an
operation that does not round takes no `rm`), and `opEnv env` takes the
whole MXCSR (x86 binary32 and binary64) or FPCR and returns the outcome with
trapped exceptions. binary128 has no `opEnv` form: a caller with an FPCR
`env` passes `env.mode` to `opWith` (`F128.addWith env.mode a b`); the
binary128 routines read no other FPCR control.

```lean
import X86Float
open IEEEFloat X86Float

#eval F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩       -- 0.1 + 0.2 = F64.ofBits 0x3fd3333333333334#64
#eval toString (F64.add ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩)  -- "3.0000000000000004e-1"
#eval F64.addWith .up ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩   -- result and MXCSR-order flags
#eval F64.ofCLiteral? "0.1"                                    -- C literal parsing, exact rounding
#eval F64.addEnv { Env.default with rc := .up } ⟨0x3FB999999999999A⟩ ⟨0x3FC999999999999A⟩
#eval F64.cvtt32With ⟨0x7FF8000000000000⟩                       -- (-2147483648, invalid): integer indefinite
#eval C.Double.fmin F64.defaultNaN ⟨0x3FF0000000000000⟩        -- C11 Annex F view
#eval F16.ofF64With .nearestEven ⟨0x3FF0020000000000⟩          -- (1.0, inexact): one rounding to binary16
```

The AArch64 layer (`import AArch64Float`):

```lean
import AArch64Float
open IEEEFloat AArch64Float

#eval F32.add ⟨0x7FC00002⟩ ⟨0x7F800001⟩                        -- sNaN beats qNaN: F32.ofBits 0x7fc00001#32
#eval F32.minnmEnv { fz := true } ⟨0x7FC00000⟩ ⟨0x00000001⟩     -- ok +0, IDC: the subnormal is flushed
#eval F64.cvtnu32With ⟨0x41EFFFFFFFF00000⟩                     -- (4294967295, IOC): saturates
#eval F32.toF16Env { ahp := true } ⟨0x7F800000⟩                -- ok 0x7fff, IOC: alternative half
#eval C.Double.fmin ⟨0x7FF8000000000000⟩ ⟨0x3FF0000000000000⟩   -- C fmin is fminnm: 1.0
#eval C.Double.toInt32AnnexF ⟨0x7FF8000000000000⟩              -- (0, IOC): (int)NaN saturates
```

The package has three libraries:

| Library | What |
|---|---|
| `IEEEFloat` | architecture-neutral IEEE 754 binary arithmetic: formats, encodings, rounding (generic in the tininess rule), the operations generic in an architecture `Policy`, literals and printing, and the theory that does not depend on an architecture |
| `X86Float` | x86-64 SSE: `x86Policy`, the specification, reference and fast implementations, MXCSR, the API and the C view; `import X86Float` also imports the `IEEEFloat` modules it is built on, whose names stay `IEEEFloat.*` |
| `AArch64Float` | AArch64 (A64): the FPCR model (`Env`), `aarch64Policy`, the specification of every A64 scalar instruction in scope at H/S/D (`AArch64Float.Spec`), trapped-exception outcomes, and the API `AArch64Float.F16`/`F32`/`F64` on the value types `IEEEFloat.F16`/`BF16`/`F32`/`F64`, defined as the specification and run through proved `@[csimp]` lemmas by the fast implementation `AArch64Float.Fast` (the core's `UInt64` kernels at the A64 policy, on the words of the value types, proved equal to the specification); the A64 theory (comparisons and `NZCV`, saturating float-to-integer, special-value class tables, identities, the FPCR environment theorems); the C view `AArch64Float.C` and its consumer facts |

The layers of `X86Float`:

| Layer | Where | What |
|---|---|---|
| Specification | `IEEEFloat/Spec/`, `IEEEFloat/Policy.lean`, `X86Float/Spec/` | `round` over `Rat` in six modes; every operation, generic in a `Policy`, stated for x86 as `IEEEFloat.Spec.* x86Policy`; the x86-only operations and theorems in `X86Float.SSE`; NaN rules and flags (`docs/SPEC.md`) |
| API | `X86Float/API.lean`, `APIEnv.lean`, `APIHalf.lean` | `F32`/`F64`/`F16`/`BF16` on the value types `IEEEFloat.F32`/`F64`/`F16`/`BF16`, defined as the specification |
| Reference and fast implementations | `IEEEFloat/Ref/`, `X86Float/Ref/`, `X86Float/Fast/` | the reference is `IEEEFloat.Ref.* x86Policy`; the fast implementation is `X86Float.Fast.F16`/`BF16`/`F32`/`F64` and `C.Fast.Double`/`Single`; both proved equal to the specification; the `F16`/`BF16`/`F32`/`F64` API runs the fast code through proved `@[csimp]` lemmas |
| Environment | `X86Float/Env.lean` | MXCSR: rounding control, FTZ, DAZ, masks, sticky flags, faults |
| Literals and printing | `IEEEFloat/Literal/`, `X86Float/Literal/` | C11 floating constants (proved parser and exact conversion), hex and shortest decimal printing, and the Clinger fast path; the x86 and AArch64 layers add the `F32`/`F64` entry points |
| C view | `IEEEFloat/C/` (the target-independent part), `X86Float/C/Basic.lean` (definitions), `X86Float/C.lean` (with the hooks) | `C.Double`/`C.Single`, Annex F semantics, the payload-agnostic `NaNRel` |
| Theory and consumer facts | `IEEEFloat/Theory/`, `X86Float/Theory/`, `X86Float/Consumer/` | characterisation, exactness, scaling, double rounding, class tables, consumer instruction sequences |
| Lean core `Float` | `IEEEFloat/Core/`, `X86Float/LeanFloat*.lean` | theorems relating core's `Float` and `Float32` to the specification and the API |
| Native path | `X86Float/Native.lean` | the default-environment binary32 and binary64 arithmetic, and the conversions from integers, compiled to core's `Float32` and `Float` operations; NaN operands and NaN results take the integer implementation, and the conversions to integers (`cvtt32`, `cvtt64`) stay on it |

The AArch64 specification follows the Arm ARM (DDI 0487) pseudocode. Its
rules and bit examples are in `docs/SPEC.md` §18. Its C view
(`AArch64Float.C`) implements most C operations as a single A64
instruction and proves that each result is one the core C contract
permits. A few are not single instructions: `copysign` is a bit
operation, and `toInt32?` and the other ordinary-C conversions return
`none` on undefined inputs through `Spec.toInt?`; it and the consumer facts of `AArch64Float.Consumer` are in §19.
The FPCR interactions of `bfcvt` (`AArch64Float/Theory/BFCvt.lean`) are
in §20. `AArch64Float/LeanFloat*.lean` and `AArch64Float/Native.lean` are
the A64 counterparts of the core `Float` bridge and the native path.

C's `long double` is covered for both platform ABIs this library targets.
Under the System V x86-64 ABI it is the x87 80-bit format
(`X86Float.X87`, on the value type `X86Float.X87.Ext`): the encodings, including the unsupported ones,
conversions, literals and printing, arithmetic and comparisons, the full
control word (precision control and unmasked exceptions) and the C view
`X86Float.C.LongDouble` (`docs/SPEC.md` §23–§27). The arithmetic and
control-word behaviour is checked against AMD and Intel hardware; literals
and printing against glibc. (MSVC's x86-64 `long double` is binary64,
which is `C.Double`.) On AArch64 Linux it is binary128
(`AArch64Float.F128`, on `IEEEFloat.F128`), specified from the AArch64 runtime routines used as
black-box oracles, with its C view `AArch64Float.C.LongDouble` (§28).

The x86 specification follows the Intel SDM throughout. That includes FMA
`0 × ∞ + qNaN`, which returns the quiet NaN `z` and raises no invalid
(Vol. 1 Table 14-17). AMD Zen 4 hardware agrees.

## Building and testing

The tests are a separate Lake package in `tests/`. A downstream git
`require` checks out `tests/` with the rest of the repository but builds
none of it: only the three libraries. Run every command from the
repository root: `lake -d tests ...` selects the test package, and its
executables land in `tests/.lake/build/bin`.

```bash
lake build                      # the libraries (IEEEFloat, X86Float, AArch64Float)
lake -d tests test              # unit and exhaustive tests
./scripts/audit.sh              # no sorry/axiom/extern/implemented_by/host floats
make -C tests/hw                # hardware driver (x86-64 only)
lake -d tests build hwdiff seqdiff && ./scripts/hw-tests.sh ci   # hardware differential tests
./scripts/fault-injection.sh tiny-spec core-types   # named lines of tests/fault-matrix.txt; each must catch broken models
lake -d tests exe litbench --check tests/lit-bench-baseline.txt   # literal/printing time per call
make -C tests/literals && lake -d tests build littest printtest
lake -d tests exe littest quick && lake -d tests exe printtest quick   # literals against strtod/strtof, printing against glibc
./scripts/fetch-testfloat.sh && lake -d tests build testfloat && ./scripts/testfloat-tests.sh ci
                                # Berkeley TestFloat, pinned: the x86 and A64 forms
make -C tests/half && lake -d tests build halftest && ./scripts/half-tests.sh ci
                                # binary16/bfloat16 against the tests/half oracle
./scripts/half-tests.sh sweep f16 add rne   # one exhaustive 2^32 sweep
lake -d tests exe testfloat --arch a64   # the A64 forms against TestFloat (tininess before rounding)
lake -d tests exe a64bfcvt spec --fpcr c00000   # bfcvt on every binary32 operand in one FPCR, against its oracle
./scripts/a64-bfcvt-tests.sh list       # the bfcvt sweeps (8 shards, run locally, not in CI)
./scripts/fetch-reflibs.sh && lake -d tests build refcheck && ./scripts/reflib-tests.sh ci
                                # cross-check against the reference libraries (x86 and A64 forms)
```

On an AArch64 Linux machine (the A64 hardware driver and harness):

```bash
make -C tests/hw/a64 && lake -d tests build a64hwdiff
./scripts/a64-hw-tests.sh ci    # driver checks, self-check, differential tests (ref, api, spec, host, kat)
lake -d tests exe a64hwdiff --model ref --n 100000 --envs all   # one model in every non-trap FPCR setting
lake -d tests build a64sweep bench
./scripts/a64-sweep-tests.sh list                     # the exhaustive sweeps (binary32 unary, binary16 pairs)
./scripts/a64-sweep-tests.sh one fadd_h 0 pairs       # one whole sweep against the hardware
tests/.lake/build/bin/bench --check tests/bench-a64-baseline.txt 1000000 a64   # the A64 performance targets
./scripts/a64-bfcvt-hw.sh all   # bfcvt against the hardware (FEAT_BF16), all FPCR settings that matter
```

Oracle contracts are in [`tests/ORACLES.md`](tests/ORACLES.md).

### The tour page

The tour is a [Verso](https://github.com/leanprover/verso) document,
`site/Demo.lean`, in its own Lake package (`site/`), so Verso is never a
dependency of the libraries. Its Lean blocks are elaborated, and their
`#guard`s checked, and their printed outputs compared with the page's
text, when it builds. Build and render it from the repository root with

```bash
lake -d site exe demo-site --output _out    # _out/html-single/index.html
```

The first build fetches and compiles Verso (a few minutes). The Pages
workflow (`.github/workflows/pages.yml`) publishes it from `main`.

## Licence

Apache-2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
