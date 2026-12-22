# lean-hardware-float: x86-64 and AArch64 scalar floating point in Lean 4

## Goal

A Lean 4 library giving the exact, bit-level behaviour of IEEE 754 binary
floating-point arithmetic as performed by two architectures:
- **x86-64** scalar SSE/SSE2 and FMA3 instructions;
- **AArch64** scalar floating-point instructions (the A64 instruction set,
  Advanced SIMD and floating-point registers used as scalars).

The headline formats are binary32 and binary64 on both architectures,
with binary16 natively on AArch64. For each architecture the *default
environment* comes first: round-to-nearest-even, exceptions masked or
untrapped, no flushing of subnormals. After that, the whole
floating-point environment is covered:
- **x86-64:** the MXCSR: rounding control, flush-to-zero (FTZ),
  denormals-are-zero (DAZ), the sticky flags, and unmasked exceptions;
- **AArch64:** the FPCR and FPSR: rounding mode (`RMode`), flush-to-zero
  (`FZ`, and `FZ16` for half precision), default-NaN mode (`DN`), the
  alternative half-precision format (`AHP`), the cumulative exception
  flags, and trapped exceptions where the implementation supports them.

Milestones 20 and 21 added C's `long double` for two ABIs: the x87
80-bit extended format under the System V x86-64 ABI, and binary128 on
AArch64 Linux. (MSVC's x86-64 `long double` is binary64.) They are not
part of the Definition of done (see *Milestones*). Nor are milestones
22–25, which add rounding to an integral value, the C library functions
that Annex F specifies exactly, the x87 scaling and remainder
instructions, and the C library's text conversions.

The library has a shared core and one layer per architecture:
1. **Core (architecture-neutral).** Formats, encodings, values and
   classification; `round` over Lean core's `Rat`, generic in the format,
   the rounding mode and the tininess-detection rule; the exact rational
   results of every operation; literal conversion and printing; the
   general theory; the C-level notion of a *permitted* result.
2. **Architecture policy.** Everything an architecture decides beyond
   "round the exact result": which NaN is returned and how, the default
   NaN, special cases such as `0 × ∞ + qNaN`, tininess detection,
   flushing, float-to-integer out-of-range results, the min/max and
   comparison instructions, and the environment register. Each
   architecture is one instantiation, and operations are specified once,
   generically, in terms of a policy.
3. **Per-architecture layers** (`X86Float`, `AArch64Float`), each with:
   - **Specification:** the generic operations at that architecture's
     policy, plus the architecture-only instructions;
   - **Implementation:** a slow, obviously correct reference
     implementation, and fast executable functions on bit patterns, both
     proved equal to the specification;
   - **Theory:** the per-architecture corollaries consumers need;
   - **C view:** the C11 Annex F operations and conversions on top of
     that architecture's instructions, proved to give results the core's
     C-level predicate permits.

It is designed to be the shared floating-point vocabulary for these
consumers:
- a C semantics and frontend (`github.com/kim-em/lean-c-frontend`), where
  `double` and `float` operations, literal conversion and constant folding
  use this library. Its target-independent reasoning uses the core's
  permitted-result predicate;
- instruction semantics such as Kraken's
  (`github.com/AeneasVerif/kraken`), which covers both x86-64 and
  AArch64. On x86-64, `addsd` and its relatives are these functions. On
  AArch64, `fadd` and its relatives will be, once Kraken has
  floating-point semantics there;
- an assembly layer (`github.com/kim-em/lean-verified-asm`), whose x86-64
  builtin instruction sequences are proved against this library.

Proving that a C float operation compiles to the matching instruction, on
either architecture, should then follow by definition.

## Scope

**In scope, shared**
- **Formats.** A generic binary format, given by an exponent width and a
  precision. The specification works on a format's encoding `Bits f`,
  the `BitVec` of its width. The API works on value types:
  `IEEEFloat.F16`, `BF16`, `F32`, `F64` and `F128`, and `X86Float.X87.Ext`
  for the x87 format.
  - binary32 and binary64 are the primary instances, with fast
    implementations and hardware testing on both architectures;
  - binary16 is a primary instance on AArch64, which has native
    half-precision arithmetic (`FEAT_FP16`); on x86-64 it is a secondary
    instance. Its API (`X86Float.F16`) has the arithmetic, `fma`,
    `min`/`max`, the comparisons and the conversions, in `…With` and
    default forms, with the results the SSE rules give at this format.
    It has no `…Env` forms, and it does not model F16C or AVX512-FP16.
    x86-64 has no SSE arithmetic at this format, so the operations are
    tested against the `tests/half` oracle, whose integer part is itself checked
    against F16C, SSE and AVX512-BF16 instructions where the hardware has
    them;
  - bfloat16 is a secondary instance, specified and tested exhaustively
    against the specification, with AArch64's `BFCVT` conversion where
    the hardware has `FEAT_BF16`;
  - binary128 is `long double` on AArch64 Linux (see *In scope,
    binary128*);
  - the x87 extended format is `long double` under the System V x86-64
    ABI (see *In scope, x87*). Its values are those of the generic format
    `⟨15, 64⟩`, and it has its own 80-bit encoding layer;
  - tiny formats are used for exhaustive testing of the generic
    algorithms.
- **Rounding.** All five IEEE 754 rounding-direction attributes, plus
  round-to-odd as an internal mode used by the theory. Each
  architecture's rounding-mode settings map onto four of these. Both
  IEEE 754 tininess-detection rules (before and after rounding) are
  supported, since the two architectures differ.
- **Literals and printing,** which are architecture-neutral:
  - correctly rounded conversion from C floating constants:
    `ofDecimal (m : Nat) (e : Int)`, `ofHex (m : Nat) (e : Int)`, and
    string parsers for the C11 constant grammar;
  - exact hex-float printing for finite values, plus a bit-preserving
    printed form for NaNs;
  - shortest round-trip decimal printing, proved correct.
- **Classification and decoding:** zero, subnormal, normal, infinity,
  quiet NaN and signalling NaN, plus `toRat?` for finite values.
- **Float to integer, specification form:** `toInt32? : F64 → Option
  Int32` and so on, for all four integer types and every format. It
  truncates toward zero and returns `none` when the input is NaN or the
  truncated value is out of range. A rounding-mode variant serves
  AArch64's rounding conversions.
- **C view:** the Annex F operations and conversions that a C semantics
  and the assembly library's builtins need (see *C view*), on each
  architecture, and the shared permitted-result predicate.

**In scope, x86-64.** Each operation has the exact SSE result, including
NaN payloads and zero signs, together with the exception flags it raises:
- `add`, `sub`, `mul`, `div` and `sqrt`;
- `fma` with the FMA3 operand orders (see *Specification*);
- `neg` and `abs`, which are sign-bit operations;
- `min` and `max` with the SSE `minss`/`minsd`/`maxss`/`maxsd`
  semantics. When either operand is a NaN, or both are zeros, the result
  is the second (source) operand, unchanged;
- comparisons: the IEEE predicates `eq`, `lt`, `le` and `unordered`, plus
  the `ucomis*`/`comis*` flag triple (ZF, PF, CF) and their differing
  invalid-flag behaviour;
- conversions between `f32` and `f64` in both directions, with SSE NaN
  payload behaviour;
- integer to float, from `Int32`, `Int64`, `UInt32` and `UInt64`, to
  every format;
- float to integer, matching `cvttss2si`/`cvttsd2si` at widths 32 and 64.
  It truncates. A NaN or an out-of-range input gives the integer
  indefinite value `0x80…0` and raises invalid;
- the MXCSR environment: rounding control, FTZ, DAZ, the exception masks,
  and the six sticky flags (invalid, denormal operand, divide-by-zero,
  overflow, underflow, precision). An operation under an unmasked
  exception gives a fault outcome.

**In scope, AArch64.** Each operation has the exact A64 result, including
NaN payloads and zero signs, together with the cumulative exception flags
it raises (`IOC`, `DZC`, `OFC`, `UFC`, `IXC`, `IDC`), for half, single and
double precision:
- `fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt` and `fnmul`;
- the fused multiply-adds `fmadd`, `fmsub`, `fnmadd` and `fnmsub`;
- `fneg` and `fabs`, which are sign-bit operations;
- `fmin`/`fmax` (NaN-propagating) and `fminnm`/`fmaxnm` (IEEE 754-2008
  `minNum`/`maxNum`: a quiet NaN loses to a number);
- comparisons: `fcmp` and `fcmpe`, giving the `NZCV` flags, with their
  differing invalid-flag behaviour; the IEEE predicates as for x86-64;
- `fcvt` between half, single and double precision, with A64 NaN
  behaviour and the `AHP` alternative half-precision format;
- integer to float: `scvtf` and `ucvtf` from 32-bit and 64-bit
  registers, to every format;
- float to integer: `fcvtzs`/`fcvtzu` (toward zero) and the rounding
  conversions `fcvtns`/`fcvtnu`, `fcvtas`/`fcvtau`, `fcvtms`/`fcvtmu`
  and `fcvtps`/`fcvtpu`, at widths 32 and 64, to `W` and `X` registers.
  These saturate: a NaN gives 0, and a value whose *rounded* integer is
  out of range gives the nearest bound; both raise invalid;
- the FPCR/FPSR environment: `RMode`, `FZ`, `FZ16`, `DN`, `AHP`, the
  cumulative flags, and trapped exceptions (the trap enable bits) on
  implementations that support trapping, with `AH`, `FIZ` and `NEP`
  fixed at 0;
- `bfcvt` (single to bfloat16) where the hardware has `FEAT_BF16`.

**In scope, x87 (milestone 20).** C's `long double` on x86-64 is the x87
80-bit double extended-precision format. Each operation has the exact x87
result, including NaN payloads, zero signs and the treatment of
non-canonical encodings, together with the status-word flags it raises
(see *x87 extended* under *Specification* for the rules):
- the 80-bit encoding, with its explicit integer bit, decoded into the
  canonical values of the generic format `⟨15, 64⟩` and the four
  non-canonical classes (pseudo-denormals, unnormals, pseudo-infinities
  and pseudo-NaNs); classification, including the `fxam` classes;
- `fchs` and `fabs`, which are sign-bit operations on every encoding;
- loads and stores: `fld` with `m32fp`, `m64fp` and `m80fp` operands,
  `fst`/`fstp` with `m32fp` and `m64fp`, and `fstp m80fp` (there is no
  `fst m80fp`), so conversions to and from binary32 and binary64;
- integer conversions: `fild` from 16, 32 and 64 bits, `fist`/`fistp`
  (rounding under the control word) and `fisttp` (truncating) to 16, 32
  and 64 bits, with the integer indefinite value for NaN and out-of-range
  inputs; the specification forms `toInt32?` … `toUInt64?` and the
  128-bit ones (`toInt128?`, `toUInt128?`, and `ofInt` from 128-bit
  integers), which have no instruction;
- `fadd`, `fsub`, `fsubr`, `fmul`, `fdiv` and `fdivr`, in their
  encodable register forms (`ST(0), ST(i)`, `ST(i), ST(0)` and the
  popping `ST(i), ST(0)` forms) and memory-operand forms (`m32fp`,
  `m64fp`, `m16int`, `m32int`), and `fsqrt` (on `ST(0)` only), at
  precision control *extended*;
- `fma` at the x87 format, correctly rounded. x87 has no fused
  multiply-add instruction, so this is a library operation, not an
  instruction model (see *x87 extended*);
- comparisons: `fcom`/`fcomp`/`fcompp`, `fucom`/`fucomp`/`fucompp`,
  `fcomi`/`fcomip`, `fucomi`/`fucomip`, `ftst`, with the condition codes
  `C0`, `C2`, `C3` or the `ZF`/`PF`/`CF` triple, and the IEEE predicates;
- the x87 environment as a value-level API needs it: the control word's
  rounding control, exception masks and precision control, and the
  status word's six sticky flags and `C1`. Unmasked exceptions and the
  single and double precision-control settings are modelled too (part
  20d);
- decimal and hexadecimal literals correctly rounded to the x87 format
  (`strtold`), and hex and shortest decimal printing;
- the C view `C.LongDouble` on x86-64, and the instruction sequences
  compilers use for the unsigned 64-bit conversions.

**In scope, binary128 (milestone 21).** C's `long double` on AArch64 is
IEEE 754 binary128. No A64 instruction operates on it; compiled code calls
soft-float library routines. The specification is the generic one at
`Format.binary128`, with a stated policy (see *binary128* under
*Specification*):
- encoding, classification, decoding, `neg` and `abs`;
- `add`, `sub`, `mul`, `div`, `sqrt` and `fma`, in the four rounding
  modes, with the exception flags;
- comparisons and the IEEE predicates;
- conversions to and from binary16, binary32 and binary64, and to and
  from signed and unsigned integers of 32, 64 and 128 bits, truncating
  to integers as C requires;
- literals and printing at binary128;
- the C view `C.LongDouble` on AArch64.

**In scope, milestones 22–25.** These extend the library after the
Definition of done (see *Rounding to integral, exact library functions
and the x87 scaling and remainder instructions* under *Specification*,
*C text conversions* under *Literals and printing*, and *Testing* item
12):
- rounding to an integral value: IEEE 754 `roundToIntegral` in the five
  rounding directions and `roundToIntegralExact`, as the instructions
  give it on each architecture (SSE4.1 `roundss`/`roundsd`, x87
  `frndint`, A64 `FRINTN`, `FRINTA`, `FRINTP`, `FRINTM`, `FRINTZ`,
  `FRINTI`, `FRINTX` and the `FEAT_FRINTTS` forms `FRINT32Z`,
  `FRINT32X`, `FRINT64Z`, `FRINT64X`), and the C functions `rint`,
  `nearbyint`, `trunc`, `floor`, `ceil`, `round`, `roundeven`, `lrint`
  and `llrint` (milestone 22);
- the C library functions that Annex F specifies exactly: `fmod`,
  `remainder`, `remquo`, `frexp`, `ldexp`, `scalbn`, `scalbln`, `ilogb`,
  `logb`, `nextafter`, `nexttoward` and `fdim` (milestone 23);
- the x87 instructions `fscale`, `fxtract`, `fprem` and `fprem1`
  (milestone 24);
- the C text conversions: the `strtod` grammar, the `printf`
  floating-point conversions `%a`, `%e`, `%f` and `%g` with their flags,
  width and precision, and `toShortestDecimal` on infinities and NaNs
  (milestone 25).

Each is provided for every format the library has on that architecture:
binary16 (A64 instructions only), binary32 and binary64 on both, the x87
format on x86-64 and binary128 on AArch64.

**Out of scope**
- The x87 register stack: `TOP`, the tag word, stack overflow and
  underflow, and so the stack-fault flag `SF` and the stack meaning of
  `C1`. Operations take and return values, as the SSE operations do, and
  the stack is the instruction semantics' responsibility (see *x87
  extended*). Also `fsave`/`frstor`/`fxsave`/`fldenv` and the other
  state-management instructions, the `B` and `ES` status bits outside the
  unmasked-exception outcome of part 20d, and the infinity-control bit
  (which has no effect on x86-64).
- x87 instructions outside *In scope, x87* and *In scope, milestones
  22–25*: the transcendental instructions, the BCD
  instructions `fbld`/`fbstp`, the constant loads (`fld1`, `fldz`,
  `fldpi` and the others), and `ficom`/`ficomp`.
- `long double` on 32-bit x86, and x87 evaluation of `float` and `double`
  expressions (`FLT_EVAL_METHOD = 2`). x86-64 evaluates them with SSE.
- binary128 hardware behaviour, since neither architecture has
  binary128 instructions. On AArch64, binary128 is modelled through the
  soft-float oracle of milestone 21. x86-64's `__float128` is not a
  modelled type, though its library routines may serve as an extra
  oracle for non-NaN results.
- Decimal floating point.
- Transcendental functions (`fsin`, `fcos`, `fptan`, `fpatan`, `f2xm1`,
  `fyl2x`, `fyl2xp1` and the C library's `exp`, `log`, `sin` and the
  rest), and reciprocal and square-root estimates (`frecpe`, `frsqrte`
  and their steps). These can be added later as an extension.
- The AVX-512 `vrndscaless`/`vrndscalesd` and `vreducess`/`vreducesd`,
  and the vector forms of `roundps`/`roundpd` and `FRINT*`.
- AArch64 `FPCR.AH = 1` (`FEAT_AFP`, alternate floating-point handling)
  and `FPCR.FIZ`/`NEP`. The specification fixes all three at 0. Adding
  `AH = 1` is a later extension, done only once hardware with `FEAT_AFP`
  is available for testing.
- AArch64 fixed-point conversions (the `#fbits` forms of
  `scvtf`/`fcvtzs`), the scalar SIMD&FP-register forms of the integer
  conversions, vector (non-scalar) operations, SVE, and Streaming SVE
  mode. The model and the hardware harness assume non-streaming
  execution, where the trap enables behave as stated (in streaming mode
  without `FEAT_SME_FA64` they are ignored).
- NaN policies for architectures other than x86-64 and AArch64. The
  policy abstraction makes a third architecture possible, but none is
  planned.

## Ground rules

- **Licence:** Apache-2.0. Add `LICENSE` (the full Apache License 2.0
  text) and a `NOTICE` file with copyright "Lean FRO, LLC" in the first
  commit.
- **Provenance:** write the specification and the theory from IEEE
  754-2019, the Intel SDM and the AMD64 Architecture Programmer's Manual
  (x86-64), and the Arm Architecture Reference Manual for A-profile,
  DDI 0487 (AArch64). The Arm ARM's pseudocode may
  be read and followed; write the Lean definitions in this library's own
  way rather than transliterating it line by line.
  - Two permissively licensed libraries may be consulted as references and
    used as test oracles: `github.com/kaznak/softfloat-lean-code`
    (Apache-2.0) and `github.com/lean-dojo/FloatLib` (MIT). Pin both to
    exact revisions.
  - Code adapted from either keeps that project's copyright and licence
    notice, in a header on the adapted file and in a `NOTICE` file. Don't
    copy FloatLib's separately licensed benchmark inputs or other bundled
    third-party material.
  - Do not adapt FloatLib's rounding-theory layer, and do not read or
    adapt any other Lean, Coq or Isabelle floating-point formalisation.
    Organise the theory in this library's own way, with its own names.
  - The one exception is Lean core's `Float` model (`Init/Data/Float`),
    which milestone 17 must read because it is the subject of the bridge
    theorems. It is not a source for this library's specifications.
  - **`long double` (milestones 20 and 21).** The x87 rules come from the
    Intel SDM alone: Vol. 1 chapters 4 and 8 (the data types, the
    unsupported encodings, the control and status words, the NaN table
    and the exception rules), and the Vol. 2 instruction pages. binary128
    comes from IEEE 754-2019, with C11 Annex F for the C view. The two
    reference libraries are not consulted for either format; if they
    implement it, they may be run as black-box oracles, as below.
  - **Black-box oracles.** The hardware, and the system's libraries
    (libgcc or compiler-rt soft-float routines such as `__addtf3`,
    glibc's `strtold`, `printf`, `fmal` and `sqrtl`), are used only by
    running them on inputs and comparing outputs. Their source code,
    their tests and their implementation notes are never read. A rule
    observed on an oracle and not stated by a permitted source is written
    down as an observation, with the runs that show it (see *binary128*).
  - Which format `long double` has on each target is an ABI fact (the
    System V x86-64 psABI and the AAPCS64). The plan records it, and the
    test harnesses confirm it on each machine through `LDBL_MANT_DIG` and
    `sizeof(long double)`. The ABI documents are not a source for any
    floating-point rule.
- **Language and dependencies:** Lean 4 and Lake, with Lean core and `Std`
  only. No Mathlib and no Batteries, so that Kraken and other projects can
  depend on this library cheaply. The reference libraries are built in a
  separate CI job and are never dependencies of this library. Everything in
  the implementation layer is executable.
- **Toolchains.**
  - **Toolchain: the one in `lean-toolchain`.** All four repositories
    (`lean-c-frontend`, `lean-verified-asm`, `lean-hardware-float`,
    `lean-verified-c-compiler`) and Kraken use this same toolchain, so
    everything builds in one process.
    - Kraken is `kim-em/kraken` at the commit in
      `tests/consumers/pins.txt`.
    - Bump the toolchain only for all four repositories and Kraken at
      once.
  - CI also builds on the latest stable Lean, so that future bumps are
    cheap. When stable is older than the pinned toolchain, the library
    (`lake build`) must still build on it. The rest of the stable job is
    advisory, but the stable library build must pass before a release tag.
  - **Release tags.** Once this library's PLAN.md is essentially complete
    (the Definition of done is met, apart from items recorded as blocked
    upstream; milestones 20 to 25 are not part of it), tag a release
    for every Lean stable release and every
    release candidate from then on. Before that, don't tag. The tag is
    named after the toolchain (for example `v4.37.0-rc2`) and points at a
    commit of `main` whose `lean-toolchain` is that toolchain and whose
    checks pass, in CI or in a local run recorded in `STATUS.md`,
    including the stable library build, so downstream projects
    can pin a tag that matches their toolchain. A further release on a
    toolchain that already has a tag gets the suffix `-patch1`,
    `-patch2`, … (for example `v4.38.0-rc1-patch1`), and tags never move.
    - Tags follow the lockstep bumps: a toolchain that `main` never adopts,
      such as a release candidate superseded before every repository was
      ready, gets no tag. Don't backfill tags on side branches.
    - Each repository's agent tags its own repository, after its
      dependencies among the four repositories have a tag for that
      toolchain, and records the tag in STATUS.md. Kraken is outside this
      policy: a Kraken commit that the repository's CI, or a local run
      recorded in STATUS.md, tests on that toolchain is enough. The other three repositories follow the same policy.
- **Proofs:** `sorry`, `axiom`, `@[extern]` and `@[implemented_by]` are
  forbidden in this library. Audit theorem dependencies to confirm that
  only Lean's standard axioms are used. The only host float operations
  allowed in compiled code are core `Float`/`Float32` operations that core
  defines through its logical model (`Float.Model`), reached only from
  the native entry points of milestone 18 through proved `@[csimp]`
  lemmas.
  - The audit lists the allowed primitives and the native entry points.
    It checks the compiled call graph after `@[csimp]` substitution, so
    that those primitives are reached only through those entry points.
    Callers of the entry points, such as the C view's `C.Double.add`,
    reach the native path through them, and that is allowed.
  - Using core's pure model types (`Float.Model.Format`, `UnpackedFloat`,
    pack and unpack) in definitions and theorems is allowed from
    milestone 19 on, and grants no host execution.
  - Every other host float operation, and every operation core leaves
    opaque, stays out of execution paths.
- **CI.** Set it up in milestone 1, before other work:
  - `.github/workflows/ci.yml` runs on every push and PR, on
    `ubuntu-latest` (x86-64). It installs elan from `lean-toolchain`,
    caches `~/.elan` and `.lake` keyed on the toolchain and
    `lake-manifest.json`, runs `lake build` and the whole test suite, and
    runs the audit for forbidden constructs (`sorry`, `axiom`, `@[extern]`,
    `@[implemented_by]`).
    The x86-64 hardware differential tests run on the x86-64 runner,
    and the AArch64 ones on a hosted arm64 runner (`ubuntu-24.04-arm`).
    The workflow builds Berkeley TestFloat.
  - Dependencies are fetched from their public GitHub repositories at the
    commits pinned in `lake-manifest.json`, never through local paths.
    Bumping a dependency is an ordinary commit that CI checks.
  - A scheduled nightly workflow runs the long jobs (large random test
    ranges and benchmarks). The exhaustive 2³² sweeps are not run in CI
    (*Testing*, item 4).
  - Third-party test inputs are fetched by the workflow at pinned versions
    with checksums, and cached.
  - Main is always green: a red CI run on main is fixed before any other
    work. `README.md` shows the CI status badge.
- **Working practice.**
  - Work on topic branches. Never push directly to `main`.
  - **Questions for the human go through the `decisions-ledger` skill.**
    This covers every decision or question that needs the human,
    including every Kraken PR offer and every `needs-human-review` PR. Use
    the skill's numbered decision files and its end-of-turn list, and
    don't ask questions inline. Never block on an answer: carry on with
    other work, and act on the answer when it comes.
  - **Use subagents freely.** Run independent pieces of work in
    parallel: separate proofs, test harnesses, instruction families,
    language features, and investigations.
    - Give each subagent its own git worktree and branch, and a precise
      brief.
    - Subagents follow every rule in this plan, including the provenance
      rules, and their briefs must say so.
    - Subagents don't open or merge PRs on `main`, and don't touch other
      repositories. You integrate their work, and it goes through the
      normal CI, Codex review and merge process.
  - Open a PR at each significant point: the end of a milestone, or a
    substantial coherent part of one. PR size is not a concern.
  - **Second opinion from Codex.** Once CI, or the recorded local checks, pass, get an independent
    review from Codex using the `gpt-6.2-sol` model, run from the
    repository root on the PR branch:

    ```bash
    git fetch origin main
    codex review \
      -c model=global.openai.gpt-6.2-sol \
      -c model_reasoning_effort=high \
      "Review the changes on this branch relative to origin/main \
       (git diff origin/main...HEAD). Look for correctness bugs, proofs \
       that are unsound or vacuous (for example, false or unused \
       hypotheses, or statements weaker than PLAN.md requires), tests \
       that cannot fail, and departures from PLAN.md. List each finding \
       with its severity and file:line." \
      > /tmp/codex-review-$(git rev-parse --short HEAD).md 2>/dev/null
    ```

    - `codex review` prints the final review on stdout. Stderr is its
      working transcript; discard it, or keep it when debugging.
    - Don't combine `--base` with a prompt; the CLI rejects that, which
      is why the prompt names the diff itself.
    - Large PRs take a while, so allow up to an hour.
  - Post the review verbatim as a PR comment, headed with the commit it
    reviewed: `gh pr comment <PR> --body-file <file>`.
  - Address every finding, with a fix or with a reasoned reply in the PR.
    If the fixes are substantial, run the review again on the new head.
  - Then squash-merge the PR yourself (`gh pr merge --squash`), and
    continue.
  - **Changes that wait for the human** instead of being merged by you:
    changes to this `PLAN.md`, and to the specification layer's definitions once
    `docs/SPEC.md` is complete. Label such a PR
    `needs-human-review`, and carry on with other work meanwhile.
  - **Interface changes across repositories** land in the producing
    repository first. Each consumer then updates its pinned commit in a
    separate PR.

## Provenance of observed rules

`docs/SPEC.md`, *Sources, and what was observed*, lists every rule that
is observed rather than specified, with its machines and evidence.

- **Records.** Every observation report starts with a header giving the
  CPU vendor, family, model and stepping, the microcode revision
  (`/proc/cpuinfo`), the kernel, and the versions of glibc and of the
  compiler and runtime library that built and ran it. On AArch64 the
  header gives `MIDR_EL1` in place of family, model and stepping. The
  report is committed, under a directory named after the machine as
  `tests/hw/x87/observations/` does. A check whose report is not committed
  is not evidence for a row of the table.
- **Scope of a claim.** An observed rule is claimed for the machines in
  its row. Documentation that says "x86-64" or "AArch64" for an observed
  rule says which machines were run.
- **The AMD APM.** The AMD64 Architecture Programmer's Manual is a source
  for x86-64, read beside the SDM. A rule on which the SDM and the APM
  disagree is recorded in `STATUS.md` and handled as a difference within
  a class, below.
- **A difference within a class.** No two machines that the
  specification treats as one class (AMD and Intel x87, two Arm cores,
  two versions of libgcc) have yet been seen to differ on a rule. When
  one is, it is recorded in `STATUS.md`, and how to specify the rule is
  decided then. The pattern already used for the A64 trap choices
  (`AArch64Float.Outcome.Permitted`, with an implementation argument
  that has a default, as `TrapImpl` does) is the first option to
  consider.

## Provenance statement

The author of this plan is familiar with CompCert, including its
floating-point library. The implementers work only from this plan and the
sources it names: IEEE 754-2019, the Intel SDM, the AMD APM, the Arm ARM, the C11
standard, and the two reference libraries named in *Ground rules*. They do not consult CompCert. We believe
the resulting library is clearly independent of CompCert.

It differs from CompCert's floating-point support in substance:
- **Bit-exact architecture behaviour.** Results are specified bit for bit
  as SSE and A64 produce them, including NaN payload propagation,
  signalling-NaN quieting, `min`/`max` operand forwarding and saturating
  conversions, through one generic specification instantiated per
  architecture. This is checked against the hardware.
- **Specification.** The specification is written directly over `Rat`,
  without building on any external floating-point formalisation. Its
  `round` has characterisation and uniqueness theorems.
- **Generality.** The theory is generic in the format and the rounding
  mode. Exception flags and the full MXCSR environment are modelled, and
  `fma` and the 16-bit formats are included.
- **Organisation of the theory.** It is built around a few general
  results: exactness by representability, exact scaling, round-to-odd
  double rounding, and per-class special-value tables. Compiler-facing
  facts are derived from these as corollaries.
- **Testing.** Results are compared bit for bit against hardware, with
  exhaustive sweeps over tiny formats and over the binary32 unary
  operations.
- **Dependencies.** It depends on Lean core and `Std` only.

The similarities are limited to what any compiler targeting IEEE 754
arithmetic on x86-64 or AArch64 must use:
- the facts that justify constant folding and simple algebraic rewrites,
  which IEEE 754 fixes;
- the instruction sequences that x86-64 forces for conversions it lacks,
  such as unsigned 64-bit integer conversions, which the SDM fixes.

These facts are determined by those documents, not by any compiler.

## Specification

The rules in this section up to *AArch64* are the x86-64 rules; the
generic parts (bit identity, formats, rounding, characterisation) are
shared. *Policies* says how the two architectures share one
specification.

- **Bit identity is the specification.**
  - Prove that decoding then encoding is the identity on every bit
    pattern, including every NaN payload, and that encoding then decoding
    is the identity on values.
  - Distinguish three relations throughout: bit equality, numerical
    equality (where `-0 = +0` and no NaN equals anything), and the ordered
    comparisons.
  - State every operation's result as bits.
- **Formats.** `structure Format where (e p : Nat)`, the exponent width and
  the precision, *including* the hidden bit, with a well-formedness
  condition. It requires e ≥ 2 and p ≥ 3: three precision bits leave two
  fraction bits, enough for a quiet bit and a nonzero signalling payload.
  So `(e := 3, p := 3)` has 64 encodings, and every special class exists
  in it.
- **NaN rules, centralised by instruction family.** Follow the Intel SDM's
  NaN-handling rules for SSE (Vol. 1, the section on operating on SNaNs and
  QNaNs, with its table). Confirm each rule on hardware (see *Testing*).
  Each family gets a single module:
  - **arithmetic** (`add`, `sub`, `mul`, `div`, `sqrt`, `fma`): which
    operand's payload wins when one or more operands are NaN, how
    signalling NaNs are quieted, and the default NaN produced by invalid
    operations. The default NaN has sign 1, the quiet bit set and payload
    0, also called *QNaN floating-point indefinite*;
  - **conversions** (`cvtss2sd`, `cvtsd2ss`): payload widening and
    narrowing, and quieting;
  - **sign-bit operations** (`neg`, `abs`, implemented by `xorps`/`andps`
    masks): the payload is untouched and no quieting happens;
  - **min/max:** the second operand is forwarded unchanged, signalling
    NaNs included;
  - **comparisons:** no NaN results, only predicates and flags. `comis*`
    raises invalid on any NaN operand. `ucomis*` raises it only on a
    signalling NaN. Both set the same ZF/PF/CF triple.
- **Operand order.** Each binary operation takes its operands in a
  documented order matching the instruction's first and second sources. So
  `add a b` is the result of `addsd b, a` in AT&T syntax, with `a` in the
  destination register. `fma` is specified once and then given three
  operand orders matching the FMA3 forms `vfmadd132`/`213`/`231`. Each
  form's NaN-operand priority follows the SDM for that encoding.
- **Rounding.** Define `round : Format → RoundingMode → Rat → Value ×
  Flags`, including:
  - overflow at IEEE 754's threshold for each mode. Nearest gives
    infinity; the directed modes give the largest finite value or
    infinity, depending on direction;
  - gradual underflow, with tininess detected before or after rounding
    as a parameter. SSE detects it after rounding, as the SDM specifies;
    AArch64 (with `AH = 0`) detects it before. Confirm both on hardware;
  - an exact zero result whose sign follows IEEE 754 §6.3, stated per
    operation. For example, `x + (−x)` is `+0` in every mode except round
    down, where it is `−0`. A nonzero result that rounds to zero keeps the
    sign of the exact value.
- **Specification structure.** Each operation's specification is an
  explicit case split on special-value classes, then `round` of the exact
  result.
  - **Finite arithmetic** is specified, and later proved, separately from
    the special-value class tables.
  - **sqrt** stays rational. For a finite positive radicand `x`, take the
    adjacent representable candidates `a < b` with `a² ≤ x < b²`. The
    nearest-mode result is chosen by comparing `x` with `((a + b)/2)²`, the
    square of the midpoint, not by minimising `|a² − x|` or `|b² − x|`.
    Prove that an exact tie can't occur for a representable radicand.
    Directed modes use the bracketing pair directly. `sqrt(-0) = -0`. The
    square root of a negative nonzero number is the default NaN and raises
    invalid.
  - **fma** is `round (a·b + c)` with a single rounding. The specification
    states every special case:
    - `±0 × ±∞` (either order), with exceptions masked: when the addend
      is not a NaN, the result is the default NaN and invalid is raised.
      When the addend is a NaN, the result is that NaN quieted, and invalid
      is raised only if the addend is signalling (SDM Vol. 1 §14.5.2,
      Table 14-17; AMD Zen 4 hardware agrees). When invalid is raised and
      unmasked, the outcome is the fault described under *Environment*;
    - infinite cancellation (`∞ − ∞`);
    - NaN priority among three operands, per operand order;
    - the sign of an exact zero.
- **Flags and environment.**
  - Every operation returns its result together with the flags it raises:
    invalid, denormal operand, divide-by-zero, overflow, underflow and
    precision.
  - An `Env` holds the rounding-control setting, FTZ, DAZ and the six
    masks. The default-environment functions are projections, with the
    default `Env` and flags discarded.
  - The full environment semantics follows the SDM. That covers:
    - which exceptions are detected before computation and which after,
      and their priority;
    - the effect of DAZ on inputs and FTZ on outputs, including the flags
      raised under each;
    - the fault outcome when an exception is unmasked, including whether
      the destination is written.
  - Sticky flags accumulate across a sequence of operations, as an `Env`
    transformer.
- **Characterisation and uniqueness of `round`.** These are the
  specification's acceptance criteria. They are stated without referring to
  `round`'s definition:
  - **Nearest mode, finite in-range results:** the result is
    representable, no representable value is strictly closer to the exact
    value, and ties go to the even significand. Together with the
    zero-sign rule and the overflow rule, these determine the bits, and a
    uniqueness theorem says any function satisfying them equals `round`.
  - **Directed modes** have one-sided characterisations. Round down gives
    the largest representable value ≤ q, and round up and round toward
    zero are analogous. Each has its own overflow and zero-sign rules, and
    uniqueness.
  - **Round-to-odd:** truncation, with the last bit set when the result is
    inexact.
- **Per-instruction bit examples.** `docs/SPEC.md` gives worked bit
  patterns for the cases where numerical reasoning misleads, and each one
  is also a test:
  - `sqrt(-0)`, and exact cancellation in each rounding mode;
  - tiny negative results rounding to `−0`;
  - signalling-NaN quieting on `cvtss2sd` and `cvtsd2ss`;
  - `minss`/`maxss` returning a second-operand signalling NaN unchanged,
    and forwarding the second operand on `±0` pairs;
  - `cvttsd2si` on NaN, on values just outside the range, and on the
    valid input that yields `INT_MIN`. That input gives the same bits as
    the indefinite value, distinguished only by the invalid flag.
- **Documentation.** `docs/SPEC.md` states every rule in prose next to its
  Lean definition, so a reader can audit the specification without reading
  the proofs. It notes that preserving the upper bits of a destination
  register (`addsd` keeps bits 64–127) is the instruction semantics'
  responsibility, and it records which bits are affected by the packed
  logical operations used for scalar sign-bit operations.

- **Policies.** The operations above are specified once, generically, in
  terms of an architecture *policy*. The x86-64 policy reproduces exactly
  the rules in this section. The AArch64 policy follows the Arm ARM's
  pseudocode (see below). A policy fixes:
  - NaN selection for one, two and three operands, and quieting;
  - the default NaN;
  - the special-case rules that differ between architectures, such as
    `0 × ∞` with a quiet-NaN addend;
  - tininess detection: before or after rounding;
  - the flushing rules, with their flags. Input flushing happens when the
    operands are unpacked, *before* special-case selection: under A64's
    `FZ`, `fdiv(1, 2^-149)` sees a zero divisor and raises input denormal
    and divide-by-zero. Output flushing sits inside rounding, so the
    shared rounding code takes it from the policy too;
  - the out-of-range and NaN results of float-to-integer conversion.

  The NaN rules don't affect finite arithmetic. Prove this once,
  generically: for finite operands whose result is not a NaN, two
  policies that differ *only* in their NaN rules give the same result
  bits and flags. Invalid operations on finite operands, such as
  `+0 / +0`, are excluded, since they return each policy's default NaN. Tininess and
  flushing do affect finite results and flags, even for normal operands
  with a normal result, so they are not covered by this theorem.

### AArch64

Follow the Arm Architecture Reference Manual for A-profile (DDI 0487),
its floating-point pseudocode in particular (`FPUnpackBase`,
`FPProcessNaNs`, `FPProcessNaNs3`, `FPRoundBase`, `FPMulAdd`,
`FPMin`/`FPMax`, `FPMinNum`/`FPMaxNum`, `FPCompare`, `FPToFixed`,
`FPConvert`, `FPConvertBF`). Where this section and the pseudocode
disagree, the pseudocode wins, and this plan is corrected. Confirm each
rule on hardware (see *Testing*).

The modelled FPCR fixes `AH = 0`, `FIZ = 0` and `NEP = 0`, and hardware
runs set them so. The rules:
- **NaN selection** (`DN = 0`): a signalling NaN in the first operand,
  then in the second, then a quiet NaN in the first, then in the second.
  So a signalling NaN beats a quiet one regardless of position, unlike
  x86. The chosen NaN is quieted, keeping sign and payload. Invalid is
  raised iff some operand is signalling.
- **`DN = 1`** applies inside NaN processing: a NaN chosen by
  `FPProcessNaN` becomes the default NaN. It does not canonicalise every
  NaN-valued result. Operations that bypass NaN processing (`fneg`,
  `fabs`) change only the sign bit of a NaN operand, even under `DN = 1`,
  and `fnmul` negates *after* the
  multiply, so its NaN result has sign 1 even under `DN = 1`.
- **Default NaN:** sign 0, quiet bit set, payload 0.
- **`fnmul`** is `−(a × b)`: the product is rounded, then negated. That
  differs from `(−a) × b` under directed rounding.
- **Three-operand fused operations** (`fmadd`, `fmsub`, `fnmadd`,
  `fnmsub`):
  - the sign changes come first: `fmsub` negates `Vn`, `fnmadd` negates
    `Va` and `Vn`, and `fnmsub` negates `Va`;
  - NaN selection (`FPProcessNaNs3`) searches signalling NaNs in the
    order `Va`, `Vn`, `Vm`, then quiet NaNs in the same order. So a quiet
    addend loses to a signalling factor;
  - `±0 × ±∞` with a *quiet NaN* addend gives the default NaN and raises
    invalid, the opposite of x86-64. The factors are tested after input
    flushing, so a flushed subnormal counts as zero. A signalling addend
    follows ordinary NaN selection.
- **Sign-bit operations** (`fneg`, `fabs`): the sign changes, nothing
  else, no flags, even for signalling NaNs and under `DN = 1`.
- **`fmin`/`fmax`:** NaN operands follow the arithmetic NaN rules.
  Otherwise the smaller or larger value, with `−0 < +0`. The result
  passes through rounding, so flushing and underflow apply to it.
- **`fminnm`/`fmaxnm`** (`FPMinNum`/`FPMaxNum`): a lone quiet NaN is
  replaced by `+∞` (for min) or `−∞` (for max), then `fmin`/`fmax`
  runs. So the other operand is *selected*, not forwarded: it is still
  subject to flushing and underflow. For example, `fminnm(qNaN,
  +subnormal)` is `+0` with `IDC` raised when `FZ = 1`. Signalling NaNs,
  and two quiet NaNs, follow ordinary NaN selection.
- **Comparisons:** `fcmp` raises invalid only for a signalling NaN,
  `fcmpe` for any NaN. Both compare the unpacked (possibly flushed)
  operands, set `NZCV` and update FPSR's cumulative flags, and have no
  other destination: less `1000`, equal `0110`, greater `0010`, unordered
  `0011`. With `FZ = 1`, `fcmp` of a positive single subnormal against
  zero raises `IDC` and reports equal.
- **Conversions between formats** (`fcvt`):
  - IEEE formats: a signalling NaN raises invalid, even with `DN = 1`.
    With `DN = 0` the NaN keeps its sign and is quieted; widening fills
    the new low payload bits with zeros, and narrowing drops the low
    bits. With `DN = 1` the result is the default NaN;
  - **`AHP = 1`** (alternative half precision) applies only to these
    conversions, not to half arithmetic or integer conversions. Converting
    to half: any NaN, quiet or signalling, raises invalid and (untrapped)
    gives a signed zero, regardless of `DN`; an infinity or a finite
    overflow gives the signed maximum magnitude and raises invalid, not
    overflow or inexact. Converting from half: an all-ones
    exponent is a finite value;
  - `fcvt` ignores `FZ16` (`FPUnpackCV`, `FPRoundCV`). So `fcvt` of the
    half subnormal `0x0001` to single gives `2^-24` even with
    `FZ16 = 1`. Which flush control applies to each conversion direction
    is stated exactly.
- **`bfcvt`** (single to bfloat16, `FPConvertBF`): rounds in `RMode`,
  handles NaNs under `DN`, raises invalid for a signalling NaN, and uses
  `FZ` for input and output flushing (not `FZ16` or `AHP`). The result is
  bfloat16, not an IEEE or alternative half.
- **Float to integer** (`fcvtzs` and relatives, `FPToFixed`): the input
  is unpacked (and flushed: under `FZ` for single and double sources,
  raising `IDC`; under `FZ16` for half sources, without `IDC`, unlike
  `fcvt`), rounded to an integer in the
  instruction's mode, then range-checked. Out of range means the
  *rounded* integer doesn't fit: the result is the type's minimum or
  maximum and invalid is raised. A NaN gives 0 and raises invalid.
  Otherwise inexact is raised when rounding changed the value. So
  `fcvtzu(−0.5)` is 0 with inexact, not invalid.
- **Integer to float** (`scvtf`, `ucvtf`): a single rounding in `RMode`.
- **Instruction forms in scope:** the conversions use general-purpose
  registers on the integer side (`W` for 32 bits, `X` for 64), with
  `H`, `S` or `D` on the floating side. A write to `W` zero-extends to 64
  bits. The scalar SIMD&FP-register forms of the integer conversions
  (for example `fcvtzs Sd, Sn`) are out of scope.
- **Tininess** is detected *before* rounding (with `AH = 0`).
- **Flushing and underflow** (`FPUnpackBase`, `FPRoundBase`):
  - **inputs:** under `FZ`, a single or double subnormal input is
    replaced by a zero of the same sign, and `IDC` is raised. Under
    `FZ16`, a half subnormal input is replaced by a signed zero *without*
    raising `IDC`;
  - **outputs, flushing on:** a nonzero result that is tiny before
    rounding is replaced by a zero of the same sign, and `UFC` is raised.
    Inexact is not raised, and the flush itself takes no underflow trap,
    even with `UFE = 1`. The write still doesn't happen if another trapped
    exception arises, for example an input-denormal trap from a flushed
    input;
  - **outputs, flushing off** (gradual underflow): underflow is signalled
    when the exact result is nonzero and tiny before rounding, and either
    the result is inexact or underflow is trapped (`UFE = 1`);
  - `FZ` applies to single and double, `FZ16` to half arithmetic.
- **Register effects:** a successful write to a SIMD&FP register puts
  the scalar in the low lane and clears the rest of the vector register,
  unlike legacy SSE. `fcmp`/`fcmpe` write `NZCV` and FPSR only. This is the
  instruction semantics' responsibility, and `docs/SPEC.md` notes it.
- **Environment:** an `Env` holds `RMode`, `FZ`, `FZ16`, `DN`, `AHP` and
  the trap enables (`IOE`, `DZE`, `OFE`, `UFE`, `IXE`, `IDE`). The
  default-environment functions are projections, with the default `Env`
  and flags discarded.
- **Trapped exceptions** (DDI 0487 §§A1.5.9.8–9). Trapping is optional,
  and many implementations don't support it. A trapped exception leaves
  the destination and `NZCV` as they were before the instruction. When
  several trapped exceptions arise, the architecture gives their
  priority (for example, input denormal before invalid in `fcmpe` of a
  quiet NaN with a flushed subnormal). Where the architecture lets
  implementations differ (how FPSR is restored, and whether
  lower-priority trapped exceptions are reported), the specification
  returns the set of permitted outcomes, or takes a named implementation
  choice as a parameter. Test trapping only where the hardware supports
  it.
- **Per-instruction bit examples** in `docs/SPEC.md`, as for x86-64:
  - signalling-before-quiet NaN selection, and the fused order;
  - the default NaN, `DN = 1` with `fneg` and `fnmul`;
  - the fused `0 × ∞ + qNaN` case;
  - `fmin` against `fminnm` on NaNs, zeros and flushed subnormals;
  - saturating conversions at each bound, on NaN, and `fcvtzu(−0.5)`;
  - tininess before rounding where x86-64 detects it after;
  - flushed outputs with `UFC` and no `IXC`;
  - the `AHP` conversions, and `fcvt` ignoring `FZ16`.

### x87 extended (milestone 20)

Follow the Intel SDM: Vol. 1 §4.2.2 and §8.2.2 for the data type and its
unsupported encodings, §8.1 for the control and status words, §4.8.3.5
and its NaN table for the NaN rules, §4.9 and §8.4–8.5 for the
exceptions, and the Vol. 2 page of each instruction for its flags and
results. Confirm each rule on hardware (see *Testing*, item 11), on AMD
and Intel. Where the hardware disagrees with the SDM, `docs/SPEC.md`
records the difference. The specification follows the SDM, except where
the AMD and Intel test machines agree with each other against it; those
cases are stated where they arise below.

- **The format fits the generic machinery.** The x87 double
  extended-precision format is not an IEEE 754 interchange format: its
  significand has an explicit integer bit `J` (bit 63), between the
  15-bit biased exponent and the 63-bit fraction. But by the SDM's table
  of its encodings, its *canonical* encodings are exactly those of a
  generic binary format with `e = 15` and `p = 64`:
  - the bias is 16383, normals have `J = 1` and a biased exponent from 1
    to 32766, so `emin = −16382` and `emax = 16383`;
  - denormals have biased exponent 0 and `J = 0`, with value
    `±0.f · 2^−16382`, which is gradual underflow at the generic quantum;
  - infinities and NaNs have the all-ones exponent and `J = 1`. Bit 62,
    the top fraction bit, is the quiet bit, so `Value.quietBit` at
    `⟨15, 64⟩` is the x87 quiet bit;
  - the *QNaN floating-point indefinite* is `0xFFFF C000000000000000`:
    sign 1, all-ones exponent, `J = 1`, quiet bit set and the remaining 62
    fraction bits zero. Without `J` it is the generic default NaN shape
    that SSE also uses.

  So `Format.x87 := ⟨15, 64⟩` (width 79) carries the values, rounding,
  classification and theory unchanged, and x87 rounding is the generic
  `round` at `p = 64`, `e = 15`. On top of it sits a separate encoding
  layer on `BitVec 80`. It is generic in the format (an *explicit
  integer bit* encoding of any well-formed format, width `f.width + 1`),
  so that tiny instances can be tested exhaustively, and `x87` is its
  instance at `⟨15, 64⟩`.
- **The encoding layer.** Decoding an 80-bit pattern gives one of:
  - a *canonical* encoding, the 79-bit `Bits Format.x87` obtained by
    dropping `J`, when `J` is what the generic format implies (1 for a
    nonzero biased exponent, 0 for biased exponent 0);
  - a *pseudo-denormal*: biased exponent 0 and `J = 1`. The SDM gives it
    the value `±1.f · 2^−16382`, the same as the normal with biased
    exponent 1, and treats it as a denormal operand: it raises the
    denormal-operand flag, then takes part in the operation by that
    value. The processor never produces one;
  - an *unnormal*: biased exponent from 1 to 32766 and `J = 0`;
  - a *pseudo-infinity* (all-ones exponent, `J = 0`, fraction 0) or a
    *pseudo-NaN* (all-ones exponent, `J = 0`, fraction nonzero).

  Unnormals, pseudo-infinities and pseudo-NaNs are *unsupported*. As an
  operand of arithmetic, a comparison, a store to a narrower format or an
  integer store, an unsupported encoding raises invalid and, masked, gives
  the QNaN floating-point indefinite, the unordered result or the integer
  indefinite. Prove that decoding then encoding is the identity on all
  2^80 patterns, and that encoding then decoding is the identity on
  decoded values.
- **Canonical results.** Every operation that computes a result (the
  arithmetic, the conversions into the x87 format, `fild`) returns a
  canonical encoding, whatever its operands. Prove this for each such
  operation. The raw-bit operations (`fchs`, `fabs`, `fld m80fp`,
  `fstp m80fp`) do not canonicalise: they change only the sign bit, or
  nothing, and so return a non-canonical encoding for a non-canonical
  operand. They stay on the 80-bit encoding layer. The theory of the
  computing operations then works on `Bits Format.x87` and its generic
  theorems, and only their operand side needs the non-canonical classes.
- **Loads and stores of `m80fp`** (`fld m80fp`, `fstp m80fp`) copy the 80
  bits unchanged and raise nothing, signalling NaNs and unsupported
  encodings included, as the SDM's instruction pages state. They need no
  operation of their own, and `docs/SPEC.md` says so. In memory, a
  `long double` occupies 16 bytes, of which bytes 10 to 15 are padding;
  `docs/SPEC.md` records this for the instruction semantics and the C
  view.
- **NaN rules** (the SDM's NaN table, x87 column):
  - one operand: a signalling NaN is quieted, a quiet NaN is returned;
  - a NaN and a number: the NaN, quieted;
  - a signalling and a quiet NaN: the quiet NaN, whatever its position;
  - two NaNs of the same kind: the one with the larger significand,
    quieted. The SDM does not say which wins when the significands are
    equal and the signs differ. On the AMD test machine the positive one
    wins, in both operand orders, for quiet and for signalling NaNs. This
    is recorded as a hardware observation (*Ground rules*, *Black-box
    oracles*), and the corpus has same-significand, opposite-sign pairs
    in both orders. The reversed forms (`fsubr`, `fdivr`), the
    `ST(i), ST(0)` forms and the memory-operand forms are tested
    separately, so that any dependence on position is caught;
  - an invalid operation with no NaN operand: the QNaN floating-point
    indefinite;
  - conversions: widening (`fld m32fp`/`m64fp`) shifts the payload to the
    top of the 63-bit fraction, and narrowing (`fst m32fp`/`m64fp`) keeps
    its top bits. Both quiet a signalling NaN, and raise invalid for it.

  These are the NaN rules of an `x87Policy`, an instance of the existing
  `Policy` at `Format.x87`. Its `nan2` depends on both operands, which
  `NaNRules` already allows.
- **Tininess** is detected as the SDM states for the x87 FPU (Vol. 1
  §4.9.1.5), which is after rounding as for SSE. Confirm it on hardware
  before the policy is fixed.
- **Denormal operands.** `DE` is raised when an operand is a denormal or
  a pseudo-denormal, for the instructions whose SDM page lists `#D`, or,
  where the Vol. 2 page and Vol. 1 Table C-2 disagree, as Table C-2 and
  the hardware give it: arithmetic, comparisons (`fcomi` and `fucomi`
  included, whose Vol. 2 page omits `#D`), and `fld` of a binary32 or
  binary64 subnormal. The `fst`/`fstp` page does not list `#D`, so a narrowing
  store of a denormal or pseudo-denormal raises underflow and precision
  as the rounding gives them, and not `DE` (the AMD test machine agrees).
  The stores therefore use the policy with the denormal-operand flag
  off. `fld m80fp`, `fild`, `fist` and `fisttp` raise no `DE` either.
  There is no flushing: the x87 unit has no FTZ or DAZ.
- **Memory-operand forms.** `fadd m32fp` and the other forms with a
  binary32 or binary64 memory operand, and the `fiadd`-family forms with
  an integer memory operand, use an operand widened exactly to the x87
  format. Widening keeps a signalling NaN signalling, so the operation's
  NaN rule sees it as signalling, and a subnormal memory operand raises
  `DE`. This is not the composition `fld` then operate, which would
  quiet the NaN first. State the forms this way, check them on hardware,
  and correct the plan if the hardware differs.
- **Arithmetic** (`fadd`, `fsub`, `fsubr`, `fmul`, `fdiv`, `fdivr`,
  `fsqrt`): the generic operations at `x87Policy`. Each encoded form is
  defined by its destination and source: `fsub ST(0), ST(i)` computes
  `ST(0) − ST(i)` into `ST(0)`, `fsub ST(i), ST(0)` computes
  `ST(i) − ST(0)` into `ST(i)`, and the `r` forms reverse the
  subtraction or division of the same form. The value-level operation
  takes its operands in the order of the expression computed (`sub a b`
  is `a − b`), and each form is stated as an instance of it. The special
  cases, zero signs and flags are the generic ones, with the masked
  precedence rules below.
- **`fma`.** x87 has no fused multiply-add. C's `fmal` is a library call,
  required by C11 (7.12.13.1) to round once. The library specifies `fma`
  at `Format.x87` as the generic correctly rounded `round (x·y + z)`,
  with every special case, under `x87Policy` extended to three operands:
  - as for two operands: a quiet NaN beats a signalling one, among NaNs
    of the same kind the larger significand wins, and on equal
    significands the positive one;
  - `±0 × ±∞` with a quiet NaN addend returns that NaN and raises nothing.

  The NaN choices are library definitions with no instruction behind
  them, and `docs/SPEC.md` says so. The C view's `fmal` is this `fma`.
  The C permitted-result predicate allows any quiet NaN for it, so the
  NaN choice is not a C-level commitment. glibc's `fmal` is an oracle
  for its non-NaN results and flags (*Testing*, item 11).
- **Comparisons.** `fcom`, `fcomp`, `fcompp` and `ftst` raise invalid
  for any NaN operand. `fucom`, `fucomp` and `fucompp` raise it only for
  a signalling NaN. Both kinds raise it for an unsupported operand. They
  set `C3 C2 C0` to `000` for greater, `001` for less, `100` for equal and
  `111` for unordered, and clear `C1`. `fcomi`/`fcomip` and
  `fucomi`/`fucomip` have the same invalid rules, set `ZF PF CF` as
  `ucomis*` does, and leave `C1` and `C3 C2 C0` unchanged. The SDM's
  Vol. 2 `FCOMI` page says `C1` is set to 0; the AMD EPYC 9R14 and the
  Intel Xeon 8488C both leave it as it was, and the specification follows
  them. An invalid comparison writes unordered (`C3 C2 C0`
  or `ZF PF CF` = `111`) whether invalid is masked or not; with invalid
  unmasked (part 20d) it also sets `ES` and `B`, leaves the fault
  pending, and does not pop. The
  SDM's Vol. 2 `FCOM` and `FCOMI` pages say instead that the codes are
  not set when the exception is unmasked ("If the invalid-arithmetic-
  operand exception is unmasked, the condition code flags are not set";
  the `FCOMI` operation writes `111` only `IF FPUControlWord.IM = 1`).
  The AMD EPYC 9R14 and the Intel Xeon 8488C both write the codes, for
  every comparison form (`tests/hw/x87/observations/note-3b-unmasked.txt`),
  and the specification follows them. The popping forms
  differ from the plain ones only in the register stack, which is out of
  scope, so they share a specification and are tested separately. `fxam`
  gives the class in `C3 C2 C0` (`000` for an unsupported encoding) and
  the sign in `C1`, and raises nothing.
- **Conversions to and from binary32 and binary64.** `fld m32fp` and
  `fld m64fp` are exact widenings. `fst`/`fstp m32fp` and `m64fp` round
  under the control word's rounding control, not its precision control,
  with overflow, underflow and precision as the generic conversion gives
  them. Conversions to and from binary16 are the generic conversions.
  No x87 instruction performs them, so their only oracle is the
  specification, plus libgcc's `__extendhfxf2`/`__truncxfhf2` as a black
  box where the toolchain has them.
- **Integer conversions.** `fild` from 16, 32 and 64 bits is exact.
  `fist`/`fistp` round under the rounding control. `fisttp` truncates
  whatever the rounding control. For a NaN, an infinity, an unsupported
  encoding or a rounded value out of range, the result is the integer
  indefinite of the width (`0x8000`, `0x80000000`, `0x8000000000000000`)
  and invalid is raised. Otherwise precision is raised when the value
  changed. `fist` has 16-bit and 32-bit forms, `fistp` and `fisttp` all
  three widths; the specification is per width, and the stubs follow the
  SDM's encodings. Unsigned
  conversions and those to and from 128-bit integers have no instruction.
  They are the specification forms `toUInt64?`, `toInt128?` and so on,
  and `ofInt` at `Format.x87`, as for the other formats.
- **The control word.** `FNINIT` sets `0x037F`, which is also the
  Linux default: precision control *extended* (`PC = 11`), round to
  nearest (`RC = 00`), all six exceptions masked. The modelled fields:
  - `RC`, mapped to the four IEEE directions;
  - the six masks `IM DM ZM OM UM PM`;
  - `PC`. Parts 20a to 20c fix it at extended. Part 20d adds single
    (`00`) and double (`10`). The SDM states that `PC` affects only the
    results of `fadd`, `fsub`, `fsubr`, `fmul`, `fdiv`, `fdivr` and
    `fsqrt` and their memory forms, which are rounded to 24 or 53
    significant bits while the exponent range stays extended. Where a
    tiny result is rounded under `PC` (on the extended subnormal grid, or
    to 24 or 53 bits below it) is settled on hardware before it is
    specified. If the result is not `round` at some format with a
    generic quantum, the plan is corrected.
- **The status word.** The six sticky flags `IE DE ZE OE UE PE` are the
  existing `Flags`. `C1` is returned with each result, by instruction:
  - for the rounding instructions (arithmetic, `fst`/`fstp` to a
    narrower format, `fist`/`fistp`) with exceptions masked, it is 1
    exactly when the result is inexact and was rounded up. The SDM says
    "rounded up"; the AMD test machine shows it means up in magnitude,
    including an overflow to infinity and a tiny result rounded away
    from zero, in every rounding mode;
  - `fisttp` clears it, even when it raises precision;
  - `fld`, `fild` and the `fcom`, `fucom` and `ftst` comparisons clear
    it, `fcomi`, `fcomip`, `fucomi` and `fucomip` leave it unchanged (as
    observed on AMD and Intel; the SDM's Vol. 2 page says they clear it),
    and `fxam` sets it to the sign;
  - with an unmasked overflow or underflow on a memory store (part 20d),
    the SDM's rule for that case applies. `C0`, `C2` and `C3` are set
  by comparisons and `fxam` as above. The stack-fault flag `SF`, `TOP`
  and `C1`'s stack meaning are out of scope (*Out of scope*): with no
  stack fault, `SF` stays 0, and invalid always means an invalid
  arithmetic operand (`#IA`).
- **Exception priority** follows the SDM (Vol. 1 §4.9.2): invalid from
  an unsupported operand, then from a signalling NaN; then a quiet NaN
  operand; then any other invalid, or divide-by-zero; then denormal
  operand; then overflow or underflow, possibly with precision; then
  precision alone. Masking does not make the flags additive: a
  higher-priority condition suppresses the lower ones. A quiet NaN
  operand suppresses `DE` from the other operand, divide-by-zero
  suppresses `DE` from a denormal dividend, and an unsupported operand
  takes precedence over a signalling NaN. These masked cases are part
  of 20c's class tables, checked on hardware with mixed operands. Only
  the unmasked outcomes wait for 20d.
- **Unmasked exceptions** (part 20d). An unmasked x87 exception is
  deferred: the instruction completes as far as the SDM says, the status
  word records the exception and `ES`, and the fault is delivered at the
  next waiting x87 instruction. The outcome states the status word, the
  pending exception, and the destination. For invalid and
  divide-by-zero, the destination is not written. For denormal, the SDM
  gives the result per instruction. In particular `fld m32fp`/`m64fp` of
  a denormal with `DM` clear still pushes the widened value, which is
  observable in the value-level API without modelling `TOP`. For unmasked overflow or
  underflow with a register destination, the result is written with its
  exponent adjusted by the SDM's bias constant. With a memory
  destination (`fst m32fp`/`m64fp`, `fist`), it is not written. For an
  unmasked precision exception, the result is written.
- **Register effects.** The value-level API takes and returns 80-bit
  values. Which stack register an instruction reads and writes, the
  popping forms, `TOP` and the tag word are the instruction semantics'
  responsibility, and `docs/SPEC.md` notes it, as for the SSE upper lanes.
- **Per-instruction bit examples** in `docs/SPEC.md`, each also a test:
  - each non-canonical class as an `fadd` operand, and `fld`/`fstp
    m80fp` copying it unchanged;
  - a pseudo-denormal added to zero, giving the canonical normal with
    `DE`, and stored to `m32fp` with underflow and no `DE`;
  - the larger-significand NaN rule, and quiet-beats-signalling
    regardless of position;
  - `fst m32fp` of a signalling NaN, and `fld m64fp` of a binary64
    subnormal, which becomes a normal with `DE`;
  - `fistp` and `fisttp` on NaN, on values just out of range, and on the
    input that gives the minimum integer;
  - `C1` after rounding up a negative result;
  - the `fcom` and `fucom` codes on a quiet NaN.

### binary128 (milestone 21)

binary128 is IEEE 754-2019's interchange format `⟨15, 113⟩`, and the
generic specification covers it: `Format.binary128` already exists and is
well-formed. What milestone 21 adds is a policy, the operations at that
policy, fast paths, an oracle and the C view.

- **No instruction defines it.** A64 has no binary128 arithmetic, so the
  Arm ARM does not fix its NaN rules, tininess or flags. On AArch64
  Linux, compiled `long double` code calls soft-float routines
  (`__addtf3`, `__subtf3`, `__multf3`, `__divtf3`, the comparisons such as
  `__lttf2` and `__unordtf2`, and the conversions `__extenddftf2`,
  `__trunctfdf2`, `__fixtfdi`, `__floatditf` and the like), and libm's
  `sqrtl` and `fmal`. These are the oracle.
- **The policy, from observation.** Before the policy is written, the
  harness runs calibration vectors through each routine, in every
  rounding mode, clearing the exception flags (`feclearexcept`) before
  every call and reading them with `fetestexcept` after it, so that no
  flag is carried from one vector to the next:
  - the NaN corpus, for the NaN results and their flags;
  - finite halfway cases and cases just either side of them, to show
    whether the routine honours the rounding mode;
  - finite cases whose exact result is below `2^emin` but rounds to
    `2^emin`, which separate tininess before rounding from tininess
    after it, and exact tiny results, for the underflow flag;
  - `0 × ∞ + qNaN` for `fmal`, and the out-of-range and NaN integer
    conversions.

  Each routine is calibrated separately, since their contracts can
  differ. The policy is then written as a `Policy`
  instance from those observations and from the rules in IEEE 754-2019,
  never from the routines' source:
  - if the observations match the AArch64 policy at binary128 (A64 NaN
    selection, default NaN with sign 0, tininess before rounding, the A64
    `0 × ∞ + qNaN` and integer rules), the binary128 policy *is*
    `a64Policy` at that format, and a theorem says so;
  - otherwise it is its own instance, `docs/SPEC.md` states each rule as
    observed behaviour, and the observation runs are kept as tests;
  - if some rule (a NaN payload, a flag) does not follow a simple stated
    rule, or depends on the library version, it is left out of the
    oracle comparison and recorded in `tests/ORACLES.md`. The C view does
    not depend on it, since the permitted-result predicate allows any
    quiet NaN.
- **Rounding modes and flags.** The routines are expected to honour
  FPCR's rounding mode and to raise FPSR's cumulative flags. If the
  oracle ignores either, that part is not compared, and the exception is
  recorded in `tests/ORACLES.md`. The specification still covers all four
  modes and the flags, checked against TestFloat and known answers.
- **No flushing and no traps.** The soft-float routines are not
  expected to read `FZ`, `DN` or the trap enables, so the binary128
  operations have no environment beyond the rounding mode and the
  cumulative flags. The harness checks this with `FZ` and `DN` set, and an
  observation to the contrary corrects the plan.
- **API.** The operations are exposed on the value type `IEEEFloat.F128`,
  under `AArch64Float.F128`, with `…With` forms returning flags, as for the
  other formats.

### Rounding to integral, exact library functions and the x87 scaling and remainder instructions (milestones 22–24)

Sources: IEEE 754-2019 §5.3.1, §5.3.3, §5.9 and §6.3; the Intel SDM
Vol. 2 pages of `ROUNDSS`, `ROUNDSD`, `FRNDINT`, `FSCALE`, `FXTRACT`,
`FPREM` and `FPREM1`, and Vol. 1 chapters 4 and 8; the Arm ARM pages
of the `FRINT*` instructions and the pseudocode functions `FPRoundInt`
and `FPRoundIntN`; the AMD APM beside the SDM (*Provenance of observed
rules*); C11 7.12 and Annex F (cited by the final draft N1570).
`roundeven` is not in C11. Here it is IEEE 754
`roundToIntegralTiesToEven` (§5.9), which raises no inexact.
Each rule below cites its section. Where a source leaves a result or a
flag open, `docs/SPEC.md` says so, states the choice this library makes,
and the permitted-result predicate allows every choice the source allows.

**Generic rounding to integral.** `Spec.roundIntegral P f rm exact a` is
IEEE 754 `roundToIntegral` in direction `rm` (`exact = false`) and
`roundToIntegralExact` (`exact = true`, §5.9) under the policy `P`:
- the operand is unpacked by the policy (input flushing raises its
  flags); a NaN goes through `P.nan.nan1`, so a signalling NaN is quieted
  and raises invalid;
- infinities and zeros are returned unchanged, with no flag;
- a finite nonzero operand rounds to the integer `Spec.roundInt f rm`,
  encoded exactly; a zero result has the sign of the operand (§6.3);
- `roundToIntegralExact` raises inexact exactly when the result differs
  from the operand; nothing else raises a flag, and the result is never
  tiny or out of range;
- the denormal-operand flag is not part of the generic operation; an
  architecture layer adds it where its instruction raises it;
- the result is exact only when the format can encode every integer up
  to `2^(p−1)`, the largest a non-integral operand can round to, which
  needs `p − 1 ≤ bias`. In `⟨2, 3⟩`, `3.5` rounded upward
  is `4`, which does not fit. The operation is defined for every format:
  it rounds the integer with the policy's rounding, so outside that
  domain the result and its flags are those of rounding the integer, and
  the tiny-format oracle computes the same. The exactness theorems
  assume `p − 1 ≤ bias`.

**x86 `roundss`/`roundsd`** (SSE4.1). `F32.roundss imm a`,
`F64.roundsd imm a` and their `…With rm` and `…Env env` forms, where
`imm : UInt8` is the instruction's immediate and `rm` stands for
`MXCSR.RC`:
- `imm[1:0]` selects nearest-even, down, up or toward zero; `imm[2] = 1`
  uses `MXCSR.RC` instead; `imm[3] = 1` suppresses the precision
  exception (the result is `roundToIntegral`, otherwise
  `roundToIntegralExact`); `imm[7:4]` are ignored;
- invalid is raised only for a signalling NaN operand, which is quieted
  as by the other SSE operations, and precision as above. The SDM lists
  no denormal-operand exception, so DE is never raised;
- `…Env`: DAZ applies to the operand, FTZ cannot apply (no result is
  tiny), and an unmasked invalid or precision exception faults, as for
  the other SSE operations. Each of these is checked on hardware before it
  is relied on.

**x87 `frndint`.** `X87.Ext.frndintWith rc a` rounds `ST(0)` to an
integer under the rounding control `rc`, with the masked-exception
results: invalid for a signalling NaN (quieted) and for the unsupported
encodings (the default NaN), the denormal-operand flag for a denormal or
pseudo-denormal operand, precision when inexact, and `C1` set when the
result was rounded up in magnitude, cleared otherwise. Precision
control does not apply: Vol. 1 §8.1.5.2 lists the instructions it
affects, and `frndint` is not among them. The hardware checks this in
every precision-control setting.

**A64 `FRINT*`.** `F16`, `F32`, `F64` (`FRINT…` on H needs `FEAT_FP16`):
- `frintn`, `frinta`, `frintp`, `frintm`, `frintz` round in a fixed
  direction, `frinti` in `FPCR.RMode`; none raises IXC. `frintx` rounds
  in `FPCR.RMode` and raises IXC when inexact;
- NaNs follow `FPProcessNaN`: a signalling NaN is quieted and raises
  IOC, and `FPCR.DN` gives the default NaN. At S and D, `FZ` flushes a
  subnormal operand to a zero of its sign, raising IDC. At H, `FZ16`
  flushes it without IDC: the `N = 16` branch of `FPUnpackBase` raises no
  input-denormal exception, so it cannot trap either. The H path is
  tested separately;
- `frint32z`, `frint32x`, `frint64z`, `frint64x` (`FEAT_FRINTTS`, S and
  D only) round toward zero (`Z`) or in `FPCR.RMode` (`X`). If the
  operand is a NaN or an infinity, or the rounded value is outside the
  signed 32- or 64-bit range, the result is `−2^31` or `−2^63` as a
  floating-point value and IOC is raised, without IXC. All four raise IXC
  when an in-range result is inexact: `FPRoundIntN` has no switch that
  suppresses it, so `frint32z(1.5)` is `1.0` with IXC, unlike `frintz`;
- the `…With rm` and `…Env env` forms follow the other A64 operations,
  with traps through `Outcome.Permitted` and `TrapImpl`.

**C rounding functions** (C11 7.12.9, F.10.6). For `float`, `double` and
`long double` on each architecture, `rint`, `nearbyint`, `trunc`,
`floor`, `ceil`, `round`, `roundeven`, `lrint` and `llrint`, each as
`fWith rm` (the result and flags, `rm` the current rounding direction)
and `f` (round to nearest, the result alone):
- `rint` raises inexact when the result differs from the argument;
  `nearbyint` never does (F.10.6.3–4). `lrint` and `llrint` round the
  argument in the current direction to a 64-bit `long` and `long long`
  (LP64 on both targets), as one conversion with its range check. If the
  argument is an infinity or a NaN, or its rounded integer is out of
  range, they raise invalid, without inexact, and the integer is
  unspecified (F.10.6.5). Each target states its integer and checks it on
  its own hardware, but the C contract and the black-box test require
  only invalid;
- C11 lets `ceil`, `floor`, `round` and `trunc` raise inexact for a
  non-integral argument (F.10.6.1, F.10.6.2, F.10.6.6, F.10.6.8). This
  library raises it in none of them, a choice among the outcomes C11
  permits; `roundeven` raises none either;
- x86 `float`/`double` use `roundss`/`roundsd` where an immediate gives
  the function (`rint` 4, `nearbyint` 12, `floor` 9, `ceil` 10, `trunc`
  11, `roundeven` 8); `round` has no immediate and is the generic
  operation; `lrint`/`llrint` are `cvtss2si`/`cvtsd2si` with a 64-bit
  destination, which the x86 API gains as `cvt32With`/`cvt64With`
  (`Spec.toInt x86Policy`, the integer indefinite out of range);
- x86 `long double` uses `frndint` under the rounding control the
  function needs (with precision discarded where C forbids inexact), the
  generic operation for `roundl`, and `fistp m64int` for
  `lrintl`/`llrintl`;
- A64 `float`/`double` use `frintx`, `frinti`, `frintz`, `frintm`,
  `frintp`, `frinta` and `frintn`, and `frintx` followed by `fcvtzs`
  to `X` for `lrint`/`llrint` (the saturated value out of range);
- A64 `long double` (binary128) uses the generic operation at the
  binary128 policy. `lrintl` and `llrintl` convert the original operand
  in the current direction (`Spec.toInt` at the binary128 policy), not
  `rintl` followed by a truncation: `2^63 − 1/2` rounds to `2^63` and must
  raise invalid without inexact;
- the permitted-result predicate: the value of the reference result, any
  quiet NaN for a NaN, invalid exactly for a signalling NaN, and for
  `lrint` and `llrint` exactly when the conversion is undefined, with any
  integer then; inexact exactly as above for `rint`, `lrint`, `llrint`
  and `nearbyint`, never for `roundeven`, and either for `ceil`, `floor`,
  `round` and `trunc`.

**Exact library functions** (C11 7.12.6, 7.12.10–7.12.12, F.10.3,
F.10.7–F.10.9). On x86-64 and AArch64 these are C library functions, not
instructions, so they are defined once over `Bits f` in the core
(`IEEEFloat.C`) and exposed in each C view for `float`, `double` and
`long double`:
- `fmod` and `remainder` are exact (IEEE 754 §5.3.1 for `remainder`):
  `x − n·y` with `n` the quotient truncated (`fmod`) or rounded to nearest
  even (`remainder`); a zero result has the sign of `x`; `fmod(x, ±∞)` is
  `x` for finite `x`; an infinite `x` or a zero `y` is invalid;
- `remquo` is `remainder` and an integer whose sign is that of `x/y` and
  whose magnitude is congruent modulo `2^n` to the magnitude of the
  integral quotient, `n ≥ 3` implementation-defined (7.12.10.3):
  `remquo(−3, 2)` has quotient `−2`, so the magnitude is `2` modulo 8,
  not `6`. The library states its `n`; the quotient is unspecified where
  the result is a NaN. The contract and the black-box test require the
  low three magnitude bits and, for a nonzero quotient, the sign; more
  bits are report-only;
- `frexp` gives a fraction whose magnitude is in `[1/2, 1)` and the sign
  of `x`, and the exponent, exactly: `frexp(−6)` is `(−0.75, 3)`.
  `frexp(±0)` is `(±0, 0)` and an infinity is returned unchanged
  (F.10.3.4), with no exception for any of these; for an infinity or a
  NaN the exponent is unspecified and the library states its value. The
  fraction is representable only when the format has `emin ≤ −1`, and the
  exactness theorem assumes it;
- `ldexp`, `scalbn` and `scalbln` are IEEE 754 `scaleB` (§5.3.3): `x·2^n`
  rounded in `rm`, with overflow, underflow and inexact as the policy's
  rounding gives. A scale beyond the range of every result is clamped to
  a bound `B` of the format, and a theorem shows that the clamp does not
  change the result;
- `ilogb` and `logb` (IEEE 754 `logB`, §5.3.3) give the exponent of the
  normalised value, also for subnormals. `logb(±0)` is `−∞` with
  divide-by-zero, `logb(±∞)` is `+∞`. `ilogb` returns `FP_ILOGB0`,
  `INT_MAX` and `FP_ILOGBNAN` for a zero, an infinity and a NaN, with
  invalid (F.10.3.5). C11 allows each of `FP_ILOGB0` and `FP_ILOGBNAN` two
  values (7.12.6.5), so they are parameters, and each target's values
  are those its C library's `<math.h>` defines, observed as a black box;
- `nextafter` and `nexttoward` give the neighbour of `x` toward `y`, `y`
  when `x = y`, a NaN if either is a NaN, overflow with inexact for a
  finite `x` and an infinite result, underflow with inexact for a
  subnormal or zero result with `x ≠ y` (F.10.8.3–4); `nexttoward`
  takes `y` as `long double`;
- `fdim` is `x − y` rounded in `rm` when `x > y`, `+0` otherwise, and a
  NaN if either is a NaN (F.10.9.1);
- `copysign` is already in the view.

Annex F does not fix NaN payloads, and F.2.1 leaves signalling NaN
arguments to the implementation. For the floating-point results, the
library's rule is that a NaN argument gives the result of the target's
arithmetic NaN rule for that number of operands (x86: `addsd`'s; A64:
`fadd`'s; x87: `fadd`'s; binary128: its policy's), quieting a signalling
NaN and raising invalid, and an invalid operation gives the target's
default NaN. The permitted-result predicate allows any quiet NaN there.
The integer results do not propagate NaNs: `ilogb` of any NaN, quiet or
signalling, is `FP_ILOGBNAN` with invalid (F.10.3.5), and its predicate
requires exactly that. Each function's
specification is over `Rat` or `Int` and has an executable integer
implementation proved equal to it, and compiled callers of the C views
reach only the integer implementation.

**x87 `fscale`, `fxtract`, `fprem`, `fprem1`.** On values, as the other
x87 operations: the results of the register stack are returned as a
pair where the instruction writes two registers. With masked
exceptions, in the four rounding controls, at precision control
extended:
- `fscale` (`ST(0) · 2^trunc(ST(1))`) rounds under the rounding control
  and follows the SDM's table of special operands; flags IA, D, O, U, P
  and `C1`. A scale beyond the range of every result is clamped, as for
  `scaleB`, and the hardware is checked at extreme `ST(1)`;
- `fxtract` gives the exponent (`ST(1)` after the push) and the
  significand with exponent 0 (`ST(0)`), exactly, also for denormals; a
  zero gives `±0` and `−∞` with divide-by-zero; an infinity gives itself
  and `+∞`. The SDM page has no special-operand table, so `docs/SPEC.md`
  gives a table of both outputs for every operand class, from the
  hardware: a quiet NaN goes to both registers, a signalling NaN is
  quieted into both with invalid, and an unsupported encoding gives the
  indefinite in both with invalid (observed on the AMD EPYC 9R14). The
  table is checked on each vendor available, as *x87 extended* requires;
- `fprem` and `fprem1` follow the SDM's pseudocode. If the exponent
  difference `D` is below 64 the reduction is complete: the remainder is
  exact with the quotient of the magnitudes truncated (`fprem`) or
  rounded to nearest even (`fprem1`), `C2 = 0`, and `C0`, `C3`, `C1` are
  the bits `Q2`, `Q1`, `Q0` of that magnitude, not of the signed
  quotient: `fprem(−3, 2)` gives `C0 C3 C1 = 001` and `fprem1(−3, 2)`
  gives `010`. Otherwise it is partial: `C2 = 1`, and the result is
  reduced by a multiple of `ST(1) · 2^(D − N)`, where the SDM makes `N` an
  implementation-dependent number from 32 to 63. `N` may depend on the
  operands, so the specification takes a rule `N(D)` as a parameter.
  The APM's rule is `N = 32 + (D mod 32)`, and the AMD EPYC 9R14 follows
  it; a single constant does not fit it (`D = 64` and `D = 66`). The
  tests cover every residue of `D` modulo 32 with inputs that tell the
  rules apart, and the condition codes of the partial case are stated as
  the hardware gives them, recorded as observations;
- the special operands follow each instruction's table in the SDM:
  invalid for a signalling NaN and the unsupported encodings, and for
  the operand combinations the table marks invalid; signed operands are
  in the tests of every case;
- milestone 24b adds the full control word (unmasked exceptions and
  precision control single and double) for `frndint`, `fscale`, `fxtract`,
  `fprem` and `fprem1`, settled on hardware first, as part 20d did.

## Implementation

- **Layout.** The core, the x86-64 layer and the AArch64 layer are three
  Lake libraries in this one repository (`IEEEFloat`, `X86Float` and
  `AArch64Float`), so a consumer imports only what it needs. Core names
  are `IEEEFloat.*`, and the architecture layers define no aliases of
  them. The one exception is the C view: `X86Float.C.Double`/`Single`
  and `AArch64Float.C.Double`/`Single` `export` the shared
  `IEEEFloat.C` operations (`isnan`, `fabs`, `copysign`, …), so
  `X86Float.C.Double.isnan` is a valid name. The tests
  are a separate Lake package in `tests/`, which a downstream `require`
  checks out but does not build.
- **Reference implementation:** decode, exact `Nat`/`Int` arithmetic,
  `round`, encode. Generic in format, mode and policy, obviously correct,
  and slow.
- **Fast implementation** for binary32 and binary64 on both
  architectures, binary16 on AArch64, and binary16 and bfloat16 on
  x86-64. AArch64's conversion from binary32 to bfloat16 (`F32.toBF16`,
  `toBF16With`, `toBF16Env`) has one too; AArch64 has no bfloat16
  arithmetic. The fixed-width rounding core is
  shared, and takes tininess and flushing from the policy; the
  special-value and NaN paths differ per policy. Fixed-width integer
  arithmetic must handle at least the common case where every operand is
  normal and the rounded result is normal; it may handle more. A guard
  decides which inputs take the fixed-width path, and everything else falls
  back to the reference. Specific
  requirements:
  - binary64 multiplication needs the full 106-bit significand product;
  - division and sqrt need justified remainder and sticky-bit
    calculations;
  - every operation keeps guard and sticky information for every rounding
    mode.

  Prove `fast = reference` for every operation, and `reference =
  specification`.
- **Native path** (milestone 18). In the default environment, round to
  nearest even, these binary32 and binary64 API operations compile to
  core's `Float`/`Float32` operation when the `X86Float.Native` or
  `AArch64Float.Native` module is imported. The umbrella imports
  `X86Float` and `AArch64Float` include it. A consumer that imports only
  `X86Float.API` or `AArch64Float.API` gets the integer fast
  implementation for every operation:
  - on x86-64, `add`, `sub`, `mul`, `div`, `sqrt`, `fma` and its three
    FMA3 orders, and the conversions from `Int32`, `Int64`, `UInt32` and
    `UInt64`;
  - on AArch64, `add`, `sub`, `mul`, `div`, `sqrt` and `madd`, the same
    conversions from integers, and the conversions to integers `cvtzs32`,
    `cvtzs64`, `cvtzu32` and `cvtzu64`.
  - NaN inputs and NaN results are handled in integer code with each
    architecture's NaN policy, since core canonicalises NaNs.
  - The `@[csimp]` lemma is proved from milestone 17's bridge.
  - The flag-returning `…With` and `…Env` operations, the other rounding
    modes, binary16, bfloat16, the A64 FZ/DN/AHP settings, the
    comparisons and x86's `cvtt` conversions keep the integer fast
    implementation.
  - **Host contract.** The native path assumes the calling thread's FPU
    is in its default state: round to nearest even, no flushing, all
    exceptions masked: MXCSR control bits as in `0x1F80`, with any
    sticky status bits, and FPCR `0`, with any FPSR. This is the assumption
    core's `Float` model already makes, and the Lean runtime never
    changes it. A program that changes it through FFI loses the
    guarantee for core `Float` and for this path alike. It can call the
    `…With` or `…Env` operations instead, which never use the host FPU.
    Host sticky flags may change, and this library never reads them.
    `docs/SPEC.md` states the contract.
  - **Eligibility.** A wrapper replaces an API operation only through a
    `@[csimp]` lemma of full bit-level equality on every input. Inputs
    the wrapper's guard rejects take the integer path inside it. Every
    guard rejects NaN operands, and the arithmetic wrappers also send a
    NaN result from core back to the integer path. The
    A64 `cvtzs`/`cvtzu` wrappers reject only NaNs, since core's
    conversions saturate as A64 does, so an out-of-range input goes to
    core. A
    bridge restricted to some inputs is enough when it covers every input
    the wrapper's guard sends to the native branch. An operation with no
    proof for some input the guard admits, or whose bridge is blocked
    upstream, stays on the integer path.
  - **Trust and testing.** Compiled code on this path trusts the C
    compiler and the host FPU, exactly as every Lean `Float` program
    does. Tests call the rewritten public entry points directly and
    compare exact bits, NaN sign and payload included, against the
    integer implementation and against the hardware oracle, on both
    architectures.
- **Core types** (milestone 19). Formats and encodings are built on
  core's `Float.Model.Format` and `UnpackedFloat`, with pack and unpack,
  wherever that loses nothing. This library's specification (`Rat`
  rounding in every mode, tininess, flags, NaN payloads through the
  `Policy`) extends core's types; it doesn't replace them.
  - **NaNs.** Core's `UnpackedFloat` has one payload-free NaN. The
    decoded representation here keeps the NaN's sign, quiet bit and
    payload: a NaN branch on the raw bits, or a wrapper around
    `UnpackedFloat`. Only the projection to core's canonical model is
    definitional. Encode/decode stays an identity on every bit pattern.
  - **Formats.** `IEEEFloat.Format` keeps its current domain and
    constructor. A proved, width-preserving map sends each well-formed
    format (`e ≥ 2`, `p ≥ 3`) to core's `Format`. Its image is the core
    formats with at least two stored mantissa bits. No unconditional
    theorem narrows its domain.
- **`long double` (milestones 20 and 21).**
  - **Layout.** The generic explicit-integer-bit encoding is in the core
    (`IEEEFloat`). The x87 policy, operations, environment and C view are
    in the `X86Float` library under `X86Float.X87`, since they are x86-64
    behaviour. The binary128 policy, API and C view are in `AArch64Float`
    under `AArch64Float.F128`. Neither changes an existing name or
    result.
  - **Reference.** The generic reference implementation at
    `Format.x87` and `Format.binary128`, with the x87 encoding layer
    around it, proved equal to the specification.
  - **Fast paths,** proved equal to the reference, with a guard and a
    fallback as for the other formats:
    - x87: every operation and conversion in scope. A 64-bit significand
      fits a `UInt64`. Multiplication needs the full 128-bit product,
      and division, `sqrt` and `fma` need justified remainder and
      sticky-bit calculations, as for binary64;
    - binary128: `add`, `sub`, `mul`, `div`, `sqrt`, `fma` and the
      conversions. The 113-bit significands may use `U128` pairs or
      `Nat` arithmetic, whichever meets the target.
  - **No native path.** Lean core has no `long double`, so there is no
    bridge (milestone 17) and no native path (milestone 18) for either
    format. The audit's list of native entry points does not change.
  - **Performance targets:** in compiled code on a CI runner, at least
    10⁶ operations per second for x87 `add`, `mul`, `div`, `sqrt` and
    `fma`, and 10⁵ for binary128. The literal and printing bound below
    applies to both formats.
- **Literal conversion.**
  - Use a fast path (Eisel–Lemire or Clinger style) for short mantissas
    and small exponents, and an exact big-integer quotient as the fallback.
    Prove the fast path equal to the fallback.
  - Bound the resources used. A written exponent far outside the format's
    range short-circuits to zero or infinity, with the correct sign and
    flags, without building `10^e`. Digits beyond the number needed for
    correct rounding are folded into a sticky bit. Both short cuts are
    covered by the correctness proof.
- **Performance targets:**
  - in compiled code on a CI runner, `add`, `mul`, `div`, `sqrt` and `fma`
    each run at least 10⁶ operations per second, on each architecture's
    API;
  - literal conversion of any C constant under 1000 characters takes under
    1 ms, as does shortest printing of any value;
  - track these in CI against a stored baseline.

## Literals and printing

- **Accepted language.** The string parsers accept exactly the C11
  floating-constant grammar (6.4.4.2):
  - decimal constants with an optional exponent;
  - hexadecimal constants, which require a `p` binary exponent;
  - every C11 suffix: none, `f`/`F` and `l`/`L`. `parseCFloat` returns
    a `CLiteral` whose `type` field is the C type the suffix selects. A
    typed entry point given a constant of another type returns
    `ParseError.wrongType`, and `X86Float.ofCLiteral`, whose result is a
    `double` or a `float`, returns `ParseError.longDouble` for an
    `l`/`L` constant.
  - **`long double` literals** (milestones 20 and 21). The entry points
    `X86Float.X87.Ext.ofCLiteral?` and `AArch64Float.F128.ofCLiteral?`,
    with their `ofCLiteralWith? rm` forms for the other rounding modes
    (`X86Float.X87.ofCLiteralWith? rm` gives the raw `F80` encoding),
    take the target's `long double` format, accept exactly
    the constants with an `l`/`L` suffix, and round the exact value
    directly to that format, never through binary64: the x87 format on
    x86-64, giving the canonical 80-bit encoding, and binary128 on
    AArch64. The other suffixes get `ParseError.wrongType` there. These
    are `strtold`'s semantics for the suffix-free text, in every rounding
    mode.
- **Details of the grammar:**
  - a leading sign is not part of a constant, since C applies unary minus
    separately;
  - the parser must consume the whole input;
  - parsing is locale-independent;
  - an `f` suffix rounds the exact value *directly* to binary32, never
    via binary64.
  `parseSigned` is a separate convenience parser for signed numbers: it
  accepts an optional `+` or `-` before the constant and returns whether
  it was negated, with the `CLiteral`.
- **Hex printing:** exact for every finite value, and parsing the output
  returns the same bits. NaNs use a separate printed form that preserves
  the bits, for example a sign, the quiet bit and the payload.
- **Shortest decimal printing.**
  - `toShortestDecimal` produces, for every finite value, a string in a
    specified grammar: optional sign, digits, an optional fraction, and an
    exponent. A flag adds the C `f` suffix for binary32.
  - The string has the fewest significant digits among strings that parse
    back, under round-to-nearest-even, to the same bits. Among those, it is
    the one closest to the exact value, with exact ties broken by a stated
    rule.
  - Prove the round-trip, the minimality and the closeness. Zeros, `±0`
    and the subnormal range are included.
- **`long double` printing.** Hex and shortest decimal printing at the
  x87 format and binary128, with the same theorems, as instances of the
  generic ones. The bit-level round trips (print, parse, get the same
  bits) are stated on canonical encodings. A pseudo-denormal prints as
  its value, which parses back to the equal canonical normal, so for it
  the theorem is numerical equality, not bit equality. An unnormal,
  pseudo-infinity or pseudo-NaN has no value, and prints in a
  bit-preserving form, as a NaN does.
- **C text conversions (milestone 25).** The C library's conversions
  between text and floating point, for `float`, `double` and
  `long double` on each architecture, in each rounding mode:
  - **`strtod`, `strtof`, `strtold`** (C11 7.22.1.3, F.5): leading white
    space as `isspace` gives it in the C locale, an optional sign, then a
    decimal or hexadecimal floating constant without a suffix (the binary
    exponent of a hexadecimal one is optional here), `INF` or `INFINITY`,
    or `NAN` or `NAN(n-char-sequence_opt)`, where `INF`, `INFINITY` and
    `NAN` ignore case and the sequence may be empty (`nan()`). The result
    is the value, the flags and the number of characters consumed: the
    leading white space plus the longest subject sequence of the expected
    form on success, so `nan()` consumes five characters, and zero with
    `+0` when there is none, also for white space alone. Finite values are
    correctly rounded in the current direction, with overflow, underflow
    and inexact. The meaning of the n-char sequence is
    implementation-defined; the library states its rule and checks it
    against glibc as a black box;
  - **`printf`** (C11 7.21.6.1, F.5): the conversions `%a`, `%A`, `%e`,
    `%E`, `%f`, `%F`, `%g` and `%G` with the flags `-`, `+`, space, `#` and
    `0`, a field width and a precision, including the `L` length modifier
    for `long double`. Decimal output is correctly rounded in the current
    direction to any precision; `%a` with a precision rounds the hex
    digits in the current direction. An infinity prints as `inf` or
    `infinity` and a NaN as `nan` or `nan(n-char-sequence)`, with the
    sign and in upper case for the upper-case conversions; 7.21.6.1
    leaves the choice to the implementation, and the library uses `inf`
    and `nan`, checked against glibc. 7.21.6.1 also leaves the
    normalisation of `%a` open (`0x0.0000000000001p-1022` and `0x1p-1074`
    are both exact). The library commits to glibc's choices on each ABI,
    states them in `docs/SPEC.md`, and the tests compare strings;
  - **`toShortestDecimal`** of an infinity or a NaN prints the text form
    `toHexString` gives (`inf`, `-inf`, `qnan:0x…`, `snan:0x…`), as the
    value types' `ToString` does; its type is unchanged, and the
    theorems about its decimal output assume a finite operand;
  - correct-rounding theorems for every conversion and every precision.
    Round trips are stated only where the conversion keeps the value:
    the parsers on the printers' output, and `printf` at a precision
    that gives the exact value or the shortest round-tripping digits,
    with the reading direction compatible with the printing one. A
    printed infinity reads back as itself, and a printed NaN as a NaN of
    the same sign, not the same payload.

## C view

Each architecture layer has a `C` namespace with the C11 Annex F
operations that a C semantics and the assembly library's builtins share,
defined on top of that architecture's instructions. The rules below are
for x86-64; the AArch64 view is defined the same way on A64 instructions,
for example `fmin` directly as `fminnm` where that meets Annex F.
- `fmin` and `fmax`. A single NaN argument loses. Two NaNs give a NaN,
  with a stated payload. Signalling NaNs are treated as quiet, with a
  stated result. For zeros, `fmin(−0, +0) = −0` and `fmax(−0, +0) = +0`.
  This differs from raw `minsd`/`maxsd`, and the policy is stated in
  `docs/SPEC.md`.
- `copysign`, `signbit`, `isnan`, `isinf`, `isfinite` and `fpclassify`.
- **Conversions with C semantics.** Ordinary C (6.3.1.4) makes an
  out-of-range float-to-integer conversion undefined. This is the
  specification form returning `none`. Annex F instead requires invalid and
  an unspecified value. Both views are provided and kept distinct.
- **A payload-agnostic NaN relation** for C-level semantics. Two values are
  related if they are bit-equal, or if both are NaNs of the format,
  regardless of sign and payload. A C interpreter that uses this relation
  stays sound for every target. It is a C-level view, not an
  architecture policy.
- **`C.LongDouble`** (milestones 20 and 21): the same operations and
  both conversion views for `long double`, on each architecture's
  format, with conversions to and from `float`, `double` and the integer
  types up to 64 bits, and to and from `__int128` and `unsigned
  __int128`. On x86-64 each is the x87 instruction where one exists
  (`fadd` for `+`, `fsqrt` for `sqrtl`, `fisttp` for a truncating
  conversion), the proved sequence where compilers use one, and the
  specification otherwise (`fmal`, the 128-bit conversions). On AArch64
  each is the binary128 operation.
  - Pseudo-denormals are finite values: the C view and the
    permitted-result predicate treat one as its value, the value of the
    canonical normal with biased exponent 1, as the hardware does.
  - The unsupported encodings (unnormals, pseudo-infinities,
    pseudo-NaNs) are outside the C contract. No C operation on canonical
    values or pseudo-denormals produces one (see *Canonical results*;
    `fchs`/`fabs` preserve the class), and no C implementation document
    available to this project says what C makes of them. So the
    permitted-result predicate is stated for operands that are not
    unsupported, and the C view functions return the hardware result on
    the others, stated by the instruction-level specification. Whether a
    C implementation calls them trap representations (C11 6.2.6.1) is
    not decided here.
  - The payload-agnostic NaN relation extends to `long double`, with the
    unsupported encodings related to each other and to nothing else.
- **Rounding and exact library functions** (milestones 22 and 23): the
  C rounding functions and the exact library functions of *Rounding to
  integral, exact library functions and the x87 scaling and remainder
  instructions*, in every C view, with their permitted-result
  predicates, and the proofs that the views' results are permitted.
- **Permitted results** (core, architecture-neutral). For each C
  operation, a predicate saying which result bits Annex F permits: a NaN
  result may be any quiet NaN; sign-bit operations (`-x`, `fabs`,
  `copysign`) and same-format conversions are exact, signalling NaNs
  included; an exact tie in `fmin`/`fmax` may return either
  zero; for every other operation a signalling-NaN operand permits any
  result (F.2.1). Each architecture proves that its C view
  operations, and the instruction sequences that implement them, give
  permitted results in the C view's supported environment (the default
  one). Raw instructions are not required to: `minsd(1, qNaN)` forwards
  the NaN, which C `fmin` doesn't permit. A compiler can then reason
  once, at C level, for both targets.

## Theory (required theorems)

Each group is stated generically in the format and, where it makes sense,
in the rounding mode and the policy. Groups that depend on the
architecture are proved for both.

- **Representation:**
  - decode and encode form a bijection on bit patterns;
  - classification is complete and exclusive;
  - `toRat?` is injective on finite values up to the sign of zero.
- **Rounding:**
  - the characterisation and uniqueness theorems in *Specification*;
  - `round` is monotone in every mode;
  - rounding a representable value gives that value, exactly;
  - error bounds: half an ulp of relative error for nearest in the
    normal range, one ulp for the directed modes, and an absolute bound in
    the subnormal range.
- **Exactness by representability.**
  - `round m q = q` with no precision flag exactly when `q` is
    representable.
  - A rational is representable exactly when it lies within the format's
    range and is an integer multiple of the spacing of its binade.
  - Corollaries:
    - an integer is representable exactly when it is in range and a
      multiple of its local spacing. `|n| ≤ 2^p` is a sufficient special
      case, not the criterion;
    - every value of a narrower format is representable in a wider one
      with at least as much precision and exponent range, so widening is
      exact and widening then narrowing is the identity.
- **Exact scaling.**
  - `scaleB x k` is the rounding of `x · 2^k`, with stated special-value
    and signed-zero behaviour.
  - Multiplying by a representable power of two equals `scaleB`, and so
    does dividing by one.
  - When the exact result is in the normal range, scaling is exact.
- **Double rounding.**
  - For target precision `p`, let the intermediate format have precision
    at least `p + 2`. Its exponent range must also cover the target's
    subnormal and overflow boundaries with at least two extra bits.
    Rounding a rational to odd in that intermediate format, then to the
    target in any mode, equals rounding it directly to the target. This
    applies only when the intermediate step really is round-to-odd, for
    example integer truncation with a sticky low bit.
  - Two successive round-to-nearest steps are *not* equal to a single
    rounding in general. Record this as a non-theorem with an explicit
    counterexample, for example `int64 → f64 → f32`.
- **Special-value class tables.**
  - For each operation, one lemma gives the result class and the source of
    the result payload as a function of the operand classes (finite, ±∞,
    ±0, quiet NaN, signalling NaN).
  - Finite arithmetic is a separate lemma: finite operands give `round`
    of the exact result, together with the zero-sign rule.
  - Algebraic identities follow from these and from exact scaling as
    short corollaries: symmetry, sign laws, and the relationships between
    the comparison predicates.
- **Comparisons:**
  - each pair of values is exactly one of less, equal, greater and
    unordered;
  - each IEEE predicate is defined in terms of that classification;
  - the `comis*`/`ucomis*` flag triples and the A64 `NZCV` results of
    `fcmp`/`fcmpe` correspond to the classification, and the invalid flag
    is stated for each instruction.
- **Float to integer:**
  - the specification form is truncation toward zero, returning `none`
    exactly when the input is NaN or the truncated value is out of range;
  - the x86 form agrees with the specification form whenever that form
    returns `some`. Otherwise it returns the indefinite value and raises
    invalid. The valid input whose result is `INT_MIN` has the same
    result bits but no invalid flag;
  - the A64 forms agree with the specification form (in their rounding
    mode) on the unpacked operand, so with input flushing off, or after
    flushing, whenever it returns `some`. Otherwise they return the
    saturated bound, or 0 for a NaN, and raise invalid. With `FZ = 1`,
    `fcvtpu` of a positive single or double subnormal is 0, not 1; for a
    half source the same holds under `FZ16 = 1`, not under `FZ`.
- **Literals and printing:**
  - `ofDecimal m e` is the rounding of `m · 10^e`, and the same holds for
    `ofHex`;
  - the string parsers implement the grammar in *Literals and printing*;
  - shortest printing satisfies round-trip, minimality and closeness.
- **Implementation:** fast equals reference equals specification, for
  every operation, format and mode.
- **Policies:** finite operations give the same bits and flags under two
  policies that differ only in NaN rules (see *Policies*), and the
  x86-64 operations shared with the generic specification are that
  specification at `x86Policy`. The x86-only instructions (SSE
  `min`/`max`, which forward the second operand, the FMA3 orders and
  the `ucomis*`/`comis*` flag triple) are defined in `X86Float.SSE`.
- **Environment,** for both MXCSR and FPCR/FPSR:
  - each environment-aware operation projects to the default-environment
    operation under the default `Env`;
  - sticky (cumulative) flags are monotone along a sequence of
    operations;
  - DAZ and FTZ, and A64's `FZ`, `FZ16`, `DN` and `AHP`, act as stated.
- **C view:** on each architecture, every C view operation and its
  implementing instruction sequence gives a permitted result (*C view*).
- **x87 and binary128** (milestones 20 and 21). The groups above, at
  `Format.x87` and `Format.binary128` where they are generic, so as
  instances. In addition:
  - the 80-bit encoding layer is a bijection on all 2^80 patterns; the
    canonical patterns are in bijection with `Bits Format.x87`; every
    decoded class is one of the canonical classes, pseudo-denormal,
    unnormal, pseudo-infinity or pseudo-NaN, and exactly one;
  - a pseudo-denormal is numerically equal to the normal with the same
    significand and biased exponent 1. So `toRat?` on raw 80-bit
    encodings is injective (up to the sign of zero) only on canonical
    encodings; on all supported encodings, equal values are exactly the
    canonical pairs and the pseudo-denormal/normal pairs;
  - the computing operations return canonical results, and `fchs`/`fabs`
    preserve the class of their operand (*Canonical results*);
  - the class tables include the four non-canonical operand classes;
  - widening from binary32 and binary64 to the x87 format and to
    binary128 is exact, and widening then narrowing is the identity on
    every encoding that is not a signalling NaN. A signalling NaN is
    quieted with invalid on widening, so it gets its own theorem: the
    round trip gives its quieted bits, sign and payload kept;
  - every 64-bit integer, signed or unsigned, is exactly representable at
    the x87 format, so `fild` and the unsigned `ofInt` are exact;
  - the x87 format is a valid intermediate for round-to-odd double
    rounding to binary64 (`64 ≥ 53 + 2`, and the exponent range covers
    binary64's with room to spare), and binary128 is one for binary64
    and the x87 format. Rounding to nearest at the x87 format and then to
    binary64 is not a single rounding, recorded as a non-theorem with a
    counterexample;
  - `fist`/`fistp` and `fisttp` agree with the specification forms
    (`toIntRound?` in the rounding control, `toInt?`) whenever those
    return `some`, and otherwise return the indefinite value and raise
    invalid. The valid input that gives the minimum integer has the same
    bits and no invalid;
  - the `fcom`/`fucom` codes `C3 C2 C0` and the `fcomi`/`fucomi` triple
    correspond to the comparison classification, with invalid stated for
    each instruction; `fxam` corresponds to the classification;
  - for the rounding instructions with exceptions masked (*The status
    word*), `C1` is 1 exactly when the result is inexact and its
    magnitude is greater than the exact value's; `fisttp`, `fld`, `fild`
    and the `fcom`/`fucom`/`ftst` comparisons clear it, `fcomi`,
    `fcomip`, `fucomi` and `fucomip` leave it unchanged,
    and `fxam` gives the sign;
  - the environment theorems for the x87 control word (projection to the
    default, sticky flags monotone);
  - if the binary128 policy is `a64Policy` at binary128 (*binary128*),
    the theorem that says so. If it differs from `a64Policy` only in its
    NaN rules (`Policy.EqExceptNaN`), the policy-independence theorem
    relates them. If it differs in anything else (tininess, the
    `0 × ∞ + qNaN` rule, the integer results), the theory states only
    what agrees: the result and flags on the inputs, and the fields, that
    the differing rules don't touch.

## Consumer requirements

The consumers' plans list the facts they depend on, and this library proves
each of them as a corollary of the theory above. The known requirements:

- **The assembly library's builtin sequences.** x86-64 lacks direct
  unsigned conversions before AVX-512, so the assembly layer emits
  instruction sequences for these conversions. Each sequence is proved
  equal to the specification:
  - **`uint64 → f64` and `uint64 → f32`:**
    - when the top bit is clear, a direct signed conversion;
    - otherwise a halving with the discarded low bit ORed back in, a
      signed conversion, then doubling.
    This follows from the double-rounding theorem, since the halving is a
    round-to-odd step at 63 bits, and from exact scaling;
  - **`f64 → uint64` and `f32 → uint64`:** subtract 2⁶³ when the input is
    at least 2⁶³, which is exact by representability, then convert and
    restore the top bit. It agrees with `toUInt64?` whenever that returns
    `some`;
  - **`uint32 → f32` and `uint32 → f64`:** zero-extend, then convert from
    `int64`. For binary64 the conversion is exact. For binary32 it is a
    single rounding;
  - **`f32 → int` via `f64`:** widening is exact, so this equals the
    direct conversion;
  - **`fabs` and `fneg` via masks:** a mask operation equals `abs` or
    `neg` on the bits;
  - **`fmin` and `fmax`:** the instruction sequence equals the C view.
- **The C frontend:**
  - literal conversion, including direct `f`-suffix rounding;
  - constant folding of every C arithmetic operator and conversion on
    `float` and `double`;
  - the C view, including the payload-agnostic NaN relation for its
    interpreter;
  - from milestones 20 and 21, the same for `long double`: `L`-suffix
    literals, constant folding of every operator and conversion on
    `long double`, and `C.LongDouble` on each target.
- **x87 sequences** (milestone 20). x86-64 has no x87 instruction for the
  unsigned 64-bit conversions, so compilers emit sequences:
  - **`uint64 → long double`:** `fild m64int` of the bits, then, when the
    top bit is set, an `fadd` of 2⁶⁴. Every 64-bit integer is exactly
    representable, so both steps are exact;
  - **`long double → uint64`:** a comparison with 2⁶³, a subtraction of
    2⁶³ when the input is at least that (exact by representability), a
    truncating conversion, and the top bit restored. It agrees with
    `toUInt64?` whenever that returns `some`;
  - **truncation without `fisttp`:** saving the control word, setting
    `RC` to toward zero, `fistp`, and restoring the control word, equals
    `fisttp`.
- **Kraken.**
  - Kraken converts the `BitVec 32` and `BitVec 64` lanes of
    `Kraken/X64/SIMD.lean` with `F32`/`F64.ofBits` and `toBits` at its SSE
    boundary.
  - Kraken's scalar SSE semantics is written on the project's Kraken
    fork, on top of this library (see `lean-verified-asm`'s *Working with
    Kraken*). Agents never act on the upstream Kraken repository. When the
    first scalar-SSE branch is offered to the human as an upstream PR, the
    proposed description suggests this library as a dependency. If the
    Kraken maintainers would rather not take it, the assembly library
    proves Kraken's definitions equal to these.
- **End-to-end checks at the consumer boundary:**
  - prove one masked scalar SSE instruction (for example `addsd`)
    end to end through Kraken's semantics, including the preserved upper
    bits;
  - prove one C conversion end to end, with its defined-input
    precondition;
  - do both with the assembly library, before the theory milestone ends.
- **AArch64.**
  - Operations are exposed on the value types `IEEEFloat.F16`, `F32` and
    `F64`, the scalar lanes of the A64 `H`, `S` and `D` registers. Their
    `ofBits` and `toBits` convert to and from `BitVec 16`, `BitVec 32` and
    `BitVec 64` and are inverse by `rfl`, so a future floating-point
    semantics for Kraken's AArch64 needs no glue.
  - No consumer needs AArch64 floating point yet, so there is no
    end-to-end check for it. When one does (for example, AArch64
    floating-point semantics on the project's Kraken fork), request it
    through `lean-verified-asm`, which owns the fork, and add the matching
    end-to-end checks here.
  - The AArch64 C view has its own consumer facts. Since A64 has direct
    unsigned conversions and IEEE `minNum`/`maxNum`, most C operations
    are single instructions. Prove each one gives the C result, or a
    permitted one: `ucvtf`/`scvtf` for integer to float; `fcvtzu`/
    `fcvtzs` against `toUInt64?` and the other specification forms on
    their defined inputs, and against Annex F's invalid otherwise;
    `fminnm`/`fmaxnm` against C `fmin`/`fmax`.

## Testing

1. **Oracle contracts.** `tests/ORACLES.md` has a table stating, for every
   oracle below, exactly which bits it checks:
   - result bits, flags, NaN payloads and the integer indefinite or
     saturated value;
   - the `comis*`/`ucomis*` flag triple and the A64 `NZCV` flags.

   Behaviours specific to an architecture are checked only against that
   architecture's hardware: NaN payloads, indefinite and saturated
   integers, the min/max instructions, and the comparison flags. The
   table has a column per architecture. Every failure prints the exact operand and result in
   hex, and every random test uses a seed that can be replayed.
2. **Fault injection.** CI runs each harness against deliberately broken
   variants of the library, and requires each harness to report a failure.
   The variants are:
   - swapped operands;
   - a one-ulp error;
   - the wrong NaN payload choice;
   - a flipped flag;
   - a misclassified zero sign.
3. **Hardware differential testing on the actual instructions.** A small C
   driver with a hand-written `.S` file executes each covered instruction
   on supplied bit patterns:
   - `addss`/`addsd`, `subs*`, `muls*`, `divs*`, `sqrts*`, `mins*` and
     `maxs*`;
   - `ucomis*` and `comis*`;
   - `cvtss2sd` and `cvtsd2ss`;
   - `cvtsi2ss`/`cvtsi2sd`, from 32-bit and 64-bit sources, tested
     separately;
   - `cvttss2si`/`cvttsd2si` at 32 and 64 bits;
   - the FMA3 forms, on runners that report FMA3. Otherwise they are
     skipped with a logged notice.

   On AArch64, a matching driver with a hand-written `.S` file executes
   each covered A64 instruction: the arithmetic, `fsqrt`, the four fused
   forms, `fmin`/`fmax`/`fminnm`/`fmaxnm`, `fcmp`/`fcmpe` (recording
   `NZCV`), `fcvt` between all three precisions, `scvtf`/`ucvtf` and the
   ten float-to-integer forms, at 32 and 64 bits. Each encoding is gated
   on its own feature: half arithmetic and the half-source integer
   conversions, and `scvtf`/`ucvtf` to half, need `FEAT_FP16`; `bfcvt`
   needs `FEAT_BF16`; but `fcvt`
   between H, S and D needs only `FEAT_FP`, so it (and `AHP`) is tested
   everywhere. A missing feature skips only its encodings, with a logged
   notice. The driver sets FPCR explicitly (with `AH`, `FIZ` and `NEP`
   clear), records FPSR after each operation, and restores the caller's
   FPCR. Trapped exceptions are tested only on hardware that supports
   trapping; the driver detects whether the trap enable bits stick, and
   logs a notice otherwise.
   - **FPCR combinations and cumulative flags:** besides each control on
     its own, directed combinations such as `FZ` with `UFE`, `DN` with
     `AHP`, and `FZ` with `IDE` and `IOE`. Some runs start with nonzero
     FPSR, to check that flags accumulate rather than being replaced.
     For trapped cases, the destination and `NZCV` are preloaded, and
     the saved state is checked, not just whether a trap occurred.

   Calling the instructions directly is required, so that the C compiler
   cannot reorder operands and hide NaN-ordering bugs.
   - **MXCSR control** (x86-64): the driver sets MXCSR explicitly, clears the
     sticky flags before each operation, records the flags afterwards,
     and restores the caller's MXCSR.
   - **Environments:** the default environment, then each rounding-control
     setting, FTZ, DAZ, and unmasked exceptions on x86-64; each `RMode`,
     `FZ`, `FZ16`, `DN` and `AHP` on AArch64. Unmasked exceptions are
     observed through the trap, recording whether the destination was
     written.
   - **Inputs:**
     - an edge-case corpus: every pair of special classes; signalling and
       quiet NaNs with distinct payloads in every operand position; ±0;
       the subnormal boundaries; halfway cases; values at the overflow
       threshold; integer conversion boundaries;
     - structured hard cases: operand pairs whose exact result is
       constructed to lie within one ulp of a rounding boundary,
       including midpoints and their neighbours;
     - at least 10⁷ random inputs per operation in CI, and more in a
       nightly job.
   - **AArch64 hardware:** a hosted arm64 runner in CI, and for local
     testing an Armv8.2-or-later machine with `FEAT_FP16`. Record the
     implementer and part number (`MIDR_EL1`, as Linux reports it) and the
     relevant feature bits with each run.
   - **CPU vendors:** record the CPU vendor and model with each run. The
     nightly job runs `hw-tests.sh nightly` and the x87 `C1` check on six
     hosted runners, so as to reach both AMD and Intel. Each runner
     records its vendor before the long run, and the job warns when no
     runner had one of the two vendors. That warning is about which
     runners were allocated; whether the suites passed is each run's own
     result. The other x87 suites run in their own nightly jobs. Vendor
     differences are recorded in `docs/SPEC.md`.
4. **Exhaustive tests.**
   - **Tiny formats:** every operand pair or triple of `(e := 3, p := 3)`
     and of a few other tiny formats, against the specification, in every
     rounding mode, on every push. This covers the generic algorithms'
     special values, rounding boundaries and subnormal edges.
   - **binary32 unary operations, against hardware:** all 2³² inputs of
     `sqrtss`, `cvtss2sd`, `cvttss2si` (32 and 64 bits) and `cvtsi2ss` (32
     bits) on x86-64, and of `fsqrt`, `fcvt` to double and to half,
     `fcvtzs`/`fcvtzu` (32 and 64 bits) and `scvtf`/`ucvtf` (32 bits) on
     AArch64.
   - **binary16 on AArch64, against hardware:** every unary input and
     every operand pair of the native half-precision instructions, in
     every rounding mode.
   - **binary16 and bfloat16:** every unary input and every operand pair,
     against the specification.
   - **How the large sweeps are run.** The sweeps of 2³² cases (the
     binary32 unary sweeps, every binary16 and bfloat16 operand pair,
     A64 `bfcvt` (milestone 16) and the x87 sweeps of item 11) and the
     A64 half unary sweeps run with them are not run in CI and are not
     scheduled. `STATUS.md` records the runs made with the repository's
     scripts, each with its commit and counts, from earlier nightly jobs
     and from local runs. The record is partial: a slice that did not
     finish, or never ran, is recorded as such. A run is not repeated for
     each change to the code under it, and unrun or unfinished slices
     block neither the Definition of done nor a release tag. The
     tiny-format tests
     and the sampled runs CI already makes (such as `half-tests.sh ci`)
     stay in CI.
5. **Berkeley TestFloat** (BSD), fetched and built at test time. Run
   `testfloat_gen` vectors for every operation and conversion in scope
   (for `long double`, see item 11), in
   every rounding mode, checking results and flags against the
   specification form. NaN payloads and integer indefinite values are
   excluded, as recorded in the oracle table. So is the invalid flag of
   `±0 × ±∞ + qNaN` in fma on x86-64: TestFloat raises it, and x86 does
   not (see *fma* above). That case is checked against hardware instead.
   On AArch64, which raises it, the flag is compared. TestFloat's
   tininess-before-rounding option is used for the AArch64 runs, and
   tininess-after-rounding for x86-64. Float-to-integer results outside
   the defined range are compared only against hardware. TestFloat
   covers only the IEEE operations it generates. It has no `bfcvt`,
   `fminnm`/`fmaxnm`, `AHP` or trap model, and its comparison vectors
   don't report `NZCV` or `IDC`. The same tininess rule applies to the
   reference-library cross-checks: for AArch64 they are configured for
   tininess before rounding, or their underflow flag is excluded from the
   comparison and recorded as such in the oracle table. `tests/ORACLES.md` lists the subset it
   checks, and how comparison results map to each flag. Everything else
   is covered by hardware and by known-answer tests derived from the
   Arm ARM, and unsupported vectors don't count as coverage.
6. **Cross-checks** against Lean core's `Float`/`Float32`, which run on
   the hardware of whichever architecture the test runs on, and against the two reference libraries, on all non-NaN
   results. These runtime checks stay after milestone 17: its theorems are
   about core's logical model, and these test the compiled code. The two reference libraries are not independent: one is
   validated against the other. So they count as a single oracle.
7. **Literal parsing and printing.**
   - Compare parsing against `strtod`, and `f`-suffixed constants
     directly against `strtof`, on hard cases:
     - long decimals near halfway points;
     - extreme and enormous written exponents;
     - subnormals and hex floats;
     - every suffix, and inputs the parser must reject.
     Then compare on random strings.
   - Shortest printing: round-trip on random and boundary values, and
     compare digit counts with an independent shortest-printing oracle.
8. **Consumer boundary:** the end-to-end checks in *Consumer requirements*
   run in CI (job `consumers`, `scripts/consumer-tests.sh`), against the
   consumer revisions in `tests/consumers/pins.txt`. The job is disabled
   (`if: false`): Kraken and lean-verified-asm do not yet build against
   the value-type API, and the check covers only
   `X86Asm.Feasibility.Float`. Before the next release tag,
   `v4.38.0-rc1-patch1` included, the consumers must be ported, the
   check must also cover lean-verified-asm's `Builtin/Convert` and
   `Builtin/MinMax`, and the job must be re-enabled and green.
9. **Regression.** A change keeps every hardware, TestFloat and oracle
   check passing. Compared with a run on the same inputs, profile and
   hardware capabilities, the counts stay the same unless the change adds
   or removes checks and says so. Skips, such as the binary16 hardware
   self-check on a runner without F16C, are counted separately.
10. **Performance:** the targets in *Implementation*, measured in CI on
   both architectures (for `long double`, from milestones 20 and 21).
11. **`long double`** (milestones 20 and 21; not part of the Definition
   of done).
   - **x87 hardware.** A driver with a hand-written `.S` file, in the
     style of `tests/hw`, executes each covered x87 instruction on
     supplied 80-bit patterns. Each stub runs `fninit`, loads the control
     word with `fldcw`, loads its operands with `fld m80fp` (or the memory
     operand of the form under test), executes the one instruction, and
     then at once records the status word with `fnstsw` (and, for
     `fcomi`/`fucomi`, RFLAGS) before anything else touches the x87
     state: a later `fstp m80fp` clears `C1`, as the AMD test machine
     shows. Only then does it store the result with `fstp m80fp` (or
     read the instruction's own store). It leaves the register stack empty and restores the caller's
     control word and MXCSR. Covered, in encodable forms only: `fadd`,
     `fsub`, `fsubr`, `fmul`, `fdiv` and `fdivr` in their `ST(0), ST(i)`,
     `ST(i), ST(0)` and popping forms and their `m32fp`, `m64fp`,
     `m16int` and `m32int` forms; `fsqrt` on `ST(0)`; `fchs`, `fabs`,
     `fxam` and `ftst`; every comparison in *In scope, x87*; `fld` at
     `m32fp`, `m64fp` and `m80fp`, `fst`/`fstp` at `m32fp` and `m64fp`,
     and `fstp m80fp`; `fild`, `fist`/`fistp` and `fisttp` at every width
     the instruction has. The `fld`/`fstp m80fp` round trip is
     checked on the whole corpus, so the harness itself cannot
     canonicalise operands unnoticed.
   - **Control words:** the default `0x037F`, each rounding control, and
     in part 20d each precision control and each mask unmasked. An
     unmasked exception is observed through `SIGFPE` at the next waiting
     instruction. The signal handler records the status word and the
     destination register from the saved x87 state in the signal context,
     and the stub preloads the destination so that an unwritten one is
     seen.
   - **Inputs:** the edge-case corpus at the x87 format, plus every
     non-canonical class with distinct payloads in each operand position,
     pseudo-denormals at both signs, NaN pairs with equal significands
     and opposite signs in both operand orders, mixed operands for the
     masked precedence rules, the binary32 and binary64 boundaries
     for the store conversions, and the integer boundaries at 16, 32 and
     64 bits; the structured hard cases; at least 10⁷ random inputs per
     operation in CI, and more nightly.
   - **Exhaustive:** `fld m32fp` on all 2³² inputs, and `fild m32int` on
     all 2³² integers, against the specification, run locally as item 4
     says; every
     operand pair of the explicit-integer-bit encoding of `⟨3, 3⟩` (128
     encodings) and of a few other tiny formats, in every rounding mode,
     against the specification, on every push.
   - **TestFloat** `extF80` vectors at rounding precision 80, with
     tininess after rounding, and `f128` vectors, for every operation and
     conversion in scope that TestFloat generates, checking results and
     flags as in item 5. The `f128` runs take their settings (tininess,
     the `0 × ∞ + qNaN` invalid flag, the integer results) from the
     modelled binary128 policy, not from item 5's AArch64 settings, and
     `tests/ORACLES.md` lists any field excluded. Vectors with a non-canonical operand are
     excluded, since TestFloat's treatment of them is not the SDM's, and
     those cases are checked against hardware instead.
   - **binary128 oracle.** A C driver calls the soft-float routines and
     `sqrtl`/`fmal` on supplied 128-bit patterns, under each rounding
     mode set with `fesetround`, clearing the flags before each call and
     recording `fetestexcept` after it. It runs on
     the arm64 runner, where it is the oracle for the whole outcome as
     far as *binary128* says. In CI (`scripts/f128-tests.sh quick`) each
     operation runs on the edge corpus, 100 structured hard cases and
     200 random inputs, in each rounding mode it rounds in, and on the
     arm64 runner again with `FPCR.FZ` and `FPCR.DN` set.
     `f128-tests.sh full` runs 10⁶ random inputs and 10⁴ hard cases per
     operation, locally. On the x86-64 runner the same driver runs on
     `__float128` as an extra check, with the same budgets. It compares
     non-NaN result bits (a NaN result must only be a NaN) and the
     invalid, divide-by-zero, overflow and inexact flags, not underflow.
     It calls `sqrtf128` and `fmaf128`, since there `sqrtl` and `fmal`
     take the x87 format, and it skips the binary16 conversions when the
     compiler has no `_Float16`. Known-answer tests derived from IEEE
     754-2019 cover the cases the oracle is not compared on.
   - **`fmal` and `sqrtl` on x86-64:** glibc's `fmal` and `sqrtl` as
     oracles for the non-NaN result bits of `fma` and `sqrt` at the x87
     format, and for their flags if the library raises them reliably,
     recorded in `tests/ORACLES.md`.
   - **Literals and printing:** `strtold` on both targets, and
     `printf("%La")` and `printf("%.*Le")` for printing, as in item 7, in
     every rounding mode.
   - **Consumer sequences:** the x87 unsigned-conversion sequences on
     hardware, as for the SSE ones.
   - **Fault injection,** as in item 2, for every new harness, with
     these variants added:
     - the integer bit ignored, so that a pseudo-denormal is treated as
       unsupported, or an unnormal as a normal;
     - the first NaN operand chosen in place of the larger significand;
     - `C1` flipped, and a driver variant that reads the status word after
       the result store, which the C1 checks must catch;
     - the wrong integer indefinite width;
     - for binary128, a one-ulp error and a dropped flag.
   - **Oracle table.** `tests/ORACLES.md` gets a row per new oracle and a
     column for the x87 status-word bits (`C0 C1 C2 C3`).
12. **Milestones 22–25** (not part of the Definition of done).
   - **Hardware.** The drivers of items 3 and 11 gain the new
     instructions: `roundss`/`roundsd` with every immediate of `imm[3:0]`
     (and some with `imm[7:4]` set) in every MXCSR setting of item 3;
     `cvtss2si`/`cvtsd2si` at 32 and 64 bits in the four rounding
     controls and every MXCSR setting of item 3, on the halfway points,
     the integer-range boundaries and the integer indefinite;
     `frndint`, `fscale`, `fxtract`, `fprem` and `fprem1` under the
     control words of item 11, recording every condition-code bit the SDM
     defines for them and every register the instruction leaves; and the
     A64 `FRINT*` forms at H, S and D, gated on `FEAT_FP16` and
     `FEAT_FRINTTS`, in every FPCR setting of item 3. Inputs: the edge
     corpus, the halfway points `k + 1/2` and their neighbours, the
     integers and non-integers at `2^(p−1)` and `2^p`, the integer-range
     boundaries of `FRINT32*`/`FRINT64*`, and for `fprem`/`fprem1`
     exponent differences around 64, every residue of `D` modulo 32 with
     operands that tell the candidate values of `N` apart, and signed
     operands for the quotient bits; at least
     10⁶ random inputs per instruction in CI.
   - **C library as a black box.** A C driver in the style of
     `tests/literals` calls the C library's `rint`, `nearbyint`, `trunc`,
     `floor`, `ceil`, `round`, `roundeven` (where the library has it),
     `lrint`, `llrint`, and the functions of milestone 23, at `float`,
     `double` and `long double`, under each rounding mode set with
     `fesetround`, clearing the flags before each call and reading
     `fetestexcept` after it. It compares non-NaN results bit for bit, a
     NaN only as a NaN, and the flags Annex F fixes. It checks the
     library's own answers against the same contract. It reports the
     choices Annex F leaves open without failing on them: the inexact of
     `ceil` and the others, `remquo`'s quotient bits beyond the low
     three, `frexp`'s exponent of an infinity or a NaN, and the integer
     of an invalid `lrint` or `llrint`. The same driver prints `FP_ILOGB0`, `FP_ILOGBNAN`
     and `LDBL_MANT_DIG`. On AArch64 it runs with the A64 hardware tests.
   - **Text.** `strtod`, `strtof` and `strtold` against the C library on
     the whole grammar (white space, signs, `inf`, `infinity` and `nan`
     in mixed case, `nan(…)` payloads, hex floats with and without an
     exponent, prefixes that stop early, and inputs with no conversion),
     comparing the value, the flags and the consumed length; and `printf`
     against the C library on every conversion, flag combination, a
     range of widths and precisions (0, 1, the shortest, and precisions
     past the exact expansion), in each rounding mode.
   - **Tiny formats and known answers.** The generic operations of
     milestones 22 and 23 exhaustively on the tiny formats of item 4,
     against an independent rational oracle in the test package, and
     known answers hand-derived from the sources for the cases the
     oracles do not compare. The integer scale of `ldexp`, `scalbn` and
     `scalbln` is exhausted on `[−B − 2, B + 2]`, the clamp bound of the
     format and just beyond it, and also tested at the ABI extremes
     (`INT_MIN`, `INT_MAX`, `LONG_MIN`, `LONG_MAX`).
   - **Fault injection,** as in item 2, for every new harness, adding a
     wrong rounding direction for the immediate or control field, a
     dropped inexact suppression, a wrong `fprem` quotient bit and a
     wrong `C2`.
   - **Oracle table.** `tests/ORACLES.md` gets a row per new oracle.

## Coordination between the four repositories

This project is four repositories, each built by its own agent running
`/goal PLAN.md`, all at the same time:
- `kim-em/lean-hardware-float`;
- `kim-em/lean-c-frontend`;
- `kim-em/lean-verified-asm`;
- `kim-em/lean-verified-c-compiler`.

This section is identical in all four plans.

**Ownership.**
- Each agent owns only its own repository. Never push to, open PRs
  against, or edit another one. Communicate through `STATUS.md` and
  issues, as described below.
- The `kim-em/kraken` fork belongs to the `lean-verified-asm` agent. If
  another repository needs a Kraken change, it asks for it as a request to
  `lean-verified-asm`.

**`STATUS.md`.** Each repository keeps `STATUS.md` at its root on `main`,
and updates it in every merged PR. It has these headings:
- `Toolchain`;
- `Milestones complete`, as a list of milestone numbers from its
  `PLAN.md`;
- `Available`: each capability other repositories may depend on, with the
  commit where it first appeared on `main` and a one-line description of
  its interface;
- `Waiting on`: each thing this repository is blocked on, naming the
  repository and the request issue;
- `Notes for consumers`: interface changes and planned breaking changes.

Read another repository's status with
`gh api repos/kim-em/<repo>/contents/STATUS.md -H "Accept: application/vnd.github.raw"`.

**Requests.**
- **Asking.** If you need something from another repository that isn't
  listed under its `Available` heading, open an issue there:
  - title `[from <your-repo>] <what you need>`, with the label
    `cross-repo`;
  - the exact interface you need;
  - which of your milestones it blocks.

  Check first that there isn't already one, and don't open duplicates.
- **Answering.** Read your own open `cross-repo` issues at the start of
  each working session and before opening each PR. Reply to each one
  with the milestone in which you'll provide it, or with a question.
  Prioritise requests that block someone else's current milestone.
- **Closing.** When the capability lands on `main`, close the issue with
  a comment giving the commit, and add the capability to `Available`.

**When something you need isn't ready.**
1. Work on something else in your plan that isn't blocked: a later
   milestone's independent parts, proofs, tests, documentation or
   performance. Record the blocker under `Waiting on`.
2. Don't build a stand-in for another repository's deliverable, unless
   your plan explicitly allows one. Two stand-ins are allowed:
   `lean-c-frontend`'s temporary floating-point module, and
   `lean-verified-c-compiler`'s milestone-1 hand-built AST and
   assembly-text printer.
3. Only if *everything* left in your plan is blocked, wait. Poll the
   dependency's `STATUS.md` and issues every 30 minutes, using your
   harness's facility for waiting on a condition, or a background
   `until …; do sleep 1800; done` loop. Never busy-wait. Resume as soon as
   the dependency is available.
4. If you have been completely blocked for more than 24 hours, say so at
   the top of `STATUS.md`, and keep polling.

**Consuming another repository.**
- Depend on it through Lake, pinned by commit in `lake-manifest.json`,
  never through a local path.
- Move the pin forward in a separate PR, only to commits that are on the
  producer's `main` with green CI.
- When a producer announces a breaking change under `Notes for
  consumers`, adapt to it in that same kind of separate PR.

**Kraken.**
- `lean-verified-asm` and `lean-verified-c-compiler` build against the
  Kraken commit each repository pins. If that commit doesn't build,
  treat Kraken as a dependency that isn't ready, as above.
- Kraken is the `lean-verified-asm` agent's responsibility (see
  its *Working with Kraken*).

**Expected dependencies.** These are milestone numbers in each
repository's `PLAN.md`. They are approximate: the details go through
requests.

| Consumer milestone | Needs |
|---|---|
| `lean-hardware-float`, all | nothing |
| `lean-c-frontend` 1 | nothing |
| `lean-c-frontend` 4 | nothing: a stand-in for `lean-hardware-float` 6 and 7 (literals, C view) is used until they exist, and replaced when they land |
| `lean-verified-asm` 1 | the Kraken branch |
| `lean-verified-asm` 2 (integration gate) | `lean-verified-c-compiler` 1 |
| `lean-verified-asm` 3 (SSE instructions) | `lean-hardware-float` 3, and 7 for the C view |
| `lean-verified-c-compiler` 1 | nothing (it uses its allowed stand-ins) |
| `lean-verified-c-compiler` 2 | the Kraken branch |
| `lean-verified-c-compiler` 3 | `lean-c-frontend` 5 and 6, and `lean-verified-asm` 3–5 |
| `lean-verified-c-compiler` floats slice | `lean-hardware-float` 7 |
| `lean-verified-c-compiler` complex slice | the complex AST, layout and interpreter of `lean-c-frontend` 14, published on its `main`; the agreed complex entry in `docs/PROFILE.md`; the floats and varargs slices; `lean-verified-asm` 5 (the shared SysV classifier) and 8 (the proofs of its varargs prologue), unless the core proves those itself |
| `lean-verified-c-compiler` 6 (PIE, PIC) | `lean-verified-asm` 4 and 6 |
| `lean-verified-c-compiler` 9 (VLAs, TLS, atomics, inline asm) | `lean-c-frontend` 9, 10 and 13, and `lean-verified-asm` 10 and 11 |

`lean-verified-c-compiler` milestone 1 unblocks `lean-verified-asm`'s
integration gate, so it goes first. End-to-end tests of
`lean-c-frontend`'s features belong to `lean-verified-c-compiler`'s
milestones: no
`lean-c-frontend` milestone waits for another repository.
`lean-hardware-float` milestones 3, 6 and 7 unblock the most
work in other repositories, so they take priority within its plan.

## Milestones

1. **Repository skeleton:** Lake project, `LICENSE`, the CI toolchain
   matrix, the hardware test driver with MXCSR control,
   `tests/ORACLES.md`, and the fault-injection harness.
2. **Specification:**
   - generic formats, decode/encode with bit identity, classification;
   - `round` in every mode, with flags;
   - the specification of every operation, including `fma`;
   - NaN rules by instruction family;
   - `docs/SPEC.md` with the bit examples;
   - exhaustive tiny-format tests against the specification.
3. **Reference implementation,** and the default-environment testing:
   hardware differential testing, TestFloat, and the cross-checks.
4. **Fast implementation:** binary32 and binary64, proved equal to the
   reference. Prove the reference equal to the specification. Meet the
   performance targets, and run the exhaustive binary32 sweeps.
5. **Theory:**
   - characterisation and uniqueness;
   - exactness, exact scaling and double rounding;
   - the class tables, comparisons and float-to-integer conversion.
6. **Literals and printing:** the parsers with their resource bounds, hex
   printing and shortest decimal printing, with proofs and tests.
7. **C view and consumer requirements:** the `C` namespace, every proved
   consumer sequence, and the end-to-end consumer checks.
8. **Full MXCSR environment:**
   - rounding control, FTZ, DAZ, sticky flags, exception priority and
     unmasked-exception outcomes;
   - the environment theorems;
   - hardware testing in every setting.
9. **Secondary formats:** binary16 and bfloat16 instances, with their
   exhaustive tests.

Milestones 1–9 are the x86-64 library. Milestones 10–16 add AArch64.
Milestone 10 comes first, and nothing in it may change an x86-64 result.
Milestones 17–19 relate the library to Lean core's `Float`. Milestones 20
and 21 add `long double`, after the Definition of done.

10. **Core and policies:**
    - split the core, the x86-64 layer and an empty AArch64 layer into
      separate Lake libraries, as in *Implementation*;
    - make `round` generic in the tininess rule, and the operations
      generic in the policy, with the x86-64 policy as the first
      instance;
    - the policy-independence theorem for finite operations; the x86-64
      specification is the generic one at `x86Policy`, and the x86-64
      reference is `IEEEFloat.Ref.* x86Policy`;
    - every x86-64 test still passes, and the consumers keep building
      (*Testing*, item 9).
11. **AArch64 specification:** the AArch64 policy and every A64
    operation in scope, including native half-precision arithmetic, with
    the FPCR environment's default setting;
    `docs/SPEC.md`'s AArch64 section with its bit examples; exhaustive
    tiny-format tests against the specification under the AArch64
    policy.
12. **AArch64 reference implementation and testing:** the A64 hardware
    driver, default-environment hardware differential testing,
    TestFloat with tininess before rounding, the cross-checks, and fault
    injection for the new harnesses.
13. **AArch64 fast implementation and theory:** binary16, binary32 and
    binary64, proved equal to the reference; the performance targets on
    the arm64 runner; the exhaustive binary32 and binary16 sweeps; the
    AArch64 corollaries in *Theory* (comparisons, saturating
    conversions, class tables).
14. **Full FPCR/FPSR environment:** `RMode`, `FZ`, `FZ16`, `DN`, `AHP`
    (including the `AHP` conversions), the cumulative flags, and trapped
    exceptions; the environment theorems; hardware testing in every
    setting and combination the hardware supports.
15. **AArch64 C view and consumer facts:** the AArch64 `C` namespace,
    its permitted-result theorems, and the single-instruction
    consumer facts in *Consumer requirements*.
16. **AArch64 bfloat16:** `bfcvt`'s specification and default hardware
    checks come with milestones 11 and 12. This milestone adds its
    environment interactions and the exhaustive tests.
17. **Lean core `Float` bridge:** Lean core gives `Float` and `Float32`
    a logical model (`Init/Data/Float/Model`, `Float.Model`: round to
    nearest even, every NaN canonical, no flags). For every operation
    core defines through that model, at both widths, prove a theorem
    relating it to this library in the default environment.
    - **What is compared:** result bits after mapping every NaN to the
      canonical one, or the Boolean result of a comparison or
      classification. Flags and traps are not compared, since core has
      none.
    - **Where the operations correspond directly** (arithmetic, `sqrt`,
      `fma`, negation, absolute value, comparisons, the bit conversions),
      the theorem relates core's operation to the x86 and A64 API
      operations.
    - **Where core's semantics differ by design** (`minimum`/`maximum`
      against SSE `min`/`max`, saturating integer conversions against
      x86's integer indefinite), the theorem relates core's operation to
      the architecture-neutral specification, or to the architecture
      operation on the inputs where they agree. The statement says
      which. These differences are expected, not upstream bugs.
    - **Neutral targets:** operations with no instruction counterpart,
      such as `Float.ofScientific` and `Float32.ofScientific`, are related
      to the architecture-neutral specification (for literals,
      `IEEEFloat.ofDecimal`).
    - **Audit:** the bridge lives in its own modules. Until milestones
      18 and 19 widen it (see *Proofs*), the audit allows them, and only
      them, to refer to `Float`, `Float32` and `Float.Model`, in theorems
      and in pure adapter definitions between core's model and this
      library's types. No implementation declaration may reach a bridge
      module or a host float operation.
      Lean's standard axioms are allowed, as everywhere.
    - **Foundation for 18 and 19:** state the format and encoding bridge
      so that milestone 19 can make it definitional.
    - **If core's model disagrees with IEEE 754** on a non-NaN input
      where it claims IEEE semantics, report it upstream with the
      counterexample. The milestone is then done for the other
      operations, and that one is recorded in STATUS.md as blocked on a
      fixed Lean release.
18. **Native path:** the *Native path* of *Implementation*, with its
    `@[csimp]` lemmas, the audit's list of allowed core operations, hardware
    and host tests of the native path on both architectures, and
    throughput measured against the integer fast path on both runners.
19. **Core types:** move formats, encodings and decoding onto core's
    `Float.Model.Format` and `UnpackedFloat` (*Implementation*, *Core
    types*). Every existing theorem keeps its meaning, possibly with a
    new proof; the x86 and A64 API names and results are unchanged.
    - Announce the change to the other three repositories with a
      `cross-repo` issue before it lands, listing any core-layer
      (`IEEEFloat.*`) names that change and their replacements.
    - `encode` goes through core's `pack` where that is lossless, with
      the field assembly as the fallback and a `@[csimp]` lemma. Core
      names have no `X86Float` aliases.

Milestones 20 and 21 add `long double`. They are not part of the
Definition of done, and the release-tag gate (*Ground rules*, *Release
tags*) does not depend on them. Their checks still pass on `main`, like
any other, and they change no x86-64 or AArch64 result of the other
formats.

20. **x87 extended format** (*In scope, x87*; *x87 extended*).
    - **20a. Format, encoding and conversions.**
      - `Format.x87`, the generic explicit-integer-bit encoding with its
        x87 instance on `BitVec 80`, decoding into the canonical and
        the four non-canonical classes, classification and `fxam`, and
        `toRat?` for canonical and pseudo-denormal encodings;
      - `fchs`, `fabs`, `fld`/`fst`/`fstp` at `m32fp` and `m64fp`, `fild`,
        `fist`/`fistp` and `fisttp` at every width, the specification
        forms `toInt32?` … `toUInt64?`, `toInt128?`, `toUInt128?`, and
        `ofInt` from 64-bit and 128-bit integers, all under the four
        rounding controls with masked exceptions, with `x87Policy`'s NaN,
        tininess and denormal rules, and `C1`;
      - the reference implementation proved equal to the specification,
        and fast paths for all of these proved equal to the reference;
      - the theorems of *Theory* for these operations: the bijections,
        the classification, canonical results, pseudo-denormal values,
        exact widening, exact 64-bit integers, the double-rounding
        statements, the `fist`/`fisttp` agreement, `C1`, and the class
        tables;
      - the x87 hardware driver for these instructions (*Testing*, item
        11), the exhaustive `fld m32fp` and `fild m32int` sweeps, the
        tiny explicit-bit exhaustive tests, the TestFloat conversion
        vectors, fault injection for the new harness, and the oracle rows;
      - `docs/SPEC.md`'s x87 section for all of the above, with its bit
        examples.
    - **20b. Literals and printing:** the `L`-suffix entry points at the
      x87 format, hex and shortest decimal printing, with their proofs
      as instances, the resource bounds, and the `strtold` and `printf`
      tests in every rounding mode.
    - **20c. Arithmetic, comparisons and the C view:**
      - `fadd`, `fsub`, `fsubr`, `fmul`, `fdiv`, `fdivr` and `fsqrt` in
        their encodable register and memory-operand forms, the correctly
        rounded `fma`, and every comparison, at precision control
        extended, masked, in the four rounding controls, with the masked
        exception precedence rules;
      - reference equals specification, fast paths equal to the
        reference, and the performance targets;
      - the *Theory* groups for these operations, including the class
        tables with non-canonical operands, the comparison codes and the
        policy-independence instance;
      - hardware differential tests for every instruction, TestFloat
        `extF80` vectors, the glibc `fmal`/`sqrtl` checks, fault
        injection and the oracle rows;
      - `C.LongDouble` on x86-64 with its permitted-result theorems, the
        x87 consumer sequences with their proofs and hardware tests, and
        `docs/SPEC.md` for all of it.
    - **20d. The full control word:** unmasked exceptions with their
      deferred-fault outcomes and condition-code write rules, and precision control
      single and double, settled on hardware first as *x87 extended*
      says; the environment theorems; hardware testing in every setting.
      lean-c-frontend does not need this part.
21. **binary128** (*In scope, binary128*; *binary128*).
    - The observation runs of the soft-float oracle on the arm64 runner,
      and the binary128 policy written from them, with the theorem
      relating it to `a64Policy`;
    - every operation in scope at binary128 in the four rounding modes:
      arithmetic, `fma`, comparisons, conversions to and from binary16,
      binary32, binary64 and the integers up to 128 bits;
    - reference equals specification, fast paths equal to the reference,
      and the performance target;
    - the *Theory* instances at binary128;
    - the binary128 oracle tests on the arm64 runner and the `__float128`
      check on x86-64, TestFloat `f128` vectors, known answers, fault
      injection and the oracle rows;
    - `L`-suffix literals and printing at binary128, tested against
      glibc on the arm64 runner;
    - `C.LongDouble` on AArch64 with its permitted-result theorems, and
      `docs/SPEC.md`'s binary128 section.

Milestones 22–25 extend the library past the Definition of done, like
20 and 21. Each changes no existing result, and its checks pass on
`main` like any other. Each lands as its own PRs, in any order, apart
from the dependencies stated.

22. **Rounding to an integral value.**
    - `Spec.roundIntegral`, with its theorems: the result is an integer
      or the operand, it is the integer `roundInt` gives, an integral
      operand is returned unchanged, `roundToIntegralExact` raises
      inexact exactly when the value changes, and the five directions
      agree with `toIntRound?` wherever that is defined. They are stated
      for policies without input flushing (or on the operand after the
      policy unpacks it: under DAZ a positive subnormal rounds up to `+0`
      without inexact), and for formats with `p − 1 ≤ bias`;
    - an executable integer implementation, generic in the format and the
      policy, proved equal to the specification, with word-level fast
      paths for binary16, binary32 and binary64 behind `@[csimp]`;
    - `roundss`/`roundsd` (default, `…With`, `…Env`) and the x86
      `cvtss2si`/`cvtsd2si`; `frndint` with masked exceptions; the A64
      `FRINT*` forms (default, `…With`, `…Env`); the binary128
      operation;
    - the C rounding functions in every C view, with their
      permitted-result theorems;
    - `docs/SPEC.md` sections, the hardware, black-box and tiny-format
      tests of *Testing* item 12, fault injection and the oracle rows.
23. **Exact library functions.**
    - the specifications of `fmod`, `remainder`, `remquo`, `frexp`,
      `ldexp`, `scalbn`, `scalbln`, `ilogb`, `logb`, `nextafter`,
      `nexttoward` and `fdim`, with the theorems that pin them to
      Annex F: exactness of `fmod`, `remainder` and `frexp`, the
      remainder's range (`|r| < |y|` for `fmod`, `|r| ≤ |y|/2` for
      `remainder`), the clamp of `scaleB`, and `nextafter` returning the
      adjacent value;
    - executable integer implementations proved equal to them, compiled
      by every C view without rational code;
    - the C views for `float`, `double` and `long double` on both
      architectures, with the permitted-result theorems;
    - `docs/SPEC.md`, the black-box C library tests, tiny-format tests,
      known answers, fault injection and the oracle rows.
24. **x87 `fscale`, `fxtract`, `fprem`, `fprem1`.**
    - **24a.** The specifications with masked exceptions, as in
      *Rounding to integral, exact library functions and the x87 scaling
      and remainder instructions*, the observation of `N` and of the
      partial-reduction condition codes on hardware, the reference and
      fast implementations proved equal, the `X87.Ext` API, the hardware
      tests of *Testing* item 12, fault injection and the oracle rows.
    - **24b.** The full control word for `frndint` and the four
      instructions, as part 20d did for the arithmetic.
25. **C text conversions** (*Literals and printing*, *C text
    conversions*).
    - `strtod`, `strtof` and `strtold` with the whole 7.22.1.3 grammar,
      for each target's formats, with the theorems that the consumed
      length is the leading white space and the longest subject sequence
      (zero when there is none) and that finite values are correctly
      rounded;
    - `printf`'s `%a`, `%e`, `%f` and `%g` with flags, width and
      precision, with correct rounding in every direction proved, and
      the round trips where they hold;
    - `toShortestDecimal` of infinities and NaNs printed as text, with
      the same type, and the decimal theorems stated for finite
      operands;
    - the black-box tests against the C library of *Testing* item 12,
      fault injection and the oracle rows.


## Definition of done

Milestones 20 to 25, and *Testing* items 11 and 12, are not part of
the Definition of done. It is the same with or without them, and so is
the release-tag gate.

- Every item in Testing up to item 10 passes on main, for the
  operations and formats of milestones 1–19 (references there to "every
  operation in scope" and to the *Implementation* targets don't include
  `long double`). A passing run in CI or a local run recorded in
  `STATUS.md` (commit, machine, counts) both count. Where an item or an
  *Implementation* target says a check runs in CI (fault injection, the
  consumer boundary, the performance baselines and the rest), CI keeps
  running it; an equivalent recorded local run, with the same coverage
  and thresholds, satisfies this item and the tag gate. The sweeps that
  *Testing* item 4 runs locally are not required for done (their
  recorded runs are evidence in `STATUS.md`). Every theorem in Theory and in Consumer requirements is
  proved (apart from the x87 and
  binary128 ones of milestones 20 and 21), and so are milestone 17's
  bridge theorems, apart from any recorded as blocked upstream.
  Milestones 18 and 19 are done.
- `docs/SPEC.md` documents every operation's specification, every NaN rule
  and the environment semantics, for both architectures, and
  `tests/ORACLES.md` states each oracle's contract, for milestones 1–19.
  The `long double` sections and oracle rows are milestones 20 and 21's,
  and their absence or incompleteness doesn't block the Definition of
  done or a tag.
- The checks added by milestones 20 to 25 must still pass on main, like
  any other, in CI or in a local run recorded in `STATUS.md`.
- `README.md` explains how to add the library as a dependency, which
  toolchain to use and what to import, how the operations are named and
  where each format lives, and how the library is tested and how to run
  the tests.
- No `sorry`, `axiom`, `@[extern]` or `@[implemented_by]`. The axiom
  audit passes.
