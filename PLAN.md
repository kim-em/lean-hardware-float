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
  precision. Each format has a `BitVec` encoding, wrapped in a thin
  structure if that helps typeclass hygiene.
  - binary32 and binary64 are the primary instances, with fast
    implementations and hardware testing on both architectures;
  - binary16 is a primary instance on AArch64, which has native
    half-precision arithmetic (`FEAT_FP16`); on x86-64 it is a secondary
    instance, with conversions only;
  - bfloat16 is a secondary instance, specified and tested exhaustively
    against the specification, with AArch64's `BFCVT` conversion where
    the hardware has `FEAT_BF16`;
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

**Out of scope**
- x87, `long double` and binary128 hardware behaviour. binary128 may be
  instantiated as a format, but it is not tested against hardware.
- Decimal floating point.
- Remainder, transcendental functions, reciprocal and square-root
  estimates (`frecpe`, `frsqrte` and their steps), and round-to-integral
  (`roundss`/`roundsd`, `frint*`). These can be added later as an
  extension.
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
  754-2019, the Intel SDM (x86-64) and the Arm Architecture Reference
  Manual for A-profile, DDI 0487 (AArch64). The Arm ARM's pseudocode may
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
- **Language and dependencies:** Lean 4 and Lake, with Lean core and `Std`
  only. No Mathlib and no Batteries, so that Kraken and other projects can
  depend on this library cheaply. The reference libraries are built in a
  separate CI job and are never dependencies of this library. Everything in
  the implementation layer is executable.
- **Toolchains.**
  - **Toolchain: `leanprover/lean4:v4.37.0-rc2`.** All four repositories
    (`lean-c-frontend`, `lean-verified-asm`, `lean-hardware-float`,
    `lean-verified-c-compiler`) and Kraken use this same toolchain, so
    everything builds in one process.
    - Upstream Kraken `main` is on an older nightly. Until it moves, take
      Kraken from the `bump/v4.37.0-rc2` branch of `kim-em/kraken`. That
      branch is an upstream toolchain-bump PR, with one commit per release
      step. Once
      upstream Kraken `main` is on `v4.37.0-rc2` or later, switch back to
      upstream `main`.
    - Bump the toolchain only for all four repositories and Kraken at
      once.
  - CI also builds on the latest stable Lean, so that future bumps are
    cheap. When stable is older than the pinned toolchain, the library
    (`lake build`) must still build on it. The rest of the stable job is
    advisory, but the stable library build must pass before a release tag.
  - **Release tags.** Once this library's PLAN.md is essentially complete
    (the Definition of done is met, apart from items recorded as blocked
    upstream), tag a release for every Lean stable release and every
    release candidate from then on. Before that, don't tag. The tag is
    named after the toolchain (for example `v4.37.0-rc2`) and points at a
    commit of `main` whose `lean-toolchain` is that toolchain and whose CI
    is green, including the stable library build, so downstream projects
    can pin a tag that matches their toolchain.
    - Tags follow the lockstep bumps: a toolchain that `main` never adopts,
      such as a release candidate superseded before every repository was
      ready, gets no tag. Don't backfill tags on side branches.
    - Each repository's agent tags its own repository, after its
      dependencies among the four repositories have a tag for that
      toolchain, and records the tag in STATUS.md. Kraken is outside this
      policy: a Kraken commit that the repository's CI tests on that
      toolchain is enough. The other three repositories follow the same policy.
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
    ranges, sweeps and benchmarks).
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
  - **Second opinion from Codex.** Once CI is green, get an independent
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

## Provenance statement

The author of this plan is familiar with CompCert, including its
floating-point library. The implementers work only from this plan and the
sources it names: IEEE 754-2019, the Intel SDM, the Arm ARM, and the two
reference libraries named in *Ground rules*. They do not consult CompCert. We believe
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

## Implementation

- **Layout.** The core, the x86-64 layer and the AArch64 layer are
  separate Lake libraries in this one repository (for example `IEEEFloat`,
  `X86Float` and `AArch64Float`), so a consumer imports only what it
  needs. The x86-64 API names (`F64.*`, `F32.*`, the environment, the `C`
  view) stay, and their results stay bit-identical. Names that moved to
  the core are `IEEEFloat.*` names; milestone 19 removed the `X86Float`
  aliases of them, at the owner's direction.
- **Reference implementation:** decode, exact `Nat`/`Int` arithmetic,
  `round`, encode. Generic in format, mode and policy, obviously correct,
  and slow.
- **Fast implementation** for binary32 and binary64 on both
  architectures, and binary16 on AArch64. The fixed-width rounding core is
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
  nearest even, the binary32 and binary64 API operations whose results
  core's `Float`/`Float32` model computes (add, sub, mul, div, sqrt, fma,
  and the comparisons and conversions where milestone 17 proves
  agreement) compile to core's operation.
  - NaN inputs and NaN results are handled in integer code with each
    architecture's NaN policy, since core canonicalises NaNs.
  - The `@[csimp]` lemma is proved from milestone 17's bridge.
  - The flag-returning `…With` operations, the other rounding modes,
    binary16, bfloat16 and the A64 FZ/DN/AHP settings keep the integer
    fast implementation.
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
    outside the proved native domain (NaNs, and for conversions
    out-of-range values) take the integer path inside the wrapper. A
    bridge restricted to some inputs is enough when it covers every input
    the wrapper's guard sends to the native branch, as for x86 `cvtt`
    with an in-range guard. An operation with no proof for some input the
    guard admits, or whose bridge is blocked upstream, stays on the
    integer path.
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
  - **Regression reference.** `X86Float.Legacy.Frozen` calls the live
    `encode`, `decode` and format helpers. Before the migration, copy
    those pre-split encoding dependencies into the frozen reference, and
    check the copies against the existing snapshot (`FrozenCheck`). The
    migrated definitions are then proved equal to the frozen ones, and
    the snapshot is not regenerated.
  - The names of the x86 and A64 API operations and their results stay
    unchanged.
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
  - the suffixes `f`/`F` and none. An `l`/`L` suffix gets a distinct
    "long double" error.
- **Details of the grammar:**
  - a leading sign is not part of a constant, since C applies unary minus
    separately;
  - the parser must consume the whole input;
  - parsing is locale-independent;
  - an `f` suffix rounds the exact value *directly* to binary32, never
    via binary64.
  A separate convenience parser for signed numbers may be offered.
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
- **Permitted results** (core, architecture-neutral). For each C
  operation, a predicate saying which result bits Annex F permits: a NaN
  result may be any quiet NaN; sign-bit operations are exact; an exact tie
  in `fmin`/`fmax` may return either zero; a signalling-NaN operand
  permits any result (F.2.1). Each architecture proves that its C view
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
  policies that differ only in NaN rules (see *Policies*), and the x86-64
  instantiation equals the x86-64
  specification as it stood before the core was split out.
- **Environment,** for both MXCSR and FPCR/FPSR:
  - each environment-aware operation projects to the default-environment
    operation under the default `Env`;
  - sticky (cumulative) flags are monotone along a sequence of
    operations;
  - DAZ and FTZ, and A64's `FZ`, `FZ16`, `DN` and `AHP`, act as stated.
- **C view:** on each architecture, every C view operation and its
  implementing instruction sequence gives a permitted result (*C view*).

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
    interpreter.
- **Kraken.**
  - Operations are exposed on exactly the `BitVec 32` and `BitVec 64` lane
    types of `Kraken/X64/SIMD.lean`, so the SSE semantics needs no glue.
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
  - Operations are exposed on `BitVec 16`, `BitVec 32` and `BitVec 64`,
    the scalar lanes of the A64 `H`, `S` and `D` registers, so a future
    floating-point semantics for Kraken's AArch64 needs no glue.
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
   - **CPU vendors:** record the CPU vendor and model with each run. No
     Intel machine is available, so AMD is the required platform. The
     nightly job reports which vendors it saw, and Intel coverage is
     taken whenever a hosted runner happens to be Intel. Vendor
     differences found on AMD are recorded in `docs/SPEC.md`.
4. **Exhaustive tests.**
   - **Tiny formats:** every operand pair or triple of `(e := 3, p := 3)`
     and of a few other tiny formats, against the specification, in every
     rounding mode, on every push. This covers the generic algorithms'
     special values, rounding boundaries and subnormal edges.
   - **binary32 unary operations, against hardware:** all 2³² inputs of
     `sqrtss`, `cvtss2sd`, `cvttss2si` (32 and 64 bits) and `cvtsi2ss` (32
     bits) on x86-64, and of `fsqrt`, `fcvt` to double and to half,
     `fcvtzs`/`fcvtzu` (32 and 64 bits) and `scvtf`/`ucvtf` (32 bits) on
     AArch64. These run nightly, sharded across jobs, after benchmarking
     the time per shard.
   - **binary16 on AArch64, against hardware:** every unary input and
     every operand pair of the native half-precision instructions, in
     every rounding mode.
   - **binary16 and bfloat16:** every unary input and every operand pair,
     against the specification.
5. **Berkeley TestFloat** (BSD), fetched and built at test time. Run
   `testfloat_gen` vectors for every operation and conversion in scope, in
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
   run in CI, against pinned revisions of the consumers.
9. **x86-64 regression across the split.** When the core is split out,
   every x86-64 hardware, TestFloat, exhaustive and consumer test still
   passes unchanged, and the consumers' pinned code still builds, or
   `STATUS.md` gives a migration note under `Notes for consumers`.
10. **Performance:** the targets in *Implementation*, measured in CI on
   both architectures.

## Coordination between the four repositories

This project is four repositories, each built by its own agent running
`/goal PLAN.md`, all at the same time:
- `kim-em/lean-hardware-float` (formerly `kim-em/lean-x86-float`, which the other plans may still use; GitHub redirects it, and either name refers to this repository in `Waiting on` entries and `[from …]` issue titles);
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
  `bump/v4.37.0-rc2` branch of `kim-em/kraken`, which the human prepares
  outside this process. If that branch doesn't exist yet or doesn't build,
  treat Kraken as a dependency that isn't ready, as above.
- After that, Kraken is the `lean-verified-asm` agent's responsibility (see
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

10. **Core and policies:**
    - split the core, the x86-64 layer and an empty AArch64 layer into
      separate Lake libraries, as in *Implementation*;
    - make `round` generic in the tininess rule, and the operations
      generic in the policy, with the x86-64 policy as the first
      instance;
    - the policy-independence theorem for finite operations, and the
      theorem that the x86-64 instance equals the pre-split
      specification;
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
    - Upstreaming the general specification to Lean core was considered
      and deferred by the owner (decision 31).
    - Greenfield design (owner's direction on PR #49): `encode` goes
      through core's `pack` where that is lossless, with the field
      assembly as the fallback and a `@[csimp]` lemma; the `X86Float`
      aliases of core names, the re-export-only modules and
      `IEEEFloat.Core.Unpack` are removed. The removed and renamed names
      are posted on the `cross-repo` issues.


## Definition of done

- Every item in Testing passes in CI on main, every theorem in Theory
  and in Consumer requirements is proved, and so are milestone 17's
  bridge theorems, apart from any recorded as blocked upstream.
  Milestones 18 and 19 are done.
- `docs/SPEC.md` documents every operation's specification, every NaN rule
  and the environment semantics, for both architectures. `tests/ORACLES.md` states each oracle's
  contract.
- `README.md` explains how to build, test and use the library, including
  the common toolchain and its intended use as the floating-point
  layer of x86-64 and AArch64 instruction semantics.
- No `sorry`, `axiom`, `@[extern]` or `@[implemented_by]`. The axiom
  audit passes.
