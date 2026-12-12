# lean-x86-float: x86-64 scalar floating point in Lean 4

## Goal

A Lean 4 library giving the exact, bit-level behaviour of IEEE 754 binary
floating-point arithmetic as performed by x86-64 scalar SSE/SSE2
instructions. The headline formats are binary32 and binary64. The
*default environment* comes first: round-to-nearest-even, exceptions
masked, denormals neither flushed nor treated as zero. After that, the
whole MXCSR environment is covered: rounding control, flush-to-zero (FTZ),
denormals-are-zero (DAZ), the sticky flags, and unmasked exceptions.

The library has four layers:
1. **Specification.** Each operation is defined as "round the exact
   rational result", plus the x86 rules for special values and NaNs. It is
   stated over Lean core's `Rat`, generically in the format and the
   rounding mode.
2. **Implementation.** A slow, obviously correct reference implementation,
   and fast executable functions on bit patterns. Both are proved equal to
   the specification.
3. **Theory.** General results about rounding, exactness, scaling and
   double rounding. The facts consumers need follow from them as
   corollaries (see *Consumer requirements*).
4. **C view.** The C11 Annex F operations and conversions, defined on top
   of the x86 operations. This includes a payload-agnostic NaN relation for
   C-level semantics.

It is designed to be the shared floating-point vocabulary for three
consumers:
- a C semantics and frontend (`github.com/kim-em/lean-c-frontend`), where
  `double` and `float` operations, literal conversion and constant folding
  use this library;
- an x86-64 instruction semantics such as Kraken's
  (`github.com/AeneasVerif/kraken`), where `addsd` and its relatives are
  these functions;
- an assembly layer (`github.com/kim-em/lean-x86-64-asm`), whose builtin
  instruction sequences are proved against this library.

Proving that a C float operation compiles to the matching instruction
should then follow by definition.

## Scope

**In scope**
- **Formats.** A generic binary format, given by an exponent width and a
  precision. Each format has a `BitVec` encoding, wrapped in a thin
  structure if that helps typeclass hygiene.
  - binary32 and binary64 are the primary instances, with fast
    implementations and hardware testing;
  - binary16 and bfloat16 are secondary instances, specified and tested
    exhaustively against the specification;
  - tiny formats are used for exhaustive testing of the generic
    algorithms.
- **Rounding.** All five IEEE 754 rounding-direction attributes, plus
  round-to-odd as an internal mode used by the theory. The four SSE
  rounding-control settings (nearest, down, up, toward zero) map onto
  four of these.
- **Operations.** Each has the exact SSE result, including NaN payloads
  and zero signs, together with the exception flags it raises:
  - `add`, `sub`, `mul`, `div` and `sqrt`;
  - `fma` with the FMA3 operand orders (see *Specification*);
  - `neg` and `abs`, which are sign-bit operations;
  - `min` and `max` with the SSE `minss`/`minsd`/`maxss`/`maxsd`
    semantics. When either operand is a NaN, or both are zeros, the
    result is the second (source) operand, unchanged;
  - comparisons: the IEEE predicates `eq`, `lt`, `le` and `unordered`,
    plus the `ucomis*`/`comis*` flag triple (ZF, PF, CF) and their
    differing invalid-flag behaviour;
  - conversions between `f32` and `f64` in both directions, with SSE NaN
    payload behaviour;
  - integer to float, from `Int32`, `Int64`, `UInt32` and `UInt64`, to
    every format.
- **Float to integer, with truncation, in two forms:**
  - a specification form, `toInt32? : F64 → Option Int32` and so on, for
    all four integer types and every format. It returns `none` when the
    input is NaN or the truncated value is out of range;
  - an x86 form, matching `cvttss2si`/`cvttsd2si` at widths 32 and 64. It
    truncates. A NaN or an out-of-range input gives the integer
    indefinite value `0x80…0` and raises invalid.
- **Literals and printing.**
  - Correctly rounded conversion from C floating constants:
    `ofDecimal (m : Nat) (e : Int)`, `ofHex (m : Nat) (e : Int)`, and
    string parsers for the C11 constant grammar;
  - exact hex-float printing for finite values, plus a bit-preserving
    printed form for NaNs;
  - shortest round-trip decimal printing, proved correct.
- **Classification and decoding:** zero, subnormal, normal, infinity,
  quiet NaN and signalling NaN, plus `toRat?` for finite values.
- **Environment.** The MXCSR state: rounding control, FTZ, DAZ, the
  exception masks, and the six sticky flags (invalid, denormal operand,
  divide-by-zero, overflow, underflow, precision). An operation under an
  unmasked exception gives a fault outcome.
- **C view:** the Annex F operations and conversions that a C semantics
  and the assembly library's builtins need (see *C view*).

**Out of scope**
- x87, `long double` and binary128 hardware behaviour. binary128 may be
  instantiated as a format, but it is not tested against hardware.
- Decimal floating point.
- Remainder, and transcendental functions.
- NaN policies for architectures other than x86. A public policy
  abstraction is deferred until a second architecture actually needs it.

## Ground rules

- **Licence:** Apache-2.0. Add `LICENSE` (the full Apache License 2.0
  text) and a `NOTICE` file with copyright "the lean-x86-float
  contributors" in the first commit.
- **Provenance:** write the specification and the theory from IEEE
  754-2019 and the Intel SDM.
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
- **Language and dependencies:** Lean 4 and Lake, with Lean core and `Std`
  only. No Mathlib and no Batteries, so that Kraken and other projects can
  depend on this library cheaply. The reference libraries are built in a
  separate CI job and are never dependencies of this library. Everything in
  the implementation layer is executable.
- **Toolchains.**
  - **Toolchain: `leanprover/lean4:v4.37.0-rc2`.** All four repositories
    (`lean-c-frontend`, `lean-x86-64-asm`, `lean-x86-float`,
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
    cheap.
- **Proofs:** `sorry`, `axiom`, `@[extern]` and `@[implemented_by]` are
  forbidden. Audit theorem dependencies to confirm that only Lean's
  standard axioms are used, and that no host float operation appears in a
  proved execution path.
- **CI.** Set it up in milestone 1, before other work:
  - `.github/workflows/ci.yml` runs on every push and PR, on
    `ubuntu-latest` (x86-64). It installs elan from `lean-toolchain`,
    caches `~/.elan` and `.lake` keyed on the toolchain and
    `lake-manifest.json`, runs `lake build` and the whole test suite, and
    runs the audit for forbidden constructs (`sorry`, `axiom`, `@[extern]`,
    `@[implemented_by]`).
    The hardware differential tests run on the x86-64 runner, and
    the workflow builds Berkeley TestFloat.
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
sources it names: IEEE 754-2019, the Intel SDM, and the two reference
libraries named in *Ground rules*. They do not consult CompCert. We believe
the resulting library is clearly independent of CompCert.

It differs from CompCert's floating-point support in substance:
- **Bit-exact x86 behaviour.** Results are specified bit for bit as SSE
  produces them, including NaN payload propagation, signalling-NaN
  quieting and `min`/`max` operand forwarding. This is checked
  against the hardware.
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
arithmetic on x86-64 must use:
- the facts that justify constant folding and simple algebraic rewrites,
  which IEEE 754 fixes;
- the instruction sequences that x86-64 forces for conversions it lacks,
  such as unsigned 64-bit integer conversions, which the SDM fixes.

These facts are determined by those documents, not by any compiler.

## Specification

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
  - gradual underflow, and tininess detected as the SDM specifies for
    SSE, confirmed on hardware;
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

## Implementation

- **Reference implementation:** decode, exact `Nat`/`Int` arithmetic,
  `round`, encode. Generic in format and mode, obviously correct, and
  slow.
- **Fast implementation** for binary32 and binary64. Fixed-width integer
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
    each run at least 10⁶ operations per second;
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

A `C` namespace with the C11 Annex F operations that a C semantics and the
assembly library's builtins share, defined on top of the x86 operations:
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

## Theory (required theorems)

Each group is stated generically in the format and, where it makes sense,
in the rounding mode.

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
  - the `comis*`/`ucomis*` flag triples correspond to the classification,
    and the invalid flag is stated for each instruction.
- **Float to integer:**
  - the specification form is truncation toward zero, returning `none`
    exactly when the input is NaN or the truncated value is out of range;
  - the x86 form agrees with the specification form whenever that form
    returns `some`. Otherwise it returns the indefinite value and raises
    invalid. The valid input whose result is `INT_MIN` has the same
    result bits but no invalid flag.
- **Literals and printing:**
  - `ofDecimal m e` is the rounding of `m · 10^e`, and the same holds for
    `ofHex`;
  - the string parsers implement the grammar in *Literals and printing*;
  - shortest printing satisfies round-trip, minimality and closeness.
- **Implementation:** fast equals reference equals specification, for
  every operation, format and mode.
- **Environment:**
  - each environment-aware operation projects to the default-environment
    operation under the default `Env`;
  - sticky flags are monotone along a sequence of operations;
  - DAZ and FTZ act as stated.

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
    fork, on top of this library (see `lean-x86-64-asm`'s *Working with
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

## Testing

1. **Oracle contracts.** `tests/ORACLES.md` has a table stating, for every
   oracle below, exactly which bits it checks:
   - result bits, flags, NaN payloads and the integer indefinite value;
   - the `comis*`/`ucomis*` flag triple.

   Behaviours specific to the x86 profile are checked only against
   hardware: NaN payloads, indefinite integers, SSE `min`/`max`, and the
   `comis*` flags. Every failure prints the exact operand and result in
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

   Calling the instructions directly is required, so that the C compiler
   cannot reorder operands and hide NaN-ordering bugs.
   - **MXCSR control:** the driver sets MXCSR explicitly, clears the
     sticky flags before each operation, records the flags afterwards,
     and restores the caller's MXCSR.
   - **Environments:** the default environment, then each rounding-control
     setting, FTZ, DAZ, and unmasked exceptions. Unmasked exceptions are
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
     bits). These run nightly, sharded across jobs, after benchmarking the
     time per shard.
   - **binary16 and bfloat16:** every unary input and every operand pair,
     against the specification.
5. **Berkeley TestFloat** (BSD), fetched and built at test time. Run
   `testfloat_gen` vectors for every operation and conversion in scope, in
   every rounding mode, checking results and flags against the
   specification form. NaN payloads and integer indefinite values are
   excluded, as recorded in the oracle table. So is the invalid flag of
   `±0 × ±∞ + qNaN` in fma: TestFloat raises it, and x86 does not (see
   *fma* above). That case is checked against hardware instead.
6. **Cross-checks** against Lean core's `Float`/`Float32`, which run on
   hardware, and against the two reference libraries, on all non-NaN
   results. The two reference libraries are not independent: one is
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
9. **Performance:** the targets in *Implementation*, measured in CI.

## Coordination between the four repositories

This project is four repositories, each built by its own agent running
`/goal PLAN.md`, all at the same time:
- `kim-em/lean-x86-float`;
- `kim-em/lean-c-frontend`;
- `kim-em/lean-x86-64-asm`;
- `kim-em/lean-verified-c-compiler`.

This section is identical in all four plans.

**Ownership.**
- Each agent owns only its own repository. Never push to, open PRs
  against, or edit another one. Communicate through `STATUS.md` and
  issues, as described below.
- The `kim-em/kraken` fork belongs to the `lean-x86-64-asm` agent. If
  another repository needs a Kraken change, it asks for it as a request to
  `lean-x86-64-asm`.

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
- `lean-x86-64-asm` and `lean-verified-c-compiler` build against the
  `bump/v4.37.0-rc2` branch of `kim-em/kraken`, which the human prepares
  outside this process. If that branch doesn't exist yet or doesn't build,
  treat Kraken as a dependency that isn't ready, as above.
- After that, Kraken is the `lean-x86-64-asm` agent's responsibility (see
  its *Working with Kraken*).

**Expected dependencies.** These are milestone numbers in each
repository's `PLAN.md`. They are approximate: the details go through
requests.

| Consumer milestone | Needs |
|---|---|
| `lean-x86-float`, all | nothing |
| `lean-c-frontend` 1 | nothing |
| `lean-c-frontend` 2 (integration gate) | `lean-verified-c-compiler` 1 |
| `lean-c-frontend` 4 | `lean-x86-float` 6 and 7 (literals, C view). A temporary stand-in is allowed until then |
| `lean-c-frontend` 9, 10 (tests through the core) | `lean-x86-64-asm` 10, 11, and the matching `lean-verified-c-compiler` slices |
| `lean-x86-64-asm` 1 | the Kraken branch |
| `lean-x86-64-asm` 2 (integration gate) | `lean-verified-c-compiler` 1 |
| `lean-x86-64-asm` 3 (SSE instructions) | `lean-x86-float` 3, and 7 for the C view |
| `lean-verified-c-compiler` 1 | nothing (it uses its allowed stand-ins) |
| `lean-verified-c-compiler` 2 | the Kraken branch |
| `lean-verified-c-compiler` 3 | `lean-c-frontend` 5 and 6, and `lean-x86-64-asm` 3–5 |
| `lean-verified-c-compiler` floats slice | `lean-x86-float` 7 |
| `lean-verified-c-compiler` 6 (PIE, PIC) | `lean-x86-64-asm` 4 and 6 |
| `lean-verified-c-compiler` 9 (VLAs, TLS, atomics, inline asm) | `lean-c-frontend` 9, 10 and 13, and `lean-x86-64-asm` 10 and 11 |

`lean-verified-c-compiler` milestone 1 unblocks two integration gates, so
it goes first. `lean-x86-float` milestones 3, 6 and 7 unblock the most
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

## Definition of done

- Every item in Testing passes in CI on main, and every theorem in Theory
  and in Consumer requirements is proved.
- `docs/SPEC.md` documents every operation's specification, every NaN rule
  and the environment semantics. `tests/ORACLES.md` states each oracle's
  contract.
- `README.md` explains how to build, test and use the library, including
  the common toolchain and its intended use as the floating-point
  layer of an x86-64 instruction semantics.
- No `sorry`, `axiom`, `@[extern]` or `@[implemented_by]`. The axiom
  audit passes.
