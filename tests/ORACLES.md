# Oracle contracts

Each oracle used by the test suite checks only the parts of an outcome
listed here.  A blank cell means *not checked by that oracle*; a harness
must never report agreement on something it did not compare.

Behaviour specific to the x86 profile — NaN payloads, the integer
indefinite value, SSE `min`/`max` operand forwarding and the
`comis*`/`ucomis*` flag triple — is checked **only against hardware**.

| Oracle | Result bits (non-NaN) | NaN payloads | Zero signs | Sticky flags | Integer indefinite | `comis*`/`ucomis*` ZF/PF/CF | Fault outcome | Environments |
|---|---|---|---|---|---|---|---|---|
| Hardware (`tests/hw`, real instructions) | yes | yes | yes | all six | yes | yes (and OF/SF/AF = 0) | yes: trap taken, destination unwritten, MXCSR at fault | every MXCSR setting |
| Known answers (`katModel`, hand-derived from the SDM) | yes | yes | yes | all six | yes | yes | yes: trap taken, destination (including RFLAGS) unwritten, flags at fault | default, unmask-ie, ftz, ftz-unmask-ue (only the listed cases) |
| Host model (`hostModel`, Lean `Float`/`Float32`) | yes | | yes | | | | | default MXCSR only |
| Specification, tiny formats (exhaustive) | yes | yes | yes | all six | n/a | n/a | | all rounding modes |
| Berkeley TestFloat (`testfloat_gen`) | yes | excluded (a NaN must be a NaN) | yes | invalid, div-by-zero, overflow, underflow, inexact (no denormal-operand flag; invalid of fma `±0 × ±∞ + qNaN` excluded) | excluded (invalid must give `toInt? = none`) | | | all rounding modes and round-to-odd; tininess after rounding |
| Reference libraries (softfloat-lean-code, FloatLib; one oracle) | yes (a NaN must be matched by a NaN) | | yes | invalid, div-by-zero, overflow, underflow, inexact (no denormal-operand flag; FloatLib: invalid of fma `±0 × ±∞ + qNaN` excluded) | excluded | | | the four rounding-control settings, masked, no FTZ/DAZ |

Notes:

* **Hardware.** The driver (`tests/hw/driver.c`, `tests/hw/ops.S`) executes
  exactly one instruction per command, with MXCSR loaded explicitly and the
  sticky flags cleared beforehand; the caller's MXCSR is restored
  afterwards.  A result is compared at the width of the result kind (32 or
  64 bits; RFLAGS masked to `0x8D5`).  A fault is compared on the
  destination register's contents at the fault (the stub preloads it with a
  known value) and on the MXCSR flags at the fault.  The driver names the
  destination register in its fault reply (`F <reg> <dest> <mxcsr>`, with
  `<reg>` one of `xmm0`, `rax`, `rflags`); for `comis*`/`ucomis*` the
  destination is RFLAGS, read from the signal context and masked to
  `0x8D5`, which the stub preloads with all six flags set.  MXCSR values
  with bits the CPU does not accept (outside the `fxsave` MXCSR_MASK) are
  rejected with an error reply instead of being loaded.  FMA3 forms are skipped
  with a logged notice on CPUs without FMA3.  Inputs: a fixed corpus (edge
  values, for FMA3 forms quiet and signalling NaNs with a distinct payload
  in each source position, and the constructed rounding-boundary cases of
  `tests/lean/X86FloatTest/Boundary.lean`), then seeded random operands.
  The FMA3 forms are modelled through the instruction-form wrappers
  (`Spec.fmadd132`…, `Ref.fmadd132`…, `F32/F64.fmadd*With` and `fmadd*`
  in model `api-fma`, `F32/F64.fmadd*Env` in model `env`), and once more
  through the generic `Spec.fma` (model `generic-fma`).
* **Exhaustive sweeps.** `sweep` (`tests/lean/X86FloatTest/Sweep.lean`,
  run nightly by `scripts/sweep-tests.sh`) runs a unary instruction on every
  operand of a range through the driver's binary `sweep` command and
  compares result bits and all six flags.  Models: `api` (the default and
  the nightly choice: the compiled public API, `F32.sqrtWith` and
  `F32.sqrt`, ..., through the `@[csimp]` hooks), `fast` (the low-level
  `X86Float.Fast` functions), `ref` and `spec`; an unknown model is a usage
  error.  The range must be nonempty and lie inside the operation's source
  width (else exit 2), so a misconfigured shard cannot count towards
  exhaustive coverage.
* **Compiled API against Ref.** `lake test` (block `api`,
  `tests/lean/X86FloatTest/ApiCheck.lean`) compares every hooked `F32` /
  `F64` function (the `*With` forms, the default-rounding projections,
  comparisons, conversions, classification, float to integer) with
  `X86Float.Ref`, result bits and flags, in all six rounding modes,
  including `.nearestAway` and `.odd`, which MXCSR cannot select: on the
  edge-case corpus, the constructed boundary cases and seeded random
  operands.
* **Host model.** Lean's `Float` operations run on the host FPU in the
  default environment.  The host may canonicalise NaNs, so NaN results are
  not checked; it gives no flags.  It is used only in tests, never in a
  proved execution path (`scripts/audit.sh` enforces this).
* **Tiny formats.** `lake test` compares the specification with an
  independent brute-force oracle (`tests/lean/X86FloatTest/TinyOracle.lean`)
  that rounds by searching the enumerated finite values of the format, and
  decides overflow and tininess in an enumerated unbounded-exponent set.
  Formats `(3,3) (2,3) (3,4) (4,3) (2,4)`, all six rounding modes; fma
  triples on `(3,3) (2,3) (2,4)`; `unordered` (true iff either operand is
  a NaN, invalid iff either is signalling).  Conversions in the MXCSR
  environment (`EnvOps.convert`, `EnvOps.ofInt`; UE, OE, PE, DE, IE
  unmasked, FTZ, FTZ with UE unmasked, DAZ) from every tiny format, from
  binary64 values at and beside the destination's values and midpoints,
  and from integers up to `±2^70`, with the unbounded-exponent rounding
  computed by locating the binade (so sources outside the enumerated set's
  range are covered).  The same run checks the worked bit examples of
  docs/SPEC.md §6 against the specification (block `examples`).
* **TestFloat.** `lake exe testfloat` (`tests/lean/X86FloatTest/TestFloat.lean`,
  run by `scripts/testfloat-tests.sh ci|nightly`) reads `testfloat_gen`
  output (`-tininessafter`, the x86 rule) and checks `X86Float.Spec`
  against it for binary16/32/64: `add sub mul div sqrt mulAdd` (our
  `Spec.fma`), conversions between the three formats, `i32 i64 ui32 ui64`
  to float (`Spec.ofInt`), in all six rounding modes including `-rodd`;
  float to `i32 i64 ui32 ui64` in `-rminMag -exact` (truncation, compared
  with `Spec.toInt?`, inexact iff the truncated value differs from the
  operand); and `eq le lt eq_signaling le_quiet lt_quiet` (`Spec.eq`,
  `Spec.le`, `Spec.lt`; the other three are test-model predicates built
  from `Spec.cmp` with quiet or signalling invalid behaviour).
  - Results: bits compared exactly, zero signs included.  When TestFloat's
    result is a NaN we require only a NaN of the same format (SoftFloat's
    NaN payload conventions are its own).  For float→integer, when
    TestFloat signals invalid we require `toInt? = none` and do not compare
    its integer (SoftFloat's overflow value is its own convention);
    otherwise `toInt?` must be `some` of TestFloat's integer.
  - Flags: SoftFloat's invalid, infinite (divide-by-zero), overflow,
    underflow and inexact are compared exactly with IE, ZE, OE, UE, PE;
    our DE is dropped, since SoftFloat has no denormal-operand flag.
  - One exemption: the invalid flag of mulAdd `±0 × ±∞ + qNaN` (either
    order).  SoftFloat 3 raises it (`s_mulAddF16/32/64.c`, label
    `infProdArg`, in every specialization, including 8086-SSE), whereas
    the SDM (Vol. 1 §14.5.2, Table 14-17), `Spec.fma` and AMD Zen 4
    hardware do not.  For exactly these cases IE is not compared on
    either side; the result and the other flags are compared as usual,
    and the case is checked against hardware instead (the hardware
    harness, including a known-answer case).  They are counted, not
    skipped: each job and the total print `ie-exempt=`.
  - Coverage: CI runs one complete level-1 sweep per function and mode,
    except the 3-operand mulAdd sweeps (6133248 cases each), of which a
    seeded uniform sample of about 500000 is checked.  The nightly run
    uses level 2 (sampled) plus complete level-1 mulAdd sweeps; level 2
    of mulAdd (over 10^10 cases) is out of reach.  `--seed` changes the
    generator's random operands and the sample; failures print the
    function, rounding mode, seed and operands in hex.
* **Reference libraries.** `kaznak/softfloat-lean-code` (core operators,
  Apache-2.0) and `lean-dojo/FloatLib` (MIT), pinned in
  `scripts/fetch-reflibs.sh`, are never dependencies of this library.  Each
  is wrapped by a test-only Lake project with the library's own toolchain,
  `tests/reflibs/softfloat-oracle` (compiled) and
  `tests/reflibs/floatlib-oracle` (`run.sh`, run with `lake env lean --run`,
  since linking would need native code for ~1800 Mathlib modules).  The
  harness `lake exe refcheck --oracle <driver>` (`scripts/reflib-tests.sh`)
  talks to a driver through a line protocol:

  ```
  <op> <rm> <a> [<b> [<c>]]   ->   <result-hex> <flags-hex>   |   unsupported
  ```

  Operands and results are hex bit patterns; `rm` is `rne`, `rdn`, `rup` or
  `rtz`; flags use the MXCSR layout (IE 01, ZE 04, OE 08, UE 10, PE 20; DE
  is never reported).  Ops: `f32.`/`f64.` `add sub mul div sqrt fma`
  (`fma a b c` = a·b+c; the three FMA3 forms are mapped onto it),
  `cvt.f32.f64`, `cvt.f64.f32`, `cvt.i32.f32`, `cvt.i64.f32`,
  `cvt.i32.f64`, `cvt.i64.f64` (signed integer to float), and
  `cvtt.f32.i32`, `cvtt.f32.i64`, `cvtt.f64.i32`, `cvtt.f64.i64`
  (truncating, `rm` ignored).

  | Driver | Library entry points | Ops | Flags |
  |---|---|---|---|
  | softfloat-oracle | `SoftFloat.softfloat sp` (`Ops`: `addition` … `fusedMultiplyAdd`, `convertFormat`, `convertFromInt`, `convertToInteger` with `exact := true`) with a specialization of our own: tininess after rounding, no invalid for `0 × ∞ + qNaN` (SDM Table 14-17) | all of the above | from the library |
  | floatlib-oracle | `FloatLib.Floats.Formats.BinaryInterchange.Model.{add,sub,mul,div,sqrt,fma}` with `(mode := …) (status := true)`, on `Model.ofNatBits`/`toNatBits` of `FloatFormat.ieee 8 23` and `ieee 11 52` | arithmetic only (conversions answer `unsupported` and are counted as skipped) | from the library |

  Each driver's support set is declared in `RefCheck.driverSupport` (the
  driver is inferred from the oracle path, or given with `--driver`): an
  `unsupported` answer for a declared op is an infrastructure error (exit
  3), and so is a selected supported op that gets no checks in some
  rounding mode (exit 4), so a driver that silently drops an operation
  fails the job.  Only FloatLib's conversions may be skipped.

  Compared, per command, against the specification (`specModel`): the
  result bits whenever either side's result is not a NaN (both NaN counts as
  agreement; payloads are not compared), hence zero signs; and the five
  IEEE flags (the spec's DE bit is masked off).  For truncating conversions
  the result bits are not compared when the oracle reports invalid (the
  integer indefinite value is hardware-only), but the flags are.  FMA
  `0 × ∞ + qNaN` is compared like every other case, flags included: the
  SDM (Vol. 1 §14.5.2, Table 14-17) raises no invalid there, and the
  softfloat driver's specialization is set to match.  FloatLib signals
  invalid there (its `Status.fma` documents this as its choice under
  IEEE 754-2019 §7.2, which leaves it to the implementation); for the
  FloatLib driver, in exactly that case, the invalid flag is not compared
  (as for TestFloat; the hardware harness checks it), and such items are
  counted (`ie-exempt=`), not skipped.
  `min`/`max` and the comparisons are not cross-checked (x86-specific).
  Both libraries are run in CI (`reference-libraries` job), but since one is
  validated against the other they count as a single oracle.
* **Known answers.** A few dozen hardware cases, each worked out by hand
  from the Intel SDM, with full outcomes.  They exercise the comparator on
  NaN payloads, flags and trap outcomes independently of the library's
  models; asymmetric cases appear in both operand orders.
* **Failures** print the exact driver command (operands in hex, replayable
  with `echo '<cmd>' | .lake/hw/x86float-hw`, or for the reference
  libraries `echo '<line>' | <driver>`) and the run's seed; every
  random run is replayable with `--seed`.

## Fault injection

`scripts/fault-injection.sh` runs each harness against deliberately broken
variants of the model under test (`tests/lean/X86FloatTest/Fault.lean`) and
requires each run to report failures.  Each harness command is first run
unmodified on the same inputs (same seed and sample count) and must pass;
a variant counts as detected only if the run completes and reports model
mismatches (`hwdiff` exit status 1).  Usage errors (2), infrastructure
errors such as a missing driver or malformed replies (3), and explicitly
requested ops or environments that the model cannot check (4) are never
counted as detections.  The variants are: swapped operands,
a one-ulp error, the wrong NaN payload choice, a flipped flag, and a
misclassified zero sign.  `tests/fault-matrix.txt` lists which variants
apply to which harness (`tests/fault-matrix-reflibs.txt` for the
reference-library cross-check, which needs `scripts/fetch-reflibs.sh` and
runs in the `reference-libraries` job); a variant is omitted only when the harness's
contract above does not check the affected bits.
