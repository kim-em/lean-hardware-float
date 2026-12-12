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
| Host model (`hostModel`, Lean `Float`/`Float32`) | yes | | yes | | | | | default MXCSR only |
| Specification, tiny formats (exhaustive) | yes | yes | yes | all six | n/a | n/a | | all rounding modes |
| Berkeley TestFloat (`testfloat_gen`) | yes | excluded | yes | invalid, div-by-zero, overflow, underflow, inexact (no denormal-operand flag) | excluded | | | all rounding modes; tininess after rounding |
| Reference libraries (softfloat-lean-code, FloatLib; one oracle) | yes | | yes | | | | | as supported |
| `strtod`/`strtof` (literal parsing) | yes | | yes | | | | | default |

Notes:

* **Hardware.** The driver (`tests/hw/driver.c`, `tests/hw/ops.S`) executes
  exactly one instruction per command, with MXCSR loaded explicitly and the
  sticky flags cleared beforehand; the caller's MXCSR is restored
  afterwards.  A result is compared at the width of the result kind (32 or
  64 bits; RFLAGS masked to `0x8D5`).  A fault is compared on the
  destination register's contents at the fault (the stub preloads it with a
  known value) and on the MXCSR flags at the fault.  FMA3 forms are skipped
  with a logged notice on CPUs without FMA3.
* **Host model.** Lean's `Float` operations run on the host FPU in the
  default environment.  The host may canonicalise NaNs, so NaN results are
  not checked; it gives no flags.  It is used only in tests, never in a
  proved execution path (`scripts/audit.sh` enforces this).
* **TestFloat.** SoftFloat's x86 specialisation is used for tininess
  (after rounding).  Its NaN results and integer-overflow results follow
  SoftFloat's own conventions, so they are excluded.
* **Failures** print the exact driver command (operands in hex, replayable
  with `echo '<cmd>' | .lake/hw/x86float-hw`) and the run's seed; every
  random run is replayable with `--seed`.

## Fault injection

`scripts/fault-injection.sh` runs each harness against deliberately broken
variants of the model under test (`tests/lean/X86FloatTest/Fault.lean`) and
requires each run to report failures.  The variants are: swapped operands,
a one-ulp error, the wrong NaN payload choice, a flipped flag, and a
misclassified zero sign.  `tests/fault-matrix.txt` lists which variants
apply to which harness; a variant is omitted only when the harness's
contract above does not check the affected bits.
