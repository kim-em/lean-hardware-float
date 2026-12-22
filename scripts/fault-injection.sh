#!/usr/bin/env bash
# Run every harness in tests/fault-matrix.txt against each deliberately
# broken model variant and require each run to report a failure.
# Usage: fault-injection.sh [matrix-file] [name...]
#   (default matrix tests/fault-matrix.txt; default: every line of it;
#   otherwise only the named harnesses, e.g. `fault-injection.sh testfloat`).
#
# For each matrix line the command is first run unmodified (same seed and
# inputs) and must pass with checks made: otherwise a pre-existing mismatch
# could make every variant look detected.  Then each variant must give the
# harness's "mismatches found" status (1) with a nonzero failure count on its
# `TOTAL` line (and no errors, where the harness counts them).  Any other
# status (0: not detected; 2 and above: usage or infrastructure error, such
# as a missing oracle or driver, or malformed replies) fails the job.
# A harness that checks detection per function (the libm lines) also
# prints `undetected=N` on its `TOTAL` line, the number of functions, types
# and rounding modes the fault applies to that showed no failure; it must
# be 0.
# A baseline that exits 77 with a `SKIP ...` line (a hardware oracle this
# machine lacks, e.g. binary16 without F16C) is reported as skipped, not
# failed, and its variants are not run.
set -uo pipefail
cd "$(dirname "$0")/.."
matrix=tests/fault-matrix.txt
if [[ $# -gt 0 && -f "$1" ]]; then matrix=$1; shift; fi
bad=0
# Trim leading and trailing whitespace (no quote processing, unlike xargs).
trim() { local x=$1; x=${x#"${x%%[![:space:]]*}"}; x=${x%"${x##*[![:space:]]}"}; printf '%s' "$x"; }
expected=0; ran=0
# Print the field `$2` of the last `TOTAL ...` line of output `$1` (empty if absent).
field() { grep -E '^TOTAL ' <<<"$1" | tail -1 | grep -oE "\b$2=[0-9]+" | head -1 | cut -d= -f2; }
seen=()
while IFS='|' read -r name faults cmd; do
  name=$(trim "$name")
  [[ -z "$name" || "$name" == \#* ]] && continue
  if [[ "$name$faults$cmd" == *[\'\"]* ]]; then
    echo "FAIL matrix line $name contains a quote character (commands are split on whitespace, not parsed)"
    bad=1; continue
  fi
  if [[ $# -gt 0 ]] && ! printf '%s\n' "$@" | grep -qxF "$name"; then continue; fi
  seen+=("$name")
  nf=$(wc -w <<<"$faults")
  expected=$((expected + 1 + nf))
  out=$($cmd 2>&1); st=$?
  if [[ $st -eq 77 ]] && grep -qE '^SKIP' <<<"$out"; then
    echo "skip $name: $(grep -E '^SKIP' <<<"$out" | head -1)"
    expected=$((expected - 1 - nf))
    continue
  fi
  checked=$(field "$out" checked)
  if [[ $st -ne 0 || -z "$checked" || "$checked" -eq 0 ]]; then
    echo "FAIL $name baseline (no fault) did not pass cleanly (exit $st, checked=${checked:-?})"
    echo "$out" | tail -5
    bad=1
    continue
  fi
  ran=$((ran + 1))
  echo "ok   $name baseline passes: $(grep -E '^TOTAL' <<<"$out" | tail -1)"
  for f in $faults; do
    ran=$((ran + 1))
    out=$($cmd --fault "$f" 2>&1); st=$?
    summary=$(grep -E '^TOTAL' <<<"$out" | tail -1)
    failures=$(field "$out" failures)
    errors=$(field "$out" errors)
    undetected=$(field "$out" undetected)
    if [[ $st -eq 1 && -n "$failures" && "$failures" -gt 0 && "${errors:-0}" -eq 0 && "${undetected:-0}" -gt 0 ]]; then
      echo "FAIL $name fault=$f detected only in part: $summary"
      grep -E '^UNDETECTED' <<<"$out" | head -10
      bad=1
    elif [[ $st -eq 1 && -n "$failures" && "$failures" -gt 0 && "${errors:-0}" -eq 0 ]]; then
      echo "ok   $name fault=$f detected: $summary"
    elif [[ $st -eq 0 ]]; then
      echo "FAIL $name fault=$f NOT detected: $summary"
      bad=1
    else
      echo "FAIL $name fault=$f harness error (exit $st), not a detection: $summary"
      echo "$out" | tail -5
      bad=1
    fi
  done
done < "$matrix"
for want in "$@"; do
  if ! printf '%s\n' "${seen[@]}" | grep -qxF "$want"; then
    echo "FAIL no line named $want in $matrix"; bad=1
  fi
done
# Every selected line's baseline and variants must have run (a skipped
# baseline accounts for its line).
if [[ $ran -ne $expected ]]; then
  echo "FAIL ran $ran baseline and fault runs, expected $expected from $matrix"; bad=1
fi
echo "fault-injection: ${#seen[@]} lines, $ran of $expected runs"
exit $bad
