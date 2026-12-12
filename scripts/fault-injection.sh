#!/usr/bin/env bash
# Run every harness in tests/fault-matrix.txt against each deliberately
# broken model variant and require each run to report a failure.
#
# For each matrix line the command is first run unmodified (same seed and
# inputs) and must pass with checks made: otherwise a pre-existing mismatch
# could make every variant look detected.  Then each variant must give the
# harness's "mismatches found" status (1) with a nonzero failure count.  Any
# other status (0: not detected; 2 and above: usage or infrastructure error,
# such as a missing driver or malformed replies) fails the job.
set -uo pipefail
cd "$(dirname "$0")/.."
bad=0
# Print the `TOTAL ...` field `$2` from output `$1` (empty if absent).
field() { grep -E '^TOTAL ' <<<"$1" | tail -1 | grep -oE "\b$2=[0-9]+" | cut -d= -f2; }
while IFS='|' read -r name faults cmd; do
  name=$(echo "$name" | xargs)
  [[ -z "$name" || "$name" == \#* ]] && continue
  out=$($cmd 2>&1); st=$?
  checked=$(field "$out" checked)
  if [[ $st -ne 0 || -z "$checked" || "$checked" -eq 0 ]]; then
    echo "FAIL $name baseline (no fault) did not pass cleanly (exit $st)"
    echo "$out" | tail -5
    bad=1
    continue
  fi
  echo "ok   $name baseline passes: $(grep -E '^TOTAL' <<<"$out" | tail -1)"
  for f in $faults; do
    out=$($cmd --fault "$f" 2>&1); st=$?
    summary=$(grep -E '^TOTAL' <<<"$out" | tail -1)
    failures=$(field "$out" failures)
    errors=$(field "$out" errors)
    if [[ $st -eq 1 && -n "$failures" && "$failures" -gt 0 && "${errors:-0}" -eq 0 ]]; then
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
done < tests/fault-matrix.txt
exit $bad
