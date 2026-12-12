#!/usr/bin/env bash
# Run every harness in tests/fault-matrix.txt against each deliberately
# broken model variant and require each run to report a failure.
set -uo pipefail
cd "$(dirname "$0")/.."
bad=0
while IFS='|' read -r name faults cmd; do
  name=$(echo "$name" | xargs)
  [[ -z "$name" || "$name" == \#* ]] && continue
  for f in $faults; do
    out=$($cmd --fault "$f" 2>&1); st=$?
    summary=$(echo "$out" | grep -E '^TOTAL' | tail -1)
    if [[ $st -eq 1 ]]; then
      echo "ok   $name fault=$f detected: $summary"
    else
      echo "FAIL $name fault=$f NOT detected (exit $st): $summary"
      echo "$out" | tail -5
      bad=1
    fi
  done
done < tests/fault-matrix.txt
exit $bad
