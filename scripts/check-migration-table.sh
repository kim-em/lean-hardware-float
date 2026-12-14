#!/usr/bin/env bash
# Check docs/migration/m19-removed-names.tsv, the milestone 19 migration table.
# Usage: scripts/check-migration-table.sh MAIN_DIR
# MAIN_DIR is a built checkout of main before milestone 19, commit bf425c9
#   (for example git archive bf425c9 | tar -x -C /tmp/main && (cd /tmp/main && lake build)).
#  * there, every name in the first column resolves and every removed
#    module exists;
#  * on this checkout (built), every replacement name resolves, no removed
#    name still resolves, and the imports suggested for each removed module
#    compile together;
#  * a table with a stale row (tests/migration-bad.tsv) is rejected.
set -euo pipefail
cd "$(dirname "$0")/.."
here=$PWD
main=${1:?usage: scripts/check-migration-table.sh MAIN_DIR}
table=docs/migration/m19-removed-names.tsv
check=tests/lean/X86FloatTest/MigrationCheck.lean
status=0
(cd "$main" && lake env lean --run "$here/$check" old "$here/$table") || status=1
lake env lean --run $check new $table || status=1
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
nmod=0
while IFS=$'\t' read -r name kind repl _; do
  [[ $name == "module "* ]] || continue
  nmod=$((nmod + 1))
  f=$tmp/M$nmod.lean
  for m in $repl; do echo "import $m"; done > "$f"
  if ! lake env lean "$f" > "$tmp/out" 2>&1; then
    echo "new: the imports suggested for ${name#module } do not compile: $repl"; cat "$tmp/out"; status=1
  fi
done < <(grep -v '^#' $table)
echo "migration table: imports of $nmod removed modules compiled"
# negative: stale rows are reported on both sides
if (cd "$main" && lake env lean --run "$here/$check" old "$here/tests/migration-bad.tsv") >/dev/null; then
  echo "check-migration-table: old check accepted tests/migration-bad.tsv"; status=1; fi
if lake env lean --run $check new tests/migration-bad.tsv >/dev/null; then
  echo "check-migration-table: new check accepted tests/migration-bad.tsv"; status=1; fi
exit $status
