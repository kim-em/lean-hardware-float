#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Negative checks of scripts/consumer-tests.sh, run after it has passed,
# on the clones it left under $CONSUMER_DIR (default tests/.lake/consumers).
#  - A `.lake/package-overrides.json` in the lean-verified-asm clone that
#    points hardwarefloat elsewhere is removed, and the run still passes.
#  - A change to the Kraken clone (tracked file, untracked file, or a Lake
#    override file) makes the run fail before building.
#  - A pin that is not a full commit SHA makes the run fail.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
base=${CONSUMER_DIR:-$root/tests/.lake/consumers}
export CONSUMER_DIR=$base
lva=$base/lean-verified-asm
kraken=$base/kraken
[ -d "$lva/.git" ] && [ -d "$kraken/.git" ] || { echo "run scripts/consumer-tests.sh first"; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"; git -C "$kraken" checkout -q -- . 2>/dev/null || true; rm -f "$kraken/selftest-extra.lean" "$kraken/.lake/package-overrides.json"' EXIT
failures=0

# expect pass|fail DESCRIPTION [PATTERN]: run consumer-tests.sh.
expect() {
  local want=$1 what=$2 pat=${3:-}
  if "$root/scripts/consumer-tests.sh" > "$tmp/log" 2>&1; then got=pass; else got=fail; fi
  if [ "$got" = "$want" ] && { [ -z "$pat" ] || grep -q -- "$pat" "$tmp/log"; }; then
    echo "ok: $what ($got)"
  else
    echo "FAIL: $what: expected $want${pat:+ with '$pat'}, got $got"; tail -5 "$tmp/log"
    failures=$((failures + 1))
  fi
}

mkdir -p "$lva/.lake"
cat > "$lva/.lake/package-overrides.json" <<'JSON'
{"schemaVersion": "1.1.0", "packages": [{"type": "path", "scope": "", "name": "hardwarefloat",
 "manifestFile": "lake-manifest.json", "inherited": false, "dir": "/nonexistent",
 "configFile": "lakefile.toml"}]}
JSON
expect pass "a stale package-overrides.json in lean-verified-asm is cleaned away"
[ ! -e "$lva/.lake/package-overrides.json" ] || { echo "FAIL: override survived"; failures=$((failures + 1)); }

f=$(git -C "$kraken" ls-files 'Kraken/*.lean' | head -1)
echo "-- selftest" >> "$kraken/$f"
expect fail "a modified tracked file in Kraken" "differs from"
git -C "$kraken" checkout -q -- "$f"
touch "$kraken/selftest-extra.lean"
expect fail "an untracked file in Kraken" "differs from"
rm "$kraken/selftest-extra.lean"
echo '{}' > "$kraken/.lake/package-overrides.json"
expect fail "a package-overrides.json in Kraken" "package-overrides"
rm "$kraken/.lake/package-overrides.json"

pins=$root/tests/consumers/pins.txt
sed 's/^\(lean-verified-asm [^ ]*\) .*/\1 HEAD/' "$pins" > "$tmp/pins-head"
CONSUMER_PINS=$tmp/pins-head expect fail "a lean-verified-asm pin of HEAD" "not a full commit SHA"
sed 's/^\(kraken [^ ]*\) \(.......\).*/\1 \2/' "$pins" > "$tmp/pins-short"
CONSUMER_PINS=$tmp/pins-short expect fail "an abbreviated Kraken pin" "not a full commit SHA"

[ "$failures" -eq 0 ] || { echo "$failures self-test failure(s)"; exit 1; }
echo "consumer-tests self-test: all checks behave as expected"
