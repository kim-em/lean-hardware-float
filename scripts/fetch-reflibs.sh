#!/usr/bin/env bash
# Fetch and build the two reference libraries at pinned revisions, each with
# its own toolchain, in tests/.lake/reflibs.  They are test oracles only and are
# never dependencies of this library.
#   kaznak/softfloat-lean-code (Apache-2.0)
#   lean-dojo/FloatLib         (MIT)
set -euo pipefail
cd "$(dirname "$0")/.."
SOFTFLOAT_LEAN_SHA=f14be66f9503b6780c40d757c9dcdce317e47629
FLOATLIB_SHA=6fe207c9044861df3647d27fcdc5c42ef455ccd4
dest=tests/.lake/reflibs
mkdir -p "$dest"
fetch() { # url sha dir
  if [[ ! -d "$dest/$3/.git" ]]; then
    git init -q "$dest/$3"; git -C "$dest/$3" remote add origin "$1"
  fi
  if [[ "$(git -C "$dest/$3" rev-parse HEAD 2>/dev/null)" != "$2" ]]; then
    git -C "$dest/$3" fetch -q --depth 1 origin "$2"
    git -C "$dest/$3" checkout -q --detach FETCH_HEAD
  fi
  [[ "$(git -C "$dest/$3" rev-parse HEAD)" == "$2" ]] || { echo "pin mismatch: $1"; exit 1; }
}
fetch https://github.com/kaznak/softfloat-lean-code.git "$SOFTFLOAT_LEAN_SHA" softfloat-lean-code
fetch https://github.com/lean-dojo/FloatLib.git "$FLOATLIB_SHA" FloatLib
( cd "$dest/softfloat-lean-code/core-operators" && lake build )
( cd "$dest/FloatLib" && (lake exe cache get || true) && lake build )
# Oracle drivers (tests/reflibs), each with its library's toolchain.
( cd tests/reflibs/softfloat-oracle && lake build )
# The FloatLib driver reuses FloatLib's own dependency checkouts: write its
# manifest from FloatLib's (same pinned revisions), then load it once so that
# a broken setup fails here rather than in the cross-check.
python3 - "$dest/FloatLib/lake-manifest.json" tests/reflibs/floatlib-oracle/lake-manifest.json <<'PY'
import json, sys
src = json.load(open(sys.argv[1]))
rel = "../../.lake/reflibs/FloatLib"
pkgs = [{"type": "path", "scope": "", "name": "floatlib", "manifestFile": "lake-manifest.json",
         "inherited": False, "dir": rel, "configFile": "lakefile.lean"}]
pkgs += [dict(p, inherited=True) for p in src["packages"]]
json.dump({"version": src["version"], "packagesDir": rel + "/.lake/packages",
           "packages": pkgs, "name": "floatlib_oracle", "lakeDir": ".lake"},
          open(sys.argv[2], "w"), indent=1)
PY
echo "f64.add rne 3ff0000000000000 3ff0000000000000" | tests/reflibs/floatlib-oracle/run.sh \
  | grep -qx "4000000000000000 0" || { echo "FloatLib oracle driver self-test failed"; exit 1; }
echo "f64.add rne 3ff0000000000000 3ff0000000000000" | tests/reflibs/softfloat-oracle/.lake/build/bin/softfloat-oracle \
  | grep -qx "4000000000000000 0" || { echo "softfloat oracle driver self-test failed"; exit 1; }
echo "reference libraries and oracle drivers built in $dest and tests/reflibs"
