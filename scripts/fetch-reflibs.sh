#!/usr/bin/env bash
# Fetch and build the two reference libraries at pinned revisions, each with
# its own toolchain, in .lake/reflibs.  They are test oracles only and are
# never dependencies of this library.
#   kaznak/softfloat-lean-code (Apache-2.0)
#   lean-dojo/FloatLib         (MIT)
set -euo pipefail
cd "$(dirname "$0")/.."
SOFTFLOAT_LEAN_SHA=f14be66f9503b6780c40d757c9dcdce317e47629
FLOATLIB_SHA=6fe207c9044861df3647d27fcdc5c42ef455ccd4
dest=.lake/reflibs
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
echo "reference libraries built in $dest"
