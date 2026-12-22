#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Disassemble an object or executable built from tests/hw/a64/ops.S and
# check that the instruction at every label a64_<op>_insn is the one the
# op name says (mnemonic and register operands), so a wrong .inst word or a
# stray macro edit cannot go unnoticed.  The set of labels must be exactly
# the driver's 162 ops: a missing, extra or duplicated stub fails.
# Usage: check-encodings.sh <file> [objdump]
set -euo pipefail
file=$1
objdump=${2:-${OBJDUMP:-objdump}}

expect() {               # op name -> expected "mnemonic operands"
  local op=$1 mn sfx a b
  if [[ $op == bfcvt ]]; then echo "bfcvt h0, s1"; return; fi
  mn=${op%_*}; sfx=${op##*_}
  if [[ $sfx == ?2? ]]; then
    a=${sfx:0:1}; b=${sfx:2:1}
    echo "$mn ${b}0, ${a}1"   # conversions: <a> source, <b> destination
    return
  fi
  case $mn in
    fcmp|fcmpe) echo "$mn ${sfx}1, ${sfx}2" ;;
    fsqrt|fneg|fabs|frint*) echo "$mn ${sfx}0, ${sfx}1" ;;
    fmadd|fmsub|fnmadd|fnmsub) echo "$mn ${sfx}0, ${sfx}1, ${sfx}2, ${sfx}3" ;;
    *) echo "$mn ${sfx}0, ${sfx}1, ${sfx}2" ;;
  esac
}

# Every op the driver links against (driver.c's OPS list), by the same
# naming scheme; each must appear exactly once, and nothing else may.
all_ops() {
  local mn p a b
  for mn in fadd fsub fmul fdiv fnmul fsqrt fmadd fmsub fnmadd fnmsub fneg fabs \
            fmin fmax fminnm fmaxnm fcmp fcmpe; do
    for p in h s d; do echo "${mn}_$p"; done
  done
  for a in h s d; do for b in h s d; do [[ $a != "$b" ]] && echo "fcvt_${a}2$b"; done; done
  for mn in scvtf ucvtf; do for a in w x; do for b in h s d; do echo "${mn}_${a}2$b"; done; done; done
  for mn in fcvtzs fcvtzu fcvtns fcvtnu fcvtas fcvtau fcvtms fcvtmu fcvtps fcvtpu; do
    for a in h s d; do for b in w x; do echo "${mn}_${a}2$b"; done; done
  done
  echo bfcvt
  for mn in frintn frinta frintp frintm frintz frinti frintx; do
    for p in h s d; do echo "${mn}_$p"; done
  done
  for mn in frint32z frint32x frint64z frint64x; do
    for p in s d; do echo "${mn}_$p"; done
  done
}

listing=$("$objdump" -d --no-show-raw-insn "$file" | awk '
  /<a64_.*_insn>:$/ { name = $2; sub(/^<a64_/, "", name); sub(/_insn>:$/, "", name); getline;
                      sub(/^[ \t]*[0-9a-f]+:[ \t]*/, ""); sub(/[ \t]*\/\/.*$/, ""); gsub(/[ \t]+/, " ");
                      print name, $0 }')
expected=$(all_ops | sort)
found=$(cut -d' ' -f1 <<<"$listing" | sort)
if [[ $(wc -l <<<"$expected") -ne 162 ]]; then
  echo "check-encodings: internal error: expected op list has $(wc -l <<<"$expected") entries, not 162" >&2
  exit 1
fi
missing=$(comm -23 <(echo "$expected") <(echo "$found"))
extra=$(comm -13 <(echo "$expected") <(echo "$found" | uniq))
dups=$(echo "$found" | uniq -d)
if [[ -n $missing || -n $extra || -n $dups ]]; then
  [[ -n $missing ]] && echo "check-encodings: missing stubs: "$missing >&2
  [[ -n $extra ]] && echo "check-encodings: unexpected stubs: "$extra >&2
  [[ -n $dups ]] && echo "check-encodings: duplicated stubs: "$dups >&2
  exit 1
fi

n=0; bad=0
while read -r op insn; do
  want=$(expect "$op")
  if [[ $insn != "$want" ]]; then
    echo "encoding mismatch: a64_${op}_insn holds '$insn', expected '$want'" >&2
    bad=$((bad + 1))
  fi
  n=$((n + 1))
done <<<"$listing"
if [[ $bad -ne 0 ]]; then echo "check-encodings: $bad of $n stubs wrong" >&2; exit 1; fi
echo "check-encodings: all $n stubs hold the named instruction"
