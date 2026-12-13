#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0; see LICENSE.
#
# Disassemble an object or executable built from tests/hw/a64/ops.S and
# check that the instruction at every label a64_<op>_insn is the one the
# op name says (mnemonic and register operands), so a wrong .inst word or a
# stray macro edit cannot go unnoticed.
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
    fsqrt|fneg|fabs) echo "$mn ${sfx}0, ${sfx}1" ;;
    fmadd|fmsub|fnmadd|fnmsub) echo "$mn ${sfx}0, ${sfx}1, ${sfx}2, ${sfx}3" ;;
    *) echo "$mn ${sfx}0, ${sfx}1, ${sfx}2" ;;
  esac
}

n=0; bad=0
while read -r op insn; do
  want=$(expect "$op")
  if [[ $insn != "$want" ]]; then
    echo "encoding mismatch: a64_${op}_insn holds '$insn', expected '$want'" >&2
    bad=$((bad + 1))
  fi
  n=$((n + 1))
done < <("$objdump" -d --no-show-raw-insn "$file" | awk '
  /<a64_.*_insn>:$/ { name = $2; sub(/^<a64_/, "", name); sub(/_insn>:$/, "", name); getline;
                      sub(/^[ \t]*[0-9a-f]+:[ \t]*/, ""); sub(/[ \t]*\/\/.*$/, ""); gsub(/[ \t]+/, " ");
                      print name, $0 }')
if [[ $n -eq 0 ]]; then echo "check-encodings: no a64_*_insn labels found in $file" >&2; exit 1; fi
if [[ $bad -ne 0 ]]; then echo "check-encodings: $bad of $n stubs wrong" >&2; exit 1; fi
echo "check-encodings: all $n stubs hold the named instruction"
