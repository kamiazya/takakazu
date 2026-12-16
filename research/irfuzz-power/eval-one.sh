#!/usr/bin/env bash
# Run the fuzz steps of tests/ir-fuzz/check.sh with one fuzz binary, and record the verdict.
#
# Usage: eval-one.sh BIN COMPILE_PY ROUNDS SEED MIN_ACCEPTED RESULT_FILE
#
# Steps (those of check.sh after its builds, in its order): the teeth (`fuzz --teeth`, then
# `compile.py teeth`), the fuzz (`fuzz OUT ROUNDS SEED`, then `compile.py check`), and the
# minimum counts of the accepted, rewritten, divided, reciprocal, operator and polynomial
# programs (each count at least MIN_ACCEPTED, with the number of counts per line as check.sh
# requires). The first failing step is the verdict; RESULT_FILE gets one line of key=value
# fields: verdict (killed/survived), step, first_round (the smallest round k among the
# programs that rustc or naga rejected), rejected (how many programs), seconds.
set -uo pipefail
bin=$1 compile=$2 rounds=$3 seed=$4 min=$5 result=$6
work=$(mktemp -d "${TMPDIR:-/tmp}/irfuzz-eval.XXXXXX")
trap 'rm -rf "$work"' EXIT
start=$(date +%s)
log="$result.log"
: > "$log"

finish() {
  local verdict=$1 step=$2 first=${3:--} rejected=${4:-0}
  echo "verdict=$verdict step=$step first_round=$first rejected=$rejected rounds=$rounds seed=$seed seconds=$(( $(date +%s) - start ))" > "$result"
  exit 0
}

mkdir -p "$work/teeth" "$work/fuzz"
if ! "$bin" --teeth "$work/teeth" >> "$log" 2>&1; then finish killed teeth-generator; fi
if ! python3 -I "$compile" teeth "$work/teeth" >> "$log" 2>&1; then finish killed teeth; fi
if ! "$bin" "$work/fuzz" "$rounds" "$seed" > "$work/accepted.txt" 2>> "$log"; then
  cat "$work/accepted.txt" >> "$log"; finish killed generator
fi
cat "$work/accepted.txt" >> "$log"
if ! python3 -I "$compile" check "$work/fuzz" >> "$log" 2>&1; then
  stats=$(sed -n 's/^  \(rustc\|naga\) rejected \([a-z0-9_]*\)[.:].*/\2/p' "$log" | sort -u |
    awk -F_ '{print $NF}' | sort -n | awk 'NR==1{min=$1} {n++} END{print min, n}')
  finish killed compile "${stats% *}" "${stats#* }"
fi
# The minimum counts, line by line as in check.sh: prefix and expected number of counts.
while IFS='|' read -r prefix expected; do
  counts=$(sed -n "s/^$prefix: //p" "$work/accepted.txt" | grep -o ' [0-9][0-9]*' | tr -d ' ')
  [ "$(echo "$counts" | grep -c .)" -eq "$expected" ] || finish killed "counts:$prefix:shape"
  for c in $counts; do
    [ "$c" -ge "$min" ] || finish killed "counts:$prefix:$c"
  done
done <<'EOF'
accepted|7
rewritten|7
divided by a power of two|2
divided by a rounded reciprocal|2
accepted u32 programs and arrays with|4
polynomials|3
EOF
finish survived none
