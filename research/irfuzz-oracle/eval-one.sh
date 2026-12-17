#!/usr/bin/env bash
# Run the fuzz steps of tests/ir-fuzz/check.sh --oracle with one fuzz binary, and record the
# verdicts of the existing steps and of the oracle.
#
# Usage: eval-one.sh BIN COMPILE_PY SEED RESULT_FILE
#
# Steps (those of check.sh after its builds): the teeth, the fuzz with --oracle (8000 rounds),
# `compile.py check`, the minimum counts (10), then `compile.py run` with the minimum counts of
# the oracle. Unlike check.sh, the oracle runs even when an existing step fails (when the
# generator ran), so that both verdicts are recorded. RESULT_FILE gets one line of key=value
# fields; RESULT_FILE.log the output; RESULT_FILE.outcomes the oracle's non-passing outcomes.
# Phase 2: when the generator writes the orc_* population (out/orc), `compile.py check-rust` on
# it (field orclint, not one of the existing steps), its outcomes in the fields orc_*, and its
# non-passing outcomes in RESULT_FILE.orc-outcomes.
set -uo pipefail
bin=$1 compile=$2 seed=$3 result=$4 rounds=8000 min=10
work=$(mktemp -d "${TMPDIR:-/tmp}/oracle-eval.XXXXXX")
trap 'rm -rf "$work"' EXIT
start=$(date +%s)
log="$result.log"
: > "$log"
fuzz=survived step=none oracle=not-run
mkdir -p "$work/teeth" "$work/fuzz"
if ! "$bin" --teeth "$work/teeth" >> "$log" 2>&1; then fuzz=killed step=teeth-generator
elif ! python3 -I "$compile" teeth "$work/teeth" >> "$log" 2>&1; then fuzz=killed step=teeth
fi
gen_start=$(date +%s)
if ! "$bin" --oracle "$work/fuzz" "$rounds" "$seed" > "$work/accepted.txt" 2>> "$log"; then
  cat "$work/accepted.txt" >> "$log"
  [ "$fuzz" = survived ] && fuzz=killed step=generator
  echo "fuzz=$fuzz step=$step oracle=not-run seed=$seed seconds=$(( $(date +%s) - start ))" > "$result"
  exit 0
fi
gen_seconds=$(( $(date +%s) - gen_start ))
cat "$work/accepted.txt" >> "$log"
check_start=$(date +%s)
if ! python3 -I "$compile" check "$work/fuzz" >> "$log" 2>&1; then
  [ "$fuzz" = survived ] && fuzz=killed step=compile
fi
check_seconds=$(( $(date +%s) - check_start ))
orclint=not-run
if [ -d "$work/fuzz/orc" ]; then
  orclint=passed
  python3 -I "$compile" check-rust "$work/fuzz/orc" >> "$log" 2>&1 || orclint=failed
fi
while IFS='|' read -r prefix expected; do
  counts=$(sed -n "s/^$prefix: //p" "$work/accepted.txt" | grep -o ' [0-9][0-9]*' | tr -d ' ')
  if [ "$(echo "$counts" | grep -c .)" -ne "$expected" ]; then
    [ "$fuzz" = survived ] && fuzz=killed step="counts:$prefix:shape"
  fi
  for c in $counts; do
    if [ "$c" -lt "$min" ] && [ "$fuzz" = survived ]; then fuzz=killed step="counts:$prefix:$c"; fi
  done
done <<'COUNTS'
accepted|7
rewritten|7
divided by a power of two|2
divided by a rounded reciprocal|2
accepted u32 programs and arrays with|4
polynomials|3
COUNTS
run_start=$(date +%s)
oracle=passed
python3 -I "$compile" run "$work/fuzz" --rounds "$rounds" --min-programs 6000 --min-vectors 60000 \
  --min-construct 200 >> "$log" 2>&1 || oracle=failed
run_seconds=$(( $(date +%s) - run_start ))
grep -v -P '\t(passed|checker-refusal|skipped)\t' "$work/fuzz/oracle/outcomes.tsv" > "$result.outcomes" || true
summary=$(sed -n 's/^oracle outcomes: //p' "$log" | tr -d ',' |
  awk '{for (i = 1; i < NF; i += 2) printf "%s%s=%s", (i > 1 ? " " : ""), $i, $(i + 1)}')
if [ -f "$work/fuzz/orc/outcomes.tsv" ]; then
  grep -v -P '\tpassed\t' "$work/fuzz/orc/outcomes.tsv" > "$result.orc-outcomes" || true
  summary="$summary orclint=$orclint $(sed -n 's/^orc outcomes: //p' "$log" | tr -d ',' |
    awk '{for (i = 1; i < NF; i += 2) printf "%sorc_%s=%s", (i > 1 ? " " : ""), $i, $(i + 1)}')"
fi
echo "fuzz=$fuzz step=$step oracle=$oracle $summary seed=$seed generate=$gen_seconds check=$check_seconds run=$run_seconds seconds=$(( $(date +%s) - start ))" > "$result"
