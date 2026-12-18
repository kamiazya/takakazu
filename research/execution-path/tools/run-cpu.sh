#!/usr/bin/env bash
# tool: p3 — run every pre-registered CPU run and control with the TEST DOUBLE (not GPU evidence), then the checker
# usage: CARGO_TARGET_DIR=<shared target dir outside this directory> tools/run-cpu.sh
set -u -o pipefail
P="$(cd "$(dirname "$0")/.." && pwd)"
source "$P/tools/env.sh"
cd "$P"; mkdir -p out/cpu
# post-review fix: no record, summary, check or verdict of an earlier run survives; a failed build fails the script
rm -f out/cpu/*.jsonl out/cpu/*.summary out/cpu/check.json out/cpu/check.txt out/cpu/verdict.txt
FAILED=0
space() { local f; f=$(df -m "$P" | awk 'NR==2{print $4}'); [ "$f" -lt 150 ] && { echo "STOP: only ${f} MB free"; exit 9; }; echo "free ${f} MB"; }
# run <fixture> <control|-> <bin> <name> <mode> [lost]
# post-review fix: remove the binary first and fail on a build error, so that no stale binary runs under another name
build() { space; local ws; ws=$(tools/assemble.sh "$1" double ${2:+$2}) || { echo "NOT RUN: assemble $1 $2"; return 1; }
  rm -f "$CARGO_TARGET_DIR/debug/$3"
  (cd "$ws" && c build -p "$3" 2>&1 | grep -E '^(warning|error)' -A5; [ "${PIPESTATUS[0]}" -eq 0 ]) || { echo "NOT RUN: build $1 $2 failed"; FAILED=1; return 1; }
  return 0; }
run() { local fx=$1 ctl=$2 bin=$3 mode=$4 st=${5:-ok}; local name="$fx-$mode${5:+-$5}${ctl:+-$ctl}"
  P3_DOUBLE=$st P3_CONTROL=${ctl:-none} "$CARGO_TARGET_DIR/debug/$bin" "$fx" "$mode" > "out/cpu/$name.jsonl" 2> "out/cpu/$name.summary"
  echo "$name: exit $? $(cat "out/cpu/$name.summary")"; }
for fx in E-kernel E-prekernel; do
  build $fx "" run_e && { run $fx "" run_e gpu; run $fx "" run_e gpu lost; run $fx "" run_e cpu; }
done
build X1-Bfb "" run_x1 && { run X1-Bfb "" run_x1 device; run X1-Bfb "" run_x1 device lost; run X1-Bfb "" run_x1 none; }
for ctl in N1a N1b N2a N2b N4b; do build E-kernel $ctl run_e && run E-kernel $ctl run_e gpu; done
build X1-Bfb N3 run_x1 && { run X1-Bfb N3 run_x1 none; run X1-Bfb N3 run_x1 device lost; run X1-Bfb N3 run_x1 device; }
# post-review addition, exploratory (outside PREREG): a device error after dispatch (double only)
build E-kernel "" run_e && run E-kernel "" run_e gpu fail_after_dispatch
build X1-Bfb "" run_x1 && run X1-Bfb "" run_x1 device fail_after_dispatch
python3 tools/mutate.py N4a out/cpu/E-kernel-gpu.jsonl out/cpu/E-kernel-gpu-N4a.jsonl
if [ "$FAILED" -ne 0 ]; then echo "FAILED: a build failed; no check and no verdict were written"; exit 1; fi
python3 tools/check_paths.py --json out/cpu/check.json out/cpu/*.jsonl > out/cpu/check.txt; echo "checker exit $? (1 expected: the controls)"
python3 tools/verdict.py out/cpu/check.json tools/expect.json | tee out/cpu/verdict.txt
echo '-- exploratory (post-review, outside PREREG):' | tee -a out/cpu/verdict.txt
python3 tools/verdict.py out/cpu/check.json tools/expect-exploratory.json | tee -a out/cpu/verdict.txt
# post-review addition: the forged-header test of the evidence rule (out/cpu/scope-test.txt)
python3 tools/scope-test.py > /dev/null
