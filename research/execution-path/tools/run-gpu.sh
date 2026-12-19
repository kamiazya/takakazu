#!/usr/bin/env bash
# tool: p3 — FOR THE GPU TEAM (never run in the P3 container): every run and control with the REAL traced runtime on
# the Vulkan adapter selected by the environment (e.g. lavapipe via VK_ICD_FILENAMES), then the checker and verdict
# usage: CARGO_TARGET_DIR=<target dir outside this directory> tools/run-gpu.sh
# This builds wgpu (several hundred MB in a debug build). Records go to out/gpu/.
set -u -o pipefail
P="$(cd "$(dirname "$0")/.." && pwd)"
source "$P/tools/env.sh"
cd "$P"; mkdir -p out/gpu
# post-review fix: no record, summary, check or verdict of an earlier run survives; a failed build fails the script
rm -f out/gpu/*.jsonl out/gpu/*.summary out/gpu/check.json out/gpu/check.txt out/gpu/verdict.txt
FAILED=0
# post-review fix: remove the binary first and fail on a build error, so that no stale binary runs under another name
build() { local ws; ws=$(tools/assemble.sh "$1" device ${2:+$2}) || { echo "NOT RUN: assemble $1 $2"; return 1; }
  rm -f "$CARGO_TARGET_DIR/debug/$3"
  (cd "$ws" && c build -p "$3" 2>&1 | grep -E '^(warning|error)' -A5; [ "${PIPESTATUS[0]}" -eq 0 ]) || { echo "NOT RUN: build $1 $2 failed"; FAILED=1; return 1; }
  return 0; }
run() { local fx=$1 ctl=$2 bin=$3 mode=$4; local name="$fx-$mode${ctl:+-$ctl}"
  P3_CONTROL=${ctl:-none} "$CARGO_TARGET_DIR/debug/$bin" "$fx" "$mode" > "out/gpu/$name.jsonl" 2> "out/gpu/$name.summary"
  echo "$name: exit $? $(cat "out/gpu/$name.summary")"; }
for fx in E-kernel E-prekernel; do build $fx "" run_e && { run $fx "" run_e gpu; run $fx "" run_e cpu; }; done
build X1-Bfb "" run_x1 && { run X1-Bfb "" run_x1 device; run X1-Bfb "" run_x1 none; }
for ctl in N1a N1b N2a N2b N4b; do build E-kernel $ctl run_e && run E-kernel $ctl run_e gpu; done
build X1-Bfb N3 run_x1 && { run X1-Bfb N3 run_x1 none; run X1-Bfb N3 run_x1 device; }
python3 tools/mutate.py N4a out/gpu/E-kernel-gpu.jsonl out/gpu/E-kernel-gpu-N4a.jsonl
if [ "$FAILED" -ne 0 ]; then echo "FAILED: a build failed; no check and no verdict were written"; exit 1; fi
python3 tools/check_paths.py --json out/gpu/check.json out/gpu/*.jsonl > out/gpu/check.txt; echo "checker exit $? (1 expected: the controls)"
python3 tools/verdict.py out/gpu/check.json tools/expect-gpu.json | tee out/gpu/verdict.txt
