#!/usr/bin/env bash
# Runs the GPU host of the lifecycle contract of experiments/stateful-lifecycle
# (src/bin/lifecycle.rs; its PREREGISTRATION-gpu.md) on Mesa lavapipe (the llvmpipe Vulkan driver,
# which runs on the CPU): the state of each instance resident in GPU buffers, the step the WGSL
# heat_advance that experiments/heat-grid generates. Run by hand, not by run.sh.
#
# Usage: bash run-lifecycle.sh
#
# Requires what run.sh requires, and lake (elan, the toolchains of experiments/heat-grid and
# experiments/stateful-lifecycle). Steps:
# - generate the inputs with `lake exe generate`: the trace of the Lean model and its coverage
#   (stateful-lifecycle), and the WESL and Rust heat_advance for 8, 16 and 32 cells (heat-grid,
#   held ends), into out/lifecycle/;
# - build the binary lifecycle (cargo feature lifecycle);
# - the resident host and the fresh host against the trace: 0 mismatched operations, every kind
#   covered with the counts of `generate coverage`, every completion reported after its signal;
# - negative controls: a copy of the trace with one result changed fails with exactly one
#   mismatched operation, and each variant of section 5 of PREREGISTRATION-gpu.md is detected;
# - the measurements of section 6: fresh, resident and in place on 8, 16 and 32 cells and 16 and
#   256 steps, final cells equal to the CPU;
# - the record of the run (record.sh): out/lifecycle-record.json must equal records/lifecycle.json,
#   the date and the keys measured. (the times per step, the machine they were measured on, and
#   the numbers of completions that a variant reported without a signal, which vary between runs)
#   apart: both are copied to out/ without the keys measured. and the copies are compared.
set -euo pipefail
cd "$(dirname "$0")"
. ./record.sh

if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
command -v lake > /dev/null || { echo "lake not found: install elan (see experiments/stateful-lifecycle)" >&2; exit 2; }

gen=out/lifecycle
mkdir -p "$gen"
echo "== generate the trace (stateful-lifecycle) and heat_advance (heat-grid, lake exe generate)"
(cd ../stateful-lifecycle && lake exe generate trace) > "$gen/trace.txt"
(cd ../stateful-lifecycle && lake exe generate coverage) > "$gen/coverage.txt"
for n in 8 16 32; do
  mkdir -p "$gen/n$n"
  (cd ../heat-grid && lake exe generate --n "$n" --boundary held wesl) > "$gen/n$n/heat_grid.wesl"
  (cd ../heat-grid && lake exe generate --n "$n" --boundary held rust) > "$gen/n$n/heat_grid.rs"
done
for f in "$gen/trace.txt" "$gen/coverage.txt" "$gen"/n{8,16,32}/heat_grid.{wesl,rs}; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 2; }
done

icd="${LVP_ICD:-/usr/share/vulkan/icd.d/lvp_icd.json}"
if [ ! -f "$icd" ]; then
  echo "lavapipe ICD not found: $icd (install mesa-vulkan-drivers, or set LVP_ICD)" >&2
  exit 2
fi
export VK_DRIVER_FILES="$icd" VK_ICD_FILENAMES="$icd"
echo "ICD: $icd"
if command -v dpkg-query > /dev/null; then
  dpkg-query -W -f='package: ${Package} ${Version}\n' mesa-vulkan-drivers libvulkan1 || true
fi
rustc --version

cargo build --release --locked --features lifecycle --bin lifecycle
bin=target/release/lifecycle
wgsl="$gen/n8/heat_grid.wesl"

echo "== the resident and the fresh host against the trace of the Lean model"
rm -f out/lifecycle.txt
for r in resident fresh; do
  "$bin" diff "$wgsl" "$gen/trace.txt" --realization "$r" | tee "$gen/diff-$r.txt"
  # The counts per kind that the host read from the trace equal those the generator states.
  sed -n 's/^coverage \(.*\)$/\1/p' "$gen/diff-$r.txt" | sort | cmp - <(sort "$gen/coverage.txt") \
    || { echo "the coverage counted by the $r host differs from generate coverage" >&2; exit 1; }
  grep -v '^coverage ' "$gen/diff-$r.txt" >> out/lifecycle.txt
done

echo "== negative control: a copy of the trace with one result changed fails the comparison"
awk '!done && / => ok committed / { $NF = $NF + 1; done = 1 } { print }' "$gen/trace.txt" > "$gen/trace-changed.txt"
if cmp -s "$gen/trace.txt" "$gen/trace-changed.txt"; then
  echo "the changed copy of the trace is not changed" >&2; exit 1
fi
set +e
"$bin" diff "$wgsl" "$gen/trace-changed.txt" > "$gen/diff-changed.txt"
code=$?
set -e
grep -q '^realization resident: mismatched operations: 1 in 1 sequences$' "$gen/diff-changed.txt" && [ "$code" = 1 ] \
  || { cat "$gen/diff-changed.txt" >&2; echo "the changed trace: exit code $code, expected 1 with 1 mismatched operation" >&2; exit 1; }
echo "changed trace: rejected, 1 mismatched operation" | tee -a out/lifecycle.txt

echo "== negative controls: each variant of the resident host is detected"
for m in uninitialized-device-buffer submission-as-completion shared-scratch in-place stale-bind-group \
  stale-read failed-commit fault-in-committed wrong-binding; do
  "$bin" diff "$wgsl" "$gen/trace.txt" --mutant "$m" | tee -a out/lifecycle.txt
done

echo "== measurements: fresh, resident and in place (software Vulkan)"
"$bin" measure "$gen" | tee -a out/lifecycle.txt

echo "== record"
r=out/lifecycle-record.json
record_platform "$r" "$gen/diff-resident.txt"
python3 "$tc" grab-all "$r" diff. out/lifecycle.txt \
  '^realization (?P<key>[a-z]+): sequences: (?P<sequences>[0-9]+), operations: (?P<operations>[0-9]+)$'
python3 "$tc" grab-all "$r" diff. out/lifecycle.txt \
  '^realization (?P<key>[a-z]+): kinds covered: (?P<kinds>[0-9]+) of [0-9]+$'
python3 "$tc" grab-all "$r" diff. out/lifecycle.txt \
  '^realization (?P<key>[a-z]+): mismatched operations: (?P<mismatched>[0-9]+) in [0-9]+ sequences$'
python3 "$tc" grab-all "$r" diff. out/lifecycle.txt \
  '^realization (?P<key>[a-z]+): completions without a signal: (?P<unsignalled>[0-9]+)$'
python3 "$tc" grab-all "$r" diff. out/lifecycle.txt \
  '^realization (?P<key>[a-z]+): device work: buffers (?P<buffers>[0-9]+), uploads (?P<uploads>[0-9]+), readbacks (?P<readbacks>[0-9]+), dispatches (?P<dispatches>[0-9]+), submissions (?P<submissions>[0-9]+)$'
python3 "$tc" grab "$r" changed out/lifecycle.txt '^changed trace: rejected, ([0-9]+) mismatched operation$'
python3 "$tc" grab-all "$r" mutant. out/lifecycle.txt \
  '^mutant (?P<key>[a-z-]+): differs in (?P<seqs>[0-9]+) of [0-9]+ sequences \([0-9]+ operations\), detected by (?P<by>[a-z ]+)$'
python3 "$tc" grab-all "$r" measure. out/lifecycle.txt \
  '^measure (?P<key>[a-z-]+ n[0-9]+ steps[0-9]+): (?P<mismatched>[0-9]+) mismatched cells; per step: buffers (?P<buffers>[0-9]+), uploads (?P<uploads>[0-9]+), readbacks (?P<readbacks>[0-9]+), dispatches (?P<dispatches>[0-9]+), submissions (?P<submissions>[0-9]+); per run: buffers (?P<run_buffers>[0-9]+), uploads (?P<run_uploads>[0-9]+), readbacks (?P<run_readbacks>[0-9]+), dispatches (?P<run_dispatches>[0-9]+), submissions (?P<run_submissions>[0-9]+)$'
# Measured, not compared (dropped before the comparison below): the median time per step, and the
# machine it was measured on (the adapter and driver are compared keys above).
python3 "$tc" grab-all "$r" measured.time. out/lifecycle.txt \
  '^time (?P<key>[a-z-]+ n[0-9]+ steps[0-9]+): median (?P<ms_per_step>[0-9.]+) ms per step of [0-9]+ runs$'
# The completions of a variant reported without a signal: their number varies between runs (wgpu
# also runs the work-done callbacks of finished submissions during later submissions); what
# detected the variant is compared above.
python3 "$tc" grab-all "$r" measured.mutant. out/lifecycle.txt \
  '^mutant (?P<key>[a-z-]+): completions without a signal: (?P<unsignalled>[0-9]+)$'
cpu=$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo 2> /dev/null | head -n 1)
python3 "$tc" set "$r" measured.cpu "${cpu:-unknown} ($(nproc) logical CPUs)"
if [ "${GITHUB_ACTIONS:-}" = true ]; then
  runner="GitHub Actions, ${RUNNER_ENVIRONMENT:-unknown} runner, image ${ImageOS:-unknown} ${ImageVersion:-unknown}"
else
  runner="not CI"
fi
python3 "$tc" set "$r" measured.runner "$runner"
# The times are information, not compared: drop the keys measured. from the committed and the
# observed record, and compare the copies (tested-claims.py same, which ignores the date only).
drop_measured() {
  python3 -I -c 'import json, sys
r = {k: v for k, v in json.load(open(sys.argv[1])).items() if not k.startswith("measured.")}
with open(sys.argv[2], "w") as f:
    json.dump(r, f, indent=2, sort_keys=True)
    f.write("\n")' "$1" "$2"
}
[ -f records/lifecycle.json ] || { echo "no committed record: copy $r to records/lifecycle.json" >&2; exit 1; }
drop_measured records/lifecycle.json out/lifecycle-committed-compared.json
drop_measured "$r" out/lifecycle-observed-compared.json
python3 "$tc" same out/lifecycle-committed-compared.json out/lifecycle-observed-compared.json || {
  echo "the run differs from records/lifecycle.json (keys measured. apart). If this run is the one to claim," \
    "copy $r (with its keys measured.) to records/lifecycle.json and update the claims." >&2
  exit 1
}
echo "run-lifecycle.sh: the record equals records/lifecycle.json (the date and the keys measured. apart)"
