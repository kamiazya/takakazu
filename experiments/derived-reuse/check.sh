#!/usr/bin/env bash
# Run the checks of the derived-reuse experiment.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the self-test of the shared checker of emitted code (scripts/check-generated.sh);
# evident-std and the shared evidentc library each on its own; the proofs (Lean core, evidentc
# and experiments/tile-pattern, no mathlib, every Lean process under a bound of 3 GiB of resident
# memory); no native_decide; the axioms of the theorems (none may trust Lean.ofReduceBool).
# Then: the emitted tile_pattern_masked_pixel (`generate rust`) compiled by rustc; the trace of
# the Lean model (`generate trace`) and its coverage of every operation, observation and
# failure; the CPU host host.rs against the trace (0 mismatches, 0 mismatches against a direct
# call of the emitted function on every query, every kind covered, the same counts per kind as
# the generator's); a copy of the trace with one value changed and a copy with one hit flag
# changed must each fail with one mismatch; each variant of the host of section 6 of
# PREREGISTRATION.md must be detected; the measured workload of section 4 (counts, 0
# mismatches). Last, tested claims: the manifest must state what these checks observe
# (scripts/tested-claims.py verify, with tested-claims.txt), and copies with a wrong count must
# fail.
#
# Usage: bash experiments/derived-reuse/check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
# Lean elaborates the theorems of a module in parallel threads; each thread's malloc arena
# reserves address space, which counts against the bound of virtual memory below (only a stop
# for a runaway allocation). Two arenas keep the reservation small without limiting the threads.
export MALLOC_ARENA_MAX=2

current=""
on_exit() {
  status=$?
  if [ "$status" -ne 0 ]; then
    echo "FAIL: ${current:-setup} (exit code $status)" >&2
  fi
}
trap on_exit EXIT

step() {
  current="$1"
  echo "==> $1"
}

for tool in lake python3; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

checker=../../scripts/check-generated.sh
# What the checks observe, for the tested claims of the manifest (scripts/tested-claims.py).
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
mkdir -p out
rm -f "$rec"

step "shared checker self-test: rustc and naga present, a u32 shift by 32 rejected in Rust and WGSL"
bash "$checker" self-test out/check-generated-self-test

step "lake build of evident-std alone (std/, Lean core only)"
(cd ../../std && lake build)

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). The bound of virtual memory
# only stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $PWD/../../scripts/lean-mem.py"
step "lake build of the shared evidentc library alone (repository root, no mathlib), every process under $((rss_kib / 1048576)) GiB of resident memory"
(cd ../.. && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build)

step "lake build (checks the proofs and the generator; builds experiments/tile-pattern as a dependency), every process under $((rss_kib / 1048576)) GiB of resident memory"
$lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build

step "no native_decide in the sources"
# Every Lean file of the experiment, also a module directory or a Main.lean added later.
if grep -rn "native_decide" --include='*.lean' --exclude-dir=.lake .; then
  echo "native_decide is not allowed (the kernel must decide concrete statements)" >&2
  exit 1
fi

step "axioms of the theorems"
axioms=$($lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean Axioms.lean)
echo "$axioms"
# --count is the number of `#print axioms` lines of Axioms.lean. No proof here may trust the
# compiler (Lean.ofReduceBool).
python3 -I ../../scripts/check-axioms.py check --count 64 <<<"$axioms"

dir=out/default
mkdir -p "$dir"
step "code generation (rust, trace, coverage, manifest)"
lake exe generate rust > "$dir/tile_pattern_pixel.rs"
lake exe generate trace > "$dir/trace.txt"
lake exe generate coverage > "$dir/coverage.txt"
lake exe generate manifest > "$dir/manifest.json"
for f in "$dir/tile_pattern_pixel.rs" "$dir/trace.txt" "$dir/coverage.txt" "$dir/manifest.json"; do
  [ -s "$f" ] || { echo "generated file is empty: $f" >&2; exit 1; }
done
python3 -c 'import json, sys; json.load(open(sys.argv[1]))' "$dir/manifest.json"

step "rustc compiles the emitted tile_pattern_masked_pixel (shared checker, full library build)"
bash "$checker" rust "$dir" "$dir/tile_pattern_pixel.rs"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"

step "the CPU host against the trace of the Lean model: 0 mismatches, every kind covered"
# The emitted function again with -O, for the host and its measurement.
mkdir -p "$dir/opt"
rustc --edition=2021 -Dwarnings -O --crate-type lib --crate-name tile_pattern_pixel \
  "$dir/tile_pattern_pixel.rs" -o "$dir/opt/libtile_pattern_pixel.rlib"
rustc --edition=2021 -Dwarnings -O host.rs --extern tile_pattern_pixel="$dir/opt/libtile_pattern_pixel.rlib" \
  -o "$dir/host"
"./$dir/host" "$dir/trace.txt" | tee "$dir/host.log"
python3 "$tc" grab "$rec" diff.sequences "$dir/host.log" '^sequences: ([0-9]+), operations: [0-9]+$'
python3 "$tc" grab "$rec" diff.operations "$dir/host.log" '^sequences: [0-9]+, operations: ([0-9]+)$'
python3 "$tc" grab "$rec" diff.mismatched "$dir/host.log" '^mismatched operations: ([0-9]+) in [0-9]+ sequences$'
python3 "$tc" grab "$rec" diff.direct "$dir/host.log" '^direct mismatches: ([0-9]+)$'
python3 "$tc" grab "$rec" diff.kinds "$dir/host.log" '^kinds covered: ([0-9]+) of [0-9]+$'
# The counts per kind that host.rs reads from the trace equal those the generator states.
sed -n 's/^coverage \(.*\)$/\1/p' "$dir/host.log" | sort > "$dir/coverage-host.txt"
sort "$dir/coverage.txt" > "$dir/coverage-lean.txt"
cmp "$dir/coverage-host.txt" "$dir/coverage-lean.txt" \
  || { echo "the coverage counted by host.rs differs from generate coverage" >&2; exit 1; }
echo "coverage: the counts of host.rs equal those of generate coverage"

step "negative controls: a copy of the trace with one value changed, and one with one hit flag changed, fail the comparison"
# The first value of the trace reported one more; the first miss reported as a hit.
awk '!done && / => ok value [0-9]+ / { $(NF - 1) = $(NF - 1) + 1; done = 1 } { print }' \
  "$dir/trace.txt" > "$dir/trace-value.txt"
awk '!done && / => ok value [0-9]+ miss$/ { $NF = "hit"; done = 1 } { print }' \
  "$dir/trace.txt" > "$dir/trace-hit.txt"
for changed in value hit; do
  if cmp -s "$dir/trace.txt" "$dir/trace-$changed.txt"; then
    echo "the copy of the trace with one $changed changed is not changed" >&2; exit 1
  fi
  set +e
  "./$dir/host" "$dir/trace-$changed.txt" > "$dir/host-$changed.log" 2>&1
  changed_status=$?
  set -e
  [ "$changed_status" = 1 ] \
    || { echo "the trace with one $changed changed passed the comparison (exit $changed_status)" >&2; exit 1; }
  grep -q '^mismatched operations: 1 in 1 sequences$' "$dir/host-$changed.log" \
    || { cat "$dir/host-$changed.log" >&2; echo "the trace with one $changed changed failed for another reason" >&2; exit 1; }
  echo "the trace with one $changed changed: rejected, 1 mismatched operation"
done

step "negative controls: each variant of the host (PREREGISTRATION.md, section 6) is detected"
rm -f "$dir/mutants.log"
for m in ignores-dependency ignores-version version-reuse ignores-profile wrong-instance \
  serves-after-invalidate publish-incomplete publish-failed publish-stale evicts-semantic-state; do
  "./$dir/host" "$dir/trace.txt" --mutant "$m" | tee -a "$dir/mutants.log"
done
python3 "$tc" grab-all "$rec" mutant. "$dir/mutants.log" \
  '^mutant (?P<key>[a-z-]+): differs in (?P<seqs>[0-9]+) of [0-9]+ sequences \(operations: value (?P<value>[0-9]+), hit (?P<hit>[0-9]+), result (?P<result>[0-9]+), direct (?P<direct>[0-9]+)\)$'

step "the measured workload (PREREGISTRATION.md, section 4): counts, and every answer equal to a direct call"
"./$dir/host" --measure | tee "$dir/measure.log"
python3 "$tc" grab-all "$rec" measure. "$dir/measure.log" \
  '^measure (?P<key>[a-z0-9-]+): queries (?P<queries>[0-9]+), function calls (?P<calls>[0-9]+), hits (?P<hits>[0-9]+), misses (?P<misses>[0-9]+), peak entries (?P<peak>[0-9]+), evicted (?P<evicted>[0-9]+), direct mismatches (?P<mismatches>[0-9]+), seconds [0-9.]+$'

step "tested claims: the manifest states what the checks above observed"
python3 "$tc" verify "$rec" tested-claims.txt "$dir/manifest.json"
python3 "$tc" teeth "$rec" tested-claims.txt "$dir/manifest.json" cpu_host_matches_model \
  "(0 mismatched)" "(1 mismatched)"
dep=$(sed -n 's/^mutant ignores-dependency: differs in \([0-9]*\) of.*/\1/p' "$dir/mutants.log")
[[ "$dep" =~ ^[0-9]+$ ]] || { echo "no single count of the variant ignores-dependency: '$dep'" >&2; exit 1; }
python3 "$tc" teeth "$rec" tested-claims.txt "$dir/manifest.json" cpu_host_negative_controls \
  "ignores-dependency $dep (" "ignores-dependency $((dep + 1)) ("
calls=$(sed -n 's/^measure cache-unbounded: queries [0-9]*, function calls \([0-9]*\),.*/\1/p' "$dir/measure.log")
[[ "$calls" =~ ^[0-9]+$ ]] || { echo "no single count of the calls with the cache: '$calls'" >&2; exit 1; }
python3 "$tc" teeth "$rec" tested-claims.txt "$dir/manifest.json" cpu_cache_work \
  "cache-unbounded: calls $calls," "cache-unbounded: calls $((calls + 1)),"

current=""
echo "All derived-reuse checks passed."
