#!/usr/bin/env bash
# Time the generated Rust functions of u64-native against hand-written u64 (bench_cpu.rs), as
# pre-registered in PREREGISTRATION.md (phase 2, section 6), and write the record
# records/timing-phase2.json (records/timing.json is the record of phase 1, kept as it is).
# Run by hand, not in CI: the times depend on the machine and on what else runs on it.
#
# Steps: generate the native and the pair Rust files; compile bench_cpu.rs, which holds them
# as modules, with rustc -C opt-level=3 (the optimization level of Cargo's release profile);
# run it; record the tools, the host, the date, each median time per call and the ratios of
# the medians (scripts/tested-claims.py), which the manifest's claim native_time must state.
#
# Usage: bash experiments/u64-native/bench.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: bench.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
for tool in lake rustc python3; do
  command -v "$tool" >/dev/null || { echo "required tool not found: $tool" >&2; exit 127; }
done

tc=../../scripts/tested-claims.py
mkdir -p out records
# Every Lean process under a bound of 4 GiB of virtual memory, as in check.sh.
export MALLOC_ARENA_MAX=2
(ulimit -v 4194304 && lake build && lake exe generate rust native > out/u64_native.rs &&
  lake exe generate rust pairs > out/u64_pairs.rs)
rustc --edition=2021 -Dwarnings -C opt-level=3 bench_cpu.rs -o out/bench_cpu
./out/bench_cpu | tee out/bench.log

rec=records/timing-phase2.json
# The first complete run is the record (pre-registration, section 6): never overwrite it.
if [ -e "$rec" ]; then echo "$rec exists: the first complete run is kept" >&2; exit 1; fi
python3 "$tc" set "$rec" date "$(date -u +%Y-%m-%d)"
python3 "$tc" set "$rec" rustc "$(rustc --version)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s), $(nproc) logical CPUs"
python3 "$tc" grab "$rec" identity out/bench.log '^time identity: median ([0-9.]+) ns'
for k in mix seed xorshift; do
  for i in native pairs hand; do
    python3 "$tc" grab "$rec" "$k.$i" out/bench.log "^time $k $i: median ([0-9.]+) ns"
  done
  python3 "$tc" grab "$rec" "$k.native_ratio" out/bench.log "^ratio $k native/hand: ([0-9.]+)$"
  python3 "$tc" grab "$rec" "$k.pairs_ratio" out/bench.log "^ratio $k pairs/hand: ([0-9.]+)$"
done
cat "$rec"
