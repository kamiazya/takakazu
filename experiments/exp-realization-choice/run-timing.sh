#!/usr/bin/env bash
# H13 of PREREGISTRATION.md (information only, not an acceptance condition): times the two Rust
# rows of the channel on the CPU (bench_cpu.rs) and writes records/timing.json. Run by hand on a
# shared machine; one run, which CI does not repeat or compare.
#
# Usage: bash run-timing.sh   (after check.sh, which leaves out/erc_native.rs and out/erc_poly.rs)
set -euo pipefail
cd "$(dirname "$0")"
tc=../../scripts/tested-claims.py
mkdir -p out/timing records
opt=(--edition=2021 -C opt-level=3 -C codegen-units=1)
for lib in erc_native erc_poly; do
  rustc "${opt[@]}" --crate-type lib "out/$lib.rs" -o "out/timing/lib$lib.rlib"
done
rustc "${opt[@]}" -Dwarnings bench_cpu.rs --extern erc_native=out/timing/liberc_native.rlib \
  --extern erc_poly=out/timing/liberc_poly.rlib -o out/timing/bench_cpu
./out/timing/bench_cpu | tee out/timing/bench.txt
rec=records/timing.json
rm -f "$rec"
python3 "$tc" set "$rec" date "$(date -u +%F)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" cpus "$(nproc)"
python3 "$tc" set "$rec" note "one run of 31 repetitions on a machine shared with other work; an observation, not a tested claim"
python3 "$tc" grab-all "$rec" "" out/timing/bench.txt \
  '^(?P<key>channel native|channel polynomial): median (?P<median_ms>[0-9.]+) ms, least (?P<least_ms>[0-9.]+) ms, greatest (?P<greatest_ms>[0-9.]+) ms$'
cat "$rec"
