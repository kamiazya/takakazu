#!/usr/bin/env bash
# The timing run of section 7.3 of PREREGISTRATION.md (H6, H7): compiles the generated library
# crate and bench_oklab.rs with rustc -C opt-level=3 -C codegen-units=1, edition 2021, the default
# target CPU, no LTO, runs it once and writes records/timing.json. Run by hand on a shared
# machine; one run, which CI does not repeat or compare (the claim time_measurements is unknown).
# Frequency scaling is not controlled.
#
# Usage: bash run-timing.sh   (after check.sh, which leaves out/f32_array_program.rs)
set -euo pipefail
cd "$(dirname "$0")"
tc=../../scripts/tested-claims.py
mkdir -p out/timing records
flags=(--edition=2021 -C opt-level=3 -C codegen-units=1)
rustc "${flags[@]}" --crate-type rlib out/f32_array_program.rs -o out/timing/libf32_array_program.rlib
rustc "${flags[@]}" -Dwarnings bench_oklab.rs \
  --extern f32_array_program=out/timing/libf32_array_program.rlib -o out/timing/bench_oklab
./out/timing/bench_oklab | tee out/timing/bench.txt
rec=records/timing.json
rm -f "$rec"
python3 "$tc" set "$rec" date "$(date -u +%F)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
python3 "$tc" set "$rec" kernel "$(uname -sr)"
python3 "$tc" set "$rec" cpu "$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo | head -1)"
python3 "$tc" set "$rec" cpus "$(nproc)"
python3 "$tc" set "$rec" rustc "$(rustc -Vv | tr '\n' ';' | sed 's/;$//')"
python3 "$tc" set "$rec" flags "${flags[*]}; the library as an rlib, linked with --extern; no LTO, no target-cpu"
python3 "$tc" set "$rec" revision "$(git rev-parse --short HEAD) with the experiment's files uncommitted: $(git status --porcelain . | wc -l) paths"
python3 "$tc" set "$rec" note "one run of 3 warm-up and 31 timed runs per variant, interleaved, on a machine shared with other work; frequency scaling not controlled; an observation, not a tested claim"
python3 "$tc" grab-all "$rec" "" out/timing/bench.txt \
  '^(?P<key>[A-Za-z0-9 ]+): median (?P<median_ns>[0-9.]+) ns, least (?P<least_ns>[0-9.]+) ns, first quartile (?P<q1_ns>[0-9.]+) ns, third quartile (?P<q3_ns>[0-9.]+) ns, greatest (?P<greatest_ns>[0-9.]+) ns$'
python3 "$tc" grab-all "$rec" "" out/timing/bench.txt '^(?P<key>[A-Za-z0-9 ]+) times: (?P<times_ns>[0-9. ]+)$'
python3 "$tc" grab-all "$rec" "ratio " out/timing/bench.txt '^ratio (?P<key>[^:]+): (?P<value>[0-9.]+), (?P<prediction>.+)$'
python3 "$tc" grab "$rec" "done item 3 restated" out/timing/bench.txt '^done item 3 restated \(evidence, not judged\): (.+)$'
python3 "$tc" grab "$rec" "done item 3 original" out/timing/bench.txt '^done item 3 original \(information only, not judged\): (.+)$'
cat "$rec"
