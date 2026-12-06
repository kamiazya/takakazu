#!/usr/bin/env bash
# Measure the neighbour scan of the CSR and the dense matrix (bench.rs, PREREGISTRATION.md
# section 7) and write the record records/timing.json. Run by hand, not in CI: the time depends
# on the machine. check.sh verifies the claim `timing` of the manifest against the committed
# record.
#
# Usage: bash experiments/graph-representations/measure.sh   (with RUSTUP_TOOLCHAIN=1.97.1)
set -euo pipefail
cd "$(dirname "$0")"
tc=../../scripts/tested-claims.py
mkdir -p out/opt records
rustc --edition=2021 --crate-type lib -Dwarnings -O graph_repr.rs -o out/opt/libgraph_repr.rlib
rustc --edition=2021 -Dwarnings -O bench.rs --extern graph_repr=out/opt/libgraph_repr.rlib -o out/bench
./out/bench | tee out/bench.log
rec=out/timing.json
rm -f "$rec"
python3 "$tc" set "$rec" date "$(date -u +%Y-%m-%d)"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(rustc -vV | sed -n 's/^host: //p')"
python3 "$tc" set "$rec" cpu "$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo | head -n 1)"
python3 "$tc" grab "$rec" repetitions out/bench.log '^repetitions: ([0-9]+)$'
for d in 1024 64 16 2; do
  python3 "$tc" grab "$rec" "csr$d" out/bench.log "^density 1/$d: .*csr median ([0-9.]+) us"
  python3 "$tc" grab "$rec" "dense$d" out/bench.log "^density 1/$d: .*dense median ([0-9.]+) us"
done
cp "$rec" records/timing.json
cat records/timing.json
