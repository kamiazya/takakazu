#!/usr/bin/env bash
# Measure the time per call of the emitted reach_lfp32 (bench.rs) and write the record
# records/timing.json. Run by hand, not in CI: the time depends on the machine. check.sh verifies
# the claim `timing` of the manifest against the committed record.
#
# Usage: bash experiments/reachability-lfp/measure.sh   (with RUSTUP_TOOLCHAIN=1.97.1)
set -euo pipefail
cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
tc=../../scripts/tested-claims.py
mkdir -p out records
lake build
lake exe generate rust > out/reach_lfp32.rs
lake exe generate vectors > out/vectors.txt
bash ../../scripts/check-generated.sh rust out out/reach_lfp32.rs
# The shared checker builds the library without optimisation; the measured one is built with -O.
mkdir -p out/opt
rustc --edition=2021 --crate-type lib -Dwarnings -O --crate-name reach_lfp32 out/reach_lfp32.rs \
  -o out/opt/libreach_lfp32.rlib
rustc --edition=2021 -Dwarnings -O bench.rs --extern reach_lfp32=out/opt/libreach_lfp32.rlib -o out/bench
./out/bench out/vectors.txt | tee out/bench.log
rec=out/timing.json
rm -f "$rec"
python3 "$tc" set "$rec" date "$(date -u +%Y-%m-%d)"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" set "$rec" host "$(rustc -vV | sed -n 's/^host: //p')"
python3 "$tc" set "$rec" cpu "$(sed -n 's/^model name[[:space:]]*: //p' /proc/cpuinfo | head -n 1)"
python3 "$tc" grab "$rec" graphs out/bench.log '^graphs: ([0-9]+)$'
python3 "$tc" grab "$rec" calls out/bench.log '^calls per repetition: ([0-9]+)$'
python3 "$tc" grab "$rec" repetitions out/bench.log '^repetitions: ([0-9]+)$'
python3 "$tc" grab "$rec" median out/bench.log '^median ns per call: ([0-9.]+)$'
python3 "$tc" grab "$rec" min out/bench.log '^min ns per call: ([0-9.]+)$'
python3 "$tc" grab "$rec" max out/bench.log '^max ns per call: ([0-9.]+)$'
cp "$rec" records/timing.json
cat records/timing.json
