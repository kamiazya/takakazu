#!/usr/bin/env bash
# H5 and control 1 of PREREGISTRATION.md, in full: Rust's f32::exp, through the emitted
# exp_native, on every f32 of the domain |x| <= 87 (2237399042 bit patterns), against the Rust
# bound of 1 ULP; and the mutants M1 and M2 on every 64th magnitude. Run by hand; check.sh runs
# the same sweep on every 4096th magnitude and verifies the claims against the committed record
# records/rust-exp.json. This script builds with -O alone, as recorded; check.sh adds
# -C overflow-checks=on, which adds panics to integer arithmetic and leaves the f32 results as
# they are.
#
# Usage: bash run-rust-sweep.sh
#
# Requires out/libassumed_ops.rlib (run check.sh first), rustc, python3 and nm. Steps:
# 1. build sweep_cpu (release, -O) against the emitted Rust; record the C library's version
#    (gnu_get_libc_version) and the versioned expf symbol that the binary imports, so that the
#    record names the realization it tested;
# 2. the full sweep (exit code 0 required: no input outside the bound), with the undecided
#    inputs re-checked by check_reference.py with the decimal reference;
# 3. control 1: M1 and M2 on every 64th magnitude must each exit with 1;
# 4. the record of the run, out/rust-exp-record.json, must equal records/rust-exp.json, the date
#    apart (as run-gpu.sh).
set -euo pipefail
cd "$(dirname "$0")"
tc=../../scripts/tested-claims.py
rec=out/rust-exp-record.json

[ -s out/libassumed_ops.rlib ] || { echo "missing out/libassumed_ops.rlib: run check.sh first" >&2; exit 2; }
rustc --version
rustc --edition=2021 -Dwarnings -O sweep_cpu.rs --extern assumed_ops=out/libassumed_ops.rlib -o out/sweep_cpu
sym=$(nm -D out/sweep_cpu | awk '$1 == "U" && $2 ~ /^expf@/ { print $2 }')
[ -n "$sym" ] || { echo "out/sweep_cpu does not import expf" >&2; exit 1; }
echo "imports $sym"

echo "== every f32 of the domain"
start=$(date +%s)
./out/sweep_cpu 1 native out/undecided-full.txt | tee out/rust-exp.txt
echo "seconds: $(($(date +%s) - start))"
python3 check_reference.py /dev/null out/undecided-full.txt | tail -n 1 | tee out/rust-undecided.log

echo "== control 1: M1 and M2 on every 64th magnitude"
for m in m1 m2; do
  set +e
  ./out/sweep_cpu 64 "$m" > "out/rust-exp-$m.txt"
  code=$?
  set -e
  grep "^$m stride" "out/rust-exp-$m.txt"
  [ "$code" = 1 ] || { echo "control 1 ($m): exit code $code, expected 1" >&2; exit 1; }
done

echo "== record"
rm -f "$rec"
python3 "$tc" set "$rec" date "$(date -u +%F)"
python3 "$tc" set "$rec" host "$(uname -m) $(uname -s)"
python3 "$tc" set "$rec" rustc "$(rustc --version | cut -d' ' -f2)"
python3 "$tc" grab "$rec" libc out/rust-exp.txt '^libc: (glibc [0-9.]+)$'
python3 "$tc" set "$rec" expf "$sym"
line='^(?P<key>native|m1|m2) stride [0-9]+: (?P<items>[0-9]+) inputs, (?P<outside>[0-9]+) outside the bound, (?P<undecided>[0-9]+) undecided, (?P<relative_outside>[0-9]+) outside the relative form, (?P<not_nearest>[0-9]+) not the nearest f32, largest error (?P<max_ulp>[0-9.]+) ULP at x (?P<max_ulp_x>[0-9a-f]+), largest error/bound [0-9.]+ at x [0-9a-f]+$'
python3 "$tc" grab-all "$rec" "" out/rust-exp.txt "$line"
cat out/rust-exp-m1.txt out/rust-exp-m2.txt > out/rust-exp-m.txt
python3 "$tc" grab-all "$rec" "control." out/rust-exp-m.txt "$line"
python3 "$tc" grab "$rec" undecided.outside out/rust-undecided.log '^undecided: [0-9]+ inputs, ([0-9]+) outside'
if [ -f records/rust-exp.json ]; then
  python3 "$tc" same records/rust-exp.json "$rec"
  echo "the record equals records/rust-exp.json"
else
  echo "no committed record: copy $rec to records/rust-exp.json after review" >&2
  exit 1
fi
