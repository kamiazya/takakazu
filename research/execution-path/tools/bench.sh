#!/usr/bin/env bash
# tool: p3 — H5 overhead (release, CPU only): E1's original CPU crates (renamed pipe_e1/pipe_cpu_e1, text otherwise
# unchanged) against P3's untraced and traced roots; the GPU rows use the TEST DOUBLE
# usage: CARGO_TARGET_DIR=<shared target dir> tools/bench.sh [trials] [min_ms]
set -eu
P="$(cd "$(dirname "$0")/.." && pwd)"
source "$P/tools/env.sh"
cd "$P"
f=$(df -m "$P" | awk 'NR==2{print $4}'); [ "$f" -lt 150 ] && { echo "STOP: only ${f} MB free"; exit 9; }
ws=$(tools/assemble.sh E-kernel double)
cp -r orig/E-kernel/pipe "$ws/pipe_e1"; cp -r orig/E-kernel/pipe_cpu "$ws/pipe_cpu_e1"
sed -i 's/^name = "pipe"$/name = "pipe_e1"/' "$ws/pipe_e1/Cargo.toml"
sed -i -e 's/^name = "pipe_cpu"$/name = "pipe_cpu_e1"/' -e 's#^pipe = { path = "../pipe" }#pipe_e1 = { path = "../pipe_e1" }#' "$ws/pipe_cpu_e1/Cargo.toml"
sed -i 's/::pipe::/::pipe_e1::/g' "$ws/pipe_cpu_e1/lib.rs"
cp -r hand/bench "$ws/"
printf '[workspace]\nresolver = "2"\nmembers = ["pipe", "pipe_cpu", "pipe_gpu", "pipe_e1", "pipe_cpu_e1", "bench"]\n' > "$ws/Cargo.toml"
(cd "$ws" && c build --release -p bench 2>&1 | grep -E '^(warning|error)' -A5 || true)
"$CARGO_TARGET_DIR/release/bench" "$@"
