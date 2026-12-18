#!/bin/sh
# Q6: emit the Rust and the vectors from Lean, compile with rustc (debug and -O), and run.
set -eu
cd "$(dirname "$0")/.."
bin=$(mktemp -d)
trap 'rm -rf "$bin"' EXIT
lake env lean --run phase4/Emit.lean
rustc --version
for opt in 0 3; do
  rustc --edition 2021 -D warnings -C opt-level=$opt -C overflow-checks=on -o "$bin/h$opt" phase4/harness.rs
  echo "opt-level=$opt:"
  "$bin/h$opt" phase4/out/vectors.txt
done
