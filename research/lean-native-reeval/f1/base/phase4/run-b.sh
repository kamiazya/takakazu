#!/bin/sh
# Q12: the Q6 run on the programs that choose returns. The existing harness.rs is compiled
# unchanged, next to the chosen Rust as out/sum4.rs in a temporary directory.
set -eu
cd "$(dirname "$0")/.."
bin=$(mktemp -d)
trap 'rm -rf "$bin"' EXIT
lake env lean --run phase4/EmitChoose.lean
mkdir "$bin/out"
cp phase4/harness.rs "$bin/"
cp phase4/out/choose/sum4.rs "$bin/out/"
rustc --version
for opt in 0 3; do
  rustc --edition 2021 -D warnings -C opt-level=$opt -C overflow-checks=on -o "$bin/h$opt" "$bin/harness.rs"
  echo "opt-level=$opt:"
  "$bin/h$opt" phase4/out/choose/vectors.txt
done
