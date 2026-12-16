#!/usr/bin/env bash
# The check of this test suite, as the gpu-conformance workflow runs it on Mesa lavapipe: run.sh
# (the WESL package of tests/generation/expected, that crate's GPU test and the mutation testing
# of it, wesl-mutants.py, the u32 heat step of
# experiments/scalar-params and run-storage.sh), then the Rust and WGSL of
# experiments/posterize-f32 generated with lake and compared on every f32 input
# (run-posterize.sh). Each script fails on a mismatch, on a negative control that passes and on a
# record that differs from the committed one in records/. The other run-*.sh scripts are run by
# hand (record.sh).
#
# Usage: bash tests/gpu-conformance/check.sh
# Requires what run.sh requires.
set -euo pipefail
cd "$(dirname "$0")"

bash run.sh

(cd ../../experiments/posterize-f32 && mkdir -p out \
  && lake exe generate rust > out/posterize_f32.rs \
  && lake exe generate wesl > out/posterize_f32.wesl \
  && lake exe generate vectors > out/vectors.txt)
bash run-posterize.sh

echo "All gpu-conformance checks passed."
