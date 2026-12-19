#!/usr/bin/env bash
# Reruns every measurement of this study. Offline from the committed data: summarize.py only.
# The replay needs the git objects of the replayed heads (fetch.sh, network, once); the import
# check and the controls need `lean`. See README §5.
# Needs python3 >= 3.11 and, for check_imports.py and controls.py, `lean` of lean-toolchain on
# PATH (used only as a header parser: --deps-json; nothing is built).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
# The committed CI records (fetch.sh writes the same layout, reduced by hand to the fields read).
[ -d data/raw ] || tar -xzf data/raw.tar.gz -C data
python3 -P check_imports.py HEAD | tee data/check_imports.txt
python3 -P check_imports.py 2f6d5329f71faa997d03fc87bf91aceb1b3a4c38 | tee -a data/check_imports.txt
{ python3 -P check_imports.py HEAD --mutant || true; } | head -n 1 | tee -a data/check_imports.txt  # must differ
python3 -P controls.py | tee data/controls.log
rm -f data/replay*.jsonl data/replay*.jsonl.gz
for i in 0 1 2; do python3 -P replay.py --shard "$i/3" & done
wait
python3 -P summarize.py > data/summary.txt
gzip -f data/replay.*.jsonl
