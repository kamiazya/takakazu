#!/usr/bin/env bash
# tool: e1 — generate every run (designs L and M, both plans, controls) into gen/ (or the dir in $1)
set -u
cd "$(dirname "$0")/.."
OUT=${1:-gen}
D=out/pipeE.jsonl
rm -rf "$OUT"; mkdir -p "$OUT"
for p in kernel:gpu-kernel prekernel:gpu-pre-kernel bad-validate:bad-validate bad-fallback:bad-fallback; do
  n=${p%%:*}; f=${p#*:}
  python3 tools/e1gen.py M $D export.json layouts/single.json sites/$f.json rules/site-crates.json "$OUT/M-$n"
  echo "M-$n exit $?"
done
for n in kernel prekernel min dup bad-validate; do
  python3 tools/e1gen.py L $D export.json layouts/L/L-$n.json "$OUT/L-$n"
  echo "L-$n exit $?"
done
python3 tools/e1gen.py M $D export.json layouts/T-neg-copy.json sites/gpu-kernel.json rules/site-crates.json "$OUT/T-neg"
echo "T-neg exit $?"
