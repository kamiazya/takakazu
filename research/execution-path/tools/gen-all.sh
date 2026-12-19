#!/usr/bin/env bash
# tool: p3 — generate the traced fixtures into gen/ (or the dir in $1): E-kernel, E-prekernel (E1 case E, design M),
# X1-Bfb (X1's plan with a declared CPU realisation; only for re-counting X1's run)
set -u
cd "$(dirname "$0")/.."
OUT=${1:-gen}
rm -rf "$OUT"; mkdir -p "$OUT"
for p in kernel:gpu-kernel prekernel:gpu-pre-kernel; do
  n=${p%%:*}; f=${p#*:}
  python3 tools/e1gen.py M inputs/dump-E.jsonl inputs/export.json inputs/layouts/single.json inputs/sites/$f.json \
    inputs/rules/site-crates.json "$OUT/E-$n"
  echo "E-$n exit $?"
done
python3 tools/x1gen.py inputs/dump-X1.jsonl inputs/layouts/single.json inputs/export.json inputs/plans/gpu-kernel-fb.json "$OUT/X1-Bfb"
echo "X1-Bfb exit $?"
