#!/usr/bin/env bash
# tool: e1 — determinism: generate every run a second time into a temporary dir and compare byte by byte with gen/
# usage: tools/determinism.sh   (writes out/determinism.log)
set -u
cd "$(dirname "$0")/.."
T=$(mktemp -d -t e1gen2.XXXXXX)
tools/gen-all.sh "$T/gen" >/dev/null 2>&1
if diff -r gen "$T/gen"; then echo "determinism: gen and a second generation are byte-equal" | tee out/determinism.log
else echo "determinism: DIFFERENT" | tee out/determinism.log; fi
rm -rf "$T"
