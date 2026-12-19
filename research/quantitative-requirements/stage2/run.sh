#!/bin/bash
# usage: run.sh FILE
# Compiles FILE with `lake env lean` from the repository root: $QUANT_ROOT if set, else the
# top of the git work tree that holds this script. Waits until no other Lake or Lean runs.
set -euo pipefail
root=${QUANT_ROOT:-$(git -C "$(dirname "$0")" rev-parse --show-toplevel)}
export PATH=$HOME/.elan/bin:$PATH MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=3
while pgrep -x lake >/dev/null || pgrep -x lean >/dev/null; do sleep 3; done
file=$(realpath "$1")
cd "$root" && timeout 900 lake env lean "$file"
