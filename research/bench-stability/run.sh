#!/usr/bin/env bash
# Reruns the whole measurement (about 8 minutes on 4 CPUs), then the analysis.
# Usage: ./run.sh [raw.json | raw_rep.json]   (the second is the replicate run)
set -euo pipefail
cd "$(dirname "$0")"
export MALLOC_ARENA_MAX=2
out="${1:-raw.json}"
python3 -I bench.py --out "$out"
python3 -I analyze.py "$out"
