# Sourced by the other tools: toolchain on PATH, memory bound, disk guard (as F2's tools/env.sh).
export PATH="$HOME/.elan/bin:$PATH"
export MALLOC_ARENA_MAX=2
export LEAN_NUM_THREADS=1
F3_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
disk_guard() {
  local free; free=$(df -m /tmp | awk 'NR==2{print $4}')
  if [ "$free" -lt 180 ]; then echo "STOP: only ${free} MB free on /tmp" >&2; exit 3; fi
}
lk() { disk_guard; (ulimit -v 8388608 && lake "$@"); }
lnv() { disk_guard; (ulimit -v 8388608 && lake env lean --tstack=65536 "$@"); }
