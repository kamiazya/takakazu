# Sourced by the other tools: toolchain on PATH, memory bound, disk guard.
# Lean's per-thread malloc arenas reserve address space that counts against `ulimit -v`;
# two arenas keep the reservation within 8 GiB without limiting the threads.
export PATH="$HOME/.elan/bin:$PATH"
export MALLOC_ARENA_MAX=2
# Under the 8 GiB bound, `lake build` aborts with "failed to create thread" unless the Lean task
# manager is limited to one worker (measured on this machine, 2026-12-18).
export LEAN_NUM_THREADS=1
F2_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
disk_guard() {
  local free; free=$(df -m /tmp | awk 'NR==2{print $4}')
  if [ "$free" -lt 180 ]; then echo "STOP: only ${free} MB free on /tmp" >&2; exit 3; fi
}
# Run one lake command under the 8 GiB bound.
lk() { disk_guard; (ulimit -v 8388608 && lake "$@"); }
# `lean` under the bound, with 64 MiB thread stacks (see lakefile.toml).
lnv() { disk_guard; (ulimit -v 8388608 && lake env lean --tstack=65536 "$@"); }
