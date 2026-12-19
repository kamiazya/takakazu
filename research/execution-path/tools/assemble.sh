#!/usr/bin/env bash
# tool: p3 — assemble one generated fixture and the hand-written harness into a Cargo workspace (sources only)
# usage: tools/assemble.sh <fixture> <double|device> [<control>]   → prints the workspace dir (build/<fixture>-<rt>[-<control>])
#   double: the generated `gpu.rs` is replaced by the hand-written TEST DOUBLE (not GPU evidence) and the wgpu/pollster
#           dependencies are removed; device: the generated real runtime is kept (needs Vulkan to run).
set -eu
cd "$(dirname "$0")/.."
FX=$1; RT=$2; CTL=${3:-}
B=build/$FX-$RT${CTL:+-$CTL}
rm -rf "$B"; mkdir -p "$B/data"
for c in gen/"$FX"/*/; do cp -r "$c" "$B/"; done
cp inputs/vectors.rs "$B/data/vectors.rs"
cp -r hand/common "$B/common"
case $FX in
  E-*) cp -r hand/run_e hand/app hand/cpu_only "$B/"; mkdir -p "$B/cpu_only/tests/data"; cp inputs/vectors.rs "$B/cpu_only/tests/data/";
       GPU=pipe_gpu; DOUBLE=hand/double/gpu_double_async.rs; PATHMOD=::pipe::path ;;
  X1-*) cp -r hand/run_x1 "$B/"; GPU=pipe; DOUBLE=hand/double/gpu_double_sync.rs; PATHMOD=crate::path ;;
  *) echo "unknown fixture $FX" >&2; exit 2 ;;
esac
if [ "$RT" = double ]; then
  sed "s#@@PATH@@#$PATHMOD#" "$DOUBLE" > "$B/$GPU/gpu.rs"
  cp hand/double/cpu_stages.rs "$B/$GPU/"
  python3 - "$B/$GPU/Cargo.toml" <<'PY'
import sys
p = sys.argv[1]; t = open(p).read()
lines = [l for l in t.splitlines() if not l.startswith(("wgpu = {", "pollster = {", "pollster = \""))]
t2 = "\n".join(lines) + "\n"
t2 = t2.replace('wgpu = ["dep:wgpu"]', 'wgpu = []').replace('blocking = ["wgpu", "dep:pollster"]', 'blocking = ["wgpu"]')
assert "dep:" not in t2 and "version" not in t2.split("[dependencies]")[1], t2
open(p, "w").write(t2)
PY
  # post-review addition: the harness is compiled with the feature p3_double; it writes the mark into the record header
  for h in "$B"/run_e "$B"/run_x1; do [ -d "$h" ] && sed -i 's/^\[features\]$/[features]\ndefault = ["p3_double"]/' "$h/Cargo.toml"; done
elif [ "$RT" != device ]; then echo "unknown runtime $RT" >&2; exit 2; fi
[ -n "$CTL" ] && python3 tools/mutate.py "$CTL" "$B" >&2
members=$(cd "$B" && ls -d */ | sed 's#/##' | grep -v -x -e data -e common | sed 's/.*/"&"/' | paste -sd, -)
printf '[workspace]\nresolver = "2"\nmembers = [%s]\n' "$members" > "$B/Cargo.toml"
cp lock/Cargo.lock "$B/Cargo.lock"
echo "$B"
