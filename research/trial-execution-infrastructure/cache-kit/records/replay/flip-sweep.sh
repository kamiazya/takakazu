#!/usr/bin/env bash
# Which single flipped bytes of one cache .olean make the kernel replay fail? (records/COMPARISON.md,
# "Kernel replay".) A scratch worktree of CHECKOUT's commit gets a plain copy of the cache with
# verify bypassed (in scratch only). For each offset, the module's .olean is restored from the
# cache, one byte at that offset is flipped (xor 1), and `cachekit.py replay` runs on that module.
#
#   flip-sweep.sh KIT OUTDIR CHECKOUT MANIFEST_SHA256 MODULE SCRATCH
set -uo pipefail
[ $# -eq 6 ] || { echo "usage: flip-sweep.sh KIT OUTDIR CHECKOUT MANIFEST_SHA256 MODULE SCRATCH" >&2; exit 2; }
kit=$1 cache=$2 co=$3 sha=$4 mod=$5 sc=$6
[ -z "$(ls -A "$sc")" ] || { echo "SCRATCH is not empty" >&2; exit 2; }
w="$sc/flipwt"
git -C "$co" worktree add -q --detach "$w" "$(git -C "$co" rev-parse HEAD)" || exit 2
trap 'rm -rf "${w:?}/.lake" "${w:?}/std/.lake"; git -C "$co" worktree remove --force "$w" > /dev/null 2>&1' EXIT
cp -a "$cache/.lake" "$w/.lake"; cp -a "$cache/std/.lake" "$w/std/.lake"
olean=.lake/build/lib/lean/${mod//.//}.olean
size=$(stat -c %s "$cache/$olean")
echo "module $mod, $olean, $size bytes"
echo -e "offset\tfraction\treplay_exit\tfirst_line"
for frac in 0 0.05 0.25 0.5 0.75 0.95 1; do
  off=$(python3 -I -c "import sys; n=int(sys.argv[1]); print(min(n - 1, int(n * float(sys.argv[2]))))" "$size" "$frac")
  cp "$cache/$olean" "$w/$olean"
  python3 -I -c 'import sys; p, i = sys.argv[1], int(sys.argv[2]); b = bytearray(open(p, "rb").read()); b[i] ^= 1; open(p, "wb").write(b)' "$w/$olean" "$off"
  while pgrep -f '[l]ake|[l]ean' > /dev/null; do sleep 60; done
  python3 -I "$kit/cachekit.py" replay "$cache" "$sha" "$w" "$sc/r-$off" "$mod" > "$sc/r-$off.txt" 2>&1
  rc=$?
  first=$(head -c 300 "$sc/r-$off/$mod.log" 2>/dev/null | head -n 1)
  echo -e "$off\t$frac\t$rc\t${first:-<no output>}"
done
cp "$cache/$olean" "$w/$olean"
