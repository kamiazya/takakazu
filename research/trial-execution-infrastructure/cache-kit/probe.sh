#!/usr/bin/env bash
# The probe (prototype 2 check 2, after trial 6's PR4.4) and the negative controls of the
# post-run check for changed modules (check 4).
#
#   probe.sh OUTDIR CHECKOUT MODULE SCRATCH
#
# OUTDIR is a cache that verify.sh accepts for CHECKOUT. MODULE is a pinned module that is not
# in a trial package. SCRATCH is an empty directory. OUTDIR and CHECKOUT are only read: the probe
# works in a scratch worktree of CHECKOUT's commit (SCRATCH/probe), with copies of the cache.
#   1. verify.sh OUTDIR CHECKOUT;
#   2. copy the cache in; `lake build --no-build` exits 0 and the log check finds no pinned
#      module compiled (the cache is complete for the commit);
#   3. append to MODULE's source a blank line, `namespace CacheKitProbe`, a blank line,
#      `def trialCacheProbe : Nat := 0`, a blank line and `end CacheKitProbe` (one definition);
#   4. `lake build` exits 0, and `cachekit.py runcheck` holds: the modules compiled are exactly
#      MODULE and every pinned module that imports it, directly or not;
#   5. MODULE's .trace in the scratch worktree differs from the cache's (re-elaborated, not
#      kept);
#   6. check 4's controls on the changed worktree, each of which runcheck must refuse: the real
#      log of step 2 (built before the change, so MODULE was not compiled), and the log of step
#      4 with MODULE's `Built` line changed to `Replayed`;
#   7. verify.sh OUTDIR CHECKOUT again (the cache is unchanged). The worktree and its .lake are
#      removed. The logs stay in SCRATCH.
set -uo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "probe: REFUSED: $*" >&2; exit 2; }
[ $# -eq 4 ] || die "usage: probe.sh OUTDIR CHECKOUT MODULE SCRATCH"
cache=$(cd "$1" && pwd) && co=$(cd "$2" && pwd) && sc=$(cd "$4" && pwd) || die "a directory is missing"
mod=$3
[ -z "$(ls -A "$sc")" ] || die "SCRATCH $sc is not empty"
if pgrep -x lake > /dev/null || pgrep -x lean > /dev/null; then die "another Lean build is running"; fi
"$kit/verify.sh" "$cache" "$co" > "$sc/verify-before.txt" || die "verify refused the cache"
commit=$(git -C "$co" rev-parse HEAD)
w="$sc/probe"
git -C "$co" worktree add -q --detach "$w" "$commit" || die "cannot add the scratch worktree"
trap 'rm -rf "${w:?}/.lake" "${w:?}/std/.lake"; git -C "$co" worktree remove --force "$w" > /dev/null 2>&1' EXIT
src=$(cd "$w" && python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import cachekit
print(cachekit.module_source(".", sys.argv[2]))' "$kit" "$mod")
grep -qx "file [0-9a-f]*  \(std/\)\?\.lake/build/lib/lean/${mod//.//}\.trace" "$cache/manifest.txt" \
  || die "$mod is not a pinned module"
[ -f "$w/$src" ] || die "no source $src for $mod"
cp -a "$cache/.lake" "$w/.lake"
[ -d "$cache/std/.lake" ] && cp -a "$cache/std/.lake" "$w/std/.lake"
fail=0
report() { if [ "$1" -eq 0 ]; then echo "OK $2"; else echo "BAD $2"; fail=1; fi; }

(cd "$w" && lake build --no-build) > "$sc/nobuild.log" 2>&1
report $? "lake build --no-build exits 0 on the copied cache (last line: $(tail -n 1 "$sc/nobuild.log"))"
python3 -I "$kit/cachekit.py" runcheck "$cache" "$w" "$sc/nobuild.log" > "$sc/runcheck-nobuild.txt"
report $? "no pinned module compiled by --no-build ($(head -n 1 "$sc/runcheck-nobuild.txt"))"

printf '\nnamespace CacheKitProbe\n\ndef trialCacheProbe : Nat := 0\n\nend CacheKitProbe\n' >> "$w/$src"
t0=$(date +%s.%N)
(cd "$w" && lake build) > "$sc/probe.log" 2>&1
rc=$?
t1=$(date +%s.%N)
report $rc "lake build after the probe change exits 0 in $(echo "$t1 - $t0" | bc) s ($(tail -n 1 "$sc/probe.log"))"
python3 -I "$kit/cachekit.py" runcheck "$cache" "$w" "$sc/probe.log" > "$sc/runcheck-probe.txt"
report $? "the probe compiled exactly $mod and its importers: $(head -n 1 "$sc/runcheck-probe.txt")"
unpinned=$(grep -oE '\] (Built|Building) [^ ]+' "$sc/probe.log" | awk '{print $3}' | while read -r m; do
  grep -q "  \(std/\)\?\.lake/build/lib/lean/${m//.//}\.trace$" "$cache/manifest.txt" || echo "$m"; done)
report "$([ -z "$unpinned" ] && echo 0 || echo 1)" "no module outside the pinned set was compiled${unpinned:+: $unpinned}"
rel=$(grep -o "  \(std/\)\?\.lake/build/lib/lean/${mod//.//}\.trace$" "$cache/manifest.txt" | sed 's/^  //')
if cmp -s "$cache/$rel" "$w/$rel"; then same=1; else same=0; fi
report "$same" "$mod's trace in the worktree differs from the cache's (it was re-elaborated)"

# Check 4's negative controls: the module's source changed, and the log does not show it rebuilt.
control() { # NAME LOG
  python3 -I "$kit/cachekit.py" runcheck "$cache" "$w" "$2" > "$sc/runcheck-$1.txt"
  if [ $? -ne 0 ] && grep -q "BAD changed module not rebuilt (stale cache used): $mod" "$sc/runcheck-$1.txt"; then
    echo "control $1: DETECTED: $(grep -m1 "BAD changed module" "$sc/runcheck-$1.txt")"
  else echo "control $1: NOT DETECTED"; sed 's/^/    /' "$sc/runcheck-$1.txt"; fail=1; fi
}
control stale-log "$sc/nobuild.log"
sed -E "s/\] Built ${mod//./\\.} /] Replayed ${mod//./\\.} /" "$sc/probe.log" > "$sc/doctored-replayed.log"
grep -q "\] Replayed $mod " "$sc/doctored-replayed.log" || { echo "control setup: no Built line to change"; fail=1; }
control doctored-replayed "$sc/doctored-replayed.log"

"$kit/verify.sh" "$cache" "$co" > "$sc/verify-after.txt"
report $? "the cache still equals its manifest after the probe"
[ "$fail" -eq 0 ] && echo "probe: PASS" || echo "probe: FAIL"
exit "$fail"
