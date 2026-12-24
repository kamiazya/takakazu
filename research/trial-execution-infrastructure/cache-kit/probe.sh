#!/usr/bin/env bash
# The probe (prototype 2 check 2, after trial 6's PR4.4) and the negative controls of the
# post-run check for changed modules (check 4).
#
#   probe.sh OUTDIR CHECKOUT MANIFEST_SHA256 TARGET SCRATCH
#
# OUTDIR is a cache that verify.sh accepts for CHECKOUT. TARGET is either a pinned module that is
# not in a trial package (module mode), or a tracked file outside every library and outside
# what check.sh runs or reads (cachekit.py CHECK_INPUT, which runcheck refuses), given as a
# path with a `/` (file mode, for example docs/README.md or ./README.md). SCRATCH is an empty
# directory. OUTDIR and CHECKOUT are only read: the probe works in a scratch worktree of
# CHECKOUT's commit (SCRATCH/probe), with copies of the cache.
#   1. verify.sh OUTDIR CHECKOUT MANIFEST_SHA256;
#   2. copy the cache in; `lake build --no-build` exits 0 and the log check finds no pinned
#      module compiled (the cache is complete for the commit);
#   2b. (module mode) the kernel replay: `cachekit.py replay` of MODULE on the copy exits 0; then,
#      with one byte of MODULE's .olean flipped in the scratch worktree's copy only (verify is
#      bypassed there), it must fail; the .olean is then restored from the cache;
#   3. append to MODULE's source a blank line, `namespace CacheKitProbe`, a blank line,
#      `def trialCacheProbe : Nat := 0`, a blank line and `end CacheKitProbe` (one definition);
#   4. `lake build` exits 0, and `cachekit.py runcheck` holds: the modules compiled are exactly
#      MODULE and every pinned module that imports it, directly or not;
#   5. MODULE's .trace in the scratch worktree differs from the cache's (re-elaborated, not
#      kept);
#   6. check 4's controls on the changed worktree, each of which runcheck must refuse: the real
#      log of step 2 (built before the change, so MODULE was not compiled), and the log of step
#      4 with MODULE's `Built` line changed to `Replayed`;
#   7. a real failing build: a syntax error appended to MODULE; `lake build` must fail, and
#      runcheck must find a failed Lake build section in which MODULE was compiled;
#   8. verify.sh OUTDIR CHECKOUT MANIFEST_SHA256 again (the cache is unchanged). The worktree
#      and its .lake are removed. The logs stay in SCRATCH.
# In file mode, step 3 appends a comment line to the file; step 4 must compile no pinned module;
# steps 5-7 are replaced by one control, a copy of step 4's log with a `Built` line for a pinned
# module added, which runcheck must refuse.
set -uo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "probe: REFUSED: $*" >&2; exit 2; }
[ $# -eq 5 ] || die "usage: probe.sh OUTDIR CHECKOUT MANIFEST_SHA256 MODULE SCRATCH"
cache=$(cd "$1" && pwd) && co=$(cd "$2" && pwd) && sc=$(cd "$5" && pwd) || die "a directory is missing"
sha=$3 mod=$4
case "$mod" in */*) mode=file ;; *) mode=module ;; esac
[ -z "$(ls -A "$sc")" ] || die "SCRATCH $sc is not empty"
if pgrep -x lake > /dev/null || pgrep -x lean > /dev/null; then die "another Lean build is running"; fi
"$kit/verify.sh" "$cache" "$co" "$sha" > "$sc/verify-before.txt" || die "verify refused the cache"
commit=$(git -C "$co" rev-parse HEAD)
w="$sc/probe"
git -C "$co" worktree add -q --detach "$w" "$commit" || die "cannot add the scratch worktree"
trap 'rm -rf "${w:?}/.lake" "${w:?}/std/.lake"; git -C "$co" worktree remove --force "$w" > /dev/null 2>&1' EXIT
if [ "$mode" = module ]; then
  src=$(cd "$w" && python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import cachekit
print(cachekit.module_source(".", sys.argv[2]))' "$kit" "$mod")
  grep -qx "file [0-9a-f]*  \(std/\)\?\.lake/build/lib/lean/${mod//.//}\.trace" "$cache/manifest.txt" \
    || die "$mod is not a pinned module"
else
  src=$mod
  git -C "$w" ls-files --error-unmatch "$src" > /dev/null 2>&1 || die "$src is not a tracked file"
  (cd "$w" && python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import cachekit
sys.exit(1 if cachekit.is_library_source(sys.argv[2], cachekit.library_roots(".")) else 0)' "$kit" "$src") \
    || die "$src is a library source: use module mode"
  (python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import cachekit
sys.exit(1 if cachekit.CHECK_INPUT.search(sys.argv[2]) else 0)' "$kit" "$src") \
    || die "$src is read by check.sh: runcheck refuses a change to it, so step 4 cannot hold"
fi
[ -f "$w/$src" ] || die "no source $src for $mod"
cp -a "$cache/.lake" "$w/.lake"
[ -d "$cache/std/.lake" ] && cp -a "$cache/std/.lake" "$w/std/.lake"
fail=0
report() { if [ "$1" -eq 0 ]; then echo "OK $2"; else echo "BAD $2"; fail=1; fi; }

(cd "$w" && lake build --no-build) > "$sc/nobuild.log" 2>&1
report $? "lake build --no-build exits 0 on the copied cache (last line: $(tail -n 1 "$sc/nobuild.log"))"
python3 -I "$kit/cachekit.py" runcheck "$cache" "$sha" "$w" "$sc/nobuild.log" > "$sc/runcheck-nobuild.txt"
report $? "no pinned module compiled by --no-build ($(head -n 1 "$sc/runcheck-nobuild.txt"))"

if [ "$mode" = module ]; then
  rel=$(grep -o "  \(std/\)\?\.lake/build/lib/lean/${mod//.//}\.trace$" "$cache/manifest.txt" | sed 's/^  //')
  olean=${rel%.trace}.olean
  python3 -I "$kit/cachekit.py" replay "$cache" "$sha" "$w" "$sc/replay-clean" "$mod" > "$sc/replay-clean.txt"
  report $? "kernel replay of $mod on the copied cache: $(head -n 1 "$sc/replay-clean.txt")"
  python3 -I -c 'import sys; p=sys.argv[1]; b=bytearray(open(p,"rb").read()); b[len(b)//2]^=1; open(p,"wb").write(b)' "$w/$olean"
  python3 -I "$kit/cachekit.py" replay "$cache" "$sha" "$w" "$sc/replay-flipped" "$mod" > "$sc/replay-flipped.txt"
  if [ $? -ne 0 ]; then echo "control replay of a flipped byte in $olean (verify bypassed): DETECTED: $(grep -m1 '^BAD' "$sc/replay-flipped.txt")"
  else echo "control replay of a flipped byte in $olean (verify bypassed): NOT DETECTED"; fail=1; fi
  cp "$cache/$olean" "$w/$olean"
  printf '\nnamespace CacheKitProbe\n\ndef trialCacheProbe : Nat := 0\n\nend CacheKitProbe\n' >> "$w/$src"
else
  printf '\n-- cache kit probe: a change outside every library\n' >> "$w/$src"
fi
t0=$(date +%s.%N)
(cd "$w" && lake build) > "$sc/probe.log" 2>&1
rc=$?
t1=$(date +%s.%N)
report $rc "lake build after the probe change exits 0 in $(echo "$t1 - $t0" | bc) s ($(tail -n 1 "$sc/probe.log"))"
python3 -I "$kit/cachekit.py" runcheck "$cache" "$sha" "$w" "$sc/probe.log" > "$sc/runcheck-probe.txt"
report $? "the probe compiled exactly the expected modules ($mod): $(head -n 1 "$sc/runcheck-probe.txt")"
unpinned=$(grep -oE '\] (Built|Building) [^ ]+' "$sc/probe.log" | awk '{print $3}' | while read -r m; do
  grep -q "  \(std/\)\?\.lake/build/lib/lean/${m//.//}\.trace$" "$cache/manifest.txt" || echo "$m"; done)
report "$([ -z "$unpinned" ] && echo 0 || echo 1)" "no module outside the pinned set was compiled${unpinned:+: $unpinned}"
if [ "$mode" = file ]; then
  first=$(grep -m1 -o '  \.lake/build/lib/lean/.*\.trace$' "$cache/manifest.txt" | sed 's#^  \.lake/build/lib/lean/##; s#\.trace$##; s#/#.#g')
  sed "\$i ✔ [1/2] Built $first (1.0s)" "$sc/probe.log" > "$sc/doctored-built.log"
  python3 -I "$kit/cachekit.py" runcheck "$cache" "$sha" "$w" "$sc/doctored-built.log" > "$sc/runcheck-doctored-built.txt"
  if [ $? -ne 0 ] && grep -q "rebuilt although neither it nor an import changed: $first" "$sc/runcheck-doctored-built.txt"; then
    echo "control doctored-built: DETECTED: $(grep -m1 '^BAD' "$sc/runcheck-doctored-built.txt")"
  else echo "control doctored-built: NOT DETECTED"; fail=1; fi
  "$kit/verify.sh" "$cache" "$co" "$sha" > "$sc/verify-after.txt"
  report $? "the cache still equals its manifest after the probe"
  [ "$fail" -eq 0 ] && echo "probe: PASS" || echo "probe: FAIL"
  exit "$fail"
fi
if cmp -s "$cache/$rel" "$w/$rel"; then same=1; else same=0; fi
report "$same" "$mod's trace in the worktree differs from the cache's (it was re-elaborated)"

# Check 4's negative controls: the module's source changed, and the log does not show it rebuilt.
control() { # NAME LOG
  python3 -I "$kit/cachekit.py" runcheck "$cache" "$sha" "$w" "$2" > "$sc/runcheck-$1.txt"
  if [ $? -ne 0 ] && grep -q "BAD changed module not rebuilt (stale cache used): $mod" "$sc/runcheck-$1.txt"; then
    echo "control $1: DETECTED: $(grep -m1 "BAD changed module" "$sc/runcheck-$1.txt")"
  else echo "control $1: NOT DETECTED"; sed 's/^/    /' "$sc/runcheck-$1.txt"; fail=1; fi
}
control stale-log "$sc/nobuild.log"
sed -E "s/\] Built ${mod//./\\.} /] Replayed ${mod//./\\.} /" "$sc/probe.log" > "$sc/doctored-replayed.log"
grep -q "\] Replayed $mod " "$sc/doctored-replayed.log" || { echo "control setup: no Built line to change"; fail=1; }
control doctored-replayed "$sc/doctored-replayed.log"

printf '\ntheorem cacheKitBroken : := 0\n' >> "$w/$src"
(cd "$w" && lake build) > "$sc/failing.log" 2>&1
rc=$?
report "$([ "$rc" -ne 0 ] && echo 0 || echo 1)" "lake build with a syntax error in $mod fails (exit $rc; last line: $(tail -n 1 "$sc/failing.log"))"
python3 -I "$kit/cachekit.py" runcheck "$cache" "$sha" "$w" "$sc/failing.log" > "$sc/runcheck-failing.txt"
grep -q "not all succeeded" "$sc/runcheck-failing.txt" && ! grep -q "changed module not rebuilt" "$sc/runcheck-failing.txt"
report $? "runcheck reads the failed build: $(head -n 1 "$sc/runcheck-failing.txt")"
"$kit/verify.sh" "$cache" "$co" "$sha" > "$sc/verify-after.txt"
report $? "the cache still equals its manifest after the probe"
[ "$fail" -eq 0 ] && echo "probe: PASS" || echo "probe: FAIL"
exit "$fail"
