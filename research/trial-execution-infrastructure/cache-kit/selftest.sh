#!/usr/bin/env bash
# Negative controls of the kit, each of which must be refused for its own reason.
#
#   selftest.sh OUTDIR CHECKOUT SCRATCH
#
# OUTDIR is a cache made by pin.sh from CHECKOUT's commit; CHECKOUT is clean; SCRATCH is an
# empty directory for the controls' copies. OUTDIR is never written: each control works on a
# hard-linked copy (cp -al) in which the changed file is replaced, not edited in place. Scratch
# checkouts are `git worktree add --detach` of CHECKOUT's repository and are removed at the end.
# A control is DETECTED when the tool exits nonzero and its output names the expected reason.
# Positive controls (the unchanged inputs pass) run first and last.
set -uo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
[ $# -eq 3 ] || { echo "usage: selftest.sh OUTDIR CHECKOUT SCRATCH" >&2; exit 2; }
cache=$(cd "$1" && pwd) && co=$(cd "$2" && pwd) && sc=$(cd "$3" && pwd) || exit 2
[ -z "$(ls -A "$sc")" ] || { echo "SCRATCH $sc is not empty" >&2; exit 2; }
commit=$(git -C "$co" rev-parse HEAD)
digest=$(sha256sum < "$cache/manifest.txt" | cut -c1-64)
fail=0
wts=()
cleanup() {
  for w in "${wts[@]}"; do git -C "$co" worktree remove --force "$w" > /dev/null 2>&1; done
  rm -rf "${sc:?}"/*
}
trap cleanup EXIT

# expect NAME REASON COMMAND...: the command must exit nonzero and print REASON.
expect() {
  local name=$1 reason=$2 out rc; shift 2
  out=$("$@" 2>&1); rc=$?
  if [ "$rc" -ne 0 ] && grep -qF -- "$reason" <<< "$out"; then
    echo "control $name: DETECTED (exit $rc): $(grep -F -m1 -- "$reason" <<< "$out" | cut -c1-200)"
  else
    echo "control $name: NOT DETECTED (exit $rc, expected reason '$reason')"; echo "$out" | sed 's/^/    /' | head -20
    fail=1
  fi
}
# positive NAME COMMAND...: the command must exit 0.
positive() {
  local name=$1 out rc; shift
  out=$("$@" 2>&1); rc=$?
  if [ "$rc" -eq 0 ]; then echo "positive $name: PASSES (exit 0)"; else
    echo "positive $name: FAILS (exit $rc)"; echo "$out" | sed 's/^/    /' | head -20; fail=1; fi
}
copy() { rm -rf "${sc:?}/$1"; cp -al "$cache" "$sc/$1"; }  # a hard-linked copy of the cache
replace() { cp "$1" "$1.new" && "${@:2}" "$1.new" && mv -f "$1.new" "$1"; }  # never edits a linked inode
worktree() { git -C "$co" worktree add -q --detach "$sc/$1" "$2" && wts+=("$sc/$1"); }
flip() { python3 -I -c 'import sys; p=sys.argv[1]; b=bytearray(open(p,"rb").read()); i=len(b)//2; b[i]^=0x01; open(p,"wb").write(b)' "$1"; }
guard() { env -u CACHE_DIR -u CACHE_MANIFEST_SHA256 -u CHECKOUT -u PKG_DIR "$@" "$kit/launch-guard.sh" -- true; }

echo "selftest: cache $cache, checkout $co at $commit, manifest sha256 $digest"
positive "verify of the unchanged cache and checkout" "$kit/verify.sh" "$cache" "$co"

# 1. a flipped byte in one .olean
copy c1
olean=$(grep -m1 '^file .*\.olean$' "$cache/manifest.txt" | sed 's/^file [0-9a-f]*  //')
replace "$sc/c1/$olean" flip
expect "flipped byte in $olean" "cache file differs" "$kit/verify.sh" "$sc/c1" "$co"

# 2. a changed toolchain line: in the manifest, and in the checkout
copy c2
replace "$sc/c2/manifest.txt" sed -i 's/^lean-toolchain .*/lean-toolchain leanprover\/lean4:v4.35.0/'
expect "changed toolchain line (manifest)" "toolchain line differs" "$kit/verify.sh" "$sc/c2" "$co"
worktree w2 "$commit"
echo "leanprover/lean4:v4.35.0" > "$sc/w2/lean-toolchain"
expect "changed toolchain line (checkout)" "toolchain line differs" "$kit/verify.sh" "$cache" "$sc/w2"

# 3. a different commit (the checkout's parent)
worktree w3 "$commit^"
expect "different commit ($(git -C "$co" rev-parse --short "$commit^"))" "commit differs" "$kit/verify.sh" "$cache" "$sc/w3"

# 4. a missing variable (each required one unset, and one empty)
worktree w4 "$commit"
set_all=(CACHE_DIR="$cache" CACHE_MANIFEST_SHA256="$digest" CHECKOUT="$sc/w4" PKG_DIR=research/t7pkg)
positive "launch-guard with every variable set" guard "${set_all[@]}"
for v in CACHE_DIR CACHE_MANIFEST_SHA256 CHECKOUT PKG_DIR; do
  rest=(); for a in "${set_all[@]}"; do [ "${a%%=*}" = "$v" ] || rest+=("$a"); done
  expect "variable $v unset" "required variable $v is unset or empty" guard "${rest[@]}"
done
expect "variable CACHE_DIR empty" "required variable CACHE_DIR is unset or empty" \
  guard "${set_all[@]}" CACHE_DIR=
expect "cache directory missing" "cache directory $sc/absent is missing" \
  guard "${set_all[@]}" CACHE_DIR="$sc/absent"
expect "registered digest differs" "not the registered" \
  guard "${set_all[@]}" CACHE_MANIFEST_SHA256="$(printf '0%.0s' {1..64})"
out=$(env -u FOO CACHE_DIR="$cache" CACHE_MANIFEST_SHA256="$digest" CHECKOUT="$sc/w4" PKG_DIR=research/t7pkg \
  FOO=bar "$kit/launch-guard.sh" -- env 2>/dev/null)
if grep -qx "CACHE_DIR=$cache" <<< "$out" && ! grep -q '^FOO=' <<< "$out"; then
  echo "positive launch-guard passes the checked variables and drops others: PASSES"
else echo "positive launch-guard environment: FAILS"; fail=1; fi

# 5. an existing package directory
mkdir -p "$sc/w4/research/t7pkg"
expect "existing package directory research/t7pkg" "package directory $sc/w4/research/t7pkg already exists" \
  guard "${set_all[@]}"

# 6. a manifest with one entry removed
copy c6
removed=$(grep -m1 '^file .*\.olean$' "$cache/manifest.txt")
replace "$sc/c6/manifest.txt" sed -i "\\#^${removed}\$#d"
[ "$(grep -c '^file ' "$sc/c6/manifest.txt")" -eq $(( $(grep -c '^file ' "$cache/manifest.txt") - 1 )) ] \
  || { echo "control setup: the entry was not removed"; fail=1; }
expect "manifest with one entry removed" "found now but not in the manifest" "$kit/verify.sh" "$sc/c6" "$co"

# 7. the post-run log check on a doctored log: a pinned module shown as compiled
mod=$(sed 's/^file [0-9a-f]*  //' "$cache/manifest.txt" | grep -m1 '^\.lake/build/lib/lean/.*\.trace$' \
  | sed 's#^\.lake/build/lib/lean/##; s#\.trace$##; s#/#.#g')
printf '✔ [1/2] Built %s (1.0s)\nBuild completed successfully (2 jobs).\n' "$mod" > "$sc/doctored.log"
expect "doctored log: pinned module $mod Built" "pinned module was rebuilt: $mod" \
  python3 -I "$kit/cachekit.py" logcheck "$cache" "$sc/doctored.log"
printf '✔ [1/2] Replayed %s\nBuild completed successfully (2 jobs).\n' "$mod" > "$sc/replayed.log"
positive "log check on a log that only replays $mod" python3 -I "$kit/cachekit.py" logcheck "$cache" "$sc/replayed.log"

# 8. a cache holding a trial path, with a manifest that lists it (so only the path check can refuse)
copy c8
mkdir -p "$sc/c8/.lake/build/lib/lean/OfferTrial"
echo trial > "$sc/c8/.lake/build/lib/lean/OfferTrial/T.olean"
replace "$sc/c8/manifest.txt" sed -i \
  "\$a file $(sha256sum < "$sc/c8/.lake/build/lib/lean/OfferTrial/T.olean" | cut -c1-64)  .lake/build/lib/lean/OfferTrial/T.olean"
expect "cache with an OfferTrial path, listed in its manifest" "trial path in the cache" \
  "$kit/verify.sh" "$sc/c8" "$co"

positive "verify of the unchanged cache and checkout, at the end" "$kit/verify.sh" "$cache" "$co"
[ "$(sha256sum < "$cache/manifest.txt" | cut -c1-64)" = "$digest" ] || { echo "the manifest changed"; fail=1; }
if [ "$fail" -eq 0 ]; then echo "selftest: ALL CONTROLS DETECTED"; else echo "selftest: FAILED"; fi
exit "$fail"
