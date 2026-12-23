#!/usr/bin/env bash
# Negative controls of the kit, each of which must be refused for its own reason.
#
#   selftest.sh OUTDIR CHECKOUT SCRATCH OTHER_OUTDIR SHA256 OTHER_SHA256
#
# OUTDIR is a cache made by pin.sh from CHECKOUT's commit, and SHA256 is its registered manifest
# digest (as pin.sh printed it). CHECKOUT is clean. SCRATCH is an empty directory for the
# controls' copies. OTHER_OUTDIR, with OTHER_SHA256, is a cache that pin.sh made at another
# commit, with the checkout at the same root (the cache-side "different commit" control).
# OUTDIR is never written: each control works on a hard-linked copy (cp -al) in which the changed
# file is replaced, not edited in place. A control that changes a manifest registers the changed
# manifest's own digest, so that only the check under test can refuse it. Scratch checkouts are
# `git worktree add --detach` of CHECKOUT's repository and are removed at the end. The use.sh
# control writes CHECKOUT/.lake and CHECKOUT/std/.lake and removes them again; it runs no build.
# A control is DETECTED when the tool exits nonzero and its output names the expected reason.
# Positive controls (the unchanged inputs pass) run first and last.
set -uo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
[ $# -eq 6 ] || { echo "usage: selftest.sh OUTDIR CHECKOUT SCRATCH OTHER_OUTDIR SHA256 OTHER_SHA256" >&2; exit 2; }
cache=$(cd "$1" && pwd) && co=$(cd "$2" && pwd) && sc=$(cd "$3" && pwd) && other=$(cd "$4" && pwd) || exit 2
[ -z "$(ls -A "$sc")" ] || { echo "SCRATCH $sc is not empty" >&2; exit 2; }
commit=$(git -C "$co" rev-parse HEAD)
digest=$5 other_digest=$6
fail=0
wts=()
cleanup() {
  for w in "${wts[@]}"; do git -C "$co" worktree remove --force "$w" > /dev/null 2>&1; done
  rm -rf "${sc:?}"/* "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/Evidentc/CacheKitStray.lean" "${co:?}/tests/stray.olean"
}
trap cleanup EXIT

# expect NAME REASON COMMAND...: the command must exit nonzero and print REASON.
expect() {
  local name=$1 reason=$2 out rc; shift 2
  out=$("$@" 2>&1); rc=$?
  if [ "$rc" -ne 0 ] && grep -qF -- "$reason" <<< "$out"; then
    echo "control $name: DETECTED (exit $rc): $(grep -F -m1 -- "$reason" <<< "$out")"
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
pin_of() { sha256sum < "$1" | cut -c1-64; }
guard() { env -u CACHE_DIR -u CACHE_MANIFEST_SHA256 -u CHECKOUT -u PKG_DIR "$@" "$kit/launch-guard.sh" -- true; }

echo "selftest: cache $cache, checkout $co at $commit, manifest sha256 $digest"
positive "verify of the unchanged cache and checkout" "$kit/verify.sh" "$cache" "$co" "$digest"

# 1. a flipped byte in one .olean
copy c1
olean=$(grep -m1 '^file .*\.olean$' "$cache/manifest.txt" | sed 's/^file [0-9a-f]*  //')
replace "$sc/c1/$olean" flip
expect "flipped byte in $olean" "cache file differs" "$kit/verify.sh" "$sc/c1" "$co" "$digest"

# 2. a changed toolchain line: in the manifest, and in the checkout
copy c2
replace "$sc/c2/manifest.txt" sed -i 's/^lean-toolchain .*/lean-toolchain leanprover\/lean4:v4.35.0/'
expect "changed toolchain line (manifest, registered as changed)" "toolchain line differs" \
  "$kit/verify.sh" "$sc/c2" "$co" "$(pin_of "$sc/c2/manifest.txt")"
worktree w2 "$commit"
echo "leanprover/lean4:v4.35.0" > "$sc/w2/lean-toolchain"
expect "changed toolchain line (checkout)" "toolchain line differs" "$kit/verify.sh" "$cache" "$sc/w2" "$digest"

# 3. a different commit (the checkout's parent)
worktree w3 "$commit^"
expect "different commit ($(git -C "$co" rev-parse --short "$commit^"))" "commit differs" "$kit/verify.sh" "$cache" "$sc/w3" "$digest"

# 3b. a cache pinned at another commit, used on this checkout (same root, so only the commit and
#     what the commit changed can differ)
expect "cache pinned at another commit ($(sed -n 's/^commit //p' "$other/manifest.txt" | cut -c1-7))" \
  "commit differs" "$kit/verify.sh" "$other" "$co" "$other_digest"

# 3c. the same commit at another checkout root (the cache is bound to the root it was pinned for)
worktree w3c "$commit"
expect "checkout at another root, same commit" "checkout root differs" "$kit/verify.sh" "$cache" "$sc/w3c" "$digest"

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
expect "manifest with one entry removed (registered as changed)" "found now but not in the manifest" \
  "$kit/verify.sh" "$sc/c6" "$co" "$(pin_of "$sc/c6/manifest.txt")"

# 7. the post-run log check on a doctored log: a pinned module shown as compiled
mod=$(sed 's/^file [0-9a-f]*  //' "$cache/manifest.txt" | grep -m1 '^\.lake/build/lib/lean/.*\.trace$' \
  | sed 's#^\.lake/build/lib/lean/##; s#\.trace$##; s#/#.#g')
printf '✔ [1/2] Built %s (1.0s)\nBuild completed successfully (2 jobs).\n' "$mod" > "$sc/doctored.log"
expect "doctored log: pinned module $mod Built" "pinned module was rebuilt: $mod" \
  python3 -I "$kit/cachekit.py" logcheck "$cache" "$digest" "$sc/doctored.log"
printf '✔ [1/2] Replayed %s\nBuild completed successfully (2 jobs).\n' "$mod" > "$sc/replayed.log"
positive "log check on a log that only replays $mod" python3 -I "$kit/cachekit.py" logcheck "$cache" "$digest" "$sc/replayed.log"

# 8. a cache holding a trial path, with a manifest that lists it (so only the path check can refuse)
copy c8
mkdir -p "$sc/c8/.lake/build/lib/lean/OfferTrial"
echo trial > "$sc/c8/.lake/build/lib/lean/OfferTrial/T.olean"
replace "$sc/c8/manifest.txt" sed -i \
  "\$a file $(sha256sum < "$sc/c8/.lake/build/lib/lean/OfferTrial/T.olean" | cut -c1-64)  .lake/build/lib/lean/OfferTrial/T.olean"
expect "cache with an OfferTrial path, listed in its manifest" "trial path in the cache" \
  "$kit/verify.sh" "$sc/c8" "$co" "$(pin_of "$sc/c8/manifest.txt")"

# 9. run.env, launch.sh and the stamp (trial 6 ANALYSIS-2.md, "Design", item 6). Every refused
#    launch must start no step: the command would create a marker file.
envfile() { # FILE TMPDIR [KEY=VALUE overrides; KEY= drops the key]
  local f=$1 t=$2 k; shift 2
  local lines=("CACHE_DIR=$cache" "CACHE_MANIFEST_SHA256=$digest" "CHECKOUT=$co" "PKG_DIR=research/t7pkg"
    "TRIAL_TMPDIR=$t" "REQUIRE_CACHE=1" "HOME=$HOME" "PATH=$HOME/.elan/bin:/usr/bin:/bin" "LC_ALL=C"
    "LEAN_NUM_THREADS=1" "RUSTUP_TOOLCHAIN=1.97.1")
  mkdir -p "$t"; : > "$f"
  for l in "${lines[@]}"; do
    k=${l%%=*}
    if printf '%s\n' "$@" | grep -q "^$k="; then
      printf '%s\n' "$@" | grep "^$k=." >> "$f"
    else echo "$l" >> "$f"; fi
  done
}
marker() { echo "$sc/ran-$1"; }
# launch_expect NAME REASON FILE PIN: refused for REASON, and the run's command never started.
launch_expect() {
  expect "$1" "$2" "$kit/launch.sh" "$3" "$4" -- touch "$(marker "$1")"
  [ ! -e "$(marker "$1")" ] || { echo "    the command ran although the launch was refused"; fail=1; }
}
envfile "$sc/run.env" "$sc/tmp-ok"
pin=$(pin_of "$sc/run.env")
out=$("$kit/launch.sh" "$sc/run.env" "$pin" -- touch "$(marker ok)" 2>&1); rc=$?
if [ "$rc" -eq 0 ] && [ -e "$(marker ok)" ] && grep -q '^PRERUN: PASS' <<< "$out" && grep -q '^stampcheck: OK' <<< "$out"
then echo "positive launch.sh with the registered run.env: PASSES (pre-run, stamp, stamp check, command ran)"
else echo "positive launch.sh: FAILS (exit $rc)"; echo "$out" | sed 's/^/    /' | head -20; fail=1; fi
envfile "$sc/run-missing.env" "$sc/tmp-m" PKG_DIR=
launch_expect "run.env: a variable missing (PKG_DIR), file pinned as it is" \
  "required variable PKG_DIR is missing" "$sc/run-missing.env" "$(pin_of "$sc/run-missing.env")"
envfile "$sc/run-changed.env" "$sc/tmp-c" LEAN_NUM_THREADS=2
launch_expect "run.env: one changed value (LEAN_NUM_THREADS=2), registered pin" "not the registered" \
  "$sc/run-changed.env" "$pin"
envfile "$sc/run-nocache.env" "$sc/tmp-n" REQUIRE_CACHE=0
launch_expect "run.env: REQUIRE_CACHE=0" "REQUIRE_CACHE is not 1" "$sc/run-nocache.env" "$(pin_of "$sc/run-nocache.env")"
# The run's preamble with the stamp of the positive launch.
mapfile -t okenv < <(grep -v '^#' "$sc/run.env")
pre() { env -i "${okenv[@]}" RUN_ENV_FILE="$sc/run.env" RUN_ENV_SHA256="$pin" "$@" "$kit/stampcheck.sh"; }
positive "stampcheck with the stamp of the positive launch" pre
expect "environment: one changed value at the run (LEAN_NUM_THREADS=2)" "variable LEAN_NUM_THREADS is '2'" \
  pre LEAN_NUM_THREADS=2
other_head=$(sed -n 's/^commit //p' "$other/manifest.txt")
cp "$sc/tmp-ok/prerun.ok" "$sc/prerun.ok.saved"
sed -i "s/^head .*/head $other_head/" "$sc/tmp-ok/prerun.ok"
expect "a stamp from another HEAD ($(cut -c1-7 <<< "$other_head"))" "is not the stamp's" pre
cp "$sc/prerun.ok.saved" "$sc/tmp-ok/prerun.ok"
cp "$sc/run.env" "$sc/run.env.saved"; echo "LC_ALL=C" > "$sc/run.env"; cat "$sc/run.env.saved" >> "$sc/run.env"
expect "run.env changed after the pre-run" "not the registered" pre
cp "$sc/run.env.saved" "$sc/run.env"
positive "stampcheck again with the restored stamp and run.env" pre

# 10. Review fixes (records/review-fixes/). Each control below is also run against the kit at
#     691514a, which does not detect it (records/review-fixes/old-kit.txt).
# 10a. symbolic links: OUTDIR itself, and each of .lake, std, std/.lake and manifest.txt, built
#      as a directory of links into the cache, and a link deep inside .lake.
ln -s "$cache" "$sc/link-cache"
expect "OUTDIR is a symbolic link" "is a link, not a directory" "$kit/verify.sh" "$sc/link-cache" "$co" "$digest"
linked() { # NAME ENTRY: a copy of the cache in which ENTRY is a symbolic link to the cache's
  copy "$1"; rm -rf "${sc:?}/$1/$2"; ln -s "$cache/$2" "$sc/$1/$2"
}
for e in .lake std std/.lake manifest.txt; do
  n=l-${e//[\/.]/_}; linked "$n" "$e"
  expect "$e is a symbolic link" "$e is a link, not a" "$kit/verify.sh" "$sc/$n" "$co" "$digest"
done
copy l-deep; deep=$(grep -m1 '^file .*\.ilean$' "$cache/manifest.txt" | sed 's/^file [0-9a-f]*  //')
rm -f "$sc/l-deep/$deep"; ln -s "$cache/$deep" "$sc/l-deep/$deep"
expect "a symbolic link deep in .lake ($deep)" "symbolic link: $deep" "$kit/verify.sh" "$sc/l-deep" "$co" "$digest"
expect "pin's manifest step on a cache whose .lake is a link" ".lake is a link, not a directory" \
  python3 -I "$kit/cachekit.py" manifest "$sc/l-_lake" "$co"
# 10b. binding to the registered digest, and the copy check of use.sh.
copy t1; replace "$sc/t1/$olean" flip
python3 -I "$kit/cachekit.py" manifest "$sc/t1" "$co" > "$sc/t1.manifest" && replace "$sc/t1/manifest.txt" cp "$sc/t1.manifest"
expect "tampered cache with a consistent regenerated manifest" "not the registered $digest" \
  "$kit/verify.sh" "$sc/t1" "$co" "$digest"
mkdir -p "$sc/fakebin"
cat > "$sc/fakebin/cp" <<FAKE
#!/usr/bin/env bash
# cp, then change one byte of the copied $olean: the cache changing between verify and copy.
/usr/bin/cp "\$@" || exit
[ -f "$co/$olean" ] && [ ! -e "$sc/flipped" ] && touch "$sc/flipped" && python3 -I -c 'import sys; p=sys.argv[1]; b=bytearray(open(p,"rb").read()); b[len(b)//2]^=1; open(p,"wb").write(b)' "$co/$olean"
exit 0
FAKE
chmod +x "$sc/fakebin/cp"
expect "use.sh: the cache changes between verify and copy" "the copy differs from the registered manifest" \
  env PATH="$sc/fakebin:$PATH" "$kit/use.sh" "$cache" "$co" "$digest" "$sc/use-swap.log"
[ ! -e "$sc/use-swap.log" ] || { echo "    lake ran although the copy was refused"; fail=1; }
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
mkdir -p "$sc/fakeco"; cp -al "$cache/.lake" "$sc/fakeco/.lake"; mkdir -p "$sc/fakeco/std"; cp -al "$cache/std/.lake" "$sc/fakeco/std/.lake"
positive "verify-copy on an exact copy" python3 -I "$kit/cachekit.py" verify-copy "$cache" "$sc/fakeco" "$digest"
echo x > "$sc/fakeco/.lake/extra.olean"
expect "verify-copy: an extra file in the copy" "found now but not in the manifest" \
  python3 -I "$kit/cachekit.py" verify-copy "$cache" "$sc/fakeco" "$digest"
rm -f "$sc/fakeco/.lake/extra.olean" "$sc/fakeco/$deep"
expect "verify-copy: a file missing in the copy" "in the manifest but not found now" \
  python3 -I "$kit/cachekit.py" verify-copy "$cache" "$sc/fakeco" "$digest"
# 10c. runcheck and logcheck need a Lake build section that ended.
: > "$sc/empty.log"
printf 'hello\n⚠ [1/2] Replayed %s\n' "$mod" > "$sc/nosection.log"
printf '✖ [1/2] Building Unpinned.Module\nSome required targets logged failures:\n- Unpinned.Module\nerror: build failed\n' > "$sc/failed.log"
printf 'Build completed successfully (2 jobs).\n✔ [1/2] Built Unpinned.Module (1s)\n' > "$sc/tail.log"
printf 'Build completed successfully (249 jobs).\n' > "$sc/noop.log"
for c in runcheck logcheck; do
  args=(); [ "$c" = runcheck ] && args=("$co")
  expect "$c: empty log" "no Lake build section" python3 -I "$kit/cachekit.py" $c "$cache" "$digest" "${args[@]}" "$sc/empty.log"
  expect "$c: log without an end line" "no Lake build section" \
    python3 -I "$kit/cachekit.py" $c "$cache" "$digest" "${args[@]}" "$sc/nosection.log"
  expect "$c: nothing changed, build failed" "$([ $c = runcheck ] && echo 'shows no completed build' || echo 'did not succeed')" \
    python3 -I "$kit/cachekit.py" $c "$cache" "$digest" "${args[@]}" "$sc/failed.log"
  expect "$c: a job line after the last end line" "after the last end line" \
    python3 -I "$kit/cachekit.py" $c "$cache" "$digest" "${args[@]}" "$sc/tail.log"
  positive "$c: a no-op build log" python3 -I "$kit/cachekit.py" $c "$cache" "$digest" "${args[@]}" "$sc/noop.log"
done
# 10d. the kit's own records must be regular files; no untracked build input in the checkout.
copy f1; rm -f "$sc/f1/build.log"; mkdir "$sc/f1/build.log"
expect "build.log is a directory" "build.log is a dir, not a regular file" "$kit/verify.sh" "$sc/f1" "$co" "$digest"
copy f2; rm -f "$sc/f2/pin.log"; ln -s "$cache/pin.log" "$sc/f2/pin.log"
expect "pin.log is a symbolic link" "pin.log is a link, not a regular file" "$kit/verify.sh" "$sc/f2" "$co" "$digest"
echo 'def cacheKitStray : Nat := 0' > "$co/Evidentc/CacheKitStray.lean"
expect "an untracked .lean in the checkout (Evidentc/CacheKitStray.lean, under the library's glob)" \
  "untracked or ignored build input in the checkout: Evidentc/CacheKitStray.lean" "$kit/verify.sh" "$cache" "$co" "$digest"
rm -f "$co/Evidentc/CacheKitStray.lean"
echo x > "$co/tests/stray.olean"
expect "an untracked .olean in the checkout (tests/stray.olean)" \
  "untracked or ignored build input in the checkout: tests/stray.olean" "$kit/verify.sh" "$cache" "$co" "$digest"
rm -f "$co/tests/stray.olean"

positive "verify of the unchanged cache and checkout, at the end" "$kit/verify.sh" "$cache" "$co" "$digest"
[ "$(sha256sum < "$cache/manifest.txt" | cut -c1-64)" = "$digest" ] || { echo "the manifest changed"; fail=1; }
if [ "$fail" -eq 0 ]; then echo "selftest: ALL CONTROLS DETECTED"; else echo "selftest: FAILED"; fi
exit "$fail"
