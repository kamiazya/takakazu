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
# and launch controls write CHECKOUT/.lake and CHECKOUT/std/.lake and remove them again. They
# run no build: a fake `lake` (section 9) prints Lake's success end line. use.sh refuses while
# another lake or lean process runs, so run the selftest when no Lean build is running.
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
  rm -rf "${sc:?}"/* "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/Evidentc/CacheKitStray.lean" "${co:?}/tests/stray.olean" "${co:?}/research/t7pkg" \
    "${co:?}/Evidentc/Zz.lean" "${co:?}/Evidentc/Sub" "${co:?}/research/other"
  git -C "$co" checkout -q -- tests/library/check.sh 2> /dev/null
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
#    The run.env files put $sc/fakelake first on PATH: a `lake` that only prints a successful
#    no-op build (Lake's end line), so use.sh runs its copy, checks and stamp without a Lean
#    build. $sc/fakelake-swap/lake also replaces one copied .olean in the working tree first.
fake_lake() { # DIR [swap]
  mkdir -p "$1"
  { echo '#!/usr/bin/env bash'
    echo '# A fake lake for the selftest: `lake build` prints a successful no-op build.'
    echo '[ "${1-}" = build ] || { echo "fake lake: only build" >&2; exit 2; }'
    [ "${2-}" = swap ] && echo "f=\"\$PWD/$olean\"; cp \"\$f\" \"\$f.new\"; printf x >> \"\$f.new\"; mv -f \"\$f.new\" \"\$f\""
    echo 'echo "Build completed successfully (249 jobs)."'; } > "$1/lake"
  chmod +x "$1/lake"
}
fake_lake "$sc/fakelake"
fake_lake "$sc/fakelake-swap" swap
# The command of a launch that uses the cache: use.sh (fake lake, no replay), then ARG1 touched.
cat > "$sc/run-use.sh" <<RUN
#!/usr/bin/env bash
set -e
"$kit/use.sh" --no-replay "\$CACHE_DIR" "\$CHECKOUT" "\$CACHE_MANIFEST_SHA256" "\$TRIAL_TMPDIR/use-lake.log"
touch "\$1"
RUN
chmod +x "$sc/run-use.sh"
envfile() { # FILE TMPDIR [KEY=VALUE overrides; KEY= drops the key]
  local f=$1 t=$2 k; shift 2
  local lines=("CACHE_DIR=$cache" "CACHE_MANIFEST_SHA256=$digest" "CHECKOUT=$co" "PKG_DIR=research/t7pkg"
    "TRIAL_TMPDIR=$t" "REQUIRE_CACHE=1" "HOME=$HOME" "PATH=$sc/fakelake:$HOME/.elan/bin:/usr/bin:/bin" "LC_ALL=C"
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
out=$("$kit/launch.sh" "$sc/run.env" "$pin" -- "$sc/run-use.sh" "$(marker ok)" 2>&1); rc=$?
if [ "$rc" -eq 0 ] && [ -e "$(marker ok)" ] && grep -q '^PRERUN: PASS' <<< "$out" && grep -q '^stampcheck: OK' <<< "$out" \
  && grep -q '^POSTRUN: PASS.*kernel replay no)$' <<< "$out"
then echo "positive launch.sh with the registered run.env: PASSES (pre-run, stamp, stamp check, use.sh with the fake lake, command ran, post-run checks)"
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

# 11. Re-check fixes (README.md, "Launch", "Expected modules", "Checks after a change"). The
#     controls that need a build use the fake lake of section 9; none runs Lean.
# 11.1 the working tree after the build and after the command.
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
expect "use.sh: an .olean of the working tree replaced during the build (fake lake)" \
  "the working tree differs from the registered manifest after the build" \
  env PATH="$sc/fakelake-swap:$PATH" "$kit/use.sh" --no-replay "$cache" "$co" "$digest" "$sc/use-swapped.log"
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
# after_use NAME ACTION: a launch whose command runs use.sh (fake lake), then the shell ACTION
# (with CHECKOUT, TRIAL_TMPDIR and CACHE_DIR of the run). The checkout's copy is removed after.
after_use() {
  printf '#!/usr/bin/env bash\nset -e\n"%s" "$1"\n%s\n' "$sc/run-use.sh" "$2" > "$sc/run-$1.sh"
  chmod +x "$sc/run-$1.sh"
  envfile "$sc/run-$1.env" "$sc/tmp-$1"
}
launch_after() { "$kit/launch.sh" "$sc/run-$1.env" "$(pin_of "$sc/run-$1.env")" -- "$sc/run-$1.sh" "$(marker "$1")"; }
after_use swap "f=\"\$CHECKOUT/$olean\"; cp \"\$f\" \"\$f.new\"; printf x >> \"\$f.new\"; mv -f \"\$f.new\" \"\$f\""
expect "launch: a pinned .olean of the working tree replaced after use.sh" "pinned file changed after the command" \
  launch_after swap
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
after_use gone "rm -f \"\$CHECKOUT/$olean\""
expect "launch: a pinned .olean of the working tree removed after use.sh" "pinned file missing after the command" \
  launch_after gone
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
after_use newstd 'mkdir -p "$CHECKOUT/std/.lake/build/lib/lean" && echo x > "$CHECKOUT/std/.lake/build/lib/lean/EvidentStd.olean"'
out=$(launch_after newstd 2>&1); rc=$?
if [ "$rc" -eq 0 ] && grep -qx 'new file: std/.lake/build/lib/lean/EvidentStd.olean' <<< "$out" && grep -q '^POSTRUN: PASS' <<< "$out"
then echo "positive launch: a new file in std/.lake that is not a pinned module (EvidentStd.olean): PASSES, listed as a new file"
else echo "positive launch with a new file in std/.lake: FAILS (exit $rc)"; echo "$out" | sed 's/^/    /' | tail -20; fail=1; fi
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
after_use shadow 'mkdir -p "$CHECKOUT/std/.lake/build/lib/lean" && echo x > "$CHECKOUT/std/.lake/build/lib/lean/Evidentc.olean"'
expect "launch: a new std/.lake/build/lib/lean/Evidentc.olean beside the pinned .lake one" \
  "new file shadows the pinned module Evidentc: std/.lake/build/lib/lean/Evidentc.olean" launch_after shadow
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
# 11.1a shadows outside .lake and std/.lake, and the other module artifact suffixes.
sub=$(sed -n 's/^module \(Evidentc\..*\)$/\1/p' "$cache/manifest.txt" | head -n 1)
subpath=${sub//.//}
after_use pkgnew 'd="$CHECKOUT/$PKG_DIR/.lake/build/lib/lean"; mkdir -p "$d" && echo x > "$d/T7.olean"'
out=$(launch_after pkgnew 2>&1); rc=$?
if [ "$rc" -eq 0 ] && grep -qx 'new file: research/t7pkg/.lake/build/lib/lean/T7.olean' <<< "$out" && grep -q '^POSTRUN: PASS' <<< "$out"
then echo "positive launch: a new unrelated file in PKG_DIR/.lake (T7.olean): PASSES, listed as a new file"
else echo "positive launch with a new file in PKG_DIR/.lake: FAILS (exit $rc)"; echo "$out" | sed 's/^/    /' | tail -20; fail=1; fi
rm -rf "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/research/t7pkg"
after_use pkgshadow "d=\"\$CHECKOUT/\$PKG_DIR/.lake/build/lib/lean/$(dirname "$subpath")\"; mkdir -p \"\$d\" && echo x > \"\$d/$(basename "$subpath").olean\""
expect "launch: a new PKG_DIR/.lake/build/lib/lean/$subpath.olean (pinned $sub)" \
  "new file shadows the pinned module $sub: research/t7pkg/.lake/build/lib/lean/$subpath.olean" launch_after pkgshadow
rm -rf "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/research/t7pkg"
after_use pkgsshadow 'd="$CHECKOUT/.lake/packages/x/.lake/build/lib/lean"; mkdir -p "$d" && echo x > "$d/Evidentc.olean"'
expect "launch: a new .lake/packages/x/.lake/build/lib/lean/Evidentc.olean" \
  "new file shadows the pinned module Evidentc: .lake/packages/x/.lake/build/lib/lean/Evidentc.olean" launch_after pkgsshadow
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
for suf in olean.private olean.server ir.sig ir.trace; do
  n=suf-${suf//./-}
  after_use "$n" "d=\"\$CHECKOUT/std/.lake/build/lib/lean\"; mkdir -p \"\$d\" && echo x > \"\$d/Evidentc.$suf\""
  expect "launch: a new std/.lake/build/lib/lean/Evidentc.$suf" \
    "new file shadows the pinned module Evidentc: std/.lake/build/lib/lean/Evidentc.$suf" launch_after "$n"
  rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
done
# 11.1c links: PKG_DIR, its .lake, and a link inside a .lake (each would hide a shadow).
mkdir -p "$sc/linked/.lake/build/lib/lean"; echo x > "$sc/linked/.lake/build/lib/lean/Evidentc.olean"
after_use pkglink "mkdir -p \"\$CHECKOUT/research\" && ln -s '$sc/linked' \"\$CHECKOUT/\$PKG_DIR\""
expect "launch: PKG_DIR is a link to a package holding Evidentc.olean" "symbolic link at PKG_DIR or above it: research/t7pkg" \
  launch_after pkglink
rm -rf "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/research/t7pkg"
after_use lakelink "mkdir -p \"\$CHECKOUT/\$PKG_DIR\" && ln -s '$sc/linked/.lake' \"\$CHECKOUT/\$PKG_DIR/.lake\""
expect "launch: PKG_DIR/.lake is a link" "symbolic link at or under a .lake: research/t7pkg/.lake" launch_after lakelink
rm -rf "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/research/t7pkg"
after_use buildlink "mkdir -p \"\$CHECKOUT/\$PKG_DIR/.lake\" && ln -s '$sc/linked/.lake/build' \"\$CHECKOUT/\$PKG_DIR/.lake/build\""
expect "launch: PKG_DIR/.lake/build is a link" "symbolic link at or under a .lake: research/t7pkg/.lake/build" \
  launch_after buildlink
rm -rf "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/research/t7pkg"
# 11.1d sources and scripts after use.sh: the stamp check runs again before POSTRUN: PASS.
after_use zz 'echo "def zz : Nat := 0" > "$CHECKOUT/Evidentc/Zz.lean"'
expect "launch: a new untracked Evidentc/Zz.lean after use.sh" \
  "untracked or ignored build input in the checkout: Evidentc/Zz.lean" launch_after zz
rm -rf "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/Evidentc/Zz.lean"
mkdir -p "$sc/subtarget"; echo 'def x : Nat := 0' > "$sc/subtarget/X.lean"
after_use sublink "ln -s '$sc/subtarget' \"\$CHECKOUT/Evidentc/Sub\""
expect "launch: an untracked link Evidentc/Sub to a directory with X.lean, after use.sh" \
  "an untracked or ignored symbolic link in the checkout: Evidentc/Sub" launch_after sublink
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"; rm -f "${co:?}/Evidentc/Sub"
after_use nested 'd="$CHECKOUT/research/other"; mkdir -p "$d" && git -C "$d" init -q && echo "def y : Nat := 0" > "$d/Y.lean"'
expect "launch: a nested git work tree research/other with a .lean, after use.sh" \
  "an untracked nested git work tree in the checkout: research/other/" launch_after nested
rm -rf "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/research/other"
after_use script 'echo "# changed after use.sh" >> "$CHECKOUT/tests/library/check.sh"'
expect "launch: tests/library/check.sh changed after use.sh" "the checkout has changes to tracked files" launch_after script
git -C "$co" checkout -q -- tests/library/check.sh
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
after_use pkgsrc 'mkdir -p "$CHECKOUT/$PKG_DIR" && echo "def t7 : Nat := 0" > "$CHECKOUT/$PKG_DIR/T7.lean"'
positive "launch: an untracked .lean under PKG_DIR (the trial package) after use.sh" launch_after pkgsrc
rm -rf "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/research/t7pkg"
[ -z "$(git -C "$co" status --porcelain)" ] || { echo "    control cleanup: the checkout is not clean"; fail=1; }
# 11.1b use.ok must name this run's cache, checkout and manifest digest (each field on its own).
copy elsewhere
after_use cswap ':'
printf '#!/usr/bin/env bash\nset -e\n"%s" --no-replay "%s" "$CHECKOUT" "$CACHE_MANIFEST_SHA256" "$TRIAL_TMPDIR/use-lake.log"\n' \
  "$kit/use.sh" "$sc/elsewhere" > "$sc/run-cswap.sh"
expect "launch: use.sh run on a copy of the cache elsewhere (same manifest)" "use.ok names another cache" launch_after cswap
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
after_use cofield 'sed -i "s#^checkout .*#checkout /nonexistent/checkout#" "$TRIAL_TMPDIR/use.ok"'
expect "launch: use.ok with another checkout" "use.ok names another checkout" launch_after cofield
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
after_use mfield "sed -i 's/^manifest-sha256 .*/manifest-sha256 $(printf '0%.0s' {1..64})/' \"\$TRIAL_TMPDIR/use.ok\""
expect "launch: use.ok with another manifest digest" "use.ok names another manifest digest" launch_after mfield
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
# 11.2 the run must have used the cache through use.sh (its success stamp, bound to this run).
envfile "$sc/run-true.env" "$sc/tmp-true"
expect "launch -- true, no .lake in the checkout" "no success stamp of use.sh" \
  "$kit/launch.sh" "$sc/run-true.env" "$(pin_of "$sc/run-true.env")" -- true
[ ! -e "$co/.lake" ] || { echo "    control setup: the checkout has a .lake"; fail=1; }
envfile "$sc/run-forge.env" "$sc/tmp-forge"
cp "$sc/tmp-ok/use.ok" "$sc/use.ok.other"
expect "launch: use.ok of another launch copied in" "use.ok names another run.env digest" \
  "$kit/launch.sh" "$sc/run-forge.env" "$(pin_of "$sc/run-forge.env")" -- cp "$sc/use.ok.other" "$sc/tmp-forge/use.ok"
envfile "$sc/run-forge2.env" "$sc/tmp-forge2"
sed "s/^run-env-sha256 .*/run-env-sha256 $(pin_of "$sc/run-forge2.env")/" "$sc/use.ok.other" > "$sc/use.ok.rebound"
expect "launch: use.ok with this run.env's digest, but not written after this prerun.ok" \
  "use.ok was not written after this run's prerun.ok" \
  "$kit/launch.sh" "$sc/run-forge2.env" "$(pin_of "$sc/run-forge2.env")" -- cp "$sc/use.ok.rebound" "$sc/tmp-forge2/use.ok"
# 11.3 a change of what check.sh runs or reads is refused by runcheck, not noted.
worktree w11 "$commit"
positive "runcheck: a change under docs/ only (a note)" bash -c \
  "echo x >> '$sc/w11/README.md' && python3 -I '$kit/cachekit.py' runcheck '$cache' '$digest' '$sc/w11' '$sc/noop.log'"
git -C "$sc/w11" checkout -q -- README.md
for f in tests/library/check.sh tests/library/native.txt tests/library/Axioms.lean scripts/check-axioms.py \
  scripts/lean-mem.py tests/library/boundary.py; do
  echo '# cache-kit control' >> "$sc/w11/$f"
  expect "runcheck: $f changed" "a file that tests/library/check.sh runs or reads differs: $f" \
    python3 -I "$kit/cachekit.py" runcheck "$cache" "$digest" "$sc/w11" "$sc/noop.log"
  git -C "$sc/w11" checkout -q -- "$f"
done
echo x > "$sc/w11/tests/library/axioms/CacheKit.New.txt"
expect "runcheck: a new file in tests/library/axioms/" "a new file where tests/library/check.sh reads: tests/library/axioms/CacheKit.New.txt" \
  python3 -I "$kit/cachekit.py" runcheck "$cache" "$digest" "$sc/w11" "$sc/noop.log"
rm -f "$sc/w11/tests/library/axioms/CacheKit.New.txt"
# non-ASCII names (git -z) and a rename (--no-renames).
echo x > "$sc/w11/tests/library/axioms/é.txt"
expect "runcheck: a new tests/library/axioms/é.txt" "a new file where tests/library/check.sh reads: tests/library/axioms/é.txt" \
  python3 -I "$kit/cachekit.py" runcheck "$cache" "$digest" "$sc/w11" "$sc/noop.log"
rm -f "$sc/w11/tests/library/axioms/é.txt"
echo 'def e : Nat := 0' > "$sc/w11/Evidentc/É.lean"
expect "runcheck: a new Evidentc/É.lean" "a new module source outside a trial path: Evidentc/É.lean" \
  python3 -I "$kit/cachekit.py" runcheck "$cache" "$digest" "$sc/w11" "$sc/noop.log"
rm -f "$sc/w11/Evidentc/É.lean"
rsub=$(sed -n 's/^module \(Evidentc\.[A-Za-z]*\)$/\1/p' "$cache/manifest.txt" | while read -r m; do
  [ -f "$sc/w11/${m//.//}.lean" ] && { echo "$m"; break; }; done)
git -C "$sc/w11" mv "${rsub//.//}.lean" Evidentc/CacheKitRenamed.lean
expect "runcheck: pinned $rsub renamed with git mv (staged)" "changed module not rebuilt (stale cache used): $rsub" \
  python3 -I "$kit/cachekit.py" runcheck "$cache" "$digest" "$sc/w11" "$sc/noop.log"
git -C "$sc/w11" mv Evidentc/CacheKitRenamed.lean "${rsub//.//}.lean"
[ -z "$(git -C "$sc/w11" status --porcelain)" ] || { echo "    control cleanup: w11 is not clean"; fail=1; }
# 11.4 a preflight is continued only by a run with the same run.env.
envfile "$sc/run-pf.env" "$sc/tmp-pf"
pfpin=$(pin_of "$sc/run-pf.env")
positive "preflight-only" "$kit/launch.sh" "$sc/run-pf.env" "$pfpin" --preflight-only
out=$("$kit/launch.sh" "$sc/run-pf.env" "$pfpin" -- "$sc/run-use.sh" "$(marker pf)" 2>&1); rc=$?
if [ "$rc" -eq 0 ] && [ -e "$(marker pf)" ] && grep -q 'continuing from the preflight' <<< "$out" \
  && grep -q '^POSTRUN: PASS' <<< "$out"; then
  echo "positive preflight, then the run with the same run.env: PASSES (continued from the stamp)"
else echo "positive preflight, then the run: FAILS (exit $rc)"; echo "$out" | sed 's/^/    /' | head -20; fail=1; fi
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
launch_expect "a second run after one preflight" "holds files of another launch" "$sc/run-pf.env" "$pfpin"
envfile "$sc/run-pa.env" "$sc/tmp-pa"
envfile "$sc/run-pb.env" "$sc/tmp-pa" LEAN_NUM_THREADS=2
pa=$(pin_of "$sc/run-pa.env") pb=$(pin_of "$sc/run-pb.env")
positive "preflight-only of config A" "$kit/launch.sh" "$sc/run-pa.env" "$pa" --preflight-only
expect "a second preflight in the same TRIAL_TMPDIR" "a preflight needs an empty one" \
  "$kit/launch.sh" "$sc/run-pa.env" "$pa" --preflight-only
launch_expect "preflight of A, run of B (LEAN_NUM_THREADS=2) in its TRIAL_TMPDIR" \
  "the preflight in TRIAL_TMPDIR was made for another run.env" "$sc/run-pb.env" "$pb"
cp "$sc/tmp-pa/prerun.ok" "$sc/prerun.ok.a"
sed "s/^run-env-sha256 .*/run-env-sha256 $pb/" "$sc/prerun.ok.a" > "$sc/tmp-pa/prerun.ok"
launch_expect "preflight of A, prerun.ok replaced by one for B, run of B" "another run.env" "$sc/run-pb.env" "$pb"
cp "$sc/prerun.ok.a" "$sc/tmp-pa/prerun.ok"
sed -i "s/^head .*/head $(printf '0%.0s' {1..40})/" "$sc/tmp-pa/prerun.ok"
launch_expect "preflight of A, its prerun.ok edited, run of A" "prerun.ok is not the stamp that the preflight wrote" \
  "$sc/run-pa.env" "$pa"
rm -f "$sc/tmp-pa/prerun.ok"
launch_expect "preflight of A, prerun.ok deleted by hand, run of B" "holds files of another launch" "$sc/run-pb.env" "$pb"
# 11.5 the cache must hold exactly the expected modules recorded at pin time.
copy m3
keep=$(grep '^module Evidentc' "$cache/manifest.txt" | head -n 3 | sed 's/^module //')
for f in $(grep '^file ' "$cache/manifest.txt" | sed 's/^file [0-9a-f]*  //' | grep '/build/lib/lean/'); do
  m=$(sed -E 's#^(std/)?\.lake/build/lib/lean/##; s#\.(olean|ilean|trace)(\.hash)?$##; s#/#.#g' <<< "$f")
  grep -qx "$m" <<< "$keep" || rm -f "$sc/m3/$f"
done
find "$sc/m3" -depth -type d -empty -delete
expect "manifest step on a cache with 3 of the expected modules" "expected module not in the cache" \
  python3 -I "$kit/cachekit.py" manifest "$sc/m3" "$co"
{ grep -v '^file ' "$cache/manifest.txt" | grep -v '^module '
  grep '^module Evidentc' "$cache/manifest.txt" | head -n 3
  python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import cachekit as c
for r, h in c.tree_files(sys.argv[2], c.CACHE_DIRS)[0]: print(f"file {h}  {r}")' "$kit" "$sc/m3"; } > "$sc/m3.manifest"
replace "$sc/m3/manifest.txt" cp "$sc/m3.manifest"
[ "$(grep -c '^module ' "$sc/m3/manifest.txt")" -eq 3 ] || { echo "    control setup: not 3 module lines"; fail=1; }
expect "a cache with 3 modules, its manifest listing those 3 (registered as changed)" "expected module not in the cache" \
  "$kit/verify.sh" "$sc/m3" "$co" "$(pin_of "$sc/m3/manifest.txt")"
copy mx
mkdir -p "$sc/mx/.lake/build/lib/lean/Evidentc"
for e in olean ilean trace; do echo x > "$sc/mx/.lake/build/lib/lean/Evidentc/CacheKitExtra.$e"; done
python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import cachekit as c
lines = [l for l in open(sys.argv[3] + "/manifest.txt").read().splitlines() if not l.startswith("file ")]
print("\n".join(lines + [f"file {h}  {r}" for r, h in c.tree_files(sys.argv[2], c.CACHE_DIRS)[0]]))' \
  "$kit" "$sc/mx" "$cache" > "$sc/mx.manifest"
replace "$sc/mx/manifest.txt" cp "$sc/mx.manifest"
expect "a cache with an extra module listed in its manifest" "module in the cache but not expected: Evidentc.CacheKitExtra" \
  "$kit/verify.sh" "$sc/mx" "$co" "$(pin_of "$sc/mx/manifest.txt")"
copy f2m
replace "$sc/f2m/manifest.txt" sed -i 's/^format cache-kit-manifest 3$/format cache-kit-manifest 2/'
expect "a format 2 manifest (no module lines), registered as it is" "format differs" \
  "$kit/verify.sh" "$sc/f2m" "$co" "$(pin_of "$sc/f2m/manifest.txt")"
# 11.6 normalize.sh keeps other programs' counters and Lake's job totals.
printf '[117/118] check a\n' > "$sc/n-a.log"; printf '[116/118] check a\n' > "$sc/n-b.log"
expect "normalize: [117/118] against [116/118] outside a Lake job line" "[117/118] check a" \
  diff <("$kit/normalize.sh" "$sc/n-a.log") <("$kit/normalize.sh" "$sc/n-b.log")
printf 'info: [117/118] check a\n' > "$sc/n-f.log"; printf 'info: [116/118] check a\n' > "$sc/n-g.log"
expect "normalize: [117/118] against [116/118] after a word that is not a Lake icon" "info: [117/118] check a" \
  diff <("$kit/normalize.sh" "$sc/n-f.log") <("$kit/normalize.sh" "$sc/n-g.log")
printf '✔ [3/25] Built A (1ms)\n' > "$sc/n-c.log"; printf '✔ [3/26] Built A (1ms)\n' > "$sc/n-d.log"
expect "normalize: a Lake job total 25 against 26" "[N/25] Built A" \
  diff <("$kit/normalize.sh" "$sc/n-c.log") <("$kit/normalize.sh" "$sc/n-d.log")
printf '✔ [19/25] Built A (5ms)\n' > "$sc/n-e.log"
positive "normalize: Lake job positions and durations only" \
  diff <("$kit/normalize.sh" "$sc/n-c.log") <("$kit/normalize.sh" "$sc/n-e.log")

positive "verify of the unchanged cache and checkout, at the end" "$kit/verify.sh" "$cache" "$co" "$digest"
[ "$(sha256sum < "$cache/manifest.txt" | cut -c1-64)" = "$digest" ] || { echo "the manifest changed"; fail=1; }
if [ "$fail" -eq 0 ]; then echo "selftest: ALL CONTROLS DETECTED"; else echo "selftest: FAILED"; fi
exit "$fail"
