#!/usr/bin/env bash
# The review-fix controls of selftest.sh (section 10), run against the kit as committed at 691514a,
# to show that each one passed undetected before the fix. Same inputs as selftest.sh builds.
#
#   old-kit-controls.sh OLDKIT OUTDIR CHECKOUT SCRATCH
#
# OLDKIT is `git archive 691514a research/trial-execution-infrastructure/cache-kit` extracted;
# OUTDIR a pin of CHECKOUT's commit; SCRATCH an empty directory. The use.sh control runs one
# no-op `lake build` in CHECKOUT (the old use.sh does not stop before it) and removes
# CHECKOUT/.lake and CHECKOUT/std/.lake afterwards. For each control the line says UNDETECTED
# when the old tool exited 0, and DETECTED otherwise.
set -uo pipefail
[ $# -eq 4 ] || { echo "usage: old-kit-controls.sh OLDKIT OUTDIR CHECKOUT SCRATCH" >&2; exit 2; }
old=$(cd "$1" && pwd) cache=$(cd "$2" && pwd) co=$(cd "$3" && pwd) sc=$(cd "$4" && pwd)
[ -z "$(ls -A "$sc")" ] || { echo "SCRATCH is not empty" >&2; exit 2; }
trap 'rm -rf "${sc:?}"/* "${co:?}/.lake" "${co:?}/std/.lake" "${co:?}/Evidentc/CacheKitStray.lean" "${co:?}/tests/stray.olean"' EXIT
run() { local n=$1 out rc; shift; out=$("$@" 2>&1); rc=$?
  if [ "$rc" -eq 0 ]; then echo "old kit: $n: UNDETECTED (exit 0)"; else echo "old kit: $n: DETECTED (exit $rc): $(grep -m1 'BAD\|REFUSED' <<< "$out")"; fi; }
copy() { cp -al "$cache" "$sc/$1"; }
replace() { cp "$1" "$1.new" && "${@:2}" "$1.new" && mv -f "$1.new" "$1"; }
flip() { python3 -I -c 'import sys; p=sys.argv[1]; b=bytearray(open(p,"rb").read()); b[len(b)//2]^=1; open(p,"wb").write(b)' "$1"; }
olean=$(grep -m1 '^file .*\.olean$' "$cache/manifest.txt" | sed 's/^file [0-9a-f]*  //')
deep=$(grep -m1 '^file .*\.ilean$' "$cache/manifest.txt" | sed 's/^file [0-9a-f]*  //')
mod=$(sed 's/^file [0-9a-f]*  //' "$cache/manifest.txt" | grep -m1 '^\.lake/build/lib/lean/.*\.trace$' \
  | sed 's#^\.lake/build/lib/lean/##; s#\.trace$##; s#/#.#g')

run "positive: verify of the unchanged cache" "$old/verify.sh" "$cache" "$co"
ln -s "$cache" "$sc/link-cache"; run "OUTDIR is a symbolic link" "$old/verify.sh" "$sc/link-cache" "$co"
for e in .lake std std/.lake manifest.txt; do
  n=l-${e//[\/.]/_}; copy "$n"; rm -rf "${sc:?}/$n/$e"; ln -s "$cache/$e" "$sc/$n/$e"
  run "$e is a symbolic link" "$old/verify.sh" "$sc/$n" "$co"
done
copy l-deep; rm -f "$sc/l-deep/$deep"; ln -s "$cache/$deep" "$sc/l-deep/$deep"
run "a symbolic link deep in .lake (detected before the fix too)" "$old/verify.sh" "$sc/l-deep" "$co"
run "pin's manifest step on a cache whose .lake is a link" python3 -I "$old/cachekit.py" manifest "$sc/l-_lake" "$co"
copy t1; replace "$sc/t1/$olean" flip
python3 -I "$old/cachekit.py" manifest "$sc/t1" "$co" > "$sc/t1.manifest" && replace "$sc/t1/manifest.txt" cp "$sc/t1.manifest"
run "tampered cache with a consistent regenerated manifest" "$old/verify.sh" "$sc/t1" "$co"
mkdir -p "$sc/fakebin"
cat > "$sc/fakebin/cp" <<FAKE
#!/usr/bin/env bash
/usr/bin/cp "\$@" || exit
[ -f "$co/$olean" ] && [ ! -e "$sc/flipped" ] && touch "$sc/flipped" && python3 -I -c 'import sys; p=sys.argv[1]; b=bytearray(open(p,"rb").read()); b[len(b)//2]^=1; open(p,"wb").write(b)' "$co/$olean"
exit 0
FAKE
chmod +x "$sc/fakebin/cp"
while pgrep -f '[l]ake|[l]ean' > /dev/null; do sleep 60; done
run "use.sh: the cache changes between verify and copy" env PATH="$sc/fakebin:$PATH" "$old/use.sh" "$cache" "$co" "$sc/use-swap.log"
echo "    (old use.sh ran lake build: $([ -e "$sc/use-swap.log" ] && tail -n 1 "$sc/use-swap.log" || echo no))"
rm -rf "${co:?}/.lake" "${co:?}/std/.lake"
: > "$sc/empty.log"
printf 'hello\n⚠ [1/2] Replayed %s\n' "$mod" > "$sc/nosection.log"
printf '✖ [1/2] Building Unpinned.Module\nSome required targets logged failures:\n- Unpinned.Module\nerror: build failed\n' > "$sc/failed.log"
printf 'Build completed successfully (2 jobs).\n✔ [1/2] Built Unpinned.Module (1s)\n' > "$sc/tail.log"
for l in empty nosection failed tail; do
  run "runcheck: $l log" python3 -I "$old/cachekit.py" runcheck "$cache" "$co" "$sc/$l.log"
  run "logcheck: $l log" python3 -I "$old/cachekit.py" logcheck "$cache" "$sc/$l.log"
done
copy f1; rm -f "$sc/f1/build.log"; mkdir "$sc/f1/build.log"; run "build.log is a directory" "$old/verify.sh" "$sc/f1" "$co"
copy f2; rm -f "$sc/f2/pin.log"; ln -s "$cache/pin.log" "$sc/f2/pin.log"; run "pin.log is a symbolic link" "$old/verify.sh" "$sc/f2" "$co"
echo 'def cacheKitStray : Nat := 0' > "$co/Evidentc/CacheKitStray.lean"
run "an untracked .lean in the checkout" "$old/verify.sh" "$cache" "$co"
rm -f "$co/Evidentc/CacheKitStray.lean"
echo x > "$co/tests/stray.olean"; run "an untracked .olean in the checkout" "$old/verify.sh" "$cache" "$co"
rm -f "$co/tests/stray.olean"
