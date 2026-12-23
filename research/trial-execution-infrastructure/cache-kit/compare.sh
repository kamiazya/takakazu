#!/usr/bin/env bash
# Before/after comparison of the kit against one requirement: the pinned commit as built and
# checked by tests/library/check.sh (records/COMPARISON.md).
#
#   compare.sh REPO COMMIT ROOT CACHE MANIFEST_SHA256 OUT
#
# REPO is the git repository, COMMIT the pinned commit, ROOT the checkout root that CACHE was
# pinned for (it must not exist: each configuration makes a fresh `git worktree add --detach`
# there and removes it at the end), CACHE pin.sh's OUTDIR, MANIFEST_SHA256 the registered SHA-256
# of CACHE/manifest.txt (passed to launch-guard.sh, use.sh and runcheck), OUT an empty directory.
#
# Before: worktree, `lake build` (cold, no cache), check.sh, then the two controls.
# After:  worktree, launch-guard.sh -- use.sh (verify, copy, verify the copy, no-op build under
#         launch-guard's `env -i`, log check), check.sh (in compare.sh's environment, not under
#         `env -i`), then the two controls, each preceded by launch-guard.sh -- use.sh on a fresh
#         copy of the cache. Every use.sh here is given --no-replay: the kernel replay of all
#         pinned modules takes about two hours (estimated from single-module runs), so it is measured on its
#         own (records/COMPARISON.md, "Kernel replay").
# Controls (each run with check.sh, which must fail; the source is reverted afterwards):
#   axiom:     a theorem that uses a new `axiom`, appended to Evidentc/Outcomes/Execution/Lang.lean;
#   statement: Evidentc.Outcomes.Execution.not_terminates_of_diverges (Props.lean) restated as
#              `True`, so its axioms and the committed shard differ.
# In After, `cachekit.py runcheck` must hold on each control's log: the changed module and its
# importers were compiled (not Replayed), and no other pinned module.
# Every phase waits for the build lock (no process matching '[l]ake|[l]ean'; 60 s polls, 90 min) and
# is measured by measure.py. The summary is OUT/phases.tsv.
set -uo pipefail
kit=$(cd "$(dirname "$0")" && pwd)
die() { echo "compare: STOP: $*" >&2; exit 2; }
[ $# -eq 6 ] || die "usage: compare.sh REPO COMMIT ROOT CACHE MANIFEST_SHA256 OUT"
repo=$1 commit=$2 root=$3 cache=$4 digest=$5 out=$6
[ -e "$root" ] && die "$root exists"
[ -d "$out" ] && [ -z "$(ls -A "$out")" ] || die "OUT must be an empty directory"
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 RUSTUP_TOOLCHAIN=1.97.1
T0=$(date +%s)
lock() {
  local i
  for i in $(seq 0 90); do
    pgrep -f '[l]ake|[l]ean' > /dev/null || return 0
    sleep 60
  done
  die "the build lock was held for 90 min"
}
phase() { # CONFIG NAME CWD -- COMMAND...
  local c=$1 n=$2 d=$3; shift 4
  lock
  python3 -I "$kit/measure.py" "$c/$n" "$out/$c-$n.log" "$d" -- "$@" | tee -a "$out/phases.tsv"
  return "${PIPESTATUS[0]}"
}
disk() { echo -e "$1\t$(du -sm "$root/.lake" 2>/dev/null | cut -f1)\t$(du -sm "$root/std/.lake" 2>/dev/null | cut -f1)\t$(df -BM --output=avail / | tail -1 | tr -d ' ')" >> "$out/disk.tsv"; }
lang=Evidentc/Outcomes/Execution/Lang.lean
props=Evidentc/Outcomes/Execution/Props.lean
edit_axiom() {
  printf '\nnamespace CacheKitControl\n\naxiom cacheKitExtra : 1 = 2\n\ntheorem cacheKitUsesExtra : (1 : Nat) = 2 := cacheKitExtra\n\nend CacheKitControl\n' >> "$root/$lang"
}
edit_statement() {
  python3 -I - "$root/$props" <<'EOF'
import sys
p = sys.argv[1]
s = open(p, encoding="utf-8").read()
old = """theorem not_terminates_of_diverges {p : Program} {pre : Input → Prop} {inp : Input}
    (hp : pre inp) (h : Diverges p inp) : ¬ Terminates p pre := by
  intro ht
  obtain ⟨n, hn⟩ := ht inp hp
  exact hn (h n)
"""
assert s.count(old) == 1, "the theorem's text was not found"
open(p, "w", encoding="utf-8").write(s.replace(old, "theorem not_terminates_of_diverges : True := trivial\n"))
EOF
}
revert() { git -C "$root" checkout -q -- "$lang" "$props" && [ -z "$(git -C "$root" status --porcelain)" ] || die "revert failed"; }
control() { # CONFIG NAME EDIT
  "$3" || die "the $2 edit failed"
  git -C "$root" diff --stat | tail -n 1 > "$out/$1-control-$2.diff.txt"
  git -C "$root" diff >> "$out/$1-control-$2.diff.txt"
  phase "$1" "control-$2" "$root" -- bash tests/library/check.sh
  local rc=$?
  if [ "$rc" -ne 0 ]; then echo -e "$1/control-$2\tDETECTED\tcheck.sh exit $rc" >> "$out/controls.tsv"
  else echo -e "$1/control-$2\tNOT DETECTED\tcheck.sh exit 0" >> "$out/controls.tsv"; fi
  if [ "$1" = after ]; then
    python3 -I "$kit/cachekit.py" runcheck "$cache" "$digest" "$root" "$out/$1-control-$2.log" > "$out/$1-control-$2.runcheck.txt"
    echo -e "$1/control-$2/runcheck\t$([ $? -eq 0 ] && echo HOLDS || echo FAILS)\t$(head -n 1 "$out/$1-control-$2.runcheck.txt")" >> "$out/controls.tsv"
  else
    echo -e "$1/control-$2/compiled\t$(grep -cE '\] (Built|Building) ' "$out/$1-control-$2.log") Built/Building lines\t$(grep -oE '\] (Built|Building|Replayed) Evidentc\.Outcomes\.Execution\.(Lang|Props)\b' "$out/$1-control-$2.log" | tr '\n' ' ')" >> "$out/controls.tsv"
  fi
  revert
}
echo -e "phase\texit\twall_s\tuser_s\tsys_s\tpeak_rss_mib\tbuilt\treplayed" > "$out/phases.tsv"
echo -e "when\troot_lake_mb\tstd_lake_mb\tfree_mb" > "$out/disk.tsv"
disk start

# --- Before: no cache -------------------------------------------------------------------------
phase before setup "$repo" -- git -C "$repo" worktree add -q --detach "$root" "$commit" || die "worktree"
phase before build "$root" -- lake build || die "the cold build failed"
phase before check "$root" -- bash tests/library/check.sh; echo "$?" > "$out/before-check.exit"
disk before-after-check
control before axiom edit_axiom
control before statement edit_statement
disk before-end
rm -rf "${root:?}/.lake" "${root:?}/std/.lake"
git -C "$repo" worktree remove --force "$root" || die "cannot remove the before worktree"

# --- After: the pinned cache ------------------------------------------------------------------
phase after setup "$repo" -- git -C "$repo" worktree add -q --detach "$root" "$commit" || die "worktree"
phase after guard-use "$root" -- env CACHE_DIR="$cache" CACHE_MANIFEST_SHA256="$digest" CHECKOUT="$root" \
  PKG_DIR=research/t7pkg "$kit/launch-guard.sh" -- "$kit/use.sh" --no-replay "$cache" "$root" "$digest" "$out/after-use-lake.log" \
  || die "launch-guard or use.sh refused"
phase after check "$root" -- bash tests/library/check.sh; echo "$?" > "$out/after-check.exit"
disk after-after-check
for c in axiom statement; do
  phase after "reuse-before-$c" "$root" -- env CACHE_DIR="$cache" CACHE_MANIFEST_SHA256="$digest" CHECKOUT="$root" \
    PKG_DIR=research/t7pkg "$kit/launch-guard.sh" -- "$kit/use.sh" --no-replay "$cache" "$root" "$digest" \
    "$out/after-use-before-$c-lake.log" \
    || die "use.sh refused before the $c control"
  control after "$c" "edit_$c"
done
disk after-end
rm -rf "${root:?}/.lake" "${root:?}/std/.lake"
git -C "$repo" worktree remove --force "$root" || die "cannot remove the after worktree"
disk end
for n in check control-axiom control-statement; do
  diff "$out/before-$n.log" "$out/after-$n.log" > "$out/diff-raw-$n.txt"
  diff <("$kit/normalize.sh" "$out/before-$n.log") <("$kit/normalize.sh" "$out/after-$n.log") > "$out/diff-normalized-$n.txt"
  echo -e "$n\traw diff $(wc -l < "$out/diff-raw-$n.txt") lines\tnormalized diff $(wc -l < "$out/diff-normalized-$n.txt") lines" >> "$out/diffs.tsv"
done
echo -e "comparison total wall\t$(( $(date +%s) - T0 )) s" | tee "$out/total.txt"
