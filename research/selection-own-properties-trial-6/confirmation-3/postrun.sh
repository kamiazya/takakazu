#!/usr/bin/env bash
# After the registered run of the third registration only (CONFIRMATION-3.md, which reuses
# CONFIRMATION.md's "Registration procedure", steps 4 to 6; confirmation-2/postrun.sh with step
# 0 added and with step 0's output among the copies):
#   0. R-cache (registered): confirmation-3/cachecheck.py runlogs on the run's out/: in each of
#      the six mutation steps Lake compiled the mutated Select.lean (not replayed), and in each
#      trial package build the trial modules were compiled and none replayed. It prints
#      `R-cache: HOLDS` only when every check is OK; anything else is `R-cache: DOES NOT HOLD`;
#   1. the SHA-256 of results/<R>.log as run.sh wrote it;
#   2. F (confirmation/FixNeutral.lean), registered: it prints `F: HOLDS` only when all six lines
#      `F PASS F1|F2 <name>` are present; anything else, an early stop included, is
#      `F: DOES NOT HOLD`;
#   3. the K3 analysis (confirmation/lean/K3.lean, tools/bodycmp.py, lean/PlanClosure.lean), not
#      registered as evidence;
#   4. the descriptive comparison of the log's sections with run 2's and run 1's (tools/sections.py);
#   5. copies of every pre-run and post-run attempt into results/<R>-<attempt>-*.txt.
# Each attempt writes to a new directory $TRIAL_TMPDIR/postrun-<UTC time>; nothing earlier is
# deleted. It builds in a scratch worktree of E′ under $TRIAL_TMPDIR, never under .work/, moving
# the build cache from TRIAL_CACHE_HOME there and back (as check.sh does). It stops (exit 3)
# before a build when free disk is under 500 MB.
#
#   LC_ALL=C LEAN_NUM_THREADS=1 TRIAL_CACHE_HOME=/home/user/t6c3/t6c3-cache-Ep-b64ae72 TRIAL_TMPDIR=<abs dir> confirmation-3/postrun.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here"
[ -d "$HOME/.elan/bin" ] && export PATH="$HOME/.elan/bin:$PATH"
export LC_ALL=C LEAN_NUM_THREADS=1
top=$(git rev-parse --show-toplevel)
for v in TRIAL_TMPDIR TRIAL_CACHE_HOME; do
  d=${!v:-}
  case "$d" in /*) ;; *) echo "$v must be an absolute path" >&2; exit 2 ;; esac
  case "$d/" in "$top"/*) echo "$v is inside the checkout" >&2; exit 2 ;; esac
done
TDIR=research/selection-own-properties-trial-6
EP=b64ae728afa2c8b8702df9f1d35c2fee06b2f264
R=$(git rev-parse --short=7 HEAD)
log="results/$R.log"
[ -f "$log" ] || { echo "no $log: run.sh has not written the clean-tree log" >&2; exit 2; }
stamp=$(date -u +%Y%m%dT%H%M%SZ)
out="${TRIAL_TMPDIR:?}/postrun-$stamp"
[ -e "$out" ] && { echo "$out exists" >&2; exit 2; }
mkdir -p "$out"
w="${TRIAL_TMPDIR:?}/postrun-Ep"
t4="$here/.work/reuse/research/realization-offer-trial"
t5="$here/.work/reuse/research/realization-offer-trial-2"

cache_back() { # move the build cache from $w back to TRIAL_CACHE_HOME, then remove $w
  if [ -d "$w/.lake" ]; then
    rm -rf "${TRIAL_CACHE_HOME:?}/.lake" "${TRIAL_CACHE_HOME:?}/std/.lake"
    mv "$w/.lake" "$TRIAL_CACHE_HOME/.lake"
    [ -d "$w/std/.lake" ] && mv "$w/std/.lake" "$TRIAL_CACHE_HOME/std/.lake"
    echo "cache: returned to TRIAL_CACHE_HOME"
  fi
  git worktree remove --force "$w" >/dev/null 2>&1 || rm -rf "${w:?}"
  git worktree prune
}

disk() {
  local free; free=$(df -P -m "$TRIAL_TMPDIR" | awk 'NR==2 {print $4}')
  echo "disk: $free MB free"
  [ "$free" -ge 500 ] || { echo "STOP: free disk under 500 MB (an environment stop: postrun may be re-run)"; return 3; }
}

f_lines() { # the six registered lines of F, and F's summary
  local n f all=1
  for n in P50_T3m_P3a P50_T8_P8c NK1_T4a; do
    for f in F1 F2; do
      if [ -f "$out/fix-neutrality.txt" ] && grep -q "^$f OfferTrial.$n: PASS\|: $f OfferTrial.$n: PASS" "$out/fix-neutrality.txt"; then
        echo "F PASS $f $n"
      else
        echo "F FAIL $f $n (a missing line counts as failing)"; all=0
      fi
    done
  done
  [ "$all" = 1 ] && echo "F: HOLDS" || echo "F: DOES NOT HOLD"
}

r_cache() { # R-cache's summary: every line OK, and at least the six mutation lines
  if [ -f "$out/cache-reuse.txt" ] && ! grep -q '^BAD ' "$out/cache-reuse.txt" \
    && [ "$(grep -c '^OK [LK][0-9]: Lake compiled the mutated' "$out/cache-reuse.txt")" = 6 ]; then
    echo "R-cache: HOLDS"
  else
    echo "R-cache: DOES NOT HOLD"
  fi
}

steps() {
  echo "postrun attempt $stamp, R $(git rev-parse HEAD)"
  echo "== 0. R-cache (registered): the run compiled every mutated Select.lean and every trial package"
  python3 -I confirmation-3/cachecheck.py runlogs out > "$out/cache-reuse.txt" 2>&1
  echo "cachecheck.py runlogs: exit $?"; cat "$out/cache-reuse.txt"
  echo "== 1. the log as run.sh wrote it"
  sha256sum "$log"
  tail -n 1 "$log"
  [ -d "$t5" ] || { echo "STOP: no .work/reuse (the files of trials 4 and 5)"; return 3; }
  echo "== the scratch worktree of E′ and the trial package"
  if [ -e "$w" ]; then echo "a worktree is left from an earlier attempt: returning its cache and removing it"; cache_back; fi
  disk || return 3
  git worktree add --detach "$w" "$EP" >/dev/null 2>&1 || { echo "STOP: cannot create the worktree"; return 3; }
  if [ -d "$TRIAL_CACHE_HOME/.lake" ]; then
    mv "$TRIAL_CACHE_HOME/.lake" "$w/.lake"
    [ -d "$TRIAL_CACHE_HOME/std/.lake" ] && mv "$TRIAL_CACHE_HOME/std/.lake" "$w/std/.lake"
    echo "cache: moved from TRIAL_CACHE_HOME"
  fi
  (cd "$w" && lake build) > "$out/build-Ep.log" 2>&1; local rc=$?; echo "lake build at E′: exit $rc"
  [ "$rc" -eq 0 ] || { tail -n 5 "$out/build-Ep.log"; echo "STOP: E′ does not build here"; return 3; }
  local t="$w/$TDIR"; mkdir -p "$t"
  python3 -I tools/package.py Ep "$t4" "$t5" "$here" "$t" || { echo "STOP: the trial package was not assembled"; return 3; }
  disk || return 3
  (cd "$t" && lake build OfferTrial.T6) > "$out/build-T6.log" 2>&1; rc=$?; echo "lake build OfferTrial.T6: exit $rc"
  echo "== 2. F (registered): confirmation/FixNeutral.lean"
  (cd "$t" && lake env lean "$here/confirmation/FixNeutral.lean") > "$out/fix-neutrality.txt" 2>&1
  echo "FixNeutral.lean: exit $?"; cat "$out/fix-neutrality.txt"
  echo "== 3. the K3 analysis (not confirmation evidence)"
  (cd "$t" && lake env lean "$here/confirmation/lean/K3.lean") > "$out/k3-analysis.txt" 2>&1
  echo "lean/K3.lean: exit $?"
  python3 -I confirmation/tools/bodycmp.py "$w/Evidentc/Realization/Select.lean" confirmation/lean/K3.lean \
    >> "$out/k3-analysis.txt" 2>&1; echo "tools/bodycmp.py: exit $?"
  (cd "$w" && lake env lean "$here/confirmation/lean/PlanClosure.lean") >> "$out/k3-analysis.txt" 2>&1
  echo "lean/PlanClosure.lean: exit $?"
  echo "== 4. the sections, compared with run 2 and run 1 (descriptive)"
  python3 -I confirmation/tools/sections.py results/ad89026.log "$log" > "$out/sections.txt" 2>&1
  echo "against run 2: exit $?"
  python3 -I confirmation/tools/sections.py results/52eec87.log "$log" >> "$out/sections.txt" 2>&1
  echo "against run 1: exit $?"
  cat "$out/sections.txt"
}

redact() { sed -e "s#$here#<trial>#g" -e "s#$top#<clone>#g" -e "s#$w#<postrun-Ep>#g" -e "s#$TRIAL_CACHE_HOME#<cache>#g" \
  -e "s#$TRIAL_TMPDIR#<tmp>#g" -e "s#$HOME#~#g"; }
{ steps; echo "steps: exit $?"; echo "== F"; f_lines; echo "== R-cache"; r_cache; } 2>&1 | redact | tee "$out/postrun.txt"
cache_back 2>&1 | redact | tee -a "$out/postrun.txt"
echo "== 5. copies into results/ (every attempt so far)"
for d in "$TRIAL_TMPDIR"/prerun-* "$TRIAL_TMPDIR"/postrun-2*; do
  [ -d "$d" ] || continue
  for f in "$d"/prerun.txt "$d"/postrun.txt "$d"/fix-neutrality.txt "$d"/k3-analysis.txt "$d"/sections.txt "$d"/cache-reuse.txt; do
    [ -f "$f" ] || continue
    dst="results/$R-$(basename "$d")-$(basename "$f")"
    redact < "$f" > "$dst"; echo "$dst"
  done
done
grep -qx 'F: HOLDS' "$out/postrun.txt" && grep -qx 'R-cache: HOLDS' "$out/postrun.txt"
