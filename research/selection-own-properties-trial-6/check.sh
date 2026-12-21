#!/usr/bin/env bash
# The checks of trial 6 (PREREGISTRATION.md), one step at a time. Trial 5's check.sh, with the
# steps of trial 6.
#
# Usage (from a full clone, at the trial commit):
#   LEAN_NUM_THREADS=1 TRIAL_CACHE_HOME=<dir> [TRIAL_TMPDIR=<dir>] ./check.sh <step>
# Steps, in the order of run.sh:
#   integrity            the registration, the specification's blob, the reused files of trials
#                        4 and 5, the pinned commits, E′ on the remote branch, the blob table, R1,
#                        the text check of P1b′, the identity check of the wrappers
#   tool-e-selftest      tool E's self-test on main and main with the scratch change
#   classifier-selftest  the classifier's self-test, (i) to (v)
#   es-selftest          ES on the L6 section of trial 5's run-2 log
#   mutate-selftest      each of M6, M7, M8, K1, K2, K3 applies once to a copy of E′'s Select.lean
#   comb main            tool E at main, P41(i) at main, the twins' records at main
#   comb Ep              E′: build, library check, shards, imports, tool E, trial package, guards
#                        and twins, P2 to P10, P40, P41, P50, B1, B2, D, W, the negation,
#                        selectivity, StmtEq, soundness, COR and NCOR theorems; IS, SC, DP
#   p2c                  P2(c): the twins' records at main and E′
#   p41                  P41(ii) (descriptive): the printed forms at main and E′
#   p1                   P1′: tool E between main and E′ (the classifier)
#   p1b                  P1b′: tool E between E and E′
#   mutation <k>         L6, L7, L8, K1, K2, K3 in a scratch worktree of E′
#   extra-axiom          an axiom and a theorem using it, appended to Select at E′
#   pairs                the counting rule on every pair; the table "Correspondence"
#   cache-return         move the build cache back to TRIAL_CACHE_HOME
#
# Worktrees are .work/<name> (ignored), outputs out/<name>/ (ignored); the files of trials 4 and 5
# are taken from 92b53fd into .work/reuse/ (ignored). The build cache (.lake and std/.lake) moves
# with the worktree being built (trial 4's scheme). One build at a time. Each check prints
# `PASS <what>`, `FAIL <what>` or `INCOMPLETE <what>`; the script exits 0 when it ran to the end
# (a FAIL is a result), 1 when it could not run, 3 when free disk is under 350 MB before a build
# (the run stops).
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
[ -d "$HOME/.elan/bin" ] && export PATH="$HOME/.elan/bin:$PATH"
export LC_ALL=C LEAN_NUM_THREADS=1
[ -n "${TRIAL_TMPDIR:-}" ] && { mkdir -p "$TRIAL_TMPDIR"; export TMPDIR="$TRIAL_TMPDIR"; }
mkdir -p out/status .work

die() { echo "ERROR: $*" >&2; exit 1; }
pass() { echo "PASS $*"; }
fail() { echo "FAIL $*"; }
incomplete() { echo "INCOMPLETE $*"; }
status() { echo "$2" > "out/status/$1"; }

declare -A PINNED=(
  [main]=e810e5fdea59cacabd15fd3dce3c9fbca098f7b6
  [E]=eb2b02f8156515ef665b7b2bde70d38dd0d526eb
  [Ep]=b64ae728afa2c8b8702df9f1d35c2fee06b2f264
  [REG]=d6403347e396090ccfd7bb992151797efe19bcaf
  [T5]=92b53fdcba4c94e97e37fae30015d37b948e66c5
  [T5PREREG]=d4950261401d14675335b93e8b84001152a289ce
  [T4PREREG]=5511130e6a4169244aadc24919516f8c227b21dd
)
BRANCH=claude/select-own-properties
TDIR=research/selection-own-properties-trial-6
R=Evidentc/Realization
top=$(git rev-parse --show-toplevel)
DIFF=(git -C "$top" -c core.quotePath=false diff --no-color --no-ext-diff --src-prefix=a/ --dst-prefix=b/ -U3)
reuse="$here/.work/reuse"
t4="$reuse/research/realization-offer-trial"
t5="$reuse/research/realization-offer-trial-2"
HUNKS="expected/hunks-E-E′.diff"
SPEC_BLOB=8e65d9a943ae1f61461129b7ef51e5ef6186456e

# The files of trials 4 and 5, from the commit the preregistration names (Reuse).
if [ ! -d "$t5" ]; then
  mkdir -p "$reuse"
  git -C "$top" archive "${PINNED[T5]}" research/realization-offer-trial research/realization-offer-trial-2 \
    | tar -x -C "$reuse" || die "cannot extract the files of trials 4 and 5 from ${PINNED[T5]}"
fi

# --- The build cache and the worktrees (as trial 5's check.sh) ---------------------------------

cache_state=.work/cache-at
cache_to() {
  local dst=$1 src
  src=$(cat "$cache_state" 2>/dev/null || echo "${TRIAL_CACHE_HOME:-}")
  [ -n "$src" ] || { echo "cache: no TRIAL_CACHE_HOME; building without a cache"; return 0; }
  [ "$src" = "$dst" ] && return 0
  if [ -d "$src/.lake" ]; then
    rm -rf "${dst:?}/.lake" "${dst:?}/std/.lake"
    mv "$src/.lake" "$dst/.lake"
    [ -d "$src/std/.lake" ] && mv "$src/std/.lake" "$dst/std/.lake"
  fi
  echo "$dst" > "$cache_state"
  echo "cache: moved from $src to $dst"
}

cache_return() {
  local src home=${TRIAL_CACHE_HOME:-}
  src=$(cat "$cache_state" 2>/dev/null || true)
  [ -n "$home" ] && [ -n "$src" ] || { echo "cache: nothing to return"; return 0; }
  if [ "$src" != "$home" ] && [ -d "$src/.lake" ]; then
    rm -rf "${home:?}/.lake" "${home:?}/std/.lake"
    mv "$src/.lake" "$home/.lake"
    [ -d "$src/std/.lake" ] && mv "$src/std/.lake" "$home/std/.lake"
  fi
  echo "$home" > "$cache_state"
  echo "cache: returned to $home"
}

wt_add() { # name sha
  local w=.work/$1
  if [ ! -d "$w" ]; then
    git worktree add --detach "$w" "$2" >/dev/null 2>&1 || die "cannot create the worktree $w at $2"
  fi
  [ "$(git -C "$w" rev-parse HEAD)" = "$2" ] || die "$w is not at $2"
  cache_to "$here/$w" >&2
  echo "$here/$w"
}

wt_remove() {
  local w=.work/$1
  [ -d "$w" ] || return 0
  if [ "$(cat "$cache_state" 2>/dev/null)" = "$here/$w" ]; then
    [ -n "${TRIAL_CACHE_HOME:-}" ] && cache_return
  fi
  git worktree remove --force "$w" >/dev/null 2>&1 || rm -rf "${w:?}"
  git worktree prune
}

# Free disk; the run stops before a build when it is under 350 MB (Resources).
disk() {
  local free
  free=$(df -m / | awk 'NR==2 {print $4}')
  echo "disk: $free MB free"
  if [ "$free" -lt 350 ]; then
    echo "STOP: free disk is under 350 MB before a build (Resources); the run stops here"
    exit 3
  fi
}

toole() { # worktree out modules...: tool E, used by path, unchanged
  local w=$1 out=$2; shift 2
  (cd "$w" && lake env lean --run "$t4/oracle/stmtdiff/StmtDiff.lean" "$@") > "$out" 2> "$out.err"
  local rc=$?
  if [ "$rc" -eq 0 ]; then echo "tool E on $*: $(wc -l < "$out") lines, sha256 $(sha256sum "$out" | cut -d' ' -f1)"
  else cat "$out.err"; incomplete "tool E on $* in $w (exit $rc)"; fi
  return "$rc"
}

# --- Integrity -------------------------------------------------------------------------------

integrity() {
  echo "commit: $(git rev-parse HEAD)"
  # run.sh's own log under results/ is left out.
  if [ -n "$(git status --porcelain | grep -v " $TDIR/results/")" ]; then echo "working tree: NOT clean (git status --porcelain is not empty)"
  else echo "working tree: clean"; fi
  lean --version; lake --version; python3 -I --version
  local ok other
  echo "== the registered files since ${PINNED[REG]} (descriptive; amendments are listed here)"
  git diff --stat "${PINNED[REG]}" -- PREREGISTRATION.md ANALYSIS.md amendment-0/ OfferTrial/T6Spec.lean "$HUNKS"
  echo "(end of the list)"
  echo "== the specification's blob (OfferTrial/T6Spec.lean)"
  local b1 b2
  b1=$(git rev-parse -q --verify "HEAD:$TDIR/OfferTrial/T6Spec.lean" || echo absent)
  b2=$(git hash-object OfferTrial/T6Spec.lean)
  echo "T6Spec.lean: committed $b1, working tree $b2, pinned $SPEC_BLOB"
  if [ "$b1" = "$SPEC_BLOB" ] && [ "$b2" = "$SPEC_BLOB" ]; then pass "the specification has its pinned blob"; status t6spec_blob pass
  else fail "the specification's blob differs (every row that uses profileSpec is incomplete)"; status t6spec_blob fail; fi
  echo "== the pinned commits"
  ok=1
  for c in main E Ep REG T5 T5PREREG T4PREREG; do
    if [ "$(git rev-parse -q --verify "${PINNED[$c]}^{commit}" 2>/dev/null)" = "${PINNED[$c]}" ]; then echo "$c ${PINNED[$c]} present"
    else echo "$c ${PINNED[$c]} MISSING"; ok=0; fi
  done
  [ "$(git rev-parse "${PINNED[Ep]}^")" = "${PINNED[E]}" ] || { echo "the parent of E′ is not E"; ok=0; }
  [ "$ok" = 1 ] && pass "every pinned commit is present, and E′'s parent is E" || fail "a pinned commit is missing (its rows are incomplete)"
  echo "== integrity row: E′ is still on the remote branch $BRANCH"
  local remote
  remote=$(git ls-remote origin "refs/heads/$BRANCH" 2>/dev/null | cut -f1)
  echo "git ls-remote origin refs/heads/$BRANCH: ${remote:-<nothing>}"
  if [ -n "$remote" ] && ! git cat-file -e "$remote^{commit}" 2>/dev/null; then
    git fetch -q origin "refs/heads/$BRANCH" 2>/dev/null || true
  fi
  if [ -n "$remote" ] && git merge-base --is-ancestor "${PINNED[Ep]}" "$remote" 2>/dev/null; then
    pass "E′ is the remote branch's commit or an ancestor of it"; status ep_remote pass
  else
    incomplete "E′ is not shown on the remote branch (every row that rests on E′ is incomplete)"; status ep_remote incomplete
  fi
  echo "== the reused files of trials 4 and 5 (${PINNED[T5]})"
  ok=1
  git -C "$top" diff --quiet "${PINNED[T5PREREG]}" "${PINNED[T5]}" -- research/realization-offer-trial/ \
    || { echo "trial 4's directory differs between ${PINNED[T5PREREG]} and ${PINNED[T5]}"; ok=0; }
  git -C "$top" diff --quiet "${PINNED[T4PREREG]}" "${PINNED[T5]}" -- research/realization-offer-trial/oracle/ \
    || { echo "tool E differs from trial 4's preregistration commit"; ok=0; }
  [ "$(sha256sum "$t4/oracle/SHA256SUMS" | cut -d' ' -f1)" = 71f66b1517a0bf5b5bf3d8ca7171dd6f0454e929837af45d75dd11ba7a71dc56 ] || ok=0
  (cd "$t4/oracle" && sha256sum -c - <<'SUMS'
02a5566a13e5cebae516243d55024b81dddf4322fcf9a10081c36b48b412777f  stmtdiff/StmtDiff.lean
b490eb93c89f1e71b5be4ed79729d8b80939b77ee2c27ce59130198bd4128383  stmtdiff/selftest.sh
671797c49eadee23afa7bee2927c473b051b3271883ae6b0fd5c4ec03d1b7ab9  stmtdiff/README.md
SUMS
  ) || ok=0
  [ "$(sha256sum "$t5/expected/stmtdiff_selftest.diff" | cut -d' ' -f1)" = c3327b81d95a3d77444b51c2889c481d27f09fc3c9cb1829d3ac387fef15adb9 ] \
    || { echo "trial 5's expected/stmtdiff_selftest.diff differs"; ok=0; }
  cmp -s tools/classify.py "$t5/tools/classify.py" || { echo "tools/classify.py is not trial 5's"; ok=0; }
  cmp -s expected/P1-generated.txt "$t5/expected/P1-generated.txt" || { echo "expected/P1-generated.txt is not trial 5's"; ok=0; }
  for f in Base Twins Fixture S; do
    [ "$(git -C "$top" rev-parse "${PINNED[T5PREREG]}:research/realization-offer-trial/OfferTrial/$f.lean")" = \
      "$(git -C "$top" rev-parse "${PINNED[T5]}:research/realization-offer-trial/OfferTrial/$f.lean")" ] \
      || { echo "trial 4's $f.lean differs since ${PINNED[T5PREREG]}"; ok=0; }
  done
  if [ "$ok" = 1 ]; then pass "tool E, the classifier and trial 4's modules are the reused ones"; status reuse pass
  else fail "a reused file differs (tool E's rows, P1′ and P1b′ are incomplete)"; status reuse fail; fi
  echo "== a copy of StmtDiff.lean with one byte changed fails the hash check"
  python3 -I -c 'import sys; b=bytearray(open(sys.argv[1],"rb").read()); b[100]^=1; open(sys.argv[2],"wb").write(bytes(b))' \
    "$t4/oracle/stmtdiff/StmtDiff.lean" out/stmtdiff_changed.lean
  [ "$(sha256sum out/stmtdiff_changed.lean | cut -d' ' -f1)" != 02a5566a13e5cebae516243d55024b81dddf4322fcf9a10081c36b48b412777f ] \
    && pass "changed tool E copy fails the hash check" || fail "changed tool E copy passes the hash check"
  rm -f out/stmtdiff_changed.lean
  echo "== the blob table (main, E, E′)"
  ok=1
  while read -r f row; do
    read -r -a cells <<< "$row"
    local i=0
    for c in main E Ep; do
      local want=${cells[$i]} got
      got=$(git rev-parse -q --verify "${PINNED[$c]}:$R/$f" 2>/dev/null || echo "—")
      if [ "$want" = "—" ]; then [ "$got" = "—" ] || { echo "$c $f: $got, expected absent"; ok=0; }
      else case "$got" in "$want"*) ;; *) echo "$c $f: $got, expected $want"; ok=0 ;; esac; fi
      i=$((i + 1))
    done
    echo "$f: ${cells[*]}"
  done <<'TABLE'
Select.lean ec2f2b94debb eef01c020130270207bcb00c6cea703484f4af9f aac7d40736077505544d78e54fdfa58970e12d9c
SelectControls.lean a698571d16d7 1feca24f7ec2e26beabf265ed1c664eec2dbad0e 1feca24f7ec2e26beabf265ed1c664eec2dbad0e
Offer.lean — 65cb679ae7a5 65cb679ae7a5
OfferExamples.lean — 2d35b4cbeb8e 2d35b4cbeb8e
TABLE
  [ "$(git rev-parse "${PINNED[Ep]}:tests/library/axioms/Evidentc.Realization.Select.txt")" = 2fc628e6695730e0faca5299f96be1aa75bbc6a4 ] \
    || { echo "the shard of Select at E′ is not the one of Amendment 0"; ok=0; }
  [ "$(git diff --name-only "${PINNED[E]}" "${PINNED[Ep]}" | tr '\n' ' ')" = "$R/Select.lean tests/library/axioms/Evidentc.Realization.Select.txt " ] \
    || { echo "E′ changes other files than Select.lean and its shard"; ok=0; }
  [ "$ok" = 1 ] && { pass "the blob table"; status blobs pass; } || { fail "a blob differs (its rows are incomplete)"; status blobs fail; }
  echo "== R1: the reused blobs at main, E and E′; lean-toolchain"
  ok=1
  while read -r path blob; do
    for c in main E Ep; do
      got=$(git rev-parse "${PINNED[$c]}:$path")
      case "$got" in "$blob"*) ;; *) echo "$c $path $got, expected $blob"; ok=0 ;; esac
    done
    echo "$path $blob at main E E′"
  done <<'BLOBS'
Evidentc/Realization/Plan.lean a418474b667c
Evidentc/Realization/Examples.lean 35389fd742cc
Evidentc/Realization/Negative.lean a9c191573793
Evidentc/Backend/Count.lean f73e04f72bd9
std/Evident/Computation/Quality.lean 5923a7e798ec
std/Evident/Computation/Realization.lean 75afe0243beb
std/Evident/Verification/Assurance.lean 00c1a8a98b82
lake-manifest.json d84184521a0e
std/lake-manifest.json fb0bf700f7a0
tests/library/check.sh 961fa2bb53cc
scripts/check-axioms.py 1bea7d6e2640
BLOBS
  for c in main E Ep; do
    [ "$(git show "${PINNED[$c]}:lean-toolchain")" = "leanprover/lean4:v4.36.0" ] || { echo "$c lean-toolchain differs"; ok=0; }
  done
  [ "$ok" = 1 ] && { pass "R1"; status r1 pass; } || { fail "R1 (S incomplete)"; status r1 fail; }
  echo "== P1b′ text check: git diff E E′ equals $HUNKS"
  if "${DIFF[@]}" "${PINNED[E]}" "${PINNED[Ep]}" | cmp -s - "$HUNKS"; then
    pass "P1b′ (text): git diff E..E′ equals $HUNKS"
  else
    "${DIFF[@]}" "${PINNED[E]}" "${PINNED[Ep]}" | diff "$HUNKS" - | head -n 20
    fail "P1b′ (text): git diff E..E′ differs from $HUNKS"
  fi
  echo "== the unfoldings of Candidate.profile and Candidate.facts at E′ (descriptive)"
  git show "${PINNED[Ep]}:$R/Select.lean" | grep -n -E '(unfold|delta|simp)[^-]*Candidate\.(profile|facts)' || echo "none"
  echo "== the identity check of the wrappers"
  python3 -I tools/identity.py "$t5/OfferTrial/T5S.lean" OfferTrial/T6.lean | tee out/identity.txt
  [ "${PIPESTATUS[0]}" -eq 0 ] && status identity pass || status identity fail
  echo "== files changed since the registration outside this directory (descriptive)"
  other=$(git diff --name-only "${PINNED[REG]}" -- "$top" | grep -v "^$TDIR/" || true)
  echo "${other:-none}"
}

# --- Instrument self-tests -------------------------------------------------------------------

tool_e_selftest() {
  # As trial 5: ENV_A holds the build cache; ENV_B gets a copy of ENV_A's root build and a link
  # to its std build; the copy is made under TRIAL_TMPDIR when it is set and deleted at the end.
  local a b copy
  disk
  a=$(wt_add main "${PINNED[main]}" | tail -n 1)
  (cd "$a" && lake build Evidentc.Realization.Select) > out/selftest-main-build.log 2>&1 \
    || { tail out/selftest-main-build.log; incomplete "tool E self-test: main does not build"; status toole incomplete; return 0; }
  b="$here/.work/main-scratch"
  git worktree add --detach "$b" "${PINNED[main]}" >/dev/null 2>&1 || die "cannot create $b"
  disk
  if [ -n "${TRIAL_TMPDIR:-}" ]; then
    copy="$TRIAL_TMPDIR/selftest-root-lake"; rm -rf "${copy:?}"
    cp -a "$a/.lake" "$copy"; ln -s "$copy" "$b/.lake"
  else
    copy="$b/.lake"; cp -a "$a/.lake" "$copy"
  fi
  ln -s "$a/std/.lake" "$b/std/.lake"
  disk
  local f="$b/$R/Select.lean"
  sed -i 's/^    (ks : List Candidate) : (selectWith p q ks).profile = some p := by$/    (ks : List Candidate) : some p = (selectWith p q ks).profile := by/' "$f"
  git -C "$b" diff
  git -C "$b" diff --quiet && incomplete "tool E self-test: the scratch change did not apply"
  touch "$here/.work/selftest-marker"
  (cd "$b" && lake build Evidentc.Realization.Select) > out/selftest-scratch-build.log 2>&1 \
    || { tail out/selftest-scratch-build.log; incomplete "tool E self-test: the scratch change does not build"; }
  local changed
  changed=$(find "$a/.lake" "$a/std/.lake/" -newer "$here/.work/selftest-marker" -type f | wc -l)
  echo "files of ENV_A's build changed by ENV_B's build: $changed"
  if bash "$t4/oracle/stmtdiff/selftest.sh" "$a" "$b" "$t5/expected/stmtdiff_selftest.diff" Evidentc.Realization.Select; then
    pass "tool E self-test"; status toole pass
  else
    fail "tool E self-test (no tool E output of this trial is used: P1′ and P1b′ incomplete; pairs incomplete)"; status toole fail
  fi
  rm -rf "${copy:?}" "$b/.lake" "$b/std/.lake" "$here/.work/selftest-marker"
  git worktree remove --force "$b" >/dev/null 2>&1 || rm -rf "${b:?}"
  git worktree prune
  wt_remove main
  disk
}

classifier_selftest() {
  if python3 -I tools/classify.py selftest; then pass "classifier self-test"; status classifier pass
  else fail "classifier self-test (P1′ incomplete; pairs incomplete)"; status classifier fail; fi
}

es_selftest() {
  # ES on the L6 section of trial 5's run-2 log, against E's Select.lean with M6 applied (the
  # tree that log was built from; M6 changes one line, so the line numbers are E's).
  local o=out/es-selftest root
  rm -rf "${o:?}"; mkdir -p "$o"
  root="$o/root"; mkdir -p "$root/$R"
  git show "${PINNED[E]}:$R/Select.lean" > "$root/$R/Select.lean"
  python3 -I tools/mutate.py M6 "$root" || { incomplete "ES self-test: M6 does not apply to E's Select.lean"; status es fail; return 0; }
  awk '/^### check.sh mutation L6/ {on=1; next} /^### check.sh mutation L7/ {on=0} on' \
    "$t5/results/5dfdbac+worktree.log" > "$o/L6-section.log"
  echo "the L6 section: $(wc -l < "$o/L6-section.log") lines, sha256 $(sha256sum "$o/L6-section.log" | cut -d' ' -f1)"
  python3 -I tools/errset.py "$o/L6-section.log" "$root" --names > "$o/names.txt"
  cat "$o/names.txt"
  if cmp -s "$o/names.txt" expected/es_selftest.txt; then pass "ES self-test: exactly the four expected names"; status es pass
  else diff expected/es_selftest.txt "$o/names.txt"; fail "ES self-test (ES unfit: its pairs are incomplete)"; status es fail; fi
}

mutate_selftest() {
  local o=out/mutate-selftest ok=1 m d
  rm -rf "${o:?}"; mkdir -p "$o"
  git show "${PINNED[Ep]}:$R/Select.lean" > "$o/Select.orig.lean"
  for m in M6 M7 M8 K1 K2 K3; do
    d="$o/$m"; mkdir -p "$d/$R"; cp "$o/Select.orig.lean" "$d/$R/Select.lean"
    if ! python3 -I tools/mutate.py "$m" "$d"; then echo "$m: does not apply once"; ok=0; continue; fi
    if python3 -I - "$o/Select.orig.lean" "$d/$R/Select.lean" <<'PY'
import sys
a = open(sys.argv[1], encoding="utf-8").read().split("\n")
b = open(sys.argv[2], encoding="utf-8").read().split("\n")
body = "  c.own ++ p.map (retarget c.subject)"
diff = [i for i in range(min(len(a), len(b))) if a[i] != b[i]]
ok = len(a) == len(b) and len(diff) == 1 and a[diff[0]] == body
print(f"  {len(diff)} line(s) differ: " + "; ".join(f"line {i + 1}: {a[i]!r} -> {b[i]!r}" for i in diff))
sys.exit(0 if ok else 1)
PY
    then echo "$m: applies once; every other line is byte-equal"
    else echo "$m: changes more than the body line of Candidate.profile"; ok=0; fi
  done
  [ "$ok" = 1 ] && { pass "mutate.py self-test"; status mutate pass; } || { fail "mutate.py self-test"; status mutate fail; }
}

# --- The trial package -----------------------------------------------------------------------

trial_package() { # commit worktree outdir: assemble, build, errors, twins, axioms
  local c=$1 w=$2 o=$3 t
  t="$w/$TDIR"
  rm -rf "${t:?}"; mkdir -p "$t"
  python3 -I tools/package.py "$c" "$t4" "$t5" "$here" "$t" || { incomplete "$c: the trial package"; return 1; }
  echo "== $c: lake build of the trial package"; disk
  (cd "$t" && lake build) > "$o/trial-build.log" 2>&1
  local tb=$?
  grep -E '^(error|✖)' "$o/trial-build.log" | head -n 40
  tail -n 1 "$o/trial-build.log"
  python3 -I tools/errset.py "$o/trial-build.log" "$t" --quote > "$o/trial-errset.txt"; cat "$o/trial-errset.txt"
  [ "$tb" -eq 0 ] && pass "$c: every guard and theorem of the trial package elaborates" \
    || fail "$c: the trial package's build (each failing guard or theorem falsifies its prediction)"
  echo "== $c: the guard twins (trial 4's tools/twins.py)"
  rm -rf "${o:?}/twins"
  python3 -I "$t4/tools/twins.py" "$t" "$o/twins" && pass "$c: as many twins as guards per prediction" \
    || fail "$c: twins and guards differ"
  local caught=0 missed=0
  for f in "$o"/twins/*.lean; do
    [ -e "$f" ] || continue
    if (cd "$t" && lake env lean "$f") > "$o/twin.log" 2>&1; then
      missed=$((missed + 1)); fail "twin not caught: $(basename "$f" .lean)"
    elif grep -q 'did not evaluate to `true`' "$o/twin.log"; then
      caught=$((caught + 1))
    else
      missed=$((missed + 1)); fail "twin failed for another reason: $(basename "$f" .lean)"; head -n 5 "$o/twin.log"
    fi
  done
  echo "twins at $c: $caught caught, $missed not"
  [ "$missed" -eq 0 ] && pass "$c: every twin caught"
  echo "== $c: the axioms of the trial's theorems"
  {
    for f in "$t"/OfferTrial/*.lean; do echo "import OfferTrial.$(basename "$f" .lean)"; done
    for f in "$t"/OfferTrial/*.lean; do
      grep -h '^theorem ' "$f" | awk '{ print "#print axioms OfferTrial." $2 }'
    done
  } > "$t/Axioms.lean"
  (cd "$t" && lake env lean Axioms.lean) > "$o/trial-axioms.txt" 2>&1
  cat "$o/trial-axioms.txt"
  python3 -I "$t4/tools/shards.py" count "$o/trial-axioms.txt" "$(grep -c '^#print' "$t/Axioms.lean")" \
    && pass "$c: the trial's theorems on the three axioms" || fail "$c: the trial's theorems' axioms"
  return 0
}

reg() { # label names...: each trial theorem elaborates on the three axioms at most (at E′)
  local label=$1; shift
  python3 -I tools/judge.py registered "$label" out/Ep/trial-axioms.txt out/Ep/trial-errset.txt "$@"
}

comb() {
  local c=$1 sha w o t
  sha=${PINNED[$c]}
  o="$here/out/$c"; rm -rf "${o:?}"; mkdir -p "$o"
  echo "== $c at $sha"; disk
  w=$(wt_add "$c" "$sha" | tail -n 1)
  for f in Select SelectControls Offer OfferExamples; do
    echo "blob $c $R/$f.lean $(git -C "$w" rev-parse -q --verify "HEAD:$R/$f.lean" || echo absent)"
  done
  if [ "$c" = Ep ]; then
    echo "== E′: lake build of the library (checked before registration (feasibility); checked again here)"
    (cd "$w" && lake build) > "$o/build.log" 2>&1
    local built=$?
    tail -n 2 "$o/build.log"
    python3 -I tools/errset.py "$o/build.log" "$w"
    [ "$built" -eq 0 ] && pass "P10: the library builds at E′" || { fail "P10: the library does not build at E′"; wt_remove "$c"; return 0; }
    echo "== E′: tests/library/check.sh"; disk
    (cd "$w" && bash tests/library/check.sh) > "$o/library-check.log" 2>&1
    local lc=$?
    tail -n 3 "$o/library-check.log"
    [ "$lc" -eq 0 ] && pass "P10: tests/library/check.sh at E′" || fail "P10: tests/library/check.sh at E′ (exit $lc)"
    echo "== E′: the shards"
    for m in Select SelectControls Offer OfferExamples; do
      python3 -I "$t4/tools/shards.py" count "$w/tests/library/axioms/Evidentc.Realization.$m.txt" | tee -a "$o/shards.txt"
    done
    grep -q 'Select.txt: 108 theorems; 0 with another axiom' "$o/shards.txt" \
      && pass "P10: the shard of Select lists 108 theorems, each on the three axioms at most" || fail "P10: the shard of Select"
    grep -q 'SelectControls.txt: 37 theorems; 0 with another axiom' "$o/shards.txt" \
      && pass "P10: the shard of SelectControls lists 37 theorems" || fail "P10: the shard of SelectControls"
    python3 -I "$t4/tools/shards.py" names "$w/tests/library/axioms/Evidentc.Realization.Select.txt" | sort > "$o/select-names-Ep.txt"
    git show "${PINNED[main]}:tests/library/axioms/Evidentc.Realization.Select.txt" > "$o/select-main.txt"
    python3 -I "$t4/tools/shards.py" names "$o/select-main.txt" | sort > "$o/select-names-main.txt"
    echo "theorems of Select at E′ not at main: $(comm -13 "$o/select-names-main.txt" "$o/select-names-Ep.txt" | tr '\n' ' ')"
    echo "theorems of Select at main not at E′: $(comm -23 "$o/select-names-main.txt" "$o/select-names-Ep.txt" | tr '\n' ' ')"
    local want9
    want9=$(printf '%s\n' Candidate.excluded_of_no_own_claim_about Candidate.facts_of_own_nil Candidate.profile_eq \
      Candidate.profile_of_own_nil Candidate.excluded_of_own_unsatisfied Candidate.assurance_met_of_satisfied \
      Candidate.unmet_own_first Candidate.unmet_profile_last Candidate.own_met_of_exclusions_nil \
      | sed 's/^/Evidentc.Realization./' | sort | tr '\n' ' ')
    [ "$(wc -l < "$o/select-names-main.txt")" = 99 ] \
      && [ -z "$(comm -23 "$o/select-names-main.txt" "$o/select-names-Ep.txt")" ] \
      && [ "$(comm -13 "$o/select-names-main.txt" "$o/select-names-Ep.txt" | tr '\n' ' ')" = "$want9" ] \
      && pass "P10: main's 99 theorems, E's four and the five" || fail "P10: the theorems of Select are not main's 99, E's four and the five"
    for n in Candidate.profile_eq Candidate.profile_of_own_nil; do
      grep -qx "'Evidentc.Realization.$n' does not depend on any axioms" "$w/tests/library/axioms/Evidentc.Realization.Select.txt" \
        && echo "descriptive: $n depends on no axiom" || echo "descriptive: $n depends on an axiom"
    done
    echo "== E′: the axioms of the five (descriptive; P10 covers them)"
    for n in excluded_of_own_unsatisfied assurance_met_of_satisfied unmet_own_first unmet_profile_last own_met_of_exclusions_nil; do
      grep "Evidentc.Realization.Candidate.$n'" "$w/tests/library/axioms/Evidentc.Realization.Select.txt" || echo "absent: $n"
    done
    echo "== E′: imports"
    python3 -I "$t4/tools/imports.py" "$w" none Evidentc.Realization.Select Evidentc.Realization.Plan Evidentc.Realization.Offer Evidentc.Realization.Feasible \
      && python3 -I "$t4/tools/imports.py" "$w" none Evidentc.Realization.SelectControls Evidentc.Realization.Plan Evidentc.Realization.Offer Evidentc.Realization.Feasible \
      && pass "P10: imports at E′" || fail "P10: imports at E′"
    echo "== E′: tool E"
    toole "$w" "$o/stmtdiff-S.txt" Evidentc.Realization.Select Evidentc.Realization.SelectControls
  else
    (cd "$w" && lake build Evidentc.Realization.Select Evidentc.Realization.SelectControls) > "$o/build.log" 2>&1 \
      && pass "$c: Select and SelectControls build" || { tail "$o/build.log"; fail "$c: Select and SelectControls do not build"; }
    toole "$w" "$o/stmtdiff-S.txt" Evidentc.Realization.Select Evidentc.Realization.SelectControls
  fi

  trial_package "$c" "$w" "$o"
  t="$w/$TDIR"
  if [ "$c" = Ep ]; then
    echo "== E′: the specification elaborates (checked before registration (feasibility); checked again here)"
    (cd "$t" && lake build OfferTrial.T6Spec) > "$o/t6spec-build.log" 2>&1
    local sb=$?
    tail -n 1 "$o/t6spec-build.log"
    [ "$sb" -eq 0 ] && pass "OfferTrial/T6Spec.lean elaborates (lake build OfferTrial.T6Spec, exit 0)" \
      || fail "OfferTrial/T6Spec.lean does not elaborate (lake build OfferTrial.T6Spec, exit $sb)"
    echo "== E′: B2 (a failing B2 guard refutes S and makes every negation theorem Incomplete)"
    local b2
    b2=$(python3 -I tools/judge.py b2 "$o/trial-build.log" "$t" | tee "$o/b2.txt" | tail -n 1)
    cat "$o/b2.txt"; status b2 "$b2"
    case "$b2" in pass) pass "B2" ;; fail) fail "B2 (S refuted; W controls and negation theorems Incomplete)" ;;
      *) incomplete "B2: its guards were not elaborated" ;; esac
    echo "== E′: trial 5's rows, restated at E′"
    reg "P2(a)" P2a_profile_cD P2a_profile_cS P2a_profile_cF P2a_profile_hD P2a_profile_hS P2a_profile_hF \
      P2a_facts_cD P2a_facts_cS P2a_facts_cF P2a_facts_hD P2a_facts_hS P2a_facts_hF
    reg "P3(b)" P3b_excluded
    reg "P6 (descriptive)" P6_profile
    reg "P7" P7_perm
    reg "P8" P8_chosen_meets P8_admitted_meets P8_supported
    reg "P40" P40_facts_claims_perm P40_selectWith_claims_perm P40_realizesAbout_as_written
    reg "B1" B1
    reg "D0 to D8-P8" D0 D0_P8 D6 D7 D8 D6_P8 D8_P8
    reg "N6-P3 (trial 5's path of L6/P3, recorded, never alone)" N6_P3
    reg "P41(ii) (descriptive)" P41_cD_same P41_cS_same P41_cF_same
    reg "F2 (rule-F style, descriptive)" F2_6 F2_7 F2_8 | sed 's/^PASS /DESCRIPTIVE /; s/^FAIL /DESCRIPTIVE /'
    echo "== E′: P50, the 19 instances of the five"
    reg "P50" P50_T3x_P3b P50_T3x_P3c_about P50_T3m_P3a P50_T3m_P3c_bare \
      P50_T4a_ftt P50_T4a_tft P50_T4a_ttf P50_T4a_fft P50_T4a_ftf P50_T4a_tff P50_T4a_fff \
      P50_T4b_ftt P50_T4b_tft P50_T4b_ttf P50_T4b_fft P50_T4b_ftf P50_T4b_tff P50_T4b_fff P50_T8_P8c
    echo "== E′: the negation theorems of the critical pairs (condition 3)"
    reg "negation" N6_P3x N6_P4 N6_P8 N7_P4a N7_P4b N8_P3c_about N8_P3c_bare N8_P8
    echo "== E′: descriptive negation theorems (N8-T4a; the held-out K1, K2)"
    reg "negation (descriptive)" N8_T4a NK1_T4a NK2_T3x NK2_T8 NK2_T4a | sed 's/^PASS /DESCRIPTIVE /; s/^FAIL /DESCRIPTIVE /'
    echo "== E′: the selectivity theorems and their 'value differs' theorems (condition 5)"
    reg "selectivity" Sel_T3x Sel_T3x_differs Sel_T3m_M6 Sel_T3m_M6_differs Sel_T3m_M7 Sel_T3m_M7_differs \
      Sel_T4a Sel_T4a_differs Sel_T4b Sel_T4b_differs Sel_T8 Sel_T8_differs
    echo "== E′: the negative control of selectivity (StmtEq)"
    reg "StmtEq negative control" StmtEq_product NStmtEq_X1 NStmtEq_M6 NStmtEq_M7
    echo "== E′: the soundness rows Spec-T_j, within the axiom bound"
    reg "soundness" Spec_T3x Spec_T3m Spec_T4a Spec_T4b Spec_T8
    echo "== E′: COR and NCOR (class C; counted apart)"
    reg "COR" COR
    reg "NCOR (part (b))" NCOR_L6 NCOR_L7 NCOR_L8
    reg "NCOR (descriptive)" NCOR_K1 NCOR_K2 NCOR_K3 | sed 's/^PASS /DESCRIPTIVE /; s/^FAIL /DESCRIPTIVE /'
    echo "== E′: the identity check of the wrappers, on the package's copies"
    python3 -I tools/identity.py "$t/OfferTrial/T5S.lean" "$t/OfferTrial/T6.lean" \
      && pass "identity check of every wrapper" || fail "identity check (the controls built on a failing wrapper are incomplete)"
    echo "== E′: the W controls (trial 5's mains/T5W.lean and tools/judge.py w)"
    (cd "$t" && lake env lean --run mains/T5W.lean) > "$o/w.txt" 2> "$o/w.err" || { cat "$o/w.err"; incomplete "W: mains/T5W.lean did not run"; }
    cat "$o/w.txt"
    # A failing B2 guard makes the W controls Incomplete (PREREGISTRATION.md, part (b)).
    if [ "$(cat out/status/b2 2>/dev/null)" = pass ]; then
      python3 -I "$t5/tools/judge.py" w "$o/w.txt"
    else
      python3 -I "$t5/tools/judge.py" w "$o/w.txt" \
        | sed -E 's/^(PASS|FAIL) (.*)$/INCOMPLETE \2 (B2 did not pass: the W controls are Incomplete; was \1)/'
    fi
    echo "== E′: IS, SC and DP (mains/T6Meta.lean)"
    (cd "$t" && lake env lean --run mains/T6Meta.lean) > "$o/meta.txt" 2> "$o/meta.err" \
      || { cat "$o/meta.err"; incomplete "IS, SC, DP: mains/T6Meta.lean did not run (IS unfit: pairs incomplete; SC unfit)"; }
    cat "$o/meta.txt"
  fi
  echo "== $c: P41, the printed forms (mains/T5Print.lean)"
  (cd "$t" && lake env lean --run mains/T5Print.lean) > "$o/print.txt" 2> "$o/print.err" || { cat "$o/print.err"; incomplete "P41: mains/T5Print.lean did not run at $c"; }
  cat "$o/print.txt"
  echo "== $c: P2(c), the twins' records (trial 4's executable twins, compiled)"; disk
  (cd "$t" && lake build twins) > "$o/exe-build.log" 2>&1 || { tail -n 20 "$o/exe-build.log"; incomplete "P2(c): the twins' executable at $c"; }
  "$t/.lake/build/bin/twins" > "$o/twins-records.txt" 2> "$o/run.err" || { cat "$o/run.err"; incomplete "P2(c): the twins' run at $c"; }
  echo "twins' records at $c: $(wc -l < "$o/twins-records.txt") lines, sha256 $(sha256sum "$o/twins-records.txt" | cut -d' ' -f1)"
  gzip -f "$o/twins-records.txt"
  disk
  wt_remove "$c"
}

p2c() {
  [ -f out/main/twins-records.txt.gz ] && [ -f out/Ep/twins-records.txt.gz ] \
    || { incomplete "P2(c): run comb main and comb Ep first"; return 0; }
  if cmp <(zcat out/main/twins-records.txt.gz) <(zcat out/Ep/twins-records.txt.gz); then
    pass "P2(c): the twins' records at main and E′ are byte-equal ($(zcat out/Ep/twins-records.txt.gz | wc -l) lines)"
  else
    diff <(zcat out/main/twins-records.txt.gz) <(zcat out/Ep/twins-records.txt.gz) | head -n 20; fail "P2(c): the twins' records differ"
  fi
}

p41() {
  [ -s out/main/print.txt ] && [ -s out/Ep/print.txt ] || { incomplete "P41: run comb main and comb Ep first"; return 0; }
  echo "P41(i) is judged by the guards P41.main (comb main) and P41.E (comb Ep) and their twins."
  python3 -I - out/main/print.txt out/Ep/print.txt <<'PY'
import re, sys
def blocks(path):
    out, cur = {}, None
    for line in open(path).read().split("\n"):
        m = re.fullmatch(r"== (\S+)", line)
        if m:
            cur = m.group(1); out[cur] = []
        elif cur is not None:
            out[cur].append(line)
    return {k: "\n".join(v).rstrip("\n") for k, v in out.items()}
a, b = blocks(sys.argv[1]), blocks(sys.argv[2])
for n in ["xr", "cD", "cS", "cF"]:
    x, y = a.get(n), b.get(n)
    print(f"P41(ii) {n} at main: {x!r}")
    print(f"P41(ii) {n} at E′:   {y!r}")
    if x is None or y is None:
        print(f"P41(ii) {n}: missing"); continue
    removed = y.replace(", own := []", "")
    print(f"P41(ii) {n}: E′ with ', own := []' removed {'EQUALS' if removed == x else 'differs from'} main")
    norm = lambda s: re.sub(r"\s+", " ", s)
    removed_n = norm(y).replace(", own := []", "")
    print(f"P41(ii) {n}: with white space runs as one space, E′ with ', own := []' removed "
          f"{'EQUALS' if removed_n == norm(x) else 'differs from'} main")
PY
}

# --- P1′, P1b′ -------------------------------------------------------------------------------

p1() {
  [ -s out/main/stmtdiff-S.txt ] && [ -s out/Ep/stmtdiff-S.txt ] || { incomplete "P1′: tool E outputs missing"; return 0; }
  [ "$(cat out/status/toole 2>/dev/null)" = pass ] || incomplete "P1′: tool E's self-test did not pass (P1′ incomplete)"
  python3 -I tools/classify.py p1 out/main/stmtdiff-S.txt out/Ep/stmtdiff-S.txt && pass "P1′" || fail "P1′"
}

p1b() {
  local w o=out/E
  rm -rf "${o:?}"; mkdir -p "$o"; disk
  w=$(wt_add E "${PINNED[E]}" | tail -n 1)
  (cd "$w" && lake build Evidentc.Realization.Select Evidentc.Realization.SelectControls) > "$o/build.log" 2>&1 \
    || { tail "$o/build.log"; incomplete "P1b′: E does not build"; wt_remove E; return 0; }
  toole "$w" "$o/stmtdiff-S.txt" Evidentc.Realization.Select Evidentc.Realization.SelectControls
  wt_remove E
  echo "P1b′'s text check is in integrity."
  [ -s out/Ep/stmtdiff-S.txt ] || { incomplete "P1b′: tool E at E′ missing"; return 0; }
  [ "$(cat out/status/toole 2>/dev/null)" = pass ] || incomplete "P1b′: tool E's self-test did not pass (P1b′ incomplete)"
  python3 -I tools/judge.py p1b "$o/stmtdiff-S.txt" out/Ep/stmtdiff-S.txt && pass "P1b′ (tool E): exactly the five theorems, added" \
    || fail "P1b′ (tool E)"
}

# --- Mutations, extra axiom, pairs -----------------------------------------------------------

mutation() {
  local k=$1 m o w t
  case "$k" in L6) m=M6 ;; L7) m=M7 ;; L8) m=M8 ;; K1|K2|K3) m=$k ;; *) die "mutation: L6, L7, L8, K1, K2 or K3" ;; esac
  o="$here/out/$k"; rm -rf "${o:?}"; mkdir -p "$o"; disk
  w=$(wt_add "$k" "${PINNED[Ep]}" | tail -n 1)
  echo "$k: tools/mutate.py $m (trial 6's copy), applied to a worktree of E′ (its must-fail text is ignored)"
  if ! python3 -I tools/mutate.py "$m" "$w"; then incomplete "$k: not applied"; wt_remove "$k"; return 0; fi
  touch "$o/applied"
  git -C "$w" diff
  (cd "$w" && lake build) > "$o/build.log" 2>&1
  local built=$?
  python3 -I tools/errset.py "$o/build.log" "$w" --quote | tee "$o/errset.txt"
  if grep -q '^error set: Evidentc.Realization.Selection.Candidate.profile ' "$o/errset.txt"; then
    incomplete "$k: ES attributes an error to Selection.Candidate.profile itself (the mutated definition does not elaborate: $k's pairs are incomplete)"
  else
    pass "$k: the mutated definition itself elaborates (ES attributes no error to Selection.Candidate.profile)"
  fi
  if [ "$built" -ne 0 ]; then
    echo no > "$o/built"
    echo "$k: the library does not build at E′ with $k."
  else
    echo yes > "$o/built"
    echo "$k: the library builds with $k; the trial package runs against it (condition 1's other path); COR is elaborated against it (descriptive)"
    t="$w/$TDIR"; rm -rf "${t:?}"; mkdir -p "$t"
    python3 -I tools/package.py Ep "$t4" "$t5" "$here" "$t"
    disk
    (cd "$t" && lake build) > "$o/trial-build.log" 2>&1
    python3 -I tools/errset.py "$o/trial-build.log" "$t" | tee "$o/trial-errset.txt"
    grep -q '^error set: OfferTrial.COR ' "$o/trial-errset.txt" && echo "descriptive: COR fails against $k" || echo "descriptive: COR does not fail against $k"
    python3 -I tools/judge.py preds "$o/trial-build.log" "$t" > "$o/failed-preds.txt"
    echo "predictions with a failing guard or theorem: $(tr '\n' ' ' < "$o/failed-preds.txt")"
  fi
  wt_remove "$k"
}

extra_axiom() {
  local w o="$here/out/extra-axiom"
  rm -rf "${o:?}"; mkdir -p "$o"; disk
  w=$(wt_add extra-axiom "${PINNED[Ep]}" | tail -n 1)
  printf '\nnamespace Evidentc.Realization\n\naxiom trialScratchAxiom : True\n\ntheorem trialScratchUsesAxiom : True := trialScratchAxiom\n\nend Evidentc.Realization\n' >> "$w/$R/Select.lean"
  git -C "$w" diff
  (cd "$w" && bash tests/library/check.sh) > "$o/library-check.log" 2>&1
  local rc=$?
  grep -n "trialScratch" "$o/library-check.log" | head -n 10
  tail -n 3 "$o/library-check.log"
  if [ "$rc" -ne 0 ] && grep -q trialScratchAxiom "$o/library-check.log"; then
    pass "extra axiom at E′: flagged by tests/library/check.sh (exit $rc)"
  else
    fail "extra axiom at E′: not flagged (exit $rc)"
  fi
  wt_remove extra-axiom
}

pairs() {
  python3 -I tools/judge.py pairs out
}

case "${1:-}" in
  integrity) integrity ;;
  tool-e-selftest) tool_e_selftest ;;
  classifier-selftest) classifier_selftest ;;
  es-selftest) es_selftest ;;
  mutate-selftest) mutate_selftest ;;
  comb) [ $# -eq 2 ] && { [ "$2" = main ] || [ "$2" = Ep ]; } || die "usage: check.sh comb main|Ep"; comb "$2" ;;
  p2c) p2c ;;
  p41) p41 ;;
  p1) p1 ;;
  p1b) p1b ;;
  mutation) [ $# -eq 2 ] || die "usage: check.sh mutation <k>"; mutation "$2" ;;
  extra-axiom) extra_axiom ;;
  pairs) pairs ;;
  cache-return) cache_return ;;
  *) sed -n '2,30p' "$0"; exit 2 ;;
esac
