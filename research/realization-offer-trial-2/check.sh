#!/usr/bin/env bash
# The checks of trial 5 (PREREGISTRATION.md, "Reproduction and resources"), one step at a time.
#
# Usage (from a full clone, at the trial commit):
#   RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 TRIAL_CACHE_HOME=<dir> ./check.sh <step>
# Steps, in the registered order (run.sh runs them all):
#   integrity            tool E's hashes, the pinned commits, blobs, R1, the expected text checks
#   tool-e-selftest      tool E's self-test on main and main with the scratch change
#   classifier-selftest  the classifier's self-test, (i) to (v)
#   comb main            twins' records, P41(i) at main, tool E at main
#   comb E               build, library check, shards, imports, trial package, guards and twins,
#                        P2, P3 to P10, P40, P41, identity check, B1, B2, W, D, N6-P3, F2
#   p2c                  P2(c): the twins' records at main and E
#   p41                  P41(i), (ii): the printed forms at main and E
#   p1                   P1: tool E between main and E
#   p1b                  P1b: the text check and tool E between C1 and E
#   mutation L<k>        L6, L7, L8 in a scratch worktree of E
#   rule-f               rule F (post hoc, not counted)
#   extra-axiom          an axiom and a theorem using it, appended to Select at E
#   u <A> <B>            U1 (C2 H2), U2 (C6a H3)
#   u3                   U3, U4 (E, M51)
#   cache-return         move the build cache back to TRIAL_CACHE_HOME
#
# Worktrees are .work/<name> (ignored), outputs out/<name>/ (ignored). The build cache (.lake and
# std/.lake) moves with the worktree being built (trial 4's scheme). One build at a time. Each
# check prints `PASS <what>`, `FAIL <what>` or `INCOMPLETE <what>`; the script exits 0 when it
# ran to the end (a FAIL is a result), 1 when it could not run.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
t4="$here/../realization-offer-trial"
[ -d "$HOME/.elan/bin" ] && export PATH="$HOME/.elan/bin:$PATH"
export LC_ALL=C
# Temporary copies (tests/library/discovery-test.sh copies the build) go to TRIAL_TMPDIR when it
# is set (deviation D1: the disk of the machine of the run had about 400 MB free).
[ -n "${TRIAL_TMPDIR:-}" ] && { mkdir -p "$TRIAL_TMPDIR"; export TMPDIR="$TRIAL_TMPDIR"; }
mkdir -p out .work

die() { echo "ERROR: $*" >&2; exit 1; }
pass() { echo "PASS $*"; }
fail() { echo "FAIL $*"; }
incomplete() { echo "INCOMPLETE $*"; }

declare -A PINNED=(
  [main]=357c838655ef32fc438a1c6545add3d042545d65
  [E]=eb2b02f8156515ef665b7b2bde70d38dd0d526eb
  [C1]=140d63b9212e8b6d8ec798c681d7fd10f7749b9a
  [C2]=5033e8012ef3e1d66ef24fbc33b1fa04e2b94c2f
  [C6a]=c97b816dae44866d933214413355db09cd3775d0
  [H2]=2ae12ed8f98ef34e114afcee6dc6f12dff10e013
  [H3]=3cfcbcb5f058f7cc3421fc404466fe61053a1e3d
  [M51]=f33f1d83165ec5fae0b0169529ce8dd58ffe291f
)
PREREG=d495026        # the preregistration commit
AMEND2=5dfdbac        # Amendment 2, the last commit before any trial code
T4PREREG=5511130e6a4169244aadc24919516f8c227b21dd
R=Evidentc/Realization
# The diffs are taken from the top of the repository, so that the paths are the repository's
# (deviation D3: run 1 ran them from this directory, where the paths matched nothing).
top=$(git rev-parse --show-toplevel)
DIFF=(git -C "$top" -c core.quotePath=false diff --no-color --no-ext-diff --src-prefix=a/ --dst-prefix=b/ -U3)
ALLOWED='propext|Classical.choice|Quot.sound'

# --- The build cache and the worktrees (as trial 4's check.sh) ---------------------------------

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

disk() { echo "disk: $(df -m / | awk 'NR==2 {print $4}') MB free"; }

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
  if [ -n "$(git status --porcelain -- .)" ]; then echo "working tree: changes under this directory (not committed)"
  else echo "working tree: clean under this directory"; fi
  lean --version; lake --version; python3 -I --version
  echo "== the preregistration and expected/ unchanged since Amendment 2 ($AMEND2)"
  git diff --quiet "$AMEND2" HEAD -- PREREGISTRATION.md expected/ && git diff --quiet HEAD -- PREREGISTRATION.md expected/ \
    && pass "preregistration and expected/ unchanged" || fail "preregistration or expected/ changed"
  echo "== tool E: unchanged since trial 4's preregistration commit, and its SHA-256"
  local ok=1
  git diff --quiet "$T4PREREG" HEAD -- "$t4/oracle/" && git diff --quiet HEAD -- "$t4/oracle/" || ok=0
  [ "$(sha256sum "$t4/oracle/SHA256SUMS" | cut -d' ' -f1)" = 71f66b1517a0bf5b5bf3d8ca7171dd6f0454e929837af45d75dd11ba7a71dc56 ] || ok=0
  (cd "$t4/oracle" && sha256sum -c - <<'SUMS'
02a5566a13e5cebae516243d55024b81dddf4322fcf9a10081c36b48b412777f  stmtdiff/StmtDiff.lean
b490eb93c89f1e71b5be4ed79729d8b80939b77ee2c27ce59130198bd4128383  stmtdiff/selftest.sh
671797c49eadee23afa7bee2927c473b051b3271883ae6b0fd5c4ec03d1b7ab9  stmtdiff/README.md
SUMS
  ) || ok=0
  [ "$ok" = 1 ] && pass "tool E hashes" || fail "tool E hashes (P1, P1b, U1 to U4 incomplete)"
  echo "== a copy of StmtDiff.lean with one byte changed fails the hash check"
  python3 -I -c 'import sys; b=bytearray(open(sys.argv[1],"rb").read()); b[100]^=1; open(sys.argv[2],"wb").write(bytes(b))' \
    "$t4/oracle/stmtdiff/StmtDiff.lean" out/stmtdiff_changed.lean
  [ "$(sha256sum out/stmtdiff_changed.lean | cut -d' ' -f1)" != 02a5566a13e5cebae516243d55024b81dddf4322fcf9a10081c36b48b412777f ] \
    && pass "changed tool E copy fails the hash check" || fail "changed tool E copy passes the hash check"
  rm -f out/stmtdiff_changed.lean
  echo "== expected/stmtdiff_selftest.diff"
  [ "$(sha256sum expected/stmtdiff_selftest.diff | cut -d' ' -f1)" = c3327b81d95a3d77444b51c2889c481d27f09fc3c9cb1829d3ac387fef15adb9 ] \
    && pass "the self-test's expected file" || fail "the self-test's expected file differs"
  echo "== trial 4's reused files unchanged since this trial's preregistration commit"
  git diff --quiet "$PREREG" HEAD -- "$t4/" && git diff --quiet HEAD -- "$t4/" \
    && pass "trial 4's directory unchanged since $PREREG" || fail "trial 4's directory changed"
  echo "== the pinned commits"
  ok=1
  for c in main E C1 C2 C6a H2 H3 M51; do
    if [ "$(git rev-parse -q --verify "${PINNED[$c]}^{commit}" 2>/dev/null)" = "${PINNED[$c]}" ]; then echo "$c ${PINNED[$c]} present"
    else echo "$c ${PINNED[$c]} MISSING"; ok=0; fi
  done
  [ "$ok" = 1 ] && pass "every pinned commit is present" || { fail "a pinned commit is missing (its rows are incomplete)"; }
  echo "== the blob table"
  ok=1
  while read -r f row; do
    read -r -a cells <<< "$row"
    local i=0
    for c in main C1 E C2 H2 C6a H3 M51; do
      local want=${cells[$i]} got
      got=$(git rev-parse -q --verify "${PINNED[$c]}:$R/$f" 2>/dev/null || echo "—")
      if [ "$want" = "—" ]; then [ "$got" = "—" ] || { echo "$c $f: $got, expected absent"; ok=0; }
      else case "$got" in "$want"*) ;; *) echo "$c $f: $got, expected $want"; ok=0 ;; esac; fi
      i=$((i + 1))
    done
    echo "$f: ${cells[*]}"
  done <<'TABLE'
Select.lean ec2f2b94debb 901c1f1973cc eef01c020130 901c1f1973cc eef01c020130 901c1f1973cc eef01c020130 23e5a732f665
SelectControls.lean a698571d16d7 1feca24f7ec2 1feca24f7ec2 1feca24f7ec2 1feca24f7ec2 1feca24f7ec2 1feca24f7ec2 00fc2d2228b8
Offer.lean — e79ed8f1ea6d 65cb679ae7a5 5a78d7ea0ad0 56a8a2a1aadd 5a78d7ea0ad0 56a8a2a1aadd 77b7bcbb458f
OfferExamples.lean — 2d35b4cbeb8e 2d35b4cbeb8e c0c26935cdf1 c0c26935cdf1 c0c26935cdf1 c0c26935cdf1 2d35b4cbeb8e
Feasible.lean — — — — — cafd815948eb 8c9931896090 —
FeasibleExamples.lean — — — — — 7b5a70162ad9 7b5a70162ad9 —
Metrics.lean — — — — — — — 2de7d9df170f
TABLE
  [ "$(git rev-parse "${PINNED[E]}:$R/Select.lean")" = eef01c020130270207bcb00c6cea703484f4af9f ] || ok=0
  [ "$(git rev-parse "${PINNED[E]}:$R/SelectControls.lean")" = 1feca24f7ec2e26beabf265ed1c664eec2dbad0e ] || ok=0
  [ "$ok" = 1 ] && pass "the blob table and the full blobs of S" || fail "a blob differs (its rows are incomplete)"
  echo "== R1: the reused blobs at main, E, H2, H3, M51; lean-toolchain at every pinned commit"
  ok=1
  while read -r path blob; do
    for c in main E H2 H3 M51; do
      got=$(git rev-parse "${PINNED[$c]}:$path")
      case "$got" in "$blob"*) ;; *) echo "$c $path $got, expected $blob"; ok=0 ;; esac
    done
    echo "$path $blob at main E H2 H3 M51"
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
  for c in main E C1 C2 C6a H2 H3 M51; do
    [ "$(git show "${PINNED[$c]}:lean-toolchain")" = "leanprover/lean4:v4.36.0" ] || { echo "$c lean-toolchain differs"; ok=0; }
  done
  for f in tests/library/check.sh scripts/check-axioms.py; do
    [ "$(git rev-parse "${PINNED[C1]}:$f")" = "$(git rev-parse "${PINNED[E]}:$f")" ] || { echo "$f differs between C1 and E"; ok=0; }
  done
  [ "$ok" = 1 ] && pass "R1" || fail "R1 (S incomplete)"
  echo "== main and trial 4's base 7a527f6: only AGENTS.md, docs/placement-policy.md and governance/ differ"
  local other
  other=$(git diff --name-only 7a527f6 "${PINNED[main]}" | grep -v -e '^AGENTS.md$' -e '^docs/placement-policy.md$' -e '^governance/' || true)
  [ -z "$other" ] && pass "7a527f6..main touches no library file" || { echo "$other"; fail "7a527f6..main touches other files"; }
  echo "== the unfoldings of Candidate.profile (P1's expectation, reported, not judged)"
  for c in main C1 E; do
    for f in Select SelectControls; do
      echo "$c $f.lean: $(git show "${PINNED[$c]}:$R/$f.lean" | grep -n 'unfold.*Candidate\.profile' | tr '\n' ' ')"
    done
  done
  echo "== the expected git diff texts (P1b(a), U1(a), U2(a), U3(a))"
  textcheck() { # label A B expected paths...
    local label=$1 a=$2 b=$3 exp=$4; shift 4
    if "${DIFF[@]}" "${PINNED[$a]}" "${PINNED[$b]}" -- "$@" | cmp -s - "expected/$exp"; then
      pass "$label: git diff $a..$b equals expected/$exp"
    else
      "${DIFF[@]}" "${PINNED[$a]}" "${PINNED[$b]}" -- "$@" | diff "expected/$exp" - | head -n 20
      fail "$label: git diff $a..$b differs from expected/$exp"
    fi
  }
  textcheck "P1b(a)" C1 E hunks-C1-eb2b02f.diff $R/Select.lean $R/SelectControls.lean
  textcheck "U1(a)" C2 H2 hunks-C2-2ae12ed.diff $R/Offer.lean $R/OfferExamples.lean
  textcheck "U2(a)" C6a H3 hunks-C6a-3cfcbcb.diff $R/Offer.lean $R/OfferExamples.lean $R/Feasible.lean $R/FeasibleExamples.lean
  textcheck "U3(a)" E M51 hunks-eb2b02f-f33f1d8.diff $R/Offer.lean $R/OfferExamples.lean $R/Metrics.lean $R/Select.lean $R/SelectControls.lean
  echo "== the committed shards (U1(c), U2(c), U3(d))"
  shardeq() { # label A B module count
    local a b
    a=$(git show "${PINNED[$2]}:tests/library/axioms/Evidentc.Realization.$4.txt" | sha256sum | cut -d' ' -f1)
    b=$(git show "${PINNED[$3]}:tests/library/axioms/Evidentc.Realization.$4.txt" | sha256sum | cut -d' ' -f1)
    local n
    n=$(git show "${PINNED[$3]}:tests/library/axioms/Evidentc.Realization.$4.txt" | grep -c "^'")
    if [ "$a" = "$b" ] && [ "$n" = "$5" ]; then pass "$1: the shard of $4 is byte-equal at $2 and $3 ($n theorems)"
    else fail "$1: the shard of $4 at $2 ($a) and $3 ($b), $n theorems (expected $5)"; fi
  }
  shardeq "U1(c)" C2 H2 Offer 13; shardeq "U1(c)" C2 H2 OfferExamples 2
  shardeq "U2(c)" C6a H3 Offer 13; shardeq "U2(c)" C6a H3 OfferExamples 2; shardeq "U2(c)" C6a H3 Feasible 19
  shardeq "U3(d)" E M51 Offer 10; shardeq "U3(d)" E M51 OfferExamples 2
  echo "== trial 2's sources at 13ee239 (P2(b))"
  ok=1
  while read -r path sum; do
    got=$(git show "13ee2394d474d14096c2ba056fd78b6868150672:experiments/realization-product-path/$path" | sha256sum | cut -d' ' -f1)
    echo "$path $got"
    [ "$got" = "$sum" ] || ok=0
  done <<'SUMS'
PREREGISTRATION.md 81f81cf937c1300413f47a3e982afa535a9009337cc1369cb67422da9506e150
README.md 97de388335ba0d4149b80e2b4da33ba20075a86bb00db60e7da53c2366eff229
results/f685c4d.log 866339f2ee3dfd7f4717c0e4f47fd42b0267df4863bbb037e134c4c8aba45436
ProductPath/Fixture.lean 3d7ec10fa566feb70041a3a09e4b967ccfa9c2586b4fb7a9fc24e6424433bf4f
ProductPath/Selection.lean f4f63115e6f9215352353ec92eeb72274373a84987fbe82b52618323e962ac6a
SUMS
  [ "$ok" = 1 ] && pass "trial 2's sources (P2(b))" || fail "trial 2's sources differ (P2(b) incomplete)"
  echo "== the identity check of profileM6, profileM7, profileM8"
  python3 -I tools/identity.py OfferTrial/T5S.lean || true
  echo "== files changed since the preregistration commit are under this directory"
  other=$(git diff --name-only "$PREREG" -- "$(git rev-parse --show-toplevel)" | grep -v '^research/realization-offer-trial-2/' || true)
  [ -z "$other" ] && pass "no file outside the trial is changed" || { echo "$other"; fail "files outside the trial changed"; }
}

# --- Tool E's self-test ----------------------------------------------------------------------

tool_e_selftest() {
  # ENV_A holds the build cache; ENV_B gets a copy of ENV_A's root build (trial 4's D4) and a
  # link to its std build. The copy is made under TRIAL_TMPDIR when it is set, and ENV_B's .lake
  # is a link to it (deviation D1); it is deleted at the end.
  local a b copy
  a=$(wt_add main "${PINNED[main]}" | tail -n 1)
  disk
  (cd "$a" && lake build Evidentc.Realization.Select) > out/selftest-main-build.log 2>&1 \
    || { tail out/selftest-main-build.log; incomplete "tool E self-test: main does not build"; return 0; }
  b="$here/.work/main-scratch"
  git worktree add --detach "$b" "${PINNED[main]}" >/dev/null 2>&1 || die "cannot create $b"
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
  if bash "$t4/oracle/stmtdiff/selftest.sh" "$a" "$b" expected/stmtdiff_selftest.diff Evidentc.Realization.Select; then
    pass "tool E self-test"
  else
    fail "tool E self-test (no tool E output of this trial is used: P1, P1b, U1 to U4 incomplete)"
  fi
  rm -rf "${copy:?}" "$b/.lake" "$b/std/.lake" "$here/.work/selftest-marker"
  git worktree remove --force "$b" >/dev/null 2>&1 || rm -rf "${b:?}"
  git worktree prune
  wt_remove main
  disk
}

# --- One commit: main or E -------------------------------------------------------------------

trial_package() { # commit worktree outdir: assemble, build, errors, twins, axioms
  local c=$1 w=$2 o=$3 t
  t="$w/research/realization-offer-trial-2"
  rm -rf "${t:?}"; mkdir -p "$t"
  python3 -I tools/package.py "$c" "$here" "$t" || { incomplete "$c: the trial package"; return 1; }
  echo "== $c: lake build of the trial package"
  (cd "$t" && lake build) > "$o/trial-build.log" 2>&1
  local tb=$?
  grep -E '^(error|✖)' "$o/trial-build.log" | head -n 20
  tail -n 1 "$o/trial-build.log"
  python3 -I "$t4/tools/errset.py" "$o/trial-build.log" "$t" > "$o/trial-errset.txt"; cat "$o/trial-errset.txt"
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

registered() { # outdir name label: the theorem is in the axiom report, on the three axioms
  local o=$1 n=$2 label=$3 line
  line=$(python3 -I "$t4/tools/shards.py" names "$o/trial-axioms.txt" 2>/dev/null | grep -x "OfferTrial.$n")
  if [ -n "$line" ] && ! grep -q "'OfferTrial.$n' depends on axioms: \[[^]]*sorryAx" "$o/trial-axioms.txt" \
     && ! grep -q "^error set: $n " "$o/trial-errset.txt" \
     && python3 -I - "$o/trial-axioms.txt" "OfferTrial.$n" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
joined = re.sub(r"\n(?!')", " ", text.strip())
for chunk in joined.split("\n"):
    m = re.match(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", chunk.strip())
    if m and m.group(1) == sys.argv[2]:
        ax = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
        sys.exit(0 if ax <= {"propext", "Classical.choice", "Quot.sound"} else 1)
sys.exit(1)
PY
  then pass "$label: $n elaborates, on the three axioms at most"; return 0
  else fail "$label: $n does not elaborate on the three axioms"; return 1; fi
}

comb() {
  local c=$1 sha w o
  sha=${PINNED[$c]}
  o="$here/out/$c"; rm -rf "${o:?}"; mkdir -p "$o"
  echo "== $c at $sha"; disk
  w=$(wt_add "$c" "$sha" | tail -n 1)
  for f in Select SelectControls Offer OfferExamples; do
    echo "blob $c $R/$f.lean $(git -C "$w" rev-parse -q --verify "HEAD:$R/$f.lean" || echo absent)"
  done
  if [ "$c" = E ]; then
    echo "== E: lake build of the library"
    (cd "$w" && lake build) > "$o/build.log" 2>&1
    local built=$?
    tail -n 2 "$o/build.log"
    python3 -I "$t4/tools/errset.py" "$o/build.log" "$w"
    [ "$built" -eq 0 ] && pass "P10: the library builds at E" || { fail "P10: the library does not build at E"; wt_remove "$c"; return 0; }
    echo "== E: tests/library/check.sh"; disk
    (cd "$w" && bash tests/library/check.sh) > "$o/library-check.log" 2>&1
    local lc=$?
    tail -n 3 "$o/library-check.log"
    [ "$lc" -eq 0 ] && pass "P10: tests/library/check.sh at E" || fail "P10: tests/library/check.sh at E (exit $lc)"
    echo "== E: the shards"
    for m in Select SelectControls Offer OfferExamples; do
      python3 -I "$t4/tools/shards.py" count "$w/tests/library/axioms/Evidentc.Realization.$m.txt" | tee -a "$o/shards.txt"
    done
    grep -q 'Select.txt: 103 theorems; 0 with another axiom' "$o/shards.txt" && pass "P10: the shard of Select lists 103 theorems, each on the three axioms at most" \
      || fail "P10: the shard of Select"
    grep -q 'SelectControls.txt: 37 theorems; 0 with another axiom' "$o/shards.txt" && pass "P10: the shard of SelectControls lists 37 theorems" \
      || fail "P10: the shard of SelectControls"
    python3 -I "$t4/tools/shards.py" names "$w/tests/library/axioms/Evidentc.Realization.Select.txt" | sort > "$o/select-names-E.txt"
    git show "${PINNED[main]}:tests/library/axioms/Evidentc.Realization.Select.txt" > "$o/select-main.txt"
    python3 -I "$t4/tools/shards.py" names "$o/select-main.txt" | sort > "$o/select-names-main.txt"
    echo "theorems of Select at E not at main: $(comm -13 "$o/select-names-main.txt" "$o/select-names-E.txt" | tr '\n' ' ')"
    echo "theorems of Select at main not at E: $(comm -23 "$o/select-names-main.txt" "$o/select-names-E.txt" | tr '\n' ' ')"
    [ "$(wc -l < "$o/select-names-main.txt")" = 99 ] \
      && [ -z "$(comm -23 "$o/select-names-main.txt" "$o/select-names-E.txt")" ] \
      && [ "$(comm -13 "$o/select-names-main.txt" "$o/select-names-E.txt" | tr '\n' ' ')" = "Evidentc.Realization.Candidate.excluded_of_no_own_claim_about Evidentc.Realization.Candidate.facts_of_own_nil Evidentc.Realization.Candidate.profile_eq Evidentc.Realization.Candidate.profile_of_own_nil " ] \
      && pass "P10: main's 99 theorems and the four new ones" || fail "P10: the theorems of Select are not main's 99 and the four new ones"
    grep -qx "'Evidentc.Realization.Candidate.profile_eq' does not depend on any axioms" "$w/tests/library/axioms/Evidentc.Realization.Select.txt" \
      && grep -qx "'Evidentc.Realization.Candidate.profile_of_own_nil' does not depend on any axioms" "$w/tests/library/axioms/Evidentc.Realization.Select.txt" \
      && pass "P10: Candidate.profile_eq and Candidate.profile_of_own_nil depend on no axiom" \
      || fail "P10: Candidate.profile_eq or Candidate.profile_of_own_nil depends on an axiom"
    echo "== E: imports"
    python3 -I "$t4/tools/imports.py" "$w" none Evidentc.Realization.Select Evidentc.Realization.Plan Evidentc.Realization.Offer Evidentc.Realization.Feasible \
      && python3 -I "$t4/tools/imports.py" "$w" none Evidentc.Realization.SelectControls Evidentc.Realization.Plan Evidentc.Realization.Offer Evidentc.Realization.Feasible \
      && pass "P10: imports at E" || fail "P10: imports at E"
    echo "== E: tool E"
    toole "$w" "$o/stmtdiff-S.txt" Evidentc.Realization.Select Evidentc.Realization.SelectControls
    toole "$w" "$o/stmtdiff-O.txt" Evidentc.Realization.Offer Evidentc.Realization.OfferExamples
  else
    (cd "$w" && lake build Evidentc.Realization.Select Evidentc.Realization.SelectControls) > "$o/build.log" 2>&1 \
      && pass "$c: Select and SelectControls build" || { tail "$o/build.log"; fail "$c: Select and SelectControls do not build"; }
    toole "$w" "$o/stmtdiff-S.txt" Evidentc.Realization.Select Evidentc.Realization.SelectControls
  fi

  trial_package "$c" "$w" "$o"
  local t="$w/research/realization-offer-trial-2"
  if [ "$c" = E ]; then
    echo "== E: the registered theorems"
    for n in P2a_profile_cD P2a_profile_cS P2a_profile_cF P2a_profile_hD P2a_profile_hS P2a_profile_hF \
             P2a_facts_cD P2a_facts_cS P2a_facts_cF P2a_facts_hD P2a_facts_hS P2a_facts_hF; do registered "$o" "$n" "P2(a)"; done
    registered "$o" P3b_excluded "P3(b)"
    registered "$o" P6_profile "P6"
    registered "$o" P7_perm "P7"
    for n in P8_chosen_meets P8_admitted_meets P8_supported; do registered "$o" "$n" "P8"; done
    for n in P40_facts_claims_perm P40_selectWith_claims_perm P40_realizesAbout_as_written; do registered "$o" "$n" "P40"; done
    registered "$o" B1 "B1"
    for n in D0 D0_P8 D6 D7 D8 D6_P8 D8_P8; do registered "$o" "$n" "discrimination"; done
    if registered "$o" N6_P3 "N6-P3 (Amendment 1)"; then echo ok > "$o/n6.txt"; else echo no > "$o/n6.txt"; fi
    for n in F2_6 F2_7 F2_8; do registered "$o" "$n" "rule F (post hoc, not counted)" | sed 's/^PASS /RULE-F /; s/^FAIL /RULE-F /'; done
    for n in U3_maxError U3_divisions; do registered "$o" "$n" "U3(c) at E"; done
    for n in P41_cD_same P41_cS_same P41_cF_same; do registered "$o" "$n" "P41(ii) (descriptive)"; done
    echo "== E: the identity check"
    python3 -I tools/identity.py "$t/OfferTrial/T5S.lean" && pass "identity check of profileM6, profileM7, profileM8" \
      || fail "identity check (the controls built on the failing profileMk are incomplete)"
    echo "== E: the W controls (mains/T5W.lean)"
    (cd "$t" && lake env lean --run mains/T5W.lean) > "$o/w.txt" 2> "$o/w.err" || { cat "$o/w.err"; incomplete "W: mains/T5W.lean did not run"; }
    cat "$o/w.txt"
    python3 -I tools/judge.py w "$o/w.txt"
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
  [ -f out/main/twins-records.txt.gz ] && [ -f out/E/twins-records.txt.gz ] \
    || { incomplete "P2(c): run comb main and comb E first"; return 0; }
  if cmp <(zcat out/main/twins-records.txt.gz) <(zcat out/E/twins-records.txt.gz); then
    pass "P2(c): the twins' records at main and E are byte-equal ($(zcat out/E/twins-records.txt.gz | wc -l) lines)"
  else
    diff <(zcat out/main/twins-records.txt.gz) <(zcat out/E/twins-records.txt.gz) | head -n 20; fail "P2(c): the twins' records differ"
  fi
  echo "trial 4's records at 7a527f6 and C1 had sha256 864517fe495ca8c02c742eb4abb97c4314c3b56edf421481127dd5b6f4c9f6f5 (context)"
}

p41() {
  [ -s out/main/print.txt ] && [ -s out/E/print.txt ] || { incomplete "P41: run comb main and comb E first"; return 0; }
  echo "P41(i) is judged by the guards P41.main (comb main) and P41.E (comb E) and their twins."
  python3 -I - out/main/print.txt out/E/print.txt <<'PY'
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
    print(f"P41(ii) {n} at E:    {y!r}")
    if x is None or y is None:
        print(f"P41(ii) {n}: missing"); continue
    removed = y.replace(", own := []", "")
    print(f"P41(ii) {n}: E with ', own := []' removed {'EQUALS' if removed == x else 'differs from'} main")
    norm = lambda s: re.sub(r"\s+", " ", s)
    removed_n = norm(y).replace(", own := []", "")
    print(f"P41(ii) {n}: with white space runs as one space, E with ', own := []' removed "
          f"{'EQUALS' if removed_n == norm(x) else 'differs from'} main")
PY
}

# --- P1, P1b ---------------------------------------------------------------------------------

p1() {
  [ -s out/main/stmtdiff-S.txt ] && [ -s out/E/stmtdiff-S.txt ] || { incomplete "P1: tool E outputs missing"; return 0; }
  python3 -I tools/classify.py p1 out/main/stmtdiff-S.txt out/E/stmtdiff-S.txt && pass "P1" || fail "P1"
}

p1b() {
  local w o=out/C1
  rm -rf "${o:?}"; mkdir -p "$o"; disk
  w=$(wt_add C1 "${PINNED[C1]}" | tail -n 1)
  (cd "$w" && lake build Evidentc.Realization.Select Evidentc.Realization.SelectControls) > "$o/build.log" 2>&1 \
    || { tail "$o/build.log"; incomplete "P1b: C1 does not build"; wt_remove C1; return 0; }
  toole "$w" "$o/stmtdiff-S.txt" Evidentc.Realization.Select Evidentc.Realization.SelectControls
  wt_remove C1
  echo "P1b(a) is the text check of integrity."
  [ -s out/E/stmtdiff-S.txt ] || { incomplete "P1b(b): tool E at E missing"; return 0; }
  python3 -I tools/classify.py p1b "$o/stmtdiff-S.txt" out/E/stmtdiff-S.txt && pass "P1b(b)" || fail "P1b(b)"
}

# --- Mutations, rule F, extra axiom ----------------------------------------------------------

mutation() {
  local l=$1 m o w t
  case "$l" in L6) m=M6 ;; L7) m=M7 ;; L8) m=M8 ;; *) die "mutation: L6, L7 or L8" ;; esac
  o="$here/out/$l"; rm -rf "${o:?}"; mkdir -p "$o"; disk
  w=$(wt_add "$l" "${PINNED[E]}" | tail -n 1)
  echo "$l: trial 4's tools/mutate.py $m (the same replacement text), applied to a worktree of E"
  python3 -I "$t4/tools/mutate.py" "$m" "$w" | sed "s/^$m: commit C1/$l (trial 4's $m; its label 'commit C1' is trial 4's, the worktree is E)/" \
    || { incomplete "$l: not applied"; wt_remove "$l"; return 0; }
  git -C "$w" diff
  (cd "$w" && lake build) > "$o/build.log" 2>&1
  local built=$?
  python3 -I "$t4/tools/errset.py" "$o/build.log" "$w" --quote | tee "$o/errset.txt"
  if [ "$built" -ne 0 ]; then
    echo "$l: the library does not build at E with $l."
    python3 -I tools/judge.py l "$l" no "$o/errset.txt" "$(cat out/E/n6.txt 2>/dev/null || echo absent)"
  else
    echo "$l: the library builds with $l; the trial package runs against it"
    t="$w/research/realization-offer-trial-2"; rm -rf "${t:?}"; mkdir -p "$t"
    python3 -I tools/package.py E "$here" "$t"
    (cd "$t" && lake build) > "$o/trial-build.log" 2>&1
    python3 -I "$t4/tools/errset.py" "$o/trial-build.log" "$t"
    python3 -I tools/judge.py preds "$o/trial-build.log" "$t" > "$o/failed-preds.txt"
    echo "predictions with a failing guard or theorem: $(tr '\n' ' ' < "$o/failed-preds.txt")"
    python3 -I tools/judge.py l "$l" yes "$o/errset.txt" "$(cat out/E/n6.txt 2>/dev/null || echo absent)" "$o/failed-preds.txt"
  fi
  wt_remove "$l"
}

rule_f() {
  python3 -I tools/judge.py rule-f out/L6/errset.txt out/L7/errset.txt out/L8/errset.txt out/E/trial-axioms.txt
}

extra_axiom() {
  local w o="$here/out/extra-axiom"
  rm -rf "${o:?}"; mkdir -p "$o"; disk
  w=$(wt_add extra-axiom "${PINNED[E]}" | tail -n 1)
  printf '\nnamespace Evidentc.Realization\n\naxiom trialScratchAxiom : True\n\ntheorem trialScratchUsesAxiom : True := trialScratchAxiom\n\nend Evidentc.Realization\n' >> "$w/$R/Select.lean"
  git -C "$w" diff
  (cd "$w" && bash tests/library/check.sh) > "$o/library-check.log" 2>&1
  local rc=$?
  grep -n "trialScratch" "$o/library-check.log" | head -n 10
  tail -n 3 "$o/library-check.log"
  if [ "$rc" -ne 0 ] && grep -q trialScratchAxiom "$o/library-check.log"; then
    pass "extra axiom at E: flagged by tests/library/check.sh (exit $rc)"
  else
    fail "extra axiom at E: not flagged (exit $rc)"
  fi
  wt_remove extra-axiom
}

# --- U1, U2, U3, U4 --------------------------------------------------------------------------

umods() { # commit: the modules of unit 5 there
  case "$1" in
    C2|H2) echo "Evidentc.Realization.Offer Evidentc.Realization.OfferExamples" ;;
    C6a|H3) echo "Evidentc.Realization.Offer Evidentc.Realization.OfferExamples Evidentc.Realization.Feasible Evidentc.Realization.FeasibleExamples" ;;
  esac
}

ucomb() { # A B: U1 (C2 H2) or U2 (C6a H3)
  local a=$1 b=$2 label wa wb mods
  case "$a" in C2) label=U1 ;; C6a) label=U2 ;; *) die "u: C2 H2 or C6a H3" ;; esac
  mods=$(umods "$a")
  mkdir -p "out/$a" "out/$b"; disk
  wa=$(wt_add "$a" "${PINNED[$a]}" | tail -n 1)
  # shellcheck disable=SC2086
  (cd "$wa" && lake build $mods) > "out/$a/build.log" 2>&1 \
    || { tail "out/$a/build.log"; fail "$label: unit 5's modules do not build at $a"; wt_remove "$a"; return 0; }
  # shellcheck disable=SC2086
  toole "$wa" "out/$a/stmtdiff-U.txt" $mods
  wt_remove "$a"; disk
  wb=$(wt_add "$b" "${PINNED[$b]}" | tail -n 1)
  (cd "$wb" && lake build) > "out/$b/build.log" 2>&1
  local built=$?
  tail -n 2 "out/$b/build.log"
  [ "$built" -eq 0 ] && pass "$label(d): $b builds" || fail "$label(d): $b does not build"
  if [ "$built" -eq 0 ]; then
    disk
    (cd "$wb" && bash tests/library/check.sh) > "out/$b/library-check.log" 2>&1
    local lc=$?
    tail -n 3 "out/$b/library-check.log"
    [ "$lc" -eq 0 ] && pass "$label(d): tests/library/check.sh at $b" || fail "$label(d): tests/library/check.sh at $b (exit $lc)"
    # shellcheck disable=SC2086
    toole "$wb" "out/$b/stmtdiff-U.txt" $mods
  fi
  wt_remove "$b"
  if [ -s "out/$a/stmtdiff-U.txt" ] && [ -s "out/$b/stmtdiff-U.txt" ]; then
    python3 -I tools/classify.py aux "out/$a/stmtdiff-U.txt" "out/$b/stmtdiff-U.txt" \
      && pass "$label(b): only auxiliary constants differ between $a and $b" || fail "$label(b): a non-auxiliary difference"
  else
    incomplete "$label(b): tool E output missing"
  fi
}

u3() {
  local w o=out/M51
  rm -rf "${o:?}"; mkdir -p "$o"; disk
  w=$(wt_add M51 "${PINNED[M51]}" | tail -n 1)
  (cd "$w" && lake build) > "$o/build.log" 2>&1
  local built=$?
  tail -n 2 "$o/build.log"
  [ "$built" -eq 0 ] && pass "U3(d): M51 builds" || { fail "U3(d): M51 does not build"; wt_remove M51; return 0; }
  disk
  (cd "$w" && bash tests/library/check.sh) > "$o/library-check.log" 2>&1
  local lc=$?
  tail -n 3 "$o/library-check.log"
  [ "$lc" -eq 0 ] && pass "U3(d): tests/library/check.sh at M51" || fail "U3(d): tests/library/check.sh at M51 (exit $lc)"
  toole "$w" "$o/stmtdiff-O.txt" Evidentc.Realization.Offer Evidentc.Realization.OfferExamples Evidentc.Realization.Metrics
  toole "$w" "$o/stmtdiff-SelectOnly.txt" Evidentc.Realization.Select
  toole "$w" "$o/stmtdiff-SelectMetrics.txt" Evidentc.Realization.Select Evidentc.Realization.Metrics
  toole "$w" "$o/stmtdiff-S.txt" Evidentc.Realization.Select Evidentc.Realization.SelectControls
  trial_package M51 "$w" "$o"
  for n in U3_maxError U3_divisions; do registered "$o" "$n" "U3(c) at M51"; done
  wt_remove M51
  echo "== U3(b): tool E on Offer, OfferExamples at E and on Offer, OfferExamples, Metrics at M51"
  if [ -s out/E/stmtdiff-O.txt ] && [ -s "$o/stmtdiff-O.txt" ]; then
    python3 -I tools/classify.py u3 out/E/stmtdiff-O.txt "$o/stmtdiff-O.txt" && pass "U3(b): the two sets of lines are equal apart from auxiliary constants" \
      || fail "U3(b): the two sets of lines differ"
  else incomplete "U3(b): tool E output missing"; fi
  local plain
  plain=$(python3 -I tools/classify.py only "$o/stmtdiff-SelectOnly.txt" "$o/stmtdiff-SelectMetrics.txt" | tee /dev/stderr | tail -n 1 | sed 's/.*not auxiliary: //')
  [ "$plain" = "Evidentc.Realization.Metrics.divisions Evidentc.Realization.Metrics.maxError" ] \
    && pass "U3(b): Metrics declares exactly Metrics.maxError and Metrics.divisions (apart from auxiliary constants)" \
    || fail "U3(b): Metrics declares: $plain"
  echo "== U4 (descriptive): tool E on Select and SelectControls at E and at M51"
  python3 -I tools/classify.py list out/E/stmtdiff-S.txt "$o/stmtdiff-S.txt"
}

case "${1:-}" in
  integrity) integrity ;;
  tool-e-selftest) tool_e_selftest ;;
  classifier-selftest) python3 -I tools/classify.py selftest && pass "classifier self-test" || fail "classifier self-test (P1, P1b incomplete)" ;;
  comb) [ $# -eq 2 ] && { [ "$2" = main ] || [ "$2" = E ]; } || die "usage: check.sh comb main|E"; comb "$2" ;;
  p2c) p2c ;;
  p41) p41 ;;
  p1) p1 ;;
  p1b) p1b ;;
  mutation) [ $# -eq 2 ] || die "usage: check.sh mutation L<k>"; mutation "$2" ;;
  rule-f) rule_f ;;
  extra-axiom) extra_axiom ;;
  u) [ $# -eq 3 ] || die "usage: check.sh u C2 H2 | u C6a H3"; ucomb "$2" "$3" ;;
  u3) u3 ;;
  cache-return) cache_return ;;
  *) sed -n '2,26p' "$0"; exit 2 ;;
esac
