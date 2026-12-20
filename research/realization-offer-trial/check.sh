#!/usr/bin/env bash
# The checks of the trial (PREREGISTRATION.md, Reproduction plan), one step at a time.
#
# Usage (from a full clone, at the trial commit, with a clean working tree):
#   RUSTUP_TOOLCHAIN=1.97.1 LEAN_NUM_THREADS=1 ./check.sh integrity
#   ... ./check.sh comb <combination>        C1 C2 C6a C3-raw C3-min C3-fix C4-raw C4-min C4-fix
#                                            C5-raw C5-fix C6b-raw C6b-fix C6c main
#   ... ./check.sh p2c                       P2(c): the twins' records at 7a527f6 and C1
#   ... ./check.sh p1                        P1: tool E between 7a527f6 and C1 (after `comb main`, `comb C1`)
#   ... ./check.sh tool-e-selftest           tool E's self-test, on 7a527f6 and a scratch change of it
#   ... ./check.sh p32                       P32(a), (b), (e) from the outputs of the combinations
#   ... ./check.sh mutation M<n>             one mutation, in a scratch worktree of its commit
#   ... ./check.sh extra-axiom <C> <S|O|F|axiom>
#   ... ./check.sh cache-return              move the build cache back to TRIAL_CACHE_HOME
#   ./run.sh runs them in the registered order and writes the log.
#
# Each combination is checked out in its own worktree, .work/<combination> (ignored), the trial's
# sources for it are copied into <worktree>/research/realization-offer-trial (tools/modules.py)
# and built there. Outputs go to out/<combination>/ (ignored). The build cache (.lake and
# std/.lake) moves with the worktree being built: TRIAL_CACHE_HOME names where it is at the
# start, and `cache-return` moves it back. One build at a time. Each step prints `PASS <what>`,
# `FAIL <what>` or `INCOMPLETE <what>` lines for what it checks, and exits 0 when it ran to the
# end (a FAIL is a result, not an error of the script), 1 when it could not run.
set -uo pipefail

here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
repo=$(git rev-parse --show-toplevel)
[ -d "$HOME/.elan/bin" ] && export PATH="$HOME/.elan/bin:$PATH"
export LC_ALL=C
mkdir -p out .work

die() { echo "ERROR: $*" >&2; exit 1; }
pass() { echo "PASS $*"; }
fail() { echo "FAIL $*"; }
incomplete() { echo "INCOMPLETE $*"; }

# The commits that PREREGISTRATION.md (with Amendment 1) pins.
declare -A PINNED=(
  [main]=7a527f6e564fc6972e9227ed6d2736a50815bbd5
  [C1]=140d63b9212e8b6d8ec798c681d7fd10f7749b9a
  [C2]=5033e8012ef3e1d66ef24fbc33b1fa04e2b94c2f
  [C6a]=c97b816dae44866d933214413355db09cd3775d0
  [C6b-fix]=04d801f334831c7663f617e4ee985643ba126793
  [C3-fix]=ff60cbd27b3f0cfc63a8ab00f7f423b4d1f7b7ba
  [C4-fix]=41917da6a5acc49d2d92be35bc8259d4600de179
)
PREREG=5511130e6a4169244aadc24919516f8c227b21dd

# The commit of a combination: the pinned one (and its tag, when present, must name it), or the
# tag `trial/realization-offer/<combination>` for a commit that the trial creates.
sha_of() {
  local c=$1 tag="trial/realization-offer/$1" t=""
  t=$(git rev-parse -q --verify "refs/tags/$tag^{commit}" 2>/dev/null || true)
  if [ -n "${PINNED[$c]:-}" ]; then
    if [ -n "$t" ] && [ "$t" != "${PINNED[$c]}" ]; then
      die "the tag $tag names $t, not the pinned ${PINNED[$c]}"
    fi
    echo "${PINNED[$c]}"
  elif [ -n "$t" ]; then
    echo "$t"
  else
    echo ""
  fi
}

# --- The build cache -------------------------------------------------------------------------

cache_state=.work/cache-at
cache_to() { # move the cache (.lake, std/.lake) into the worktree $1
  local dst=$1 src
  src=$(cat "$cache_state" 2>/dev/null || echo "${TRIAL_CACHE_HOME:-}")
  [ -n "$src" ] || { echo "cache: no TRIAL_CACHE_HOME; building without a cache"; return 0; }
  [ "$src" = "$dst" ] && return 0
  if [ -d "$src/.lake" ]; then
    rm -rf "$dst/.lake" "$dst/std/.lake"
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
    rm -rf "$home/.lake" "$home/std/.lake"
    mv "$src/.lake" "$home/.lake"
    [ -d "$src/std/.lake" ] && mv "$src/std/.lake" "$home/std/.lake"
  fi
  echo "$home" > "$cache_state"
  echo "cache: returned to $home"
}

# --- Worktrees -------------------------------------------------------------------------------

wt_add() { # name sha
  local w=.work/$1
  if [ ! -d "$w" ]; then
    git worktree add --detach "$w" "$2" >/dev/null 2>&1 || die "cannot create the worktree $w at $2"
  fi
  [ "$(git -C "$w" rev-parse HEAD)" = "$2" ] || die "$w is not at $2"
  cache_to "$here/$w"
  echo "$here/$w"
}

wt_remove() { # name (the cache stays where it is until the next worktree or cache-return)
  local w=.work/$1
  [ -d "$w" ] || return 0
  if [ "$(cat "$cache_state" 2>/dev/null)" = "$here/$w" ]; then
    local home=${TRIAL_CACHE_HOME:-}
    [ -n "$home" ] && cache_return
  fi
  git worktree remove --force "$w" >/dev/null 2>&1 || rm -rf "$w"
  git worktree prune
}

# --- Integrity -------------------------------------------------------------------------------

integrity() {
  echo "commit: $(git rev-parse HEAD)"
  echo "preregistration commit: $PREREG"
  if [ -n "$(git status --porcelain -- .)" ]; then
    echo "working tree: changes under research/realization-offer-trial (not committed)"
  else
    echo "working tree: clean under research/realization-offer-trial"
  fi
  lean --version; lake --version; rustc --version; naga --version 2>&1 | head -n 1; python3 -I --version
  rustc --version | grep -q '^rustc 1\.97\.1 ' && pass "rustc 1.97.1" || incomplete "rustc is not 1.97.1 (P25)"
  naga --version 2>&1 | grep -q '30\.0\.2' && pass "naga-cli 30.0.2" || incomplete "naga-cli is not 30.0.2 (P25)"

  echo "== oracles A and E: SHA-256, unchanged since the preregistration commit"
  if (cd oracle && sha256sum -c SHA256SUMS) && git diff --quiet "$PREREG" HEAD -- oracle/ \
      && git diff --quiet HEAD -- oracle/ \
      && grep -q '^421655827a22e1d89bfb290233b59b193a96ecd96c38ee3fd541883fb5d6452f  select_oracle.py$' oracle/SHA256SUMS \
      && grep -q '^02a5566a13e5cebae516243d55024b81dddf4322fcf9a10081c36b48b412777f  stmtdiff/StmtDiff.lean$' oracle/SHA256SUMS; then
    pass "oracle hashes"
  else
    fail "oracle hashes (every row that uses an oracle is incomplete)"
  fi
  echo "== a copy of select_oracle.py with one byte changed fails the hash check"
  python3 -I -c 'import sys; b=bytearray(open(sys.argv[1],"rb").read()); b[100]^=1; open(sys.argv[2],"wb").write(bytes(b))' \
    oracle/select_oracle.py out/oracle_changed.py
  if [ "$(sha256sum out/oracle_changed.py | cut -d' ' -f1)" != 421655827a22e1d89bfb290233b59b193a96ecd96c38ee3fd541883fb5d6452f ]; then
    pass "changed oracle copy fails the hash check"
  else
    fail "changed oracle copy passes the hash check"
  fi
  rm -f out/oracle_changed.py

  echo "== compare.py self-test"
  python3 -I compare.py --selftest && pass "compare.py self-test" || fail "compare.py self-test (every grid row is incomplete)"

  echo "== oracle A self-test, then its grid"
  if bash oracle/select_selftest.sh > out/oracleA_selftest.log 2>&1; then
    tail -n 5 out/oracleA_selftest.log; pass "oracle A self-test"
  else
    cat out/oracleA_selftest.log; fail "oracle A self-test (every grid row is incomplete)"
  fi
  python3 -I oracle/select_oracle.py > out/oracleA.jsonl
  echo "oracle A: $(wc -l < out/oracleA.jsonl) lines, sha256 $(sha256sum out/oracleA.jsonl | cut -d' ' -f1)"
  [ "$(wc -l < out/oracleA.jsonl)" -eq 102400 ] && pass "oracle A: 102400 lines" || fail "oracle A line count"
  gzip -f out/oracleA.jsonl  # disk; read back with zcat

  echo "== oracle B (trial 3), extracted from e66623c, its hashes and its self-test"
  mkdir -p out/oracleB
  for f in oracle.py SPEC.md selftest.sh; do
    git show "e66623c76177878f29c148bf459751e50cbcddad:experiments/realization-plan-check/oracle/$f" > "out/oracleB/$f"
  done
  if (cd out/oracleB && sha256sum -c - <<'SUMS'
4266ad42039f5e671dbf194e1c4406b1625fa05bb801b2943728bcd867158cad  oracle.py
c7580600e9630ddf5884758feb1198363bcffad059f5e9e69722b72e319412ac  SPEC.md
9d1ffff1b923ea5006eb7de29a4aa97f4f5ca61f5832291334460e02d71398b9  selftest.sh
SUMS
  ); then
    pass "oracle B hashes"
  else
    fail "oracle B hashes (P25 incomplete)"
  fi
  if (cd out/oracleB && bash selftest.sh) > out/oracleB_selftest.log 2>&1 && [ "$(tail -n 1 out/oracleB_selftest.log)" = "SELFTEST OK" ]; then
    pass "oracle B self-test"
  else
    tail -n 20 out/oracleB_selftest.log; fail "oracle B self-test (P25 incomplete)"
  fi

  echo "== trial 2's sources at 13ee239 (P2(b))"
  local t2=experiments/realization-product-path
  local ok=1
  while read -r path sum; do
    got=$(git show "13ee2394d474d14096c2ba056fd78b6868150672:$t2/$path" | sha256sum | cut -d' ' -f1)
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

  echo "== R1: the reused blobs at main, C1, C2 and C6a"
  ok=1
  while read -r path blob; do
    for c in main C1 C2 C6a; do
      got=$(git rev-parse "${PINNED[$c]}:$path")
      echo "$c $path $got"
      [ "$got" = "$blob" ] || ok=0
    done
  done <<'BLOBS'
Evidentc/Realization/Plan.lean a418474b667c211e554bf97b7c16f12bb5308e78
Evidentc/Realization/Examples.lean 35389fd742cc6b152d367540c6a463de3a8aa6fa
Evidentc/Realization/Negative.lean a9c1915737939c0c68511c000ca4ffdf8b9901f4
Evidentc/Backend/Count.lean f73e04f72bd93a7a01d73f569119eb788ae84d92
std/Evident/Computation/Quality.lean 5923a7e798ec90831469b64a2dc4971b4c344df0
std/Evident/Computation/Realization.lean 75afe0243bebc36a91a8edd491233e15c32e95c3
std/Evident/Verification/Assurance.lean 00c1a8a98b829dda9ba9c230fd14dde07297fef8
BLOBS
  [ "$ok" = 1 ] && pass "R1" || fail "R1 (the reused rows are incomplete)"

  echo "== the blob condition for S, and the blobs of O and F"
  ok=1
  while read -r c path blob; do
    got=$(git rev-parse "${PINNED[$c]}:$path")
    echo "$c $path $got"
    [ "$got" = "$blob" ] || ok=0
  done <<'BLOBS'
C1 Evidentc/Realization/Select.lean 901c1f1973cc2792de2551173937caea0b6a23bd
C2 Evidentc/Realization/Select.lean 901c1f1973cc2792de2551173937caea0b6a23bd
C6a Evidentc/Realization/Select.lean 901c1f1973cc2792de2551173937caea0b6a23bd
C1 Evidentc/Realization/SelectControls.lean 1feca24f7ec2e26beabf265ed1c664eec2dbad0e
C2 Evidentc/Realization/SelectControls.lean 1feca24f7ec2e26beabf265ed1c664eec2dbad0e
C6a Evidentc/Realization/SelectControls.lean 1feca24f7ec2e26beabf265ed1c664eec2dbad0e
C1 Evidentc/Realization/Offer.lean e79ed8f1ea6df254a74f2f5b86a93f239f230a6e
C1 Evidentc/Realization/OfferExamples.lean 2d35b4cbeb8ea844f5ceb83a30c9d8ce417d03c7
C2 Evidentc/Realization/Offer.lean 5a78d7ea0ad0d8c8049a6ed57e39864464a708d2
C2 Evidentc/Realization/OfferExamples.lean c0c26935cdf1efbe3c3e64c2d7bf2fd6fa3b5eac
C6a Evidentc/Realization/Offer.lean 5a78d7ea0ad0d8c8049a6ed57e39864464a708d2
C6a Evidentc/Realization/OfferExamples.lean c0c26935cdf1efbe3c3e64c2d7bf2fd6fa3b5eac
C6a Evidentc/Realization/Feasible.lean cafd815948eb936e26efbc5e24858cf168252e55
C6a Evidentc/Realization/FeasibleExamples.lean 7b5a70162ad952f7df7394792e5945ba25fc8860
C6b-fix Evidentc/Realization/Select.lean f083be5bbd859ea758c08a8d7099e4c7e4ce0ef0
C6b-fix Evidentc/Realization/SelectControls.lean c308eecba0c0d71d87449b273067ef819945864e
C6b-fix Evidentc/Realization/Offer.lean 43fb58bf910faad6af0d3f1665c4a586effb7f84
C6b-fix Evidentc/Realization/OfferExamples.lean f6d1e41c13ddbf2f96dac77b84dd98c454cd2bd8
C6b-fix Evidentc/Realization/Feasible.lean 8c993189609038abbc97092b16b540efae257080
C6b-fix Evidentc/Realization/FeasibleExamples.lean 7b5a70162ad952f7df7394792e5945ba25fc8860
C6b-fix Evidentc/Realization/SelectChecks.lean 94ccf508a0af67b1359575fefd796ef891db6ed1
C3-fix Evidentc/Realization/Select.lean f083be5bbd859ea758c08a8d7099e4c7e4ce0ef0
C3-fix Evidentc/Realization/SelectControls.lean c308eecba0c0d71d87449b273067ef819945864e
C3-fix Evidentc/Realization/Offer.lean 778f42cfdb731ed901b5a232cfb10e861237c581
C3-fix Evidentc/Realization/OfferExamples.lean ca643b2c41683c15dbbe7a945e67999043a31489
C4-fix Evidentc/Realization/Select.lean 48532fb65840642af7e6f803a599404e14478360
C4-fix Evidentc/Realization/SelectChecks.lean 94ccf508a0af67b1359575fefd796ef891db6ed1
C4-fix Evidentc/Realization/SelectControls.lean 1feca24f7ec2e26beabf265ed1c664eec2dbad0e
C4-fix Evidentc/Realization/Offer.lean 65cb679ae7a50417bb09fdf3ca8debe1acc4fb53
C4-fix Evidentc/Realization/OfferExamples.lean 2d35b4cbeb8ea844f5ceb83a30c9d8ce417d03c7
BLOBS
  [ "$ok" = 1 ] && pass "blob condition and pinned blobs" || fail "a pinned blob differs (its rows are incomplete)"

  echo "== R2: P2 is the condition (checked by comb C1); the earlier blobs"
  for b in c6171476d985 ec2f2b94debbdddc24a6ac34267933f340740e35; do
    git cat-file -e "$b" 2>/dev/null && echo "blob $b present" || echo "blob $b not in this clone"
  done
  echo "== the files changed since the preregistration commit are under research/realization-offer-trial or the record"
  outside=$(git diff --name-only "$PREREG" -- "$repo" | grep -v '^research/realization-offer-trial/' \
    | grep -vx 'docs/incubation/realization-offer.md' || true)
  [ -z "$outside" ] && pass "no file outside the trial is changed" || { echo "$outside"; fail "files outside the trial changed"; }
}

# run_main <Main> args...: run in the trial package's directory; builds and runs the compiled
# executable of mains/<Main>.lean (deviation D6). Logs the build to $o/exe-build.log.
run_main() {
  local exe
  exe=$(echo "$1" | tr '[:upper:]' '[:lower:]'); shift
  lake build "$exe" >> "$o/exe-build.log" 2>&1 || { tail -n 20 "$o/exe-build.log" >&2; return 1; }
  ".lake/build/bin/$exe" "$@"
}

# run_grid MODE: the grid executable on GRID_JOBS (default 4) contiguous chunks of the cells in
# parallel, joined in order (deviation D9); fails if any chunk fails.
run_grid() {
  local mode=$1 n=${GRID_JOBS:-4} k pids=() rc=0
  lake build grid >> "$o/exe-build.log" 2>&1 || { tail -n 20 "$o/exe-build.log" >&2; return 1; }
  for ((k = 0; k < n; k++)); do
    .lake/build/bin/grid "$mode" "$k" "$n" > "$o/.chunk$k" 2> "$o/.chunk$k.err" &
    pids+=($!)
  done
  for k in "${!pids[@]}"; do wait "${pids[$k]}" || { rc=1; cat "$o/.chunk$k.err" >&2; }; done
  for ((k = 0; k < n; k++)); do cat "$o/.chunk$k"; rm -f "$o/.chunk$k" "$o/.chunk$k.err"; done
  return $rc
}

# --- One combination -------------------------------------------------------------------------

# Modules of S, O and F present in a worktree.
sof_modules() {
  local w=$1 out=""
  for m in Select SelectControls Offer OfferExamples Feasible; do
    [ -f "$w/Evidentc/Realization/$m.lean" ] && out="$out Evidentc.Realization.$m"
  done
  echo "$out"
}

shard_counts() { # worktree outdir
  local w=$1 o=$2
  for m in Select SelectControls Offer OfferExamples Feasible SelectChecks; do
    local f="$w/tests/library/axioms/Evidentc.Realization.$m.txt"
    [ -f "$f" ] && python3 -I tools/shards.py count "$f" | tee -a "$o/shards.txt"
  done
}

expect_count() { # outdir module n label
  local line
  line=$(grep "Evidentc.Realization.$2.txt:" "$1/shards.txt" | head -n 1)
  if echo "$line" | grep -q ": $3 theorems; 0 with another axiom"; then pass "$4: shard of $2 has $3 theorems, each on the three axioms"
  else fail "$4: shard of $2: ${line:-absent} (expected $3)"; fi
}

comb() {
  local c=$1 sha w o t
  sha=$(sha_of "$c")
  [ -n "$sha" ] || { incomplete "$c: no commit (no tag trial/realization-offer/$c): every row of $c is incomplete"; return 0; }
  o="$here/out/$c"; rm -rf "$o"; mkdir -p "$o"
  echo "== $c at $sha"
  w=$(wt_add "$c" "$sha" | tail -n 1)
  for f in Select SelectControls SelectChecks Offer OfferExamples Feasible FeasibleExamples Plan; do
    b=$(git -C "$w" rev-parse "HEAD:Evidentc/Realization/$f.lean" 2>/dev/null || echo absent)
    echo "blob $c Evidentc/Realization/$f.lean $b"
  done

  case "$c" in
    C3-raw|C5-raw|C6b-raw|C5-fix|C6c)
      echo "== $c: the merge rule's regeneration of the axiom shards (tests/library/check.sh --update; not committed)"
      (cd "$w" && bash tests/library/check.sh --update) > "$o/regen.log" 2>&1
      echo "regeneration exit: $?"; tail -n 5 "$o/regen.log"
      git -C "$w" diff -- tests/library/axioms > "$o/shard-regen.diff"
      echo "shard diff after regeneration ($(wc -l < "$o/shard-regen.diff") lines):"
      cat "$o/shard-regen.diff" ;;
  esac
  echo "== $c: lake build of the library"
  (cd "$w/std" && lake build) > "$o/build-std.log" 2>&1
  (cd "$w" && lake build) > "$o/build.log" 2>&1
  local built=$?
  tail -n 3 "$o/build.log"
  case "$c" in
    C3-raw) python3 -I tools/errset.py "$o/build.log" "$w" --expect $(cat expected/P26.txt) \
              && pass "P26: the error set" || fail "P26: the error set" ;;
    C4-raw) python3 -I tools/errset.py "$o/build.log" "$w" --expect $(cat expected/P29.txt) \
              && pass "P29: the error set" || fail "P29: the error set" ;;
    C5-raw|C6b-raw) python3 -I tools/errset.py "$o/build.log" "$w" --expect $(cat expected/P26.txt expected/P29.txt) \
              && pass "P32(d): the error set at $c" || fail "P32(d): the error set at $c" ;;
    *) python3 -I tools/errset.py "$o/build.log" "$w" ;;
  esac
  if [ "$built" -ne 0 ]; then
    echo "$c: the library does not build; the other observations: not built"
    case "$c" in C3-raw|C4-raw|C5-raw|C6b-raw) ;; *) fail "$c: build" ;; esac
    wt_remove "$c"
    return 0
  fi
  case "$c" in C3-raw|C4-raw|C5-raw|C6b-raw) fail "$c builds (P26/P29/P32(d) predict errors)";; esac
  pass "$c: the library builds"

  echo "== $c: tests/library/check.sh"
  (cd "$w" && bash tests/library/check.sh) > "$o/library-check.log" 2>&1
  local lc=$?
  tail -n 5 "$o/library-check.log"
  [ "$lc" -eq 0 ] && pass "$c: tests/library/check.sh" || fail "$c: tests/library/check.sh (exit $lc)"
  shard_counts "$w" "$o"
  case "$c" in
    C1) expect_count "$o" Select 102 P10; expect_count "$o" SelectControls 37 P10
        expect_count "$o" Offer 10 P24-O; expect_count "$o" OfferExamples 2 P24-O ;;
    C2) expect_count "$o" Offer 13 P24-O; expect_count "$o" OfferExamples 2 P24-O ;;
    C6a) expect_count "$o" Offer 13 P24-O; expect_count "$o" OfferExamples 2 P24-O
         expect_count "$o" Feasible 19 P24-F ;;
    C6b-fix) expect_count "$o" Select 149 "P32(c)"; expect_count "$o" SelectControls 41 "P32(c)"
             expect_count "$o" Offer 14 "P32(c)"; expect_count "$o" OfferExamples 3 "P32(c)"
             expect_count "$o" Feasible 19 "P32(c)"; expect_count "$o" SelectChecks 50 "P32(c)" ;;
    C6c) if grep -q 'with another axiom' "$o/shards.txt" && ! grep -q ' [1-9][0-9]* with another axiom' "$o/shards.txt"; then
           pass "P32(c): at C6c every theorem is on the three axioms (counts recorded)"
         else fail "P32(c): at C6c a theorem depends on another axiom"; fi ;;
  esac

  echo "== $c: imports"
  case "$c" in
    C1|C2|C6a)
      python3 -I tools/imports.py "$w" none Evidentc.Realization.Select Evidentc.Realization.Plan Evidentc.Realization.Offer Evidentc.Realization.Feasible \
        && python3 -I tools/imports.py "$w" none Evidentc.Realization.SelectControls Evidentc.Realization.Plan Evidentc.Realization.Offer Evidentc.Realization.Feasible \
        && pass "P10 imports at $c" || fail "P10 imports at $c"
      python3 -I tools/imports.py "$w" none Evidentc Evidentc.Realization.Offer Evidentc.Realization.OfferExamples Evidentc.Realization.Feasible Evidentc.Realization.FeasibleExamples \
        && python3 -I tools/imports.py "$w" direct Evidentc.Realization.Offer | grep -qx Evidentc.Realization.Plan \
        && python3 -I tools/imports.py "$w" direct Evidentc.Realization.Offer | grep -qx Evidentc.Realization.Select \
        && python3 -I tools/imports.py "$w" none Evidentc.Realization.Plan Evidentc.Realization.Select Evidentc.Realization.Offer Evidentc.Realization.OfferExamples Evidentc.Realization.Feasible Evidentc.Realization.FeasibleExamples \
        && pass "P24-O imports at $c" || fail "P24-O imports at $c"
      if [ "$c" = C6a ]; then
        python3 -I tools/imports.py "$w" direct Evidentc.Realization.Feasible | grep -qx Evidentc.Realization.Offer \
          && python3 -I tools/imports.py "$w" only-via Evidentc.Realization.Feasible Evidentc.Realization.Offer Evidentc.Realization.Plan Evidentc.Realization.Select \
          && pass "P24-F imports at C6a" || fail "P24-F imports at C6a"
      fi ;;
  esac

  echo "== $c: tool E on the modules of S, O and F present"
  local mods
  mods=$(sof_modules "$w")
  # shellcheck disable=SC2086
  (cd "$w" && lake env lean --run "$here/oracle/stmtdiff/StmtDiff.lean" $mods) > "$o/stmtdiff.txt" 2> "$o/stmtdiff.err"
  [ $? -eq 0 ] && echo "tool E: $(wc -l < "$o/stmtdiff.txt") lines" || { cat "$o/stmtdiff.err"; incomplete "tool E at $c"; }
  (cd "$w" && lake env lean --run "$here/oracle/stmtdiff/StmtDiff.lean" Evidentc.Realization.Select Evidentc.Realization.SelectControls) \
    > "$o/stmtdiff-S.txt" 2>> "$o/stmtdiff.err" || true

  # The trial's sources for this combination.
  case "$c" in C3-raw|C4-raw|C5-raw|C6b-raw) wt_remove "$c"; return 0;; esac
  t="$w/research/realization-offer-trial"
  rm -rf "$t"; mkdir -p "$t"
  python3 -I tools/modules.py "$c" "$here" "$t" || { incomplete "$c: no module set"; wt_remove "$c"; return 0; }

  echo "== $c: lake build of the trial's modules"
  (cd "$t" && lake build) > "$o/trial-build.log" 2>&1
  local tb=$?
  tail -n 3 "$o/trial-build.log"
  python3 -I tools/errset.py "$o/trial-build.log" "$t"
  [ "$tb" -eq 0 ] && pass "$c: every guard and theorem of the trial" || fail "$c: the trial's build (see the error set: each failing guard or theorem falsifies its prediction)"

  echo "== $c: the guard twins"
  rm -rf "$o/twins"
  python3 -I tools/twins.py "$t" "$o/twins" && pass "$c: as many twins as guards per prediction" || fail "$c: twins and guards differ"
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
  python3 -I tools/shards.py count "$o/trial-axioms.txt" "$(grep -c '^#print' "$t/Axioms.lean")" \
    && pass "$c: the trial's theorems on the three axioms" || fail "$c: the trial's theorems' axioms"

  echo "== $c: runs"
  case "$c" in
    main|C1)
      (cd "$t" && run_main Twins) > "$o/twins-records.txt" 2> "$o/run.err" || { cat "$o/run.err"; incomplete "P2(c): the twins' run at $c"; }
      echo "twins' records at $c: $(wc -l < "$o/twins-records.txt") lines, sha256 $(sha256sum "$o/twins-records.txt" | cut -d' ' -f1)" ;;
  esac
  case "$c" in
    C2|C6a|C5-fix|C6b-fix|C6c)
      (cd "$t" && run_grid plain) > "$o/plain.jsonl" 2> "$o/run.err" || { cat "$o/run.err"; incomplete "$c: the plain grid"; }
      (cd "$t" && run_grid aux-plain) > "$o/aux-plain.jsonl" 2>> "$o/run.err" || incomplete "$c: the auxiliary plain grid"
      echo "plain: $(wc -l < "$o/plain.jsonl") lines, sha256 $(sha256sum "$o/plain.jsonl" | cut -d' ' -f1)"
      python3 -I compare.py <(zcat out/oracleA.jsonl.gz) "$o/plain.jsonl" --mode plain > "$o/compare-plain.txt"
      local cp=$?
      tail -n 1 "$o/compare-plain.txt"; head -n 20 "$o/compare-plain.txt"
      [ "$cp" -eq 0 ] && pass "$c: plain grid equals oracle A (P16 at C2/C6a)" || fail "$c: plain grid differs from oracle A"
      python3 -I tools/grid_checks.py plain "$o/plain.jsonl" "$o/aux-plain.jsonl" ;;
  esac
  case "$c" in
    C6a|C6b-fix|C6c)
      (cd "$t" && run_grid feasible) > "$o/feasible.jsonl" 2>> "$o/run.err" || incomplete "$c: the feasible grid"
      (cd "$t" && run_grid aux-feasible) > "$o/aux-feasible.jsonl" 2>> "$o/run.err" || incomplete "$c: the auxiliary feasible grid"
      echo "feasible: $(wc -l < "$o/feasible.jsonl") lines, sha256 $(sha256sum "$o/feasible.jsonl" | cut -d' ' -f1)"
      python3 -I compare.py <(zcat out/oracleA.jsonl.gz) "$o/feasible.jsonl" --mode feasible > "$o/compare-feasible.txt"
      local cf=$?
      tail -n 1 "$o/compare-feasible.txt"; head -n 20 "$o/compare-feasible.txt"
      [ "$cf" -eq 0 ] && pass "$c: feasible grid equals oracle A (P19 at C6a)" || fail "$c: feasible grid differs from oracle A"
      python3 -I tools/grid_checks.py feasible "$o/feasible.jsonl" "$o/aux-feasible.jsonl" "$o/plain.jsonl" ;;
  esac
  case "$c" in
    C3-min|C3-fix)
      (cd "$t" && run_main Allowing) > "$o/allowing.jsonl" 2> "$o/run.err" || { cat "$o/run.err"; incomplete "$c: the allowing grid"; }
      python3 -I tools/grid_checks.py allowing "$o/allowing.jsonl" "$([ "$c" = C3-min ] && echo p27 || echo p28)" ;;
    C4-min|C4-fix)
      (cd "$t" && run_main Checks) > "$o/checks.jsonl" 2> "$o/run.err" || { cat "$o/run.err"; incomplete "$c: the checks grid"; }
      python3 -I tools/grid_checks.py checks "$o/checks.jsonl" "$([ "$c" = C4-min ] && echo p30 || echo p31)" ;;
  esac
  case "$c" in
    C2|C6a)
      echo "== $c: P23 (the scan of the use path)"
      python3 -I tools/scan_path.py OfferTrial/Path.lean plain && pass "P23-O scan" || fail "P23-O scan"
      [ "$c" = C6a ] && { python3 -I tools/scan_path.py OfferTrial/Path.lean feasible && pass "P23-F scan" || fail "P23-F scan"; }
      echo "== $c: the literal texts and the texts of the use path (section C, P25)"
      for x in direct split fixed; do
        (cd "$t" && run_main Texts literal "$x") > "$o/L_$x.txt"
        (cd "$t" && run_main Texts path "$x") > "$o/path_$x.txt"
      done
      if (cd "$o" && sha256sum -c - <<'SUMS'
f1a53c952cd3e61fcfea6bb5c5edaa633ea2eb2d958b130d587151f63b35e43b  L_direct.txt
a993ce48a65d77467576ff549671d0beb91a0817357d1d9c60cbd7242c7da20b  L_split.txt
35a9de966286c41573b35d379906ebd29defff63415cdea5a3bf31f05e167475  L_fixed.txt
f1a53c952cd3e61fcfea6bb5c5edaa633ea2eb2d958b130d587151f63b35e43b  path_direct.txt
a993ce48a65d77467576ff549671d0beb91a0817357d1d9c60cbd7242c7da20b  path_split.txt
35a9de966286c41573b35d379906ebd29defff63415cdea5a3bf31f05e167475  path_fixed.txt
SUMS
      ); then pass "$c: literal and generated texts equal the pinned SHA-256"; else fail "$c: a text differs from its pinned SHA-256"; fi
      p25 "$c" "$o" ;;
  esac
  gzip -f "$o"/*.jsonl 2>/dev/null  # disk; read back with zcat
  wt_remove "$c"
}

# --- P25: the generated code (context row) -------------------------------------------------------

p25() {
  local c=$1 o=$2 d
  for x in direct split; do
    d="$o/rust_$x"; mkdir -p "$d"
    cp tools/driver.rs "$d/driver.rs"; cp "$o/path_$x.txt" "$d/scale.rs"
    if rustc --edition=2021 -Dwarnings -O "$d/driver.rs" -o "$d/driver" > "$d/rustc.log" 2>&1; then
      "$d/driver" > "$d/run.txt"; rm -f "$d/driver"
      if python3 -I out/oracleB/oracle.py --accuracy within:2 --name "$x" < "$d/run.txt" > "$d/judge.log" 2>&1 \
          && [ "$(tail -n 1 "$d/judge.log")" = "$x: PASS" ]; then
        pass "P25 ($c): oracle B accepts the run of $x at within:2"
      else
        tail -n 3 "$d/judge.log"; fail "P25 ($c): oracle B does not accept the run of $x"
      fi
      rm -f "$d/run.txt"
    else
      cat "$d/rustc.log"; fail "P25 ($c): rustc does not compile $x"
    fi
  done
  cp "$o/path_fixed.txt" "$o/fixed.wgsl"
  naga "$o/fixed.wgsl" > "$o/naga.log" 2>&1 && pass "P25 ($c): naga validates the WGSL of fixed (validation only)" \
    || { cat "$o/naga.log"; fail "P25 ($c): naga rejects the WGSL of fixed"; }
}

# --- P2(c), P1, tool E's self-test, P32 ---------------------------------------------------------

p2c() {
  [ -f out/main/twins-records.txt ] && [ -f out/C1/twins-records.txt ] \
    || { incomplete "P2(c): run \`comb main\` and \`comb C1\` first"; return 0; }
  if cmp out/main/twins-records.txt out/C1/twins-records.txt; then
    pass "P2(c): the twins' records at 7a527f6 and C1 are byte-equal ($(wc -l < out/C1/twins-records.txt) lines)"
  else
    diff out/main/twins-records.txt out/C1/twins-records.txt | head -n 20
    fail "P2(c): the twins' records differ"
  fi
}

p1() {
  [ -s out/main/stmtdiff-S.txt ] && [ -s out/C1/stmtdiff-S.txt ] || { incomplete "P1: tool E outputs missing"; return 0; }
  python3 -I tools/stmtdiff_classify.py p1 out/main/stmtdiff-S.txt out/C1/stmtdiff-S.txt \
    && pass "P1" || fail "P1"
}

tool_e_selftest() {
  # ENV_A and ENV_B must both be built at once: ENV_A holds the build cache, ENV_B gets a copy
  # of the root build (the scratch change rebuilds part of it) and a link to the unchanged std
  # build. The copy is deleted at the end.
  local a b
  a=$(wt_add main "${PINNED[main]}" | tail -n 1)
  (cd "$a" && lake build Evidentc.Realization.Select) > out/selftest-main-build.log 2>&1 || { incomplete "tool E self-test: main does not build"; return 0; }
  b="$here/.work/main-scratch"
  git worktree add --detach "$b" "${PINNED[main]}" >/dev/null 2>&1 || die "cannot create $b"
  cp -a "$a/.lake" "$b/.lake"
  ln -s "$a/std/.lake" "$b/std/.lake"
  local f="$b/Evidentc/Realization/Select.lean"
  sed -i 's/^    (ks : List Candidate) : (selectWith p q ks).profile = some p := by$/    (ks : List Candidate) : some p = (selectWith p q ks).profile := by/' "$f"
  git -C "$b" diff --stat
  git -C "$b" diff --quiet && { incomplete "tool E self-test: the scratch change did not apply"; }
  (cd "$b" && lake build Evidentc.Realization.Select) > out/selftest-scratch-build.log 2>&1 || { tail out/selftest-scratch-build.log; incomplete "tool E self-test: the scratch change does not build"; }
  if bash oracle/stmtdiff/selftest.sh "$a" "$b" expected/stmtdiff_selftest.diff Evidentc.Realization.Select; then
    pass "tool E self-test"
  else
    fail "tool E self-test (P1 incomplete)"
  fi
  rm -rf "$b/.lake" "$b/std/.lake"
  git worktree remove --force "$b" >/dev/null 2>&1 || rm -rf "$b"
  git worktree prune
  wt_remove main
}

p32() {
  python3 -I tools/grid_checks.py same <(zcat out/C2/plain.jsonl.gz) <(zcat out/C5-fix/plain.jsonl.gz)
  for c in C6b-fix C6c; do
    python3 -I tools/grid_checks.py same <(zcat out/C6a/plain.jsonl.gz) <(zcat "out/$c/plain.jsonl.gz")
    python3 -I tools/grid_checks.py same <(zcat out/C6a/feasible.jsonl.gz) <(zcat "out/$c/feasible.jsonl.gz")
    python3 -I tools/stmtdiff_classify.py p32b out/C6a/stmtdiff.txt "out/$c/stmtdiff.txt" \
      && pass "P32(b) at $c" || fail "P32(b) at $c"
  done
  python3 -I tools/grid_checks.py same <(zcat out/C6b-fix/plain.jsonl.gz) <(zcat out/C6c/plain.jsonl.gz)
  python3 -I tools/grid_checks.py same <(zcat out/C6b-fix/feasible.jsonl.gz) <(zcat out/C6c/feasible.jsonl.gz)
  python3 -I tools/stmtdiff_classify.py p32e out/C6b-fix/stmtdiff.txt out/C6c/stmtdiff.txt \
    && pass "P32(e) tool E" || fail "P32(e) tool E"
}

# --- Mutations and the extra-axiom controls ----------------------------------------------------

mutation() {
  local m=$1 c o w t
  c=$(python3 -I -c "import sys; sys.path.insert(0,'tools'); import mutate; print(mutate.MUTATIONS[sys.argv[1]][0])" "$m") \
    || die "unknown mutation $m"
  o="$here/out/$m"; rm -rf "$o"; mkdir -p "$o"
  w=$(wt_add "$m" "$(sha_of "$c")" | tail -n 1)
  python3 -I tools/mutate.py "$m" "$w" || { incomplete "$m: not applied"; wt_remove "$m"; return 0; }
  git -C "$w" diff
  (cd "$w" && lake build) > "$o/build.log" 2>&1
  if [ $? -ne 0 ]; then
    python3 -I tools/errset.py "$o/build.log" "$w" --quote
    echo "$m: the library does not build. Amendment 2: caught by proof only if the set above holds a"
    echo "$m: theorem named by a Must-fail prediction or a library theorem about the mutated definition"
    echo "$m: (quoted above); otherwise not built. The judgement is written in the run log."
    wt_remove "$m"; return 0
  fi
  t="$w/research/realization-offer-trial"; mkdir -p "$t"
  python3 -I tools/modules.py "$c" "$here" "$t"
  (cd "$t" && lake build) > "$o/trial-build.log" 2>&1
  echo "$m: the trial's guards and theorems that fail under the mutation:"
  python3 -I tools/errset.py "$o/trial-build.log" "$t"
  if [ -f "$t/mains/Grid.lean" ] && grep -q 'OfferTrial.Grid' "$t/mains/Grid.lean"; then
    (cd "$t" && run_grid plain) > "$o/plain.jsonl" 2>/dev/null \
      && python3 -I compare.py <(zcat out/oracleA.jsonl.gz) "$o/plain.jsonl" --mode plain | tail -n 1
    if [ "$c" = C6a ]; then
      (cd "$t" && run_grid feasible) > "$o/feasible.jsonl" 2>/dev/null \
        && python3 -I compare.py <(zcat out/oracleA.jsonl.gz) "$o/feasible.jsonl" --mode feasible | tail -n 1
      (cd "$t" && run_grid aux-feasible) > "$o/aux-feasible.jsonl" 2>/dev/null
      [ -s "$o/plain.jsonl" ] && python3 -I tools/grid_checks.py feasible "$o/feasible.jsonl" "$o/aux-feasible.jsonl" "$o/plain.jsonl"
    else
      (cd "$t" && run_grid aux-plain) > "$o/aux-plain.jsonl" 2>/dev/null
      python3 -I tools/grid_checks.py plain "$o/plain.jsonl" "$o/aux-plain.jsonl"
    fi
  fi
  echo "$m: the run log above lists which of the predictions it must make fail did fail"
  wt_remove "$m"
}

extra_axiom() {
  local c=$1 k=$2 w o file
  o="$here/out/extra-$c-$k"; rm -rf "$o"; mkdir -p "$o"
  w=$(wt_add "extra-$c-$k" "$(sha_of "$c")" | tail -n 1)
  case "$k" in
    S) file=Evidentc/Realization/Select.lean ;;
    O) file=Evidentc/Realization/Offer.lean ;;
    F) file=Evidentc/Realization/Feasible.lean ;;
    axiom) file=Evidentc/Realization/Select.lean ;; # appended to a module the shards cover
    *) die "extra-axiom: S, O, F or axiom" ;;
  esac
  [ -f "$w/$file" ] || { incomplete "extra-axiom $c $k: no $file"; wt_remove "extra-$c-$k"; return 0; }
  if [ "$k" = axiom ]; then
    printf '\nnamespace Evidentc.Realization\n\naxiom trialScratchAxiom : True\n\ntheorem trialScratchUsesAxiom : True := trialScratchAxiom\n\nend Evidentc.Realization\n' >> "$w/$file"
  else
    printf '\nnamespace Evidentc.Realization\n\ntheorem trialScratchSorry : True := sorry\n\nend Evidentc.Realization\n' >> "$w/$file"
  fi
  (cd "$w" && bash tests/library/check.sh) > "$o/library-check.log" 2>&1
  local rc=$?
  grep -n "sorryAx\|trialScratch" "$o/library-check.log" | head -n 10
  local want=sorryAx; [ "$k" = axiom ] && want=trialScratchAxiom
  if [ "$rc" -ne 0 ] && grep -q "$want" "$o/library-check.log"; then
    pass "extra-axiom $c $k: flagged ($want)"
  else
    fail "extra-axiom $c $k: not flagged (exit $rc)"
  fi
  wt_remove "extra-$c-$k"
}

case "${1:-}" in
  integrity) integrity ;;
  comb) [ $# -eq 2 ] || die "usage: check.sh comb <combination>"; comb "$2" ;;
  p2c) p2c ;;
  p1) p1 ;;
  tool-e-selftest) tool_e_selftest ;;
  p32) p32 ;;
  mutation) [ $# -eq 2 ] || die "usage: check.sh mutation M<n>"; mutation "$2" ;;
  extra-axiom) [ $# -eq 3 ] || die "usage: check.sh extra-axiom <C> <S|O|F|axiom>"; extra_axiom "$2" "$3" ;;
  cache-return) cache_return ;;
  *) sed -n '2,24p' "$0"; exit 2 ;;
esac
