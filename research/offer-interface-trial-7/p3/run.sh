#!/usr/bin/env bash
# Trial 7: the trial code's steps (PREREGISTRATION.md, sections 5.3, 6, 7, 9). Not run when written.
#
#   p3/run.sh text F_CHECKOUT SCRATCH      before P4: the self-tests of mutate.py, b1.py and the
#                                          failure classifier, and identity.py
#   p3/run.sh selftest MAIN_CHECKOUT       before P4: IS and SC self-tests at main
#   p3/run.sh phase-m A0 F_CHECKOUT CACHE MANIFEST SCRATCH
#                                          P5: Phase M (section 5.3)
#   p3/run.sh run1 A0 F_CHECKOUT MAIN_CHECKOUT CACHE MANIFEST SCRATCH PR_REF REF_COMMIT
#                                          P7: run 1 (sections 6, 7.3; B1 to B8)
#
# A0 is the full id of the commit that adds Amendment 0 (P4). phase-m and run1 refuse to run
# without it: the commit must be in the trial repository's history, its PREREGISTRATION.md must
# have a line `## Amendment 0` that its parent's does not have, and each value checked against
# "Amendment 0" must be the value of exactly one line `t7-value <key> <value>` that this commit
# adds to PREREGISTRATION.md (p3/README.md, "Open", item 9). CACHE is the pinned build cache (a
# directory with `.lake` and `std/.lake` from the build of F unmutated); MANIFEST is the
# registered manifest of CACHE. SCRATCH is the scratch directory (TRIAL_TMPDIR). PR_REF is the
# ref of the trial's draft pull request on `origin` (I2). REF_COMMIT is the commit that holds the
# reference's SHA-256 (`reference/SHA256`, section 4.2); run1 refuses the grid without it.
#
# Start phase-m and run1 detached from any tool time limit (section 9):
#   setsid nohup env -i HOME="$HOME" p3/run.sh run1 ... > LOG 2>&1 < /dev/null &
# The script sets LC_ALL, LEAN_NUM_THREADS, PATH, TRIAL_TMPDIR, TRIAL_CACHE_HOME and
# XDG_CACHE_HOME itself, and refuses a caller's GIT_*, LAKE_* and ELAN_* variables (I7).
set -uo pipefail
P3="$(cd "$(dirname "$0")" && pwd)"
TRIAL="$(dirname "$P3")"
F=49b2f4250ec34c67722acd4ef473ab8b8286e6da
F_TREE=a335c2fc43b1f85700e091a189f64903436196bf
MAIN=fee578cefa04ec2d875954e787448a3b29d0167f
E_PRIME=b64ae728afa2c8b8702df9f1d35c2fee06b2f264
E=eb2b02f8156515ef665b7b2bde70d38dd0d526eb
C1=140d63b9212e8b6d8ec798c681d7fd10f7749b9a
SPEC_SHA=9fc5358e4ff9b36fded2220e3af2a4814120f670267c26db5e9bc42d54d54536
FLOOR_MB=350           # section 9
BUDGET_S=3600          # section 9: each of Phase M and run 1 aborts at 60 minutes wall time
# Section 6.1a, resource shortage: the patterns fixed in P3 (OUTPUT-MUTANTS.md, with the Lean
# v4.36.0 source lines they come from).
RES_DEPTH='maximum recursion depth has been reached'
RES_KDEPTH='\(kernel\) deep recursion detected'
RES_KTIME='\(kernel\) deterministic timeout'
RES_HEART='\(deterministic\) timeout.*maxHeartbeats|maxHeartbeats.*\(deterministic\) timeout'
LEAN_BASE="T7Stmt T7SpecDef T7ChainDefs T7ChainLemmas WrapperBase"
OUT_TAGS="A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 H1 H2 H3 O6 O7 O8p"
LEAN_OUTCOME="Neg/A1 Neg/A2 Neg/A3 Neg/A4 Neg/A5_AL Neg/A5_AE Neg/A6 Neg/A7 Neg/A8 Neg/A9 Neg/A10 \
Neg/A11 Neg/A12 Neg/O6_CV Neg/O6_SF Neg/O8_SF Neg/O7_GOS SpecT/DU SpecT/DF SpecT/CC SpecT/PS SpecT/AE \
Sel/DU Sel/DF Sel/CC Sel/PS Sel/AE Eq/Fit Eq/Cover Eq/Plan Eq/Asks T7ChainF"
LIBRARY_ROWS="A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 O6 O7 O8′"
OUTPUT_ROWS="A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 O6 O7 O8′ H1 H2 H3"
mode="${1:-}"

usage() { sed -n '2,25p' "$0" >&2; exit 2; }
log() { echo "$(date -u +%FT%TZ) $*"; }
die() { log "STOP: $*"; exit 2; }
hex40() { [[ "$1" =~ ^[0-9a-f]{40}$ ]] || die "$2 is not a full 40-hex id: $1"; }

# --- the environment (I7, section 9) -------------------------------------------------------------
pin_env() { # SCRATCH CACHE
  local v
  for v in $(env | cut -d= -f1); do
    case "$v" in GIT_*|LAKE_*|ELAN_*) die "the caller set $v (I7)";; esac
  done
  [ -d "$1" ] && [ -d "$2/.lake" ] || die "SCRATCH or CACHE/.lake is missing"
  export LC_ALL=C LEAN_NUM_THREADS=1 PATH="$HOME/.elan/bin:/usr/bin:/bin"
  export TRIAL_TMPDIR="$1" TRIAL_CACHE_HOME="$2" XDG_CACHE_HOME="$1/xdg-cache"
  mkdir -p "$XDG_CACHE_HOME"
  T0=$(date +%s)
  log "env: LC_ALL=$LC_ALL LEAN_NUM_THREADS=$LEAN_NUM_THREADS TRIAL_TMPDIR=$TRIAL_TMPDIR" \
    "TRIAL_CACHE_HOME=$TRIAL_CACHE_HOME XDG_CACHE_HOME=$XDG_CACHE_HOME"
}

disk() {
  local free; free=$(df -B1M --output=avail "$TRIAL_TMPDIR" | tail -1 | tr -d ' ')
  log "disk: $free MB free (floor $FLOOR_MB MB)"
  [ "$free" -ge "$FLOOR_MB" ] || { log "STOP: free disk under the floor (environment failure)"; exit 3; }
}

# budget WHERE: stop when the 60-minute limit has passed (section 9), also after the last step of a run.
budget() {
  [ $(( $(date +%s) - T0 )) -lt "$BUDGET_S" ] || { log "STOP: the 60-minute limit is reached before $1 (resource shortage)"; exit 4; }
}

# step NAME LOGFILE COMMAND...: one step, with the rest of the 60-minute budget as its wall limit.
step() {
  local name=$1 out=$2; shift 2
  disk
  local left=$((BUDGET_S - ($(date +%s) - T0)))
  [ "$left" -gt 0 ] || { log "STOP: the 60-minute limit is reached before $name (resource shortage)"; exit 4; }
  local t0 t1 rc wall cls; t0=$(date +%s.%N)
  timeout --signal=KILL "$left" stdbuf -oL -eL "$@" > "$out" 2>&1; rc=$?
  t1=$(date +%s.%N)
  wall=$(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.3f", b-a}')
  log "step $name rc=$rc wall_s=$wall log=$out"
  # The time limit only when exit 137 comes with the elapsed time at `left`; another 137 is a kill.
  # Failure evidence other than the kill comes first (classify), as in section 6.1a's table order.
  cls=$(classify "$rc" "$out" "$wall" "$left")
  [ "$rc" -eq 137 ] && awk -v w="$wall" -v l="$left" 'BEGIN {exit !(w >= l)}' &&
    { log "step $name: TIME LIMIT reached; class $cls recorded; STOP (section 9: the run ends at 60 minutes)"; exit 4; }
  [ "$cls" = timeout ] && exit 4
  [ "$cls" = killed ] && log "step $name: killed by a signal (environment failure)"
  return "$rc"
}

# resource LOGFILE: 0 when the log matches a resource pattern of section 6.1a.
resource() {
  grep -qE "$RES_DEPTH|$RES_KDEPTH|$RES_KTIME" "$1" && return 0
  awk '/^(error|warning|info): |^[^ ]+\.lean:[0-9]+:[0-9]+: / {if (m != "") print m; m = $0; next}
       {m = m " " $0}
       END {if (m != "") print m}' "$1" | grep -qE "$RES_HEART"
}

# signal_class CODE: `killed` for 137 and 143 (SIGKILL, SIGTERM: stopped from outside), `other`
# for any other code above 128 (134 is Lean's own abort, for example "Stack overflow detected.
# Aborting."; 139 a segfault: neither is external), and nothing below 129.
signal_class() {
  case "$1" in 137|143) echo killed;; *) [ "$1" -gt 128 ] && echo other;; esac
}

# lake_codes LOGFILE: the code N of each Lake line "external command '<cmd>' exited with code N"
# (`lake/Lake/Util/Proc.lean`:47, :56 in v4.36.0; Lake itself then exits 1).
lake_codes() {
  grep -oE "external command '.*' exited with code [0-9]+" "$1" 2>/dev/null | grep -oE '[0-9]+$'
}

# ordinary_error LOGFILE: 0 when the log holds failure evidence that is neither a resource pattern
# nor a kill: an error message (`error: ...` or `<file>.lean:L:C: error: ...`, continuation lines
# joined) that matches no resource pattern, is not Lake's "external command ... exited with code"
# and is not Lake's closing "build failed" (`lake/Lake/Build/Run.lean`:342); or Lean's abort text
# "Stack overflow detected".
ordinary_error() {
  grep -q 'Stack overflow detected' "$1" && return 0
  awk '/^(error|warning|info): |^[^ ]+\.lean:[0-9]+:[0-9]+: / {if (m != "") print m; m = $0; next}
       {m = m " " $0}
       END {if (m != "") print m}' "$1" |
    grep -E '^error: |^[^ ]+\.lean:[0-9]+:[0-9]+: error: ' |
    grep -vE "$RES_DEPTH|$RES_KDEPTH|$RES_KTIME|$RES_HEART" |
    grep -vE "external command '.*' exited with code [0-9]+|^error: build failed" | grep -q .
}

# classify RC LOGFILE [ELAPSED LEFT]: the class of section 6.1a a Lean step's evidence points to,
# as one word. Section 6.1a takes the first matching row of its table (not caught 2nd, resource
# shortage 4th, environment failure 5th), so a kill is the last fallback, also when RC is 137:
# 1. `ok`: RC 0;
# 2. `other`: RC or a Lake code N (`lake_codes`) above 128 and not 137 or 143 (`signal_class`:
#    Lean's own abort 134, a segfault 139), or an ordinary error (`ordinary_error`);
# 3. `timeout`: RC 137 and ELAPSED (seconds, decimal) at least LEFT, the step's wall limit
#    (section 9);
# 4. `resource`: a resource pattern of OUTPUT-MUTANTS.md;
# 5. `killed`: RC or a Lake code N is 137 or 143, with no evidence above;
# 6. `other`: any other failure.
# `timeout` and `resource` are resource shortages, `killed` an environment failure. `other` covers
# "(kernel) interrupted" and "(kernel) excessive memory consumption detected", and is classified by
# the order of section 6.1a's table: not caught for a negation or a mutant row, the corresponding B
# refutation on the F side (OUTPUT-MUTANTS.md, "Resource patterns").
classify() {
  local rc=$1 log=$2 elapsed=${3:-0} left=${4:-} c codes kill=0
  if [ "$rc" -eq 0 ]; then echo ok; return; fi
  codes="$rc $(lake_codes "$log")"
  for c in $codes; do
    case "$(signal_class "$c")" in other) echo other; return;; killed) kill=1;; esac
  done
  if ordinary_error "$log"; then echo other
  elif [ "$rc" -eq 137 ] && [ -n "$left" ] && awk -v w="$elapsed" -v l="$left" 'BEGIN {exit !(w >= l)}'
  then echo timeout
  elif resource "$log"; then echo resource
  elif [ "$kill" -eq 1 ]; then echo killed
  else echo other; fi
}

# classify_selftest: the self-test of `classify` and `resource` (section 7.1) on sixteen
# hand-written cases. Exit 0 only when each is put in its expected class.
classify_selftest() {
  local d; d=$(mktemp -d) || return 1
  local ok=0 name rc want got
  printf 'error: ./X.lean:3:0: (kernel) interrupted\n' > "$d/interrupted.log"
  printf 'error: ./X.lean:3:0: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit\n' > "$d/kdepth.log"
  printf 'error: ./X.lean:3:0: (kernel) deterministic timeout\n' > "$d/ktime.log"
  printf 'error: ./X.lean:3:0: (kernel) excessive memory consumption detected\n' > "$d/memory.log"
  printf 'error: ./X.lean:3:0: unknown identifier '"'"'foo'"'"'\n' > "$d/ordinary.log"
  : > "$d/killed.log"
  printf 'Stack overflow detected. Aborting.\n' > "$d/abort.log"
  : > "$d/segv.log"
  printf "error: external command 'lean' exited with code 137\n" > "$d/lake137.log"
  printf "error: external command 'lean' exited with code 134\n" > "$d/lake134.log"
  printf "error: external command 'lean' exited with code 137\nerror: external command 'lean' exited with code 134\n" > "$d/k137a134.log"
  printf 'error: ./X.lean:3:0: type mismatch\n  h\nhas type\n  P : Prop\n' > "$d/k137type.log"
  cp "$d/kdepth.log" "$d/k137res.log"
  while read -r name rc elapsed left want; do
    [ "$left" = - ] && left=
    got=$(classify "$rc" "$d/$name.log" "$elapsed" "$left")
    if [ "$got" = "$want" ]; then echo "PASS classify $name: $got"
    else echo "FAIL classify $name: $got, expected $want"; ok=1; fi
  done <<'EOF'
interrupted 1 0 - other
kdepth 1 0 - resource
ktime 1 0 - resource
memory 1 0 - other
ordinary 1 0 - other
killed 137 0 - killed
killed 137 3600 3600 timeout
killed 137 120 3600 killed
killed 143 120 3600 killed
abort 134 120 3600 other
segv 139 120 3600 other
lake137 1 120 3600 killed
lake134 1 120 3600 other
k137a134 1 120 3600 other
k137type 137 120 3600 other
k137res 137 120 3600 resource
EOF
  rm -rf "$d"
  [ "$ok" -eq 0 ] && echo "classify selftest: all pass" || echo "classify selftest: FAIL"
  return "$ok"
}

# --- Amendment 0 (P4) -----------------------------------------------------------------------------
require_a0() {
  A0=$1; hex40 "$A0" "A0"
  REPO="$(git -C "$P3" rev-parse --show-toplevel)" || die "no trial repository"
  [ "$(git -C "$REPO" rev-parse "$A0^{commit}" 2>/dev/null)" = "$A0" ] || die "A0 $A0 is not a commit"
  git -C "$REPO" merge-base --is-ancestor "$A0" HEAD || die "A0 is not in the trial's history"
  local pr=research/offer-interface-trial-7/PREREGISTRATION.md
  git -C "$REPO" show "$A0:$pr" | grep -q '^## Amendment 0' || die "A0's $pr has no Amendment 0"
  if git -C "$REPO" show "$A0^:$pr" 2>/dev/null | grep -q '^## Amendment 0'; then
    die "Amendment 0 is already in A0's parent: A0 is not the commit that adds it"
  fi
  log "A0: $A0 adds Amendment 0"
}
# in_a0 KEY VALUE: A0 adds to PREREGISTRATION.md exactly one line `t7-value KEY <v>` (three
# fields), and <v> is VALUE. The value itself is compared, not a substring of the added lines.
in_a0() {
  local pr=research/offer-interface-trial-7/PREREGISTRATION.md lines
  lines=$(git -C "$REPO" show --format= "$A0" -- "$pr" | sed -n 's/^+t7-value //p' \
    | awk -v k="$1" '$1 == k')
  [ -n "$lines" ] && [ "$(wc -l <<< "$lines")" -eq 1 ] || return 1
  awk -v v="$2" 'NF == 2 && $2 == v {ok = 1} END {exit !ok}' <<< "$lines"
}

manifest() { (cd "$1" && find . -type f -print0 | sort -z | xargs -0 sha256sum); }

# --- integrity rows (section 7.3) ---------------------------------------------------------------
check_i1() { # F_CHECKOUT
  [ "$(git -C "$1" rev-parse HEAD)" = "$F" ] || die "I1: $1 is not at F"
  [ "$(git -C "$1" rev-parse "$F^{tree}")" = "$F_TREE" ] || die "I1: F's tree is not $F_TREE"
  in_a0 f-tree "$F_TREE" || die "I1: F's tree id is not in Amendment 0"
  git -C "$1" diff --quiet "$F" || die "I1: F's checkout has a change"
  local p b n=0
  while IFS=$'\t' read -r p b; do
    [ "$(git -C "$1" rev-parse "$F:$p")" = "$b" ] || die "I1: the blob of $p is not $b"
    in_a0 "blob:$p" "$b" || die "I1: the blob $b of $p is not in Amendment 0"
    n=$((n + 1))
  done < "$P3/integrity/blobs.tsv"
  log "I1: tree and $n blobs equal Amendment 0"
}
check_i2() { # F_CHECKOUT PR_REF
  local head; head=$(git -C "$1" ls-remote origin "$2" | awk 'NR == 1 {print $1}')
  hex40 "$head" "I2: the remote head of $2"
  git -C "$1" fetch --no-tags origin "$2" || die "I2: cannot fetch $2"
  [ "$(git -C "$1" rev-parse FETCH_HEAD)" = "$head" ] || die "I2: FETCH_HEAD is not the remote head"
  git -C "$1" merge-base --is-ancestor "$F" "$head" || die "I2: F is not an ancestor of $head"
  log "I2: F is the remote head of $2 ($head) or an ancestor of it"
}
check_i3_i5() { # F_CHECKOUT
  local x rc
  for x in "$E_PRIME" "$E" "$C1"; do
    git -C "$1" merge-base --is-ancestor "$x" "$F" 2>/dev/null; rc=$?
    [ "$rc" -eq 1 ] || die "I3: $x is an ancestor of F, or is not in the repository (rc $rc)"
  done
  log "I3: none of E′, E, C1 is an ancestor of F"
  git -C "$1" show "$F:Evidentc/Realization/Select.lean" \
    | awk '/^structure Candidate/ {f = 1; next} f && /^$/ {f = 0} f' | grep -qE '^ +own +:' \
    && die "I4: Selection.Candidate has a field own"
  for x in Candidate.excluded_of_own_unsatisfied Candidate.assurance_met_of_satisfied \
      Candidate.unmet_own_first Candidate.unmet_profile_last Candidate.own_met_of_exclusions_nil; do
    git -C "$1" grep -qF "$x" "$F" -- '*.lean' && die "I4: $x occurs at F"
  done
  log "I4: no field own; none of E′'s five theorem names occurs at F"
  [ "$(git -C "$1" show "$F:Evidentc/Realization/Select.lean" \
    | grep -cF 'c.own ++ p.map (retarget c.subject)')" = 0 ] || die "I5: the L6-L8, K1-K3 target occurs"
  log "I5: the target of trial 6's L6-L8 and K1-K3 does not occur in F's Select.lean"
}
check_i6() { # PHASE_M_TABLE (or -) REF_COMMIT (or -)
  (cd "$P3" && sha256sum --quiet -c SHA256) || die "I6: a P3 text differs from p3/SHA256"
  git -C "$REPO" diff --quiet HEAD -- "$TRIAL" || die "I6: the trial directory has an uncommitted change"
  [ "$(sha256sum < "$TRIAL/spec/SPEC.md" | cut -c1-64)" = "$SPEC_SHA" ] || die "I6: SPEC.md's hash"
  # The reference and its faulty variant (section 6.4) exist before Phase M and before run 1.
  local r
  for r in offer_ref.py offer_ref_faulty.py; do
    git -C "$REPO" ls-files --error-unmatch "$TRIAL/reference/$r" > /dev/null 2>&1 \
      || die "I6: reference/$r is not committed (it must exist before Phase M)"
  done
  in_a0 p3-sha256 "$(sha256sum < "$P3/SHA256" | cut -c1-64)" || die "I6: p3/SHA256's hash is not in Amendment 0"
  if [ "$1" != - ]; then
    git -C "$REPO" ls-files --error-unmatch "$1" > /dev/null 2>&1 || die "I6: $1 is not committed"
  fi
  if [ "$2" != - ]; then check_reference "$2"; fi
  log "I6: P3 texts, SPEC.md$([ "$1" != - ] && echo ', the Phase M table')$([ "$2" != - ] && echo ', the reference') equal those committed"
}
# check_reference REF_COMMIT: section 4.2, "its SHA-256 is committed before any grid output".
check_reference() {
  hex40 "$1" "REF_COMMIT"
  git -C "$REPO" merge-base --is-ancestor "$1" HEAD || die "the reference's commit is not in the history"
  git -C "$REPO" show "$1:research/offer-interface-trial-7/reference/SHA256" > "$TRIAL_TMPDIR/ref.SHA256" \
    || die "no reference/SHA256 at $1: the reference's hash is not committed (section 4.2)"
  grep -q ' offer_ref.py$' "$TRIAL_TMPDIR/ref.SHA256" || die "reference/SHA256 does not list offer_ref.py"
  grep -q ' offer_ref_faulty.py$' "$TRIAL_TMPDIR/ref.SHA256" \
    || die "reference/SHA256 does not list offer_ref_faulty.py"
  (cd "$TRIAL/reference" && sha256sum --quiet -c "$TRIAL_TMPDIR/ref.SHA256") \
    || die "the reference differs from the hash committed at $1"
  log "reference: its hash is committed at $1 and matches"
}
check_i8() { # CACHE MANIFEST WHEN
  in_a0 manifest-sha256 "$(sha256sum < "$2" | cut -c1-64)" || die "I8: the manifest's hash is not in Amendment 0"
  manifest "$1" | cmp -s - "$2" || die "I8: the cache's manifest differs from the registered one ($3)"
  log "I8: the cache's manifest equals the registered manifest ($3)"
}

# --- the trial package --------------------------------------------------------------------------
package() { # COMB CHECKOUT -> sets PKG
  PKG="$2/research/t7pkg"
  [ -e "$PKG" ] && die "$PKG exists"
  python3 -I "$P3/tools/package.py" "$1" "$P3" "$PKG" || die "package.py failed"
}
cache_in() { # CHECKOUT: copy the pinned cache in (the cache itself is never written)
  rm -rf "${1:?}/.lake" "${1:?}/std/.lake"
  cp -a "$TRIAL_CACHE_HOME/.lake" "$1/.lake"
  [ -d "$TRIAL_CACHE_HOME/std/.lake" ] && cp -a "$TRIAL_CACHE_HOME/std/.lake" "$1/std/.lake"
  log "cache: copied into $1"
}

# --- Phase M (section 5.3) ----------------------------------------------------------------------
phase_m() { # F_CHECKOUT CACHE MANIFEST SCRATCH
  local fco=$1 out="$TRIAL/results/phase-m" row tag w rc decl file es first deg builds t0 t1
  mkdir -p "$out"; [ -e "$out/table.tsv" ] && die "$out/table.tsv exists"
  # I6 first: no mutant is built from P3 texts that differ from those registered.
  check_i6 - -; check_i1 "$fco"; check_i8 "$2" "$3" before
  printf 'row\tapplies\tdefinition_elaborates\tfirst_error\tlibrary_builds\terror_set\tbuild_s\n' \
    > "$out/table.tsv"
  for row in $LIBRARY_ROWS; do
    tag=${row/′/p}; w="$TRIAL_TMPDIR/m-$tag"
    rm -rf "$w"; git -C "$fco" worktree add --detach "$w" "$F" > /dev/null || die "worktree for $row"
    cache_in "$w"
    if python3 -I "$P3/tools/mutate.py" "$row" "$w" > "$out/$tag.mutate.txt" 2>&1; then
      t0=$(date +%s.%N)
      step "phase-m-$row" "$out/$tag.build.log" bash -c "cd '$w' && lake build"; rc=$?
      t1=$(date +%s.%N)
      python3 -I "$P3/tools/errset.py" "$out/$tag.build.log" "$w" --quote > "$out/$tag.es.txt" 2>&1
      read -r file decl < <(awk -v r="$row" '$1 == "--" && $2 == "wrapper" && $3 == r {print $4, $5}' \
        "$P3/lean/OfferTrial/Wrappers/$tag.lean")
      es=$(python3 -I "$P3/tools/errset.py" "$out/$tag.build.log" "$w" --names 2>/dev/null | paste -sd';' -)
      # The mutated definition elaborates unless ES attributes an error to it: a line
      # `error set: <name> (<file>)` with <file> the mutated file and <name> the declaration in
      # one of the two namespaces of F's files (`Evidentc.Realization`, and
      # `Evidentc.Realization.Selection` for `KeyOrder.least`). ES prints a private name (A12's
      # `select`) with its namespace and without Lean's `_private` prefix.
      if python3 -I "$P3/tools/errset.py" "$out/$tag.build.log" "$w" 2>/dev/null | awk -v f="$file" \
          -v a="Evidentc.Realization.$decl" -v b="Evidentc.Realization.Selection.$decl" '
          $1 == "error" && $2 == "set:" && NF == 4 {
            g = $4; gsub(/^\(|\)$/, "", g); sub(/^(\.\/)+/, "", g)
            if (($3 == a || $3 == b) && g == f) ok = 1 }
          END {exit !ok}'; then deg=no; else deg=yes; fi
      first=$(grep -m1 -E "error: (\./)*$file:" "$out/$tag.build.log" | tr '\t' ' ' | cut -c1-300)
      builds=$([ "$rc" -eq 0 ] && echo yes || echo no)
      printf '%s\tyes\t%s\t%s\t%s\t%s\t%s\n' "$row" "$deg" "${first:--}" "$builds" "${es:--}" \
        "$(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.1f", b-a}')" >> "$out/table.tsv"
      log "phase-m $row: build rc=$rc, class $(classify "$rc" "$out/$tag.build.log") (section 6.1a; see classify)"
    else
      printf '%s\tno\t-\t-\t-\t-\t-\n' "$row" >> "$out/table.tsv"
      log "phase-m $row: the target does not apply once: degenerate, not built, not caught (5.3.3)"
    fi
    git -C "$fco" worktree remove --force "$w"; rm -rf "$w"
  done
  # Each wrapper copy is elaborated (section 5.3, step 1).
  package F "$fco"; cache_in "$fco"
  # Each wrapper module is built on its own, so one that does not elaborate stops only its row.
  for tag in $OUT_TAGS; do
    step "phase-m-wrapper-$tag" "$out/wrapper-$tag.build.log" bash -c "cd '$PKG' && lake build OfferTrial.Wrappers.$tag"
    python3 -I "$P3/tools/errset.py" "$out/wrapper-$tag.build.log" "$PKG" --quote > "$out/wrapper-$tag.es.txt" 2>&1
  done
  budget "phase-m-i8-after"
  check_i8 "$2" "$3" after
  budget "phase-m-end"
  log "phase-m: table $out/table.tsv sha256 $(sha256sum < "$out/table.tsv" | cut -c1-64)" \
    "(commit it as written, section 5.3 step 1)"
}

# --- run 1 ----------------------------------------------------------------------------------------
lean_step() { # NAME LOG COMMAND...: a Lean step of run 1; a failure is classified, not hidden
  local name=$1 out=$2; shift 2
  step "$name" "$out" "$@"; local rc=$?
  if [ "$rc" -ne 0 ]; then
    case "$(classify "$rc" "$out")" in
      killed) log "$name: FAILED, killed by a signal (section 6.1a: environment failure, Incomplete)";;
      resource) log "$name: FAILED, resource pattern (section 6.1a: Incomplete; B-own: not caught)";;
      *) log "$name: FAILED, no resource pattern (section 6.1a, by the table's order: not caught for a negation or mutant row, the B refutation on the F side; $out)";;
    esac
  fi
  return 0
}

# --- instrument self-tests and B1 (sections 6.2, 7.1) ---------------------------------------------
# selftests_text OUT: compare.py's, ES's and the reference's self-tests (no build).
selftests_text() {
  local out=$1 s="$TRIAL_TMPDIR/selftests"
  rm -rf "$s"; mkdir -p "$s"
  (cd "$P3/tools" && python3 -I compare.py --selftest) > "$out/selftest-compare.txt" 2>&1
  log "self-test compare.py: rc=$? (0 required)"
  classify_selftest > "$out/selftest-classify.txt" 2>&1
  log "self-test classify: rc=$? (0 required)"
  python3 -I "$P3/tools/b1.py" selftest > "$out/selftest-b1.txt" 2>&1
  log "self-test b1.py: rc=$? (0 required)"
  # ES: as trial 6's check.sh:329-344 (8c213a9; p1c/PROBLEMS.md, ES): E's Select.lean with M6
  # applied by trial 6's mutate.py, then ES on the L6 section of trial 5's run-2 log (92b53fd).
  local root="$s/es-root" t6=research/selection-own-properties-trial-6
  mkdir -p "$root/Evidentc/Realization" "$s/t6"
  git -C "$REPO" show "$E:Evidentc/Realization/Select.lean" > "$root/Evidentc/Realization/Select.lean"
  git -C "$REPO" show "8c213a9:$t6/tools/mutate.py" > "$s/t6/mutate.py"
  git -C "$REPO" show "8c213a9:$t6/expected/es_selftest.txt" > "$s/es_selftest.txt"
  git -C "$REPO" show "92b53fd:research/realization-offer-trial-2/results/5dfdbac+worktree.log" \
    | awk '/^### check.sh mutation L6/ {on=1; next} /^### check.sh mutation L7/ {on=0} on' > "$s/L6-section.log"
  if python3 -I "$s/t6/mutate.py" M6 "$root" > "$s/m6.txt" 2>&1; then
    python3 -I "$P3/tools/errset.py" "$s/L6-section.log" "$root" --names > "$out/selftest-es.txt"
    cmp -s "$out/selftest-es.txt" "$s/es_selftest.txt"; log "self-test ES: cmp rc=$? (0 required)"
  else
    log "self-test ES: M6 does not apply to E's Select.lean (the self-test fails)"
  fi
  # The reference's self-test (P7: cells H1 to H16 and H18 to H25 of SPEC.md, section 2).
  python3 -I "$TRIAL/reference/offer_ref.py" --selftest > "$out/selftest-reference.txt" 2>&1
  log "self-test reference: rc=$? (0 required)"
}

# b1 OUT F_CHECKOUT MAIN_CHECKOUT: tool E's self-test (trial 5's), then tool E at main and at F
# over the modules of `tools/b1.py modules`, compared with B1-EXPECTED.tsv by `tools/b1.py check`.
b1() {
  local out=$1 fco=$2 mco=$3 t4="$TRIAL_TMPDIR/t4" t5="$TRIAL_TMPDIR/t5" mods
  rm -rf "$t4" "$t5"; mkdir -p "$t4/oracle/stmtdiff" "$t5/expected"
  cp "$P3/tools/toolE/StmtDiff.lean" "$P3/tools/toolE/selftest.sh" "$t4/oracle/stmtdiff/"
  git -C "$REPO" show "92b53fd:research/realization-offer-trial-2/expected/stmtdiff_selftest.diff" \
    > "$t5/expected/stmtdiff_selftest.diff"
  step toole-selftest "$out/selftest-toole.log" bash "$TRIAL/p1c/tools/toole_selftest.sh" \
    "$mco" "$TRIAL_TMPDIR/toole-scratch" "$t4" "$t5" "$REPO"
  log "self-test tool E: rc=$? (0 required)"
  python3 -I "$P3/tools/b1.py" modules "$REPO" "$MAIN" > "$out/b1-modules-main.txt" || die "b1.py modules"
  python3 -I "$P3/tools/b1.py" modules "$REPO" "$F" > "$out/b1-modules-F.txt" || die "b1.py modules"
  mods=$(paste -sd' ' "$out/b1-modules-main.txt")
  step toole-main "$out/toole-main.log" bash -c \
    "cd '$mco' && lake env lean --run '$P3/tools/toolE/StmtDiff.lean' $mods > '$out/toole-main.txt'"
  mods=$(paste -sd' ' "$out/b1-modules-F.txt")
  step toole-F "$out/toole-F.log" bash -c \
    "cd '$fco' && lake env lean --run '$P3/tools/toolE/StmtDiff.lean' $mods > '$out/toole-F.txt'"
  python3 -I "$P3/tools/b1.py" check "$REPO" "$P3/B1-EXPECTED.tsv" "$out/toole-main.txt" "$out/toole-F.txt" \
    > "$out/b1-check.txt" 2>&1
  log "B1: b1.py check rc=$? ($(tail -1 "$out/b1-check.txt"))"
}

run1() { # A0 F_CHECKOUT MAIN_CHECKOUT CACHE MANIFEST SCRATCH PR_REF REF_COMMIT
  local fco=$2 mco=$3 cache=$4 man=$5 pr=$7 refc=$8 out="$TRIAL/results/run1" row tag rc
  mkdir -p "$out"; [ -e "$out/grid-F.jsonl" ] && die "$out exists from an earlier run"
  # Integrity, before any outcome (section 7.3).
  check_i1 "$fco"; check_i2 "$fco" "$pr"; check_i3_i5 "$fco"
  check_i6 "$TRIAL/results/phase-m/table.tsv" "$refc"; check_i8 "$cache" "$man" before
  log "I7: full ids checked; LC_ALL=$LC_ALL; no GIT_, LAKE_ or ELAN_ variable from the caller"
  # B7: the instrument self-tests that need no build (section 7.1).
  selftests_text "$out"
  # B1: main is built (BM-warm), tool E's self-test, then tool E at main and at F.
  cache_in "$fco"
  step build-main "$out/build-main.log" bash -c "cd '$mco' && lake build"; log "build main: rc=$?"
  b1 "$out" "$fco" "$mco"
  package F "$fco"
  # Part (a), B2's axioms, B5: each module is built on its own, one row per outcome module, so a
  # failure stops only its own row (p3/README.md, "Modules").
  local m n
  for m in $LEAN_BASE $(printf 'Wrappers/%s ' $OUT_TAGS) $LEAN_OUTCOME T7Grid Out/Base \
      $(printf 'Out/%s ' $OUT_TAGS); do
    lean_step "build-${m//\//-}" "$out/build-${m//\//-}.log" bash -c "cd '$PKG' && lake build OfferTrial.${m//\//.}"
  done
  for m in $LEAN_OUTCOME; do
    python3 -I "$P3/tools/errset.py" "$out/build-${m//\//-}.log" "$PKG" --quote > "$out/es-${m//\//-}.txt" 2>&1
  done
  for m in "$P3"/lean/mains/axioms/*.lean; do
    m=$(basename "$m" .lean)
    n=$(grep -o 'count <output> [0-9]*' "$P3/lean/mains/axioms/$m.lean" | grep -o '[0-9]*$')
    lean_step "axioms-$m" "$out/axioms-$m.log" bash -c "cd '$PKG' && lake env lean mains/axioms/$m.lean"
    python3 -I "$P3/tools/shards.py" count "$out/axioms-$m.log" "$n" > "$out/axioms-$m.check.txt" 2>&1
    log "axioms $m: shards.py count rc=$? (0 required: $n reports, no axiom outside the three)"
  done
  lean_step is-rows "$out/is-rows.log" bash -c "cd '$PKG' && lake env lean --run mains/T7Meta.lean rows"
  for m in DU DF CC PS AE; do
    lean_step "sc-spec-$m" "$out/sc-spec-$m.log" bash -c "cd '$PKG' && lake env lean --run mains/T7Meta.lean spec $m"
  done
  # B2: F's own check.
  step check-sh "$out/check-sh.log" bash -c "cd '$fco' && tests/library/check.sh"; log "B2 check.sh: rc=$?"
  # B3: the grid, after the reference's hash is committed (section 4.2; checked in I6 above).
  python3 -I "$P3/tools/grid.py" "$out/cells.tsv" > "$out/grid-count.txt" || die "grid.py failed"
  lean_step grid-F "$out/grid-F.log" bash -c \
    "cd '$PKG' && lake env lean --run mains/T7GridPrint.lean '$out/cells.tsv' '$out/grid-F.jsonl'"
  step reference "$out/reference.log" bash -c \
    "python3 -I '$TRIAL/reference/offer_ref.py' '$out/cells.tsv' > '$out/reference.jsonl'"
  step compare-B3 "$out/compare-B3.txt" python3 -I "$P3/tools/compare.py" \
    "$out/reference.jsonl" "$out/grid-F.jsonl"; log "B3: compare.py rc=$? ($(tail -1 "$out/compare-B3.txt"))"
  # B6: the positive controls of section 6.3, at F and in the reference.
  step positive-F "$out/positive-F.txt" python3 -I "$P3/tools/positive.py" "$out/grid-F.jsonl"
  log "B6 at F: positive.py rc=$? ($(tail -1 "$out/positive-F.txt"))"
  step positive-ref "$out/positive-ref.txt" python3 -I "$P3/tools/positive.py" "$out/reference.jsonl"
  log "B6 in the reference: positive.py rc=$? ($(tail -1 "$out/positive-ref.txt"))"
  # B4: the identity control, then the 18 output mutants (OUTPUT-MUTANTS.md).
  lean_step out-F "$out/out-F.log" bash -c \
    "cd '$PKG' && lake env lean --run mains/out/F.lean '$out/cells.tsv' '$out/out-F.jsonl'"
  step compare-identity "$out/compare-identity.txt" python3 -I "$P3/tools/compare.py" \
    "$out/grid-F.jsonl" "$out/out-F.jsonl"
  rc=$?; log "B4 identity control: compare.py rc=$rc (0 required; otherwise B4 is Incomplete)"
  for row in $OUTPUT_ROWS; do
    tag=${row/′/p}
    lean_step "out-$row" "$out/out-$tag.log" bash -c \
      "cd '$PKG' && lake env lean --run mains/out/$tag.lean '$out/cells.tsv' '$out/out-$tag.jsonl'"
    if [ -s "$out/out-$tag.jsonl" ]; then
      python3 -I "$P3/tools/project.py" "$row" "$out/reference.jsonl" "$out/out-$tag.jsonl" \
        "$out/proj-$tag" > "$out/proj-$tag.txt" 2>&1; log "project $row: rc=$? $(tail -1 "$out/proj-$tag.txt")"
      step "compare-$row" "$out/compare-$tag.txt" python3 -I "$P3/tools/compare.py" \
        "$out/proj-$tag/reference.jsonl" "$out/proj-$tag/mutant.jsonl"
      log "B4 $row: compare.py rc=$? (1 with a DIFF line: differs; 0: differs on no cell, refuted)"
    else
      log "B4 $row: no output produced (OUTPUT-MUTANTS.md: not built, not caught, unless a resource pattern)"
    fi
  done
  controls "$out" "$refc"
  # IS controls at main (section 6.4).
  package main "$mco"
  lean_step is-controls "$out/is-controls.log" bash -c \
    "cd '$PKG' && lake build OfferTrial.T7Fixtures && lake env lean --run mains/T7Meta.lean fixtures"
  budget "run1-i8-after"
  check_i8 "$cache" "$man" after
  budget "run1-end"
  log "run1: end"
}

# --- negative controls (section 6.4) --------------------------------------------------------------
controls() { # OUT REF_COMMIT
  local out=$1 c="$TRIAL_TMPDIR/controls" rc
  rm -rf "$c"; mkdir -p "$c"
  # Reference tamper: one changed byte fails the hash check.
  python3 -I -c '
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[0] = ord("#") if b[0] != ord("#") else ord(" ")
open(sys.argv[2], "wb").write(bytes(b))' "$TRIAL/reference/offer_ref.py" "$c/offer_ref.py"
  (cd "$c" && grep ' offer_ref.py$' "$TRIAL_TMPDIR/ref.SHA256" | sha256sum --quiet -c - > /dev/null 2>&1)
  rc=$?; log "control reference-tamper: hash check rc=$rc (flagged when not 0)"
  # Comparison control: one cell changed, reported by compare.py, naming the cell.
  python3 -I -c '
import json, sys
ls = open(sys.argv[1], encoding="utf-8").read().splitlines()
k = len(ls) // 2
o = json.loads(ls[k]); f = [x for x in o if x not in ("mode", "list", "sites", "request", "quality", "claims")][0]
o[f] = "changed-by-control"
ls[k] = json.dumps(o, ensure_ascii=False, separators=(",", ":"))
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(ls) + "\n")
print(json.dumps(o["mode"]), json.dumps(o["list"]))' "$out/reference.jsonl" "$c/reference-changed.jsonl" \
    > "$c/changed-cell.txt"
  python3 -I "$P3/tools/compare.py" "$out/reference.jsonl" "$c/reference-changed.jsonl" > "$out/control-compare.txt"
  rc=$?; log "control comparison: rc=$rc, $(grep -c '^DIFF' "$out/control-compare.txt") DIFF lines" \
    "(flagged when rc 1 and one DIFF line naming $(cat "$c/changed-cell.txt"))"
  # Wrong reference: the registered faulty variant disagrees with F on at least one cell.
  # (Its presence is checked by I6, and its hash by check_reference, before any build.)
  python3 -I "$TRIAL/reference/offer_ref_faulty.py" "$out/cells.tsv" > "$c/faulty.jsonl"
  python3 -I "$P3/tools/compare.py" "$c/faulty.jsonl" "$out/grid-F.jsonl" > "$out/control-faulty.txt"
  log "control wrong-reference: compare.py rc=$? (flagged when 1)"
  # Extra axiom: flagged by the axiom check (one report expected; the extra axiom fails it).
  (cd "$PKG" && lake env lean "$P3/lean/controls/ExtraAxiom.lean") > "$c/extra-axiom.log" 2>&1
  python3 -I "$P3/tools/shards.py" count "$c/extra-axiom.log" 1 > "$out/control-extra-axiom.txt" 2>&1
  log "control extra-axiom: shards.py rc=$? (flagged when 1)"
  # Wrapped report: a report with sorryAx on a continuation line is still read (flagged when 1).
  python3 -I "$P3/tools/shards.py" count "$P3/controls/wrapped-sorry.txt" 1 > "$out/control-wrapped.txt" 2>&1
  log "control wrapped-report: shards.py rc=$? (flagged when 1)"
  # Import scan: a copy of the reference that imports a trial module is flagged.
  printf 'import grid\n' | cat - "$TRIAL/reference/offer_ref.py" > "$c/offer_ref_import.py"
  for f in "$TRIAL/reference/offer_ref.py" "$c/offer_ref_import.py"; do
    python3 -I -c '
import ast, sys
tree = ast.parse(open(sys.argv[1], encoding="utf-8").read())
mods = {a.name.split(".")[0] for n in ast.walk(tree) if isinstance(n, ast.Import) for a in n.names}
mods |= {n.module.split(".")[0] for n in ast.walk(tree) if isinstance(n, ast.ImportFrom) and n.module}
bad = sorted(m for m in mods if m not in sys.stdlib_module_names)
print("imports outside the standard library:", bad or "none")
sys.exit(1 if bad else 0)' "$f"
    log "import scan $(basename "$f"): rc=$? (the reference 0; the scratch copy flagged when 1)"
  done
  # Selectivity control: the NStmtEq_* theorems of Eq/*.lean (built and printed above).
  log "control selectivity: NStmtEq_* in build-Eq-*.log and axioms-Eq_*.log"
  # Guard twins: the trial files have no #guard (p3/README.md), so there is no twin to run.
  log "control guard-twins: $(grep -rl '#guard' "$P3/lean" | wc -l) files with #guard"
}

case "$mode" in
  text)
    [ $# -eq 3 ] || usage
    python3 -I "$P3/tools/mutate_selftest.py" "$2" "$3"
    python3 -I "$P3/tools/identity.py" "$2" "$P3/lean/OfferTrial/Wrappers"
    python3 -I "$P3/tools/b1.py" selftest
    classify_selftest
    ;;
  selftest)
    [ $# -eq 2 ] || usage
    [ "$(git -C "$2" rev-parse HEAD)" = "$MAIN" ] || die "$2 is not at main"
    export LC_ALL=C LEAN_NUM_THREADS=1 PATH="$HOME/.elan/bin:$PATH"
    package main "$2"
    (cd "$PKG" && lake build OfferTrial.T7Fixtures && lake env lean --run mains/T7Meta.lean fixtures)
    ;;
  phase-m)
    [ $# -eq 6 ] || usage
    require_a0 "$2"; pin_env "$6" "$4"
    phase_m "$3" "$4" "$5" "$6"
    ;;
  run1)
    [ $# -eq 9 ] || usage
    require_a0 "$2"; pin_env "$7" "$5"
    run1 "$2" "$3" "$4" "$5" "$6" "$7" "$8" "$9"
    ;;
  *)
    usage
    ;;
esac
