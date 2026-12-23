#!/usr/bin/env bash
# Trial 7: the trial code's steps (PREREGISTRATION.md, sections 5.3, 6, 7, 9). Not run when written.
#
#   p3/run.sh text F_CHECKOUT SCRATCH      before P4: mutate.py's self-test and identity.py
#   p3/run.sh selftest MAIN_CHECKOUT       before P4: IS and SC self-tests at main
#   p3/run.sh phase-m A0 F_CHECKOUT CACHE MANIFEST SCRATCH
#                                          P5: Phase M (section 5.3)
#   p3/run.sh run1 A0 F_CHECKOUT MAIN_CHECKOUT CACHE MANIFEST SCRATCH PR_REF REF_COMMIT
#                                          P7: run 1 (sections 6, 7.3)
#
# A0 is the full id of the commit that adds Amendment 0 (P4). phase-m and run1 refuse to run
# without it: the commit must be in the trial repository's history, its PREREGISTRATION.md must
# have a line `## Amendment 0` that its parent's does not have, and the values checked against
# "Amendment 0" must occur in the lines that commit adds. CACHE is the pinned build cache (a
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
# Section 6.1a, resource shortage: the patterns fixed in P3 (OUTPUT-MUTANTS.md).
RES_DEPTH='maximum recursion depth has been reached'
RES_HEART='\(deterministic\) timeout.*maxHeartbeats|maxHeartbeats.*\(deterministic\) timeout'
LIBRARY_ROWS="A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 O6 O7 O8′"
OUTPUT_ROWS="A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 O6 O7 O8′ H1 H2 H3"
mode="${1:-}"

usage() { sed -n '2,24p' "$0" >&2; exit 2; }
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

# step NAME LOGFILE COMMAND...: one step, with the rest of the 60-minute budget as its wall limit.
step() {
  local name=$1 out=$2; shift 2
  disk
  local left=$((BUDGET_S - ($(date +%s) - T0)))
  [ "$left" -gt 0 ] || { log "STOP: the 60-minute limit is reached before $name (resource shortage)"; exit 4; }
  local t0 t1 rc; t0=$(date +%s.%N)
  timeout --signal=KILL "$left" stdbuf -oL -eL "$@" > "$out" 2>&1; rc=$?
  t1=$(date +%s.%N)
  [ "$rc" -eq 137 ] && log "step $name: TIME LIMIT reached (resource shortage)"
  log "step $name rc=$rc wall_s=$(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.3f", b-a}') log=$out"
  [ "$rc" -eq 137 ] && exit 4
  return "$rc"
}

# resource LOGFILE: 0 when the log matches a resource pattern of section 6.1a.
resource() {
  grep -qE "$RES_DEPTH" "$1" && return 0
  awk '/^(error|warning|info): |^[^ ]+\.lean:[0-9]+:[0-9]+: / {if (m != "") print m; m = $0; next}
       {m = m " " $0}
       END {if (m != "") print m}' "$1" | grep -qE "$RES_HEART"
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
# in_a0 VALUE: VALUE occurs in a line that A0 adds.
in_a0() { git -C "$REPO" show --format= "$A0" | grep '^+' | grep -qF -- "$1"; }

manifest() { (cd "$1" && find . -type f -print0 | sort -z | xargs -0 sha256sum); }

# --- integrity rows (section 7.3) ---------------------------------------------------------------
check_i1() { # F_CHECKOUT
  [ "$(git -C "$1" rev-parse HEAD)" = "$F" ] || die "I1: $1 is not at F"
  [ "$(git -C "$1" rev-parse "$F^{tree}")" = "$F_TREE" ] || die "I1: F's tree is not $F_TREE"
  in_a0 "$F_TREE" || die "I1: F's tree id is not in Amendment 0"
  git -C "$1" diff --quiet "$F" || die "I1: F's checkout has a change"
  local p b n=0
  while IFS=$'\t' read -r p b; do
    [ "$(git -C "$1" rev-parse "$F:$p")" = "$b" ] || die "I1: the blob of $p is not $b"
    in_a0 "$b" || die "I1: the blob $b of $p is not in Amendment 0"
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
  in_a0 "$(sha256sum < "$P3/SHA256" | cut -c1-64)" || die "I6: p3/SHA256's hash is not in Amendment 0"
  if [ "$1" != - ]; then
    git -C "$REPO" ls-files --error-unmatch "$1" > /dev/null 2>&1 || die "I6: $1 is not committed"
  fi
  if [ "$2" != - ]; then check_reference "$2"; fi
  log "I6: P3 texts, SPEC.md${1:+, the Phase M table}${2:+, the reference} equal those committed"
}
# check_reference REF_COMMIT: section 4.2, "its SHA-256 is committed before any grid output".
check_reference() {
  hex40 "$1" "REF_COMMIT"
  git -C "$REPO" merge-base --is-ancestor "$1" HEAD || die "the reference's commit is not in the history"
  git -C "$REPO" show "$1:research/offer-interface-trial-7/reference/SHA256" > "$TRIAL_TMPDIR/ref.SHA256" \
    || die "no reference/SHA256 at $1: the reference's hash is not committed (section 4.2)"
  grep -q ' offer_ref.py$' "$TRIAL_TMPDIR/ref.SHA256" || die "reference/SHA256 does not list offer_ref.py"
  (cd "$TRIAL/reference" && sha256sum --quiet -c "$TRIAL_TMPDIR/ref.SHA256") \
    || die "the reference differs from the hash committed at $1"
  log "reference: its hash is committed at $1 and matches"
}
check_i8() { # CACHE MANIFEST WHEN
  in_a0 "$(sha256sum < "$2" | cut -c1-64)" || die "I8: the manifest's hash is not in Amendment 0"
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
  check_i1 "$fco"; check_i8 "$2" "$3" before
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
        "$P3/lean/OfferTrial/T7Wrappers.lean")
      es=$(python3 -I "$P3/tools/errset.py" "$out/$tag.build.log" "$w" --names 2>/dev/null | paste -sd';' -)
      if grep -qxF "Evidentc.Realization.$decl" <(tr ';' '\n' <<< "$es"); then deg=no; else deg=yes; fi
      first=$(grep -m1 -E "error: (\./)*$file:" "$out/$tag.build.log" | tr '\t' ' ' | cut -c1-300)
      builds=$([ "$rc" -eq 0 ] && echo yes || echo no)
      printf '%s\tyes\t%s\t%s\t%s\t%s\t%s\n' "$row" "$deg" "${first:--}" "$builds" "${es:--}" \
        "$(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.1f", b-a}')" >> "$out/table.tsv"
      resource "$out/$tag.build.log" && log "phase-m $row: the log matches a resource pattern (section 6.1a)"
    else
      printf '%s\tno\t-\t-\t-\t-\t-\n' "$row" >> "$out/table.tsv"
      log "phase-m $row: the target does not apply once: degenerate, not built, not caught (5.3.3)"
    fi
    git -C "$fco" worktree remove --force "$w"; rm -rf "$w"
  done
  # Each wrapper copy is elaborated (section 5.3, step 1).
  package F "$fco"; cache_in "$fco"
  step phase-m-wrappers "$out/wrappers.build.log" bash -c "cd '$PKG' && lake build OfferTrial.T7Wrappers"
  python3 -I "$P3/tools/errset.py" "$out/wrappers.build.log" "$PKG" --quote > "$out/wrappers.es.txt" 2>&1
  check_i8 "$2" "$3" after
  log "phase-m: table $out/table.tsv sha256 $(sha256sum < "$out/table.tsv" | cut -c1-64)" \
    "(commit it as written, section 5.3 step 1)"
}

# --- run 1 ----------------------------------------------------------------------------------------
lean_step() { # NAME LOG COMMAND...: a Lean step of run 1; a failure is classified, not hidden
  local name=$1 out=$2; shift 2
  step "$name" "$out" "$@"; local rc=$?
  if [ "$rc" -ne 0 ]; then
    if resource "$out"; then log "$name: FAILED, resource pattern (section 6.1a: Incomplete; B-own: not caught)"
    else log "$name: FAILED, no resource pattern (classified by section 6.1a from $out)"; fi
  fi
  return 0
}

run1() { # A0 F_CHECKOUT MAIN_CHECKOUT CACHE MANIFEST SCRATCH PR_REF REF_COMMIT
  local fco=$2 mco=$3 cache=$4 man=$5 pr=$7 refc=$8 out="$TRIAL/results/run1" row tag rc
  mkdir -p "$out"; [ -e "$out/grid-F.jsonl" ] && die "$out exists from an earlier run"
  # Integrity, before any outcome (section 7.3).
  check_i1 "$fco"; check_i2 "$fco" "$pr"; check_i3_i5 "$fco"
  check_i6 "$TRIAL/results/phase-m/table.tsv" "$refc"; check_i8 "$cache" "$man" before
  log "I7: full ids checked; LC_ALL=$LC_ALL; no GIT_, LAKE_ or ELAN_ variable from the caller"
  package F "$fco"; cache_in "$fco"
  # Part (a), B2's axioms, B5 (each module built separately: one failure does not hide another).
  for m in T7Stmt T7SpecDef T7Wrappers T7 T7Spec T7Chain T7Grid T7Out; do
    lean_step "build-$m" "$out/build-$m.log" bash -c "cd '$PKG' && lake build OfferTrial.$m"
  done
  python3 -I "$P3/tools/errset.py" "$out/build-T7.log" "$PKG" --quote > "$out/es-T7.txt" 2>&1
  python3 -I "$P3/tools/errset.py" "$out/build-T7Chain.log" "$PKG" --quote > "$out/es-T7Chain.txt" 2>&1
  python3 -I "$P3/tools/errset.py" "$out/build-T7Spec.log" "$PKG" --quote > "$out/es-T7Spec.txt" 2>&1
  lean_step axioms "$out/axioms.log" bash -c "cd '$PKG' && lake env lean mains/T7Axioms.lean"
  python3 -I "$P3/tools/axioms.py" "$out/axioms.log" > "$out/axioms.check.txt"; log "axioms: rc=$?"
  lean_step is-rows "$out/is-rows.log" bash -c "cd '$PKG' && lake env lean --run mains/T7Meta.lean rows"
  lean_step sc-spec "$out/sc-spec.log" bash -c "cd '$PKG' && lake env lean --run mains/T7Meta.lean spec"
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
  # B4: the identity control, then the 18 output mutants (OUTPUT-MUTANTS.md).
  lean_step out-F "$out/out-F.log" bash -c \
    "cd '$PKG' && lake env lean --run mains/T7OutPrint.lean F '$out/cells.tsv' '$out/out-F.jsonl'"
  step compare-identity "$out/compare-identity.txt" python3 -I "$P3/tools/compare.py" \
    "$out/grid-F.jsonl" "$out/out-F.jsonl"
  rc=$?; log "B4 identity control: compare.py rc=$rc (0 required; otherwise B4 is Incomplete)"
  for row in $OUTPUT_ROWS; do
    tag=${row/′/p}
    lean_step "out-$row" "$out/out-$tag.log" bash -c \
      "cd '$PKG' && lake env lean --run mains/T7OutPrint.lean '$row' '$out/cells.tsv' '$out/out-$tag.jsonl'"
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
  check_i8 "$cache" "$man" after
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
  if [ -f "$TRIAL/reference/offer_ref_faulty.py" ]; then
    python3 -I "$TRIAL/reference/offer_ref_faulty.py" "$out/cells.tsv" > "$c/faulty.jsonl"
    python3 -I "$P3/tools/compare.py" "$c/faulty.jsonl" "$out/grid-F.jsonl" > "$out/control-faulty.txt"
    log "control wrong-reference: compare.py rc=$? (flagged when 1)"
  else
    log "control wrong-reference: reference/offer_ref_faulty.py is missing (the control is not run)"
  fi
  # Extra axiom: flagged by the axiom check.
  (cd "$PKG" && lake env lean "$P3/lean/controls/ExtraAxiom.lean") > "$c/extra-axiom.log" 2>&1
  python3 -I "$P3/tools/axioms.py" "$c/extra-axiom.log" > "$out/control-extra-axiom.txt"
  log "control extra-axiom: axioms.py rc=$? (flagged when 1)"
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
  # Selectivity control: the NStmtEq_* theorems of T7Spec.lean (built and printed above).
  log "control selectivity: NStmtEq_* in build-T7Spec.log and axioms.log"
  # Guard twins: the trial files have no #guard (p3/README.md), so there is no twin to run.
  log "control guard-twins: $(grep -rl '#guard' "$P3/lean" | wc -l) files with #guard"
}

case "$mode" in
  text)
    [ $# -eq 3 ] || usage
    python3 -I "$P3/tools/mutate_selftest.py" "$2" "$3"
    python3 -I "$P3/tools/identity.py" "$2" "$P3/lean/OfferTrial/T7Wrappers.lean"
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
