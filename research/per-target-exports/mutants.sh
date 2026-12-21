#!/usr/bin/env bash
# Mutation check of the per-target rules of Evidentc.GenerationRequest: four mutants, each made
# in a scratch copy of the module (the module itself is not changed), and a control.
#
#   M0: no mutation (control).   Expected: the copy elaborates; both trial files pass.
#   M1: duplicate contract-glue names counted request-wide (`dups r.glueNames`) instead of per
#       target.                  Expected: first error in duplicateGlues_eq_nil_iff; every case
#                                of PerTarget.lean fails, and N16 of Earlier.lean.
#   M2: an enforcer always binds across all targets (no preference for its own target).
#                                Expected: first error in boundGlue_sameTarget; PerTarget.lean
#                                fails at exactly N4, N6 and N9; Earlier.lean passes. (PREDICTION.md
#                                predicted that the proof would not kill M2; the first run refuted
#                                that, and this expectation was changed after it: README.md.)
#   M3: the clause `enforcerMismatches r` removed from `check`.
#                                Expected: first error in check_eq_nil_iff; PerTarget.lean fails at
#                                exactly N5, N6 and N9; Earlier.lean passes.
#   M4: the clause `ambiguousEnforcers r` removed from `check` (PREDICTION-2.md).
#                                Expected: first error in check_eq_nil_iff; PerTarget.lean fails at
#                                exactly N11 and N12 (PREDICTION-3.md); Earlier.lean passes.
#
# For each mutant: (a) the mutated module elaborates or fails as stated, its first error inside
# the stated theorem; (b) the mutated module with its theorems and examples removed is compiled,
# put before the real module on LEAN_PATH, and the trial files must then fail at exactly the
# stated cases. Exits nonzero unless the control passes and every mutant is killed as stated.
#
# Run from this directory after `lake build` (the trial's build of evidentc is reused).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
src="$here/../../Evidentc/GenerationRequest.lean"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

mutate() { # mutate FROM TO KEEP_THEOREMS OUT
  python3 -I - "$src" "$1" "$2" "$3" "$4" <<'EOF'
import sys
src, frm, to, keep, out = sys.argv[1:]
text = open(src, encoding="utf-8").read()
if text.count(frm) != 1:
    sys.exit(f"mutation pattern matched {text.count(frm)} times, expected 1: {frm!r}")
text = text.replace(frm, to)
if keep == "no":
    def cut(t, start, end):
        i, j = t.index(start), t.index(end)
        return t[:i] + t[j:]
    text = cut(text, "theorem dups_eq_nil_iff", "/-- The hand-written files a tree implies")
    text = cut(text, "/-- The derived hand-written list gives", "/-- Whether `n` names a declaration")
    text = cut(text, "theorem checkEnv_eq_nil_iff", "/-- `checkEnv` with the environment")
    text = cut(text, "/-! ## Examples", "end Examples")
    text = text.replace("end Examples\n", "")
open(out, "w", encoding="utf-8").write(text)
EOF
}

trials() { # trials DIR LOGDIR: runs both trial files with DIR's module first on LEAN_PATH
  local rc=0
  for t in PerTarget Earlier; do
    lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$2.lean"' _ "$1" "$t" >"$2/$t.log" 2>&1 || rc=1
  done
  return $rc
}

failed_cases() { # failed_cases LOGDIR: the failing cases, as FILE/CASE joined by ';'
  for t in PerTarget Earlier; do
    grep -o 'error: [^:]*: expected' "$1/$t.log" | sed "s/^error: /$t\//; s/: expected\$//" || true
  done | paste -sd';' -
}

compile_cut() { # compile_cut NAME: compiles the cut copy to an .olean under $work/NAME
  lake env lean --root="$work/$1" -o "$work/$1/Evidentc/GenerationRequest.olean" \
    "$work/$1/Evidentc/GenerationRequest.lean"
}

run_mutant() { # run_mutant NAME FROM TO PROOF_THEOREM_OR_none EXPECTED_FAILED_CASES
  local name=$1 frm=$2 to=$3 thm=$4 expected=$5 log
  mkdir -p "$work/$name/Evidentc"
  mutate "$frm" "$to" yes "$work/$name/full.lean"
  log="$work/$name/full.log"
  if lake env lean "$work/$name/full.lean" >"$log" 2>&1; then
    if [ "$thm" != none ]; then
      echo "$name: SURVIVED the proof (the mutated module elaborates)"; return 1
    fi
    echo "$name: elaborates, as expected (not killed by the proof)"
  else
    if [ "$thm" = none ]; then
      echo "$name: expected to elaborate, but it fails"; cat "$log"; return 1
    fi
    local first start end
    first=$(grep -m1 -o 'full.lean:[0-9]*:[0-9]*: error' "$log" | cut -d: -f2)
    start=$(grep -n "^theorem $thm " "$work/$name/full.lean" | cut -d: -f1)
    end=$(awk -v s="$start" 'NR > s && (/^theorem / || /^\/-- /) { print NR; exit }' \
      "$work/$name/full.lean")
    if [ -z "$first" ] || [ -z "$start" ] || [ "$first" -lt "$start" ] || [ "$first" -ge "$end" ]; then
      echo "$name: first error at line ${first:-none}, outside $thm (${start:-?}-${end:-?})"
      cat "$log"; return 1
    fi
    echo "$name: killed by the proof (first error at line $first, in $thm)"
  fi

  mutate "$frm" "$to" no "$work/$name/Evidentc/GenerationRequest.lean"
  compile_cut "$name" || { echo "$name: the mutant without its theorems does not compile"; return 1; }
  if trials "$work/$name" "$work/$name"; then
    echo "$name: SURVIVED the trial"; return 1
  fi
  local failed
  failed=$(failed_cases "$work/$name")
  echo "$name: trial failed at: $failed"
  if [ "$failed" != "$expected" ]; then
    echo "$name: expected failures at exactly: $expected"
    cat "$work/$name/PerTarget.log" "$work/$name/Earlier.log"; return 1
  fi
}

control() { # the harness on the unmutated module: both steps must pass
  mkdir -p "$work/M0/Evidentc"
  mutate "def check (" "def check (" yes "$work/M0/full.lean"
  lake env lean "$work/M0/full.lean" >/dev/null 2>&1 || { echo "M0: the copy does not elaborate"; return 1; }
  mutate "def check (" "def check (" no "$work/M0/Evidentc/GenerationRequest.lean"
  compile_cut M0 || { echo "M0: the cut copy does not compile"; return 1; }
  trials "$work/M0" "$work/M0" \
    || { echo "M0: the trial fails on the unmutated module"; cat "$work/M0/"*.log; return 1; }
  echo "M0 (control, no mutation): proof elaborates, both trial files pass"
}

P="PerTarget/"
all="${P}good;${P}P1 WESL rng_next binds the Rust seed_lo;${P}L1 one target is not compared"
all="$all;${P}L2 Rust rng_next binds the WESL seed_lo;${P}N1 glue name twice in one target"
all="$all;${P}N2 glue name twice in one WESL file;${P}N3 cross-target enforcer misspelt"
all="$all;${P}N4 own-target glue test-only;${P}N5 host glue for another contract"
all="$all;${P}N6 WESL glue for another contract;${P}N7 api WESL step, test-only host glue"
all="$all;${P}N8 WESL glue enforcing itself;${P}N9 WESL glue with an unknown contract"
all="$all;${P}N10 the WESL file renamed to Rust"
all="$all;${P}P2 own-target glue shadows the other targets;${P}N11 enforcer ambiguous across targets"
all="$all;${P}N12 same contract in two other targets"
n11="${P}N11 enforcer ambiguous across targets;${P}N12 same contract in two other targets"
n4="${P}N4 own-target glue test-only"
n5="${P}N5 host glue for another contract"
n6="${P}N6 WESL glue for another contract"
n9="${P}N9 WESL glue with an unknown contract"

cd "$here"
status=0
control || status=1
run_mutant M1 "dups (r.glueNamesIn t)" "dups r.glueNames" duplicateGlues_eq_nil_iff \
  "$all;Earlier/N16 glue name in two files" || status=1
run_mutant M2 "if ((r.glueIn t).filter (·.name = g)).isEmpty then" "if true then" \
  boundGlue_sameTarget \
  "$n4;$n6;$n9" || status=1
run_mutant M3 "  selfEnforcers r ++
  enforcerMismatches r ++
" "  selfEnforcers r ++
" check_eq_nil_iff "$n5;$n6;$n9" || status=1
run_mutant M4 "  enforcerMismatches r ++
  ambiguousEnforcers r
" "  enforcerMismatches r
" check_eq_nil_iff "$n11" || status=1
if [ "$status" -eq 0 ]; then echo "mutants: 4 of 4 killed by the proof and by the trial"; fi
exit "$status"
