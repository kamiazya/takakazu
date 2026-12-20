#!/usr/bin/env bash
# Mutation check of Evidentc.GenerationRequest.check: two mutants, each made in a scratch copy
# of the module (the module itself is not changed), and a control.
#
#   M0: no mutation (control).          Expected: the copy elaborates; the trial passes.
#   M1: the `unowned` clause deleted.   Expected: check_eq_nil_iff fails; the trial fails at
#                                       exactly N5 and N6 (N6's list holds an `unowned`).
#   M2: `missingEnforcers r` -> [].     Expected: check_eq_nil_iff fails; the trial fails at
#                                       exactly N7.
#
# For each mutant: (a) the mutated module must fail to elaborate, with its first error inside
# check_eq_nil_iff; (b) the mutated module with its theorems and examples removed is compiled,
# put before the real module on LEAN_PATH, and Trial.lean must then fail at exactly the expected
# cases, no other (in particular none before them). Exits nonzero unless the control passes and
# both mutants are killed both ways.
#
# Run from this directory after `lake build` (the trial's build of evidentc is reused).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
src="$here/../../Evidentc/GenerationRequest.lean"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

mutate() { # mutate NAME FROM TO KEEP_THEOREMS OUT
  python3 -I - "$src" "$2" "$3" "$4" "$5" <<'EOF'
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

trial_with() { # trial_with DIR LOG: runs Trial.lean with DIR's module first on LEAN_PATH
  lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean Trial.lean' _ "$1" >"$2" 2>&1
}

compile_cut() { # compile_cut NAME: compiles the cut copy to an .olean under $work/NAME
  lake env lean --root="$work/$1" -o "$work/$1/Evidentc/GenerationRequest.olean" \
    "$work/$1/Evidentc/GenerationRequest.lean"
}

run_mutant() { # run_mutant NAME FROM TO EXPECTED_FAILED_CASES
  local name=$1 frm=$2 to=$3 expected=$4 log
  mkdir -p "$work/$name/Evidentc"
  mutate "$name" "$frm" "$to" yes "$work/$name/full.lean"
  log="$work/$name/full.log"
  if lake env lean "$work/$name/full.lean" >"$log" 2>&1; then
    echo "$name: SURVIVED the proof (the mutated module elaborates)"; return 1
  fi
  # The first error must lie inside check_eq_nil_iff.
  local first start end
  first=$(grep -m1 -o 'full.lean:[0-9]*:[0-9]*: error' "$log" | cut -d: -f2)
  start=$(grep -n '^theorem check_eq_nil_iff' "$work/$name/full.lean" | cut -d: -f1)
  end=$(grep -n '^/-- The hand-written files a tree implies' "$work/$name/full.lean" | cut -d: -f1)
  if [ -z "$first" ] || [ "$first" -lt "$start" ] || [ "$first" -ge "$end" ]; then
    echo "$name: first error at line ${first:-none}, outside check_eq_nil_iff ($start-$end)"
    cat "$log"; return 1
  fi
  echo "$name: killed by the proof (first error at line $first, in check_eq_nil_iff)"

  mutate "$name" "$frm" "$to" no "$work/$name/Evidentc/GenerationRequest.lean"
  compile_cut "$name" || { echo "$name: the mutant without its theorems does not compile"; return 1; }
  log="$work/$name/trial.log"
  if trial_with "$work/$name" "$log"; then
    echo "$name: SURVIVED the trial"; return 1
  fi
  local failed
  failed=$(grep -o 'error: [^:]*: expected' "$log" | sed 's/^error: //; s/: expected$//' | paste -sd, -)
  echo "$name: trial failed at: $failed"
  if [ "$failed" != "$expected" ]; then
    echo "$name: expected failures at exactly: $expected"; cat "$log"; return 1
  fi
}

control() { # the harness on the unmutated module: both steps must pass
  mkdir -p "$work/M0/Evidentc"
  mutate M0 "def check (" "def check (" yes "$work/M0/full.lean"
  lake env lean "$work/M0/full.lean" >/dev/null 2>&1 || { echo "M0: the copy does not elaborate"; return 1; }
  mutate M0 "def check (" "def check (" no "$work/M0/Evidentc/GenerationRequest.lean"
  compile_cut M0 || { echo "M0: the cut copy does not compile"; return 1; }
  trial_with "$work/M0" "$work/M0/trial.log" \
    || { echo "M0: the trial fails on the unmutated module"; cat "$work/M0/trial.log"; return 1; }
  echo "M0 (control, no mutation): proof elaborates, trial passes"
}

cd "$here"
status=0
control || status=1
run_mutant M1 \
  "  (tree.filter fun p => p ∉ r.paths ∧ p ∉ r.handWritten).map .unowned ++
" "" "N5 unowned file,N6 same path twice" || status=1
run_mutant M2 \
  "  missingEnforcers r ++
" "  [] ++
" "N7 contract-glue export dropped" || status=1
if [ "$status" -eq 0 ]; then echo "mutants: 2 of 2 killed by the proof and by the trial"; fi
exit "$status"
