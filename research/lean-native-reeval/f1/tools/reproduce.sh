#!/usr/bin/env bash
# F1: rebuild the package and reproduce every table of REPORT.md. Each lake/lean run is under
# ulimit -v 8 GiB, one at a time. Run from anywhere: tools/reproduce.sh
set -eu
F1=$(cd "$(dirname "$0")/.." && pwd); cd "$F1"
export PATH=$HOME/.elan/bin:$PATH MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=1
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
free=$(df -m --output=avail /tmp | tail -1); [ "$free" -ge 150 ] || { echo "less than 150 MB free"; exit 1; }
(ulimit -v 8388608; lake build > out/build-base.log 2>&1)
(ulimit -v 8388608; lake build +Evidentc.Frontend.Negative > out/build-negative.log 2>&1)
LP=$(lake env printenv LEAN_PATH)
# Lean's elaboration of the forms used by A-04, A-12, A-14.
(ulimit -v 8388608; LEAN_PATH=$LP "$LEAN" --tstack=8192 tools/elab_forms.lean > out/elab-forms.log 2>&1)
# H1.1, H1.2, H1.4: the corpus.
python3 -I tools/run_corpus.py > out/run-corpus.log 2>&1
python3 -I tools/tables.py > /dev/null
# H1.5: cost (5 interleaved runs). Note: this measures the corpus as it is now, i.e. after the
# post-hoc R-06 `opqlit` addition (33 commands); REPORT.md's H1.5 numbers are from the corpus
# before it (32 commands).
python3 -I tools/measure_cost.py 5 > out/measure-cost.log 2>&1
# H1.3: edits on copies, then the realization unit (new files only).
python3 -I tools/h13_edits.py
tools/h13_run.sh > out/h13/run.log 2>&1
for ap in A B Cp; do
  (ulimit -v 8388608; LEAN_PATH=$LP "$LEAN" --tstack=8192 "h13/realization/$ap.lean" > "out/h13/realization-$ap.log" 2>&1) \
    && echo "realization $ap: accepted and bound" || echo "realization $ap: FAILED"
done
python3 -I tools/h13_table.py > /dev/null
# Controls: the archived #guard_msgs files and the C' bypass probe, unchanged.
mkdir -p out/controls
for f in LeanNativeFrontend/A/Models.lean LeanNativeFrontend/B/Models.lean LeanNativeFrontend/CPrimeModels.lean phase3/CPrime-bypass.lean; do
  n=$(echo "base/$f" | tr '/' '_')
  # CPrime-bypass.lean exits 1 by design (its eight refusals are errors); `|| true` keeps set -e
  # from stopping the script there (review fix).
  (cd base; ulimit -v 8388608; LEAN_PATH=$LP "$LEAN" --tstack=8192 "$f" > "../out/controls/$n.log" 2>&1; echo "control $f: exit $?") || true
done
# Review probe: what the whole pipeline does with R-06 opqlit, R-08 and R-09 lit (C').
(ulimit -v 8388608; LEAN_PATH=$LP "$LEAN" --tstack=8192 tools/gate_probe.lean > out/gate-probe.log 2>&1) || true
