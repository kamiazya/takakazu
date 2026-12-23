#!/usr/bin/env bash
# Trial 7: the steps of the trial code that P3 has fixed (PREREGISTRATION.md, sections 5.3, 6, 7).
# A skeleton in the form of trial 6's run.sh: it logs to results/<commit>.log. It has not been run.
#
# Usage: p3/run.sh selftest MAIN_CHECKOUT    -- after P3, before P4: IS and SC self-tests at main
#        p3/run.sh rows F_CHECKOUT           -- run 1: wrappers, negations, axioms, IS at F
#        p3/run.sh text F_CHECKOUT SCRATCH   -- after P3, before P4: mutate.py and identity.py
#        p3/run.sh grid F_CHECKOUT           -- run 1: the grid's cells and F's outputs (GRID.md)
#
# The rows step also builds T7Spec (SC on the Spec rows: `T7Meta spec`) and T7Chain (the B-own
# rows through the selection and the generation). Steps that P3 has not fixed (the reference,
# tool E's run) are not here; p3/README.md lists them under "Open". This script exits 3 for them
# instead of passing them.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
P3="$(cd "$(dirname "$0")" && pwd)"
mode="${1:-}"
case "$mode" in
  text)
    f="$2"; scratch="$3"
    python3 -I "$P3/tools/mutate_selftest.py" "$f" "$scratch"
    python3 -I "$P3/tools/identity.py" "$f" "$P3/lean/OfferTrial/T7Wrappers.lean"
    ;;
  selftest|rows|grid)
    root="$2"
    commit="$(git -C "$root" rev-parse HEAD)"
    if [ "$mode" = selftest ]; then comb=main; want=fee578cefa04ec2d875954e787448a3b29d0167f
    else comb=F; want=49b2f4250ec34c67722acd4ef473ab8b8286e6da; fi
    if [ "$commit" != "$want" ]; then echo "run.sh: $root is at $commit, not $want" >&2; exit 2; fi
    pkg="$root/research/t7pkg"
    if [ -e "$pkg" ]; then echo "run.sh: $pkg exists" >&2; exit 2; fi
    mkdir -p "$P3/results"
    log="$P3/results/${commit:0:7}-$mode.log"
    {
      python3 -I "$P3/tools/package.py" "$comb" "$P3" "$pkg"
      cd "$pkg"
      if [ "$mode" = selftest ]; then
        lake build OfferTrial.T7Fixtures
        lake env lean --run mains/T7Meta.lean fixtures
      elif [ "$mode" = grid ]; then
        python3 -I "$P3/tools/grid.py" "$P3/results/cells.tsv"
        lake build OfferTrial.T7Grid
        lake env lean --run mains/T7GridPrint.lean "$P3/results/cells.tsv" "$P3/results/grid-F.tsv"
      else
        lake build OfferTrial.T7 OfferTrial.T7Spec OfferTrial.T7Chain
        lake env lean mains/T7Axioms.lean
        lake env lean --run mains/T7Meta.lean rows
        lake env lean --run mains/T7Meta.lean spec
      fi
    } 2>&1 | tee "$log"
    exit "${PIPESTATUS[0]}"
    ;;
  reference|toolE)
    echo "run.sh: step $mode is not fixed by P3 (p3/README.md, Open)" >&2; exit 3
    ;;
  *)
    sed -n '2,13p' "$0" >&2; exit 2
    ;;
esac
