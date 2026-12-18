#!/usr/bin/env bash
# Check the pre-registration hash, rebuild the prototype (a build error fails the script), list
# the axioms of every theorem, and report where the model is defined and which realization
# bodies name it. The mutants (N6) are a separate step, ./mutate.sh, because they rewrite sources.
# Lean core + evidentc + evident only. Requires `lake` (elan) on PATH.
set -euo pipefail
cd "$(dirname "$0")"
echo "== pre-registration"
sha256sum -c <(head -1 PREREG.sha256)
echo "== build"
out=$(lake build 2>&1) || { printf '%s\n' "$out"; echo "BUILD FAILED"; exit 1; }
printf '%s\n' "$out" | grep -E '^(info|error): Realizations|Build completed' || true
echo "== axioms"
ax=$(lake env lean Axioms.lean 2>&1)
if printf '%s\n' "$ax" | grep -qE 'error|sorryAx|ofReduceBool'; then printf '%s\n' "$ax"; exit 1; fi
printf '%s\n' "$ax" | grep -oE "depends on axioms: \[[^]]*\]|does not depend on any axioms" | sort | uniq -c
echo "theorems: $(grep -c '^#print axioms' Axioms.lean)"
echo "== model definitions (each must be 1; case (b)'s model is core's List.sum, not redefined)"
for d in 'def satAdd' 'def modelStream' 'def scale'; do
  echo "$d: $(cat Realizations/*.lean | grep -c "^$d ")"
done
echo "def sum (local redefinition of the model of case (b)): $(cat Realizations/*.lean | grep -cE '^def (sum|List\.sum) ')"
echo "== realization bodies that name the model (from PREREG H1)"
for r in perWord:satAdd perWordStream:perWord u32Impl:scale fixedImpl:scale sumLeft:List.sum sumPairwise:List.sum; do
  def=${r%%:*}; model=${r#*:}
  body=$(awk "/^def $def /{p=1} p&&/^$/{exit} p" Realizations/*.lean)
  if printf '%s\n' "${body#def $def }" | grep -qwF "$model"; then
    echo "$def names $model"
  else
    echo "$def does NOT name $model"
  fi
done
