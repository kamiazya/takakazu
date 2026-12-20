#!/usr/bin/env bash
# Run the checks of the placement policy: docs/placement-policy.md and its machine form, the
# package governance/.
# Exit code 0 means every check passed. On the first failure, print which check failed
# and exit with a nonzero code.
#
# Steps: the experiments agree with themselves (scripts/lint-experiments.py: its self-test,
# then no finding of a code that starts with E; the other findings are printed and do not
# fail), and the files that scripts/new-experiment.py creates give no finding (its
# self-test); the toolchains agree; the dependency boundary (governance requires evident
# only, its modules import only Lean core, evident and each other, and nothing in
# Evidentc, evident or an experiment requires or imports it); the build of governance
# (every Lean process under a bound of 3 GiB of resident memory, scripts/lean-mem.py), which checks every proof of
# the checker against its specification and proves that the policy is well formed; the
# self-test of the shared check of axiom reports (scripts/check-axioms.py); the
# axioms of those theorems (only propext, Classical.choice and Quot.sound; never sorryAx or
# Lean.ofReduceBool); the policies the checker must reject (empty requirements, a
# duplicated destination, a requirement that accepts nothing); the tables of the document
# against the data (`lake exe policy-table`), which must classify every requirement as one
# of the kinds the document states, and the negative controls of that comparison (a flipped
# cell, a changed status, a moved kind, a reworded criterion, a changed admission mode and a
# removed section must each be caught); the assessment command (`lake exe assess`) against
# the hand assessments of governance/records/ and its negative controls (assess_checks.py);
# the collector of placement facts (scripts/placement-collect.py) on the repository and its
# negative controls on small built repositories (collect_checks.py); that every module of the
# libraries is listed by a unit or is in governance/unlisted-modules.txt
# (scripts/unit-coverage.py state; its self-test, and that the list only shrinks, run in the
# job `discover` of the workflow, which has the history); and the references to the document
# from AGENTS.md and experiments/README.md.
#
# Usage: bash governance/check.sh
set -euo pipefail

case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac

cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
# Lean elaborates the theorems of a module in parallel threads; each thread's malloc arena
# reserves address space, which counts against the bound of virtual memory below (only a stop
# for a runaway allocation). Two arenas keep the reservation small without limiting the threads.
export MALLOC_ARENA_MAX=2

current=""
on_exit() {
  status=$?
  if [ "$status" -ne 0 ]; then
    echo "FAIL: ${current:-setup} (exit code $status)" >&2
  fi
}
trap on_exit EXIT

step() {
  current="$1"
  echo "==> $1"
}

for tool in lake python3 diff; do
  command -v "$tool" >/dev/null || { echo "FAIL: required tool not found: $tool" >&2; exit 127; }
done

root=..
governance="$root/governance"
doc="$root/docs/placement-policy.md"
mkdir -p out

# The memory bound of every Lean process: resident memory, in KiB (scripts/lean-mem.py, which
# stops the command as soon as one of its processes is over it). The bound of virtual memory only
# stops a runaway allocation between two readings of the resident memory.
rss_kib=3145728
vm_kib=67108864
lean_mem="python3 -I $(cd "$root" && pwd)/scripts/lean-mem.py"

step "experiments: the lint's self-test, then no inconsistency inside an experiment (E codes)"
python3 -I "$root/scripts/lint-experiments.py" --self-test
python3 -I "$root/scripts/lint-experiments.py" --strict "$root"

step "a new experiment as scripts/new-experiment.py creates it gives no finding of the lint"
python3 -I "$root/scripts/new-experiment.py" self-test --root "$root"

step "toolchains: governance, evident and the root package agree"
for file in "$governance/lean-toolchain" "$root/std/lean-toolchain"; do
  if ! cmp -s "$file" "$root/lean-toolchain"; then
    echo "$file differs from $root/lean-toolchain" >&2
    exit 1
  fi
done

step "dependency boundary: governance requires evident only and nothing requires governance"
required=$(python3 -I -c 'import sys, tomllib; print(" ".join(r["name"] for r in tomllib.load(open(sys.argv[1], "rb")).get("require", [])))' "$governance/lakefile.toml")
if [ "$required" != "evident" ]; then
  echo "governance/lakefile.toml must require evident only, got: $required" >&2
  exit 1
fi
# Every import of governance's own modules names Lean core, evident or governance.
bad=$(find "$governance" -path "$governance/.lake" -prune -o -name '*.lean' -print0 \
  | xargs -0 grep -hE '^import ' \
  | grep -vE '^import (Init|Std|Lean|Evident|Governance|PolicyTable)(\.|$| )' || true)
if [ -n "$bad" ]; then
  echo "governance imports outside Lean core, evident and itself:" >&2
  echo "$bad" >&2
  exit 1
fi
# No lakefile in the repository requires governance, and no source outside it imports it.
users=$(find "$root" -path "$root/.git" -prune -o -path '*/.lake' -prune -o -name lakefile.toml -print \
  | xargs grep -lE '^name = "governance"|path = "(\.\./)*governance"' \
  | grep -v "^$governance/lakefile.toml$" || true)
if [ -n "$users" ]; then
  echo "these packages require governance, which nothing may depend on:" >&2
  echo "$users" >&2
  exit 1
fi
importers=$(grep -rlE '^import Governance' --include='*.lean' --exclude-dir=out --exclude-dir=.lake \
  "$root/Evidentc" "$root/std" "$root/experiments" || true)
if [ -n "$importers" ]; then
  echo "these files import governance, which nothing may depend on:" >&2
  echo "$importers" >&2
  exit 1
fi

step "lake build of governance (checks every proof and Governance.V6.policy_wellFormed)"
(cd "$governance" && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build)

step "the shared check of axiom reports catches its controls"
python3 -I "$root/scripts/check-axioms.py" self-test

step "axioms of the theorems about the checker and the policy"
# Each theorem named in docs/placement-policy.md (Machine form): the policy is well formed; the
# checker against its specification (soundness and completeness, the reason of every gap);
# the precedence of the outcome; gap exactness; non-compensation and conflict safety;
# determinism; composition and no vacuous admission; version binding; the dependency closure
# and the closure rules of the shared cores on concrete graphs;
# the lifecycle (Governance.Lifecycle): the safety invariant over finite traces, no validation
# without a fresh assessment, the rejected bypass transitions and the concrete legal traces;
# the delegation before the first release 0.1: its conditions, the rejections without them or
# after the release, what it validates before the release, that it does not cover retain nor
# target-specific implementation of a new backend (version 6), and the concrete traces that it
# admits and rejects.
theorems="
V6.policy_wellFormed
Request.outcome_eligible_iff
Request.judge_none_iff
Request.judge_invalidEvidence_iff
Request.judge_unknown_iff
Request.judge_refuted_iff
Request.judge_conflicting_iff
Request.judge_insufficient_iff
Request.structural_eq_nil_iff
Request.outcomeOf_invalid_iff
Request.outcomeOf_conflicting_iff
Request.outcomeOf_refuted_iff
Request.outcomeOf_insufficient_iff
Request.mem_gapsOf
Request.mem_gapEvidence_invalid
Request.mem_gapEvidence_valid
Request.not_eligible_of_unsatisfied
Request.outcome_of_conflicting
Request.outcome_of_stale
Request.assess_reorder
Request.outcome_observations
Request.gaps_observations
Request.gapsOf_append
Request.requirementsIn_ne_nil_of_eligible
Request.fresh_of_eligible
Request.currentFor_iff
Request.not_currentFor_of_revision
Request.not_currentFor_of_policy
Request.not_currentFor_of_not_eligible
Closure.check_ok_iff
Closure.check_ne_failure
Closure.closure_isSome
Closure.mem_closure
Closure.Example.evidentcCore_allows_evidentc
Closure.Example.evidentcCore_forbids_mathlib
Closure.Example.evidentcCore_forbids_experiment
Closure.Example.evidentcCore_forbids_through_evidentc
Closure.Example.evidentStdCore_allows_evident
Closure.Example.evidentStdCore_forbids_evidentc
Closure.Example.sharedMath_allows_mathlib_and_evident
Closure.Example.sharedMath_forbids_evidentc
Closure.Example.sharedMath_forbids_through_evident
Lifecycle.admitted_safe
Lifecycle.newly_admitted
Lifecycle.step_validated
Lifecycle.validated_requires_assess
Lifecycle.needsRevalidation_requires_assess
Lifecycle.step_admitted_from
Lifecycle.step_approved_from
Lifecycle.researching_admitted_rejected
Lifecycle.admit_rejected_of_not_approved
Lifecycle.approve_rejected_of_not_eligible_after_release
Lifecycle.approve_rejected_of_assessment
Lifecycle.approve_rejected_of_unauthorized
Lifecycle.approve_rejected_of_unclean
Lifecycle.approve_rejected_of_stale
Lifecycle.admit_rejected_of_revision
Lifecycle.admit_rejected_of_policy
Lifecycle.admit_rejected_of_snapshot
Lifecycle.admit_rejected_of_unauthorized
Lifecycle.admit_rejected_of_stale
Lifecycle.admit_rejected_of_other_pull_request
Lifecycle.admit_rejected_of_head
Lifecycle.admitDirectly_rejected_of_incubation
Lifecycle.admitDirectly_rejected_of_existing
Lifecycle.admitDirectly_rejected_of_unauthorized
Lifecycle.admitDirectly_rejected_of_not_eligible
Lifecycle.admitDirectly_rejected_of_unclean
Lifecycle.assess_rejected_of_stale
Lifecycle.revalidate_rejected_of_destination
Lifecycle.revalidate_not_admitted_of_basis
Lifecycle.needsRevalidation_rejects
Lifecycle.Example.incubation_admits
Lifecycle.Example.direct_admits
Lifecycle.Example.sharedMath_eligible
Lifecycle.Example.sharedMath_direct_rejected
Lifecycle.Example.revision_change_reapproves
Lifecycle.Example.revalidation_readmits
Lifecycle.delegates_iff
Lifecycle.approve_rejected_of_not_delegated
Lifecycle.admit_rejected_of_not_delegated
Lifecycle.admitDirectly_rejected_of_not_delegated
Lifecycle.revalidate_not_admitted_of_delegated
Lifecycle.Example.delegated_insufficient
Lifecycle.Example.delegated_admits
Lifecycle.Example.delegated_rejected_after_release
Lifecycle.Example.delegated_rejected_of_self_review
Lifecycle.Example.delegated_rejected_of_unstated_gaps
Lifecycle.Example.delegated_rejected_of_stale_head
Lifecycle.Example.delegated_rejected_without_ci_assessment
Lifecycle.Example.delegated_rejected_of_other_revision
Lifecycle.step_validated_early
Lifecycle.not_delegates_of_retain
Lifecycle.approve_rejected_of_retained
Lifecycle.admit_rejected_of_retained
Lifecycle.retained_by_maintainer
Lifecycle.retain_placed_by_maintainer
Lifecycle.Example.delegated_approval_expires
Lifecycle.Example.delegated_revalidation_needs_maintainer
Lifecycle.Example.delegated_rejected_of_retained
Lifecycle.not_clean_of_changesUnits
Lifecycle.not_clean_of_two_units
Lifecycle.not_clean_of_other_unit
Lifecycle.units_of_clean
Lifecycle.approve_rejected_of_changesUnits
Lifecycle.approve_rejected_of_two_units
Lifecycle.approve_rejected_of_other_unit
Lifecycle.approve_rejected_of_unit_after_release
Lifecycle.approve_rejected_of_unit_not_delegated
Lifecycle.Example.delegated_admits_with_own_unit
Lifecycle.Example.delegated_rejected_of_other_unit
Lifecycle.Example.delegated_rejected_of_two_units
Lifecycle.Example.delegated_rejected_of_changed_unit
Lifecycle.Example.maintainer_rejected_of_own_unit
Lifecycle.not_delegates_of_newTargetCode
Lifecycle.approve_rejected_of_newTargetCode
Lifecycle.admitDirectly_rejected_of_newTargetCode
Lifecycle.Example.delegated_rejected_of_new_target
Lifecycle.Example.maintainer_admits_new_target
"
# The generated Lean files import Governance, so they are written under governance/.lake,
# outside the trees that the dependency boundary scans.
generated="$governance/.lake/checks"
mkdir -p "$generated"
{
  echo "import Governance"
  for t in $theorems; do echo "#print axioms Governance.$t"; done
} > "$generated/Axioms.lean"
axioms=$(cd "$governance" && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean .lake/checks/Axioms.lean)
echo "$axioms" | tee out/axioms.txt
# One report for each theorem, and every axiom used is one of Lean's three standard axioms:
# no sorry, no Lean.ofReduceBool (native evaluation), and no axiom of our own.
python3 -I "$root/scripts/check-axioms.py" check --count "$(wc -w <<<"$theorems")" out/axioms.txt

step "negative controls: policies the checker must reject"
# A destination without requirements would make every request vacuously eligible; a
# duplicated destination or a requirement that accepts nothing makes the policy ambiguous.
# Each must make the outcome invalid, through the well-formedness check, while the same
# request under V6 is not invalid.
cat > "$generated/Controls.lean" <<'LEAN'
import Governance
open Governance

def request : Request where
  result := ⟨"example/eligible"⟩
  revision := ⟨"0", none⟩
  destination := .sharedMath
  scope := "example scope"
  evidenceSnapshot := "snapshot-1"
  evidence := []

def withSharedMath (f : DestinationPolicy → List DestinationPolicy) : Policy :=
  { V6.policy with destinations := V6.policy.destinations.flatMap fun d =>
      if d.destination = .sharedMath then f d else [d] }

def emptyRequirements := withSharedMath fun d => [{ d with requirements := [] }]
def duplicated := withSharedMath fun d => [d, d]
def acceptsNothing := withSharedMath fun d =>
  [{ d with requirements := d.requirements.map ({ · with accepts := [] }) }]

#guard request.outcome V6.policy == .insufficient
#guard !emptyRequirements.wellFormed
#guard request.outcome emptyRequirements == .invalid
#guard (request.assess emptyRequirements).structural.contains "the policy is not well formed"
#guard !duplicated.wellFormed
#guard request.outcome duplicated == .invalid
#guard (request.assess duplicated).structural.contains
  "the destination shared-math does not have exactly one policy"
#guard !acceptsNothing.wellFormed
#guard request.outcome acceptsNothing == .invalid
LEAN
(cd "$governance" && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake env lean .lake/checks/Controls.lean)
echo "caught: empty requirements, duplicated destination, requirement that accepts nothing"

step "the tables of docs/placement-policy.md match the policy data"
(cd "$governance" && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake exe policy-table) | sort > out/policy.tsv
python3 -I checks/doc_tables.py "$doc" | sort > out/doc.tsv
if [ "$(grep -c '^applies' out/policy.tsv)" -ne 133 ]; then
  echo "expected 133 applicability facts (19 criteria by 7 destinations)" >&2
  exit 1
fi
if grep -E '^kind	[^	]*	(mixed|other)$' out/policy.tsv >&2; then
  echo "requirements above are of no kind that the document states" >&2
  exit 1
fi
diff -u out/doc.tsv out/policy.tsv

step "negative controls: a changed document must be caught"
# Each control edits a copy of the document; the comparison (or the parser) must fail.
control() {
  local name="$1" script="$2"
  python3 -I -c "$script" "$doc" out/control.md
  if cmp -s "$doc" out/control.md; then
    echo "control $name did not change the document" >&2
    exit 1
  fi
  if python3 -I checks/doc_tables.py out/control.md 2>/dev/null | sort | diff -q - out/policy.tsv >/dev/null; then
    echo "control $name was not caught" >&2
    exit 1
  fi
  echo "caught: $name"
}
control "flipped applicability cell" '
import sys
s = open(sys.argv[1]).read()
old = "| `common.generality` | R | R | R | n/a |"
assert old in s
open(sys.argv[2], "w").write(s.replace(old, "| `common.generality` | R | R | R | R |", 1))'
control "changed assurance status" '
import sys
s = open(sys.argv[1]).read()
old = "| `model-kernel` | tested |"
assert old in s
open(sys.argv[2], "w").write(s.replace(old, "| `model-kernel` | proven |", 1))'
control "moved requirement kind" '
import sys
s = open(sys.argv[1]).read()
old = "- **Observed** (`common.reproducible`, "
assert old in s
open(sys.argv[2], "w").write(s.replace(old, "- **Observed** (", 1).replace("- **Judged** (", "- **Judged** (`common.reproducible`, ", 1))'
control "reworded criterion" '
import sys
s = open(sys.argv[1]).read()
old = "| `test.limits` | States what it does not detect |"
assert old in s
open(sys.argv[2], "w").write(s.replace(old, "| `test.limits` | States its limits |", 1))'
control "changed admission mode" '
import sys
import re
s = open(sys.argv[1]).read()
t, n = re.subn(r"^(\| `shared-math` \|.*\| )Incubation \|$", r"\1Direct or incubation |", s, count=1, flags=re.M)
assert n == 1
open(sys.argv[2], "w").write(t)'
control "removed section" '
import sys
s = open(sys.argv[1]).read()
assert "\n## Applicability\n" in s
open(sys.argv[2], "w").write(s.replace("\n## Applicability\n", "\n## Where criteria apply\n", 1))'

step "the assessment command reproduces the hand assessments and catches its controls"
(cd "$governance" && $lean_mem "$rss_kib" --vm-kib "$vm_kib" -- lake build assess)
python3 -I checks/assess_checks.py "$governance/.lake/build/bin/assess" \
  "$governance/records/assessments-64fbd82.md" out/policy.tsv checks/fixtures

step "the collector reads the repository completely and catches its controls"
python3 -I checks/collect_checks.py "$root/scripts/placement-collect.py" \
  "$governance/.lake/build/bin/assess" "$root"

step "every module of the libraries is listed by a unit or is in governance/unlisted-modules.txt"
python3 -I "$root/scripts/unit-coverage.py" state "$root"

step "references: AGENTS.md and experiments/README.md point to the policy"
for file in "$root/AGENTS.md" "$root/experiments/README.md"; do
  if ! grep -q 'docs/placement-policy.md' "$file"; then
    echo "$file does not refer to docs/placement-policy.md" >&2
    exit 1
  fi
done

echo "OK: placement policy"
