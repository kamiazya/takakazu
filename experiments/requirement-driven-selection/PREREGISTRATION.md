# Preregistration: one model, several requirements, one checked path to code

Written before any code of this experiment. Later edits are appended under "Amendments" with a
reason; the text above them is not rewritten.

## Question

Can the pieces that exist as separate drafts (realizations and plans; quality requirements and
selection; the assurance evaluator) be connected so that one path leads from a mathematical model
and a statement of requirements to generated code and a record of why that code was chosen, with
no step that a person connects by hand?

The path under test:

1. take a mathematical model;
2. take quality requirements (hard requirements and ordered objectives);
3. take the capabilities of the execution environment;
4. build the candidates;
5. exclude every candidate that fails a hard requirement;
6. choose among the rest by the order of the objectives;
7. build a typed plan from the choice;
8. generate code;
9. write out the reasons for the choice, the scope of the guarantee, the assumptions and the
   reasons for every exclusion;
10. run the generated code and compare it with the model.

## Scope

- Model: `scale x = 7 * x / 10` on natural numbers, with the three realizations of the plan
  draft (`direct`, `split`, `fixed`). No new realization is written unless a scenario below cannot
  be built without one; if one is added, it is named in an amendment.
- Target: the Rust printer. Other targets appear only as capabilities that are absent.
- The assurance evaluator is used as it is on `main` at commit `4ad18c7`. This experiment does not
  define, copy or modify a rule that decides whether a claim is met. Where the evaluator's
  interface does not fit, an adapter converts data and calls it.
- Nothing here fixes a public interface. Names are provisional.

## Design rules that the path must keep

R1. The model contains no decision about a target.
R2. Hard requirements and objectives are separate inputs; an objective never admits a candidate
    that a hard requirement excludes.
R3. Accuracy of the computed value and the strength of the evidence for it are separate inputs.
R4. An objective of speed never selects a candidate whose error exceeds the stated bound.
R5. If exactness is required, no approximate candidate is selected.
R6. If no candidate meets the requirements, the result is a refusal with a reason per candidate.
R7. "Best" is claimed only over the candidates considered and the facts supplied, and the record
    says so.
R8. A value that was not measured is not recorded as measured. Every fact carries where it comes
    from: derived from a proof term, measured (with the environment), assumed, or unknown.
R9. The code that is printed is the code of the candidate that was chosen.

## Hypotheses

Each is falsified by the observation named after it.

H1 (no manual link). There is one function from (model-indexed candidates, request) to an
   outcome that is either a plan with its code and record, or a refusal with its record; a caller
   supplies no name, plan or lowering after the selection.
   Falsified if a scenario needs a caller to pass the selected name or a plan to a later step.

H2 (chosen is what is printed). For every outcome with code, the code is the printer's output for
   the chosen candidate's own lowering, the plan's realization is that candidate's realization,
   and the evaluation of the printed function meets the need's guarantee against the model
   (proved in Lean, not tested).
   Falsified by an outcome whose code comes from another candidate, or if the statement cannot be
   proved for the general function.

H3 (hard requirements dominate). For every outcome with code, the chosen candidate fits the need
   (domain, guarantee, site), has every required capability, and passes the assurance check.
   Proved for the general function. Falsified by a counterexample or a failed proof.

H4 (order independence). The outcome is the same for every permutation of the candidate list.
   Attempt a proof for the general function. If the proof is not finished, the fallback is an
   exhaustive check over all permutations of the scenario lists, and the result is reported as
   "checked on these lists", not as proved.
   Falsified by two permutations with different outcomes.

H5 (ties are decided openly). When the objectives do not separate the best candidates, the outcome
   is determined by a tie rule that the request states; with no tie rule the outcome is a refusal
   that names the tied candidates, and no code is printed.
   Falsified by a tie resolved by list position.

H6 (wrong evidence is not attached by a string). A candidate cannot gain an accepted guarantee by
   carrying the name or the claim id of another candidate.
   Expected result: NOT fully supported. Claim ids are strings and the evaluator's notion of the
   subject of a claim is outside this experiment. What is tested: (a) duplicate names are refused;
   (b) two candidates that carry the same claim id are refused; (c) the accuracy fact used by the
   selection is derived from the realization's guarantee term and cannot be supplied as a number.
   The remaining gap is written down with a concrete impostor.

H7 (no silent change at code generation). The calling convention is part of the request and is
   the one the printer uses; a printed function whose reading of inputs or outputs differs from
   the request's is not accepted by the type of the outcome.
   Falsified by an outcome built with a convention other than the request's.

H8 (missing capability refuses). A candidate that requires a capability absent from the
   environment is excluded with that capability as the reason, and a request whose target is
   absent yields a refusal.

H9 (the generated code agrees with the model when run). The printed Rust for each scenario,
   compiled and run, agrees with an oracle written independently of the Lean development: exact
   scenarios on all inputs of the stated domain up to a stated bound and on boundary inputs;
   the approximate scenario on all inputs of its domain within its bound.
   Falsified by one disagreement.

## Scenarios

The same model in all; only the request changes.

A. Exactness required over the full input range.
   Expected: `split`. `direct` excluded (domain), `fixed` excluded (guarantee).
B. Error at most 2 allowed on inputs below 65536, fewest divisions first.
   Expected: `fixed`.
C. Capability restricted (the environment lacks what a candidate needs).
   Expected: the candidates that need the missing capability are excluded with that reason, and
   the choice is made among the rest; stated per variant before running.
D. A candidate's evidence is weaker than the requirement asks.
   Expected: that candidate is excluded with the unmet guarantee as the reason, and the next
   admissible candidate is chosen.
E. No candidate meets the request.
   Expected: refusal, one reason per candidate, no code.

The expected outcome of each scenario is fixed here or, for the variants of C, in an amendment
made before the scenario is first evaluated.

## Negative controls

N1. A request for speed first with exactness required must not return `fixed`.
N2. Reordering the candidates of every scenario must not change the outcome (all permutations).
N3. A tie without a tie rule must print no code.
N4. A candidate with the claim id of another must be refused (shared claim id).
N5. A candidate with a claim recorded as tested where proved is required must be excluded.
N6. A printed function altered after printing (one constant changed) must be caught by the run
    of step 10. This shows that the run can fail.
N7. An unmeasured cost used as an objective must lead to "undetermined", not to a choice.
N8. A lowering of another candidate must not be accepted for the chosen one (type error or
    refusal).

## What counts as proved, measured, assumed

- Proved: statements checked by the Lean kernel, with the axioms listed by the repository's axiom
  check and nothing beyond the standard three.
- Measured: results of running the printed Rust in this repository's CI image or the recorded
  local toolchain; the environment is recorded next to the value.
- Assumed: anything a scenario supplies as data without a proof or a run, marked as such in the
  record that the path prints.
- No performance claim is made. Cost facts in the scenarios are counts read from the expression
  (divisions), marked as derived from the expression, not as measured speed.

## Reproduction

`experiments/requirement-driven-selection/check.sh` builds the Lean modules, prints the code and
the record of every scenario, compiles the Rust and runs the comparison. The README lists the
exact commands and the toolchain versions.

## Amendments

(none yet)
