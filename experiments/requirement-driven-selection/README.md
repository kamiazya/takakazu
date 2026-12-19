# Requirement-driven selection: one model, several requests, one checked path to code

The question, the hypotheses H1 to H9, the scenarios and the controls were written before the
code, in [PREREGISTRATION.md](PREREGISTRATION.md). Its Amendment 1 fixes the details of the
scenarios and was written before any scenario was evaluated (it shares a commit with the first
evaluation, see the gaps below). This file reports what was built
and what was observed.

## What is here

The path is a function of the shared library, not of this directory:

- `Evidentc/Realization/Pipeline.lean`: `run request candidates`, the record and its text
  (`render`), and the theorems about `run` for every request and every list of candidates;
- `Evidentc/Realization/Scenarios.lean`: the scenarios A, B, C0, C1, C2, D, E and the controls,
  each with its printed Rust and the text of its record pinned (`#guard_msgs`, `#guard`).

This directory holds the run of step 10:

- `Emit.lean` writes the code and the record of every scenario;
- `main.rs` is the driver put after a printed function: it prints `x scale(x)` and nothing else;
- `oracle.py` computes the model `7 * x // 10` itself and compares; it does not read the Lean
  development;
- `check.sh` runs all of it.

`lean-toolchain` is a copy of the repository's: the CI job of an experiment reads it from the
experiment's directory.

This experiment has no Lake package and no `Axioms.lean` of its own: its Lean code is two
modules of evidentc, whose theorems are listed in the axiom inventory of the library
(`tests/library/axioms/Evidentc.Realization.Pipeline.txt`).

## Reproduce

```sh
bash tests/library/check.sh                                # the library: build, axioms
bash experiments/requirement-driven-selection/check.sh     # scenarios, Rust, oracle, teeth
```

Recorded run: Lean 4.36.0, rustc 1.97.1 (8bab26f4f 2026-07-14), Python 3, on Linux x86-64.
`check.sh` prints the version of rustc it used.

## Results

"Proved" means checked by the Lean kernel for every request and every list of candidates.
"Evaluated" means computed by compiled Lean code on the scenario and compared with a pinned
value: `run` orders the candidates with `List.mergeSort`, which the kernel does not reduce, so
no statement about the outcome of one concrete scenario is kernel-checked. "Measured" means
observed by running the printed Rust.

| | Result | How |
| --- | --- | --- |
| H1 no manual link | supported | `run` is one function; the scenarios pass a request and candidates and nothing after the selection |
| H2 chosen is printed, and meets the need | supported | proved: `run_code` |
| H3 hard requirements dominate | supported | proved: `run_admissible` |
| H4 order independence | supported | proved: `run_perm`. The candidates are put in the order of their names first |
| H5 ties decided openly | supported without a rule; with the rule evaluated only | proved: `run_chosen_of_no_tie_rule`, `run_tie_refused`; evaluated: N3 |
| H6 wrong evidence not attached by a string | not fully supported, as expected | (a) duplicate names and (b) a shared claim id are refused, (c) the accuracy is computed from the guarantee: evaluated. The gap is shown below |
| H7 no silent change at code generation | supported | by the types: a candidate's lowering is one for the request's convention; evaluated as a type error |
| H8 missing capability refuses | supported | proved: `missingCapability_mem_reasons`, `run_planned_of_rust`, `run_entries`; evaluated: C1, C2, E |
| H9 the code agrees with the model when run | supported on the inputs run | measured, below |

Scenarios, all as expected in the preregistration and its amendment:

| Scenario | Outcome | Run against the oracle |
| --- | --- | --- |
| A | `split` | exact on 1048584 inputs: every x < 2^20, and 613566756, 613566757, 613566758, 2^31 - 1, 2^31, 2^32 - 10, 2^32 - 2, 2^32 - 1 |
| B | `fixed`, decided by `divisions` | within 2 on every x < 65536; largest difference 1 |
| C0 | `direct`, decided by `divisions` | exact on every x < 65536 |
| C1 | `fixed`; `direct`, `split` excluded (divide) | within 2 on every x < 65536; largest difference 1 |
| C2 | `direct`; `fixed` excluded (shift) | exact on every x < 65536 |
| D | `split`; `direct` excluded (claim tested) | exact on every x < 65536 |
| E | refusal, a reason for each candidate | no code |
| N1 | `direct`, not `fixed` | exact on every x < 65536 |
| N3 | refusal that names `direct`, `split`; with the rule "least name", `direct` | no code; with the rule, exact on every x < 65536 |

Controls: N2 is `run_perm`, with reversed lists also evaluated. N4: refused for the shared
claim id. N5 is D. N6: the function of A with the first `7u32` changed to `8u32` is rejected by
the oracle at x = 10. N7: `undetermined` on `latency`, no code. N8: a type error.

## What is not supported, and the gaps

- **A claim is attached by its id (H6).** A candidate that is `direct` under another name and
  the claim id of `split`, in a list without `split`, is accepted on the proven claim of
  `split`, and the code of `direct` is printed (pinned in `Scenarios.lean`). Refusing a shared
  id only helps when both candidates are in the list.
- **The scope in the record is text.** The inputs of the need and the domain of a candidate
  are predicates and cannot be printed. The record prints descriptions that the request and
  the candidates state, marked "as stated"; nothing checks them against the predicates.
- **The fit is supplied.** A candidate carries a proof that it fits or that it does not. The
  path cannot find out by itself, and it cannot refuse a candidate for which neither proof is
  known: such a candidate cannot be written.
- **Candidates are built per request.** A candidate is indexed by the request, since its fit
  and its lowering are. The same realization is wrapped again for each request.
- **Capabilities required are stated.** They are not computed from the implementation.
- **Costs are counts stated by the candidate**, marked as derived from the expression; nothing
  computes them from the lowering. No speed was measured, and none is claimed.
- **Two metrics with one name and opposite directions are two metrics.** A request that names
  the one for which the candidates have no value gets `undetermined`; the record prints the
  name only (pinned in `Scenarios.lean`).
- **A reading that computes makes the statement empty.** The need's interface and the request's
  convention are data of the request. A request whose `readOut` is `fun w => 7 * w / 10`, with
  the identity as implementation, gets `pub fn scale(x) { x }` printed as "exact, found proven"
  (found by an independent review). `run_code` is a statement relative to the readings; it says
  nothing about whether the readings are the intended ones.
- **An empty set of inputs makes the statement empty.** A need whose `space` holds for no input,
  with a description that says "x < 2^32", gets code printed under that description, and the
  code is wrong when run. The description is not checked against the predicate.
- **The reason label of a candidate that does not fit is not checked.** A candidate states why
  it does not fit and proves that it does not; a label "guarantee" on a candidate that fails
  for its domain is accepted and printed.
- **Provenance is a label.** A cost marked "measured in" an environment nobody ran decides a
  selection and is printed as measured. Not recording an unmeasured value as measured is kept
  by convention only; nothing ties a measured fact to a run.
- **The claims are data of the request.** "found proven" reports the status of a claim the
  request supplied; the path does not look for the evidence behind it.
- **The tie rule "least name" has no theorem.** The theorems cover the case without a rule; the
  case with the rule is evaluated in N3 only. `run_chosen_of_no_tie_rule` does not relate the
  name in the decision to the chosen candidate's name.
- **A candidate with two values for a metric** is printed as admissible while the selection
  line counts only the others as admissible (pinned).
- **Order of the record.** Amendment 1 and the first evaluation of scenarios A, B and E are in
  one commit; that the amendment was written first is the author's statement and cannot be
  verified from the history. The amendment loosens no expected outcome.
- **Scenario outcomes are evaluated, not kernel-checked**, for the reason given above.
- **The run covers the inputs listed.** For A it is not exhaustive over 2^32 inputs; the
  statement for every input is the theorem `run_code`, about the printed AST's evaluation in
  Lean, not about rustc.
