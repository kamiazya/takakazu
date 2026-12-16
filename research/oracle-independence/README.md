# Oracle independence of the verification suites

Question: for each verification claim that the repository's suites make, where does the expected
value come from, and is that source independent of the code under test? A check whose oracle
shares the implementation's mistakes cannot catch them.

Base revision: `07df11b1eeb0f286a42e8f8514d554f150dc78d0` (origin/main). This directory is a
research record on the branch `research/oracle-independence`; it changes no suite, model or
workflow.

## Pre-registration

This section was written and committed before the inventory and the controls were made.

### Hypothesis

H: a measurable share (at least one, reported as a fraction) of the claims that the suites check
relies only on oracles that are not independent of the code under test (classes C, D, E, F-self,
or B without any independent check of the model), so that some defect classes, notably an error
shared by the specification (model) and the generated code, cannot be detected by the current
suites.

Refutation: H is refuted if every inventoried claim has at least one oracle of class A or F-ext,
or a class-B oracle whose model is itself checked against a class A or F-ext oracle on the same
inputs or for all inputs.

### Taxonomy of oracle sources

| Class | Expected value comes from |
| --- | --- |
| A | an independent source written from an external specification: a second implementation (from IEEE 754, a reference C program, a paper), published test vectors, or a property stated in the external literature (for example the period of a maximal-length generator). Subtypes `A-impl`, `A-vec`, `A-prop`. |
| B | the Lean model or specification from which the generated code is derived, evaluated (compiled Lean, `decide`, `#eval`) to produce expected values. |
| C | a differential comparison between two outputs of the same generator or model (Rust vs WGSL, CPU vs GPU, two lowerings), with no third value. |
| D | acceptance (or a required rejection) by an external tool only: rustc, syn, naga, wesl. |
| E | a committed snapshot of the system's own earlier output (`expected/`, golden records). |
| F-self | a proof checked by the Lean kernel that the code (or AST) equals the repository's own model. |
| F-ext | a proof checked by the Lean kernel against a definition that is not the repository's (for example `Real.exp` of mathlib), i.e. the model is related to an externally defined object. |
| M | a meta-check: tests of the tests (mutants, teeth), or bookkeeping of evidence (a manifest states the counts a check observed). Not an oracle on the code; it inherits the detection power of the oracle it exercises. |

Defect classes:

| Code | Defect |
| --- | --- |
| S | wrong specification: the model does not mean what was intended (a wrong constant in the model, a wrong formula). |
| G | wrong code generation or lowering: the generated AST or code differs from the model. |
| P | printer error: the printed text differs from the AST. |
| T | target mismatch: the target (rustc, a GPU driver) computes differently from the semantics assumed for it. |
| SH | an error shared by both sides of the comparison (common mode), for example in a definition that both the model and the generator import. |
| R | regression: the output changed from an earlier accepted version. |

Predicted detection power (pre-registered; the controls test a part of it):

| Class | S | G | P | T | SH | R |
| --- | --- | --- | --- | --- | --- | --- |
| A | yes | yes, if executed on the generated code | yes, if executed on the printed text | yes, if executed on the target | yes, unless the independent source made the same mistake | yes |
| B | no | yes | yes, if executed on the printed text | yes, if executed on the target | no | yes |
| C | no | only when the two sides lower differently | only when the printers differ | yes, if one target differs | no | only when one side changes |
| D | no | only defects that make the code invalid | only syntax or type errors | no | no | only invalidating changes |
| E | no | no (only change) | no (only change) | no | no | yes |
| F-self | no | yes, for the proven region and under the assumed target semantics | no (printers are assumed) | no (semantics assumed) | no | yes |
| F-ext | yes, for the stated relation | yes, if the proof reaches the code | no | no | yes, unless the external definition is wrong | yes |
| M | inherits | inherits | inherits | inherits | inherits | inherits |

### Method and criteria

1. Unit of inventory: a check step that compares something with an expected value (a step of a
   suite's `check.sh`, a generated test, a theorem listed in `Axioms.lean`). Where a manifest
   names claims, the check is mapped to them.
2. For each check: the oracle class; the file and line where the expected value is produced; and
   whether that producer imports, generates from, or shares code with what it checks
   (`independent`, `same-model`: derived from the same model as the code, `shared-code`: imports
   the definition under test, or `n/a` for a tool or a proof). Traced by reading code and imports
   with `git grep` and Python's `ast`.
3. A claim is *covered independently* when at least one of its checks is of class A or F-ext, or
   class B with the model itself checked by A or F-ext. Otherwise it is a *gap*.
4. Controls: for each oracle class claimed, plant a wrong expected value or a wrong implementation
   in a scratch copy and run only the comparison step (Python, or a script with no Lean or cargo
   build), and observe whether it is caught. A class without a runnable control is recorded as
   `unknown`, not as confirmed.
5. No Lean and no cargo build is run in this study (the machine is shared with a build).
   Consequently the outputs of Lean programs are taken from committed files, not regenerated.

Measures reported: number of checks per class; number and fraction of claims that are gaps; for
each defect class, which claims can detect it.
