# contract-vacuity

A contract can be proven sound and still say nothing. If no input satisfies its
precondition, or its postcondition holds of every output, then it is sound for every
function, and a proof of soundness carries no information about the function. A
requirement profile with no requirements is met by every set of claims, by design. This
experiment separates what can be proven about such cases from what cannot, and adds a
strict policy beside the existing one without changing it.

It is a Lean package that depends on evident-std only (Lean core only: no mathlib, not
the shared evidentc library, no generator), so that its core could become part of
evident-std. `check.sh` enforces that boundary. Like the other experiments, its files are
under the repository's root license; moved into evident-std, they would be relicensed
under that library's MIT OR Apache-2.0.

## Specifications and vacuity

`ContractVacuity/Spec.lean` is generic: a specification of `f : α → β` is a precondition
on the input and a postcondition on the input and the output.

| Definition | Meaning |
|---|---|
| `Spec.Sound s f` | every input that satisfies the precondition gives an output that satisfies the postcondition |
| `Spec.Vacuous s` | `s` is sound for every function |
| `Spec.Witness s` | an input that satisfies the precondition and an output that violates the postcondition there |
| `Spec.Covers s D` | the precondition accepts every input of the intended domain `D` |

Proven:

- `Spec.vacuous_iff`: `s` is vacuous exactly when, at every input that satisfies the
  precondition, every output satisfies the postcondition. Antecedent failure
  (`Spec.vacuous_of_unsat`) and a valid postcondition (`Spec.vacuous_of_valid`, which
  includes `True`, `Q ∨ ¬ Q` and a postcondition implied by the precondition) are the two
  ways this happens.
- `Spec.not_vacuous_iff`: `s` is not vacuous exactly when it has a witness. One witness
  shows both that the precondition is satisfiable (`Spec.satisfiable_of_witness`) and that
  the postcondition is not implied by it; the constant function with the witness's output
  is not sound for `s` (`Spec.not_vacuous_of_witness`).
- `Spec.sound_post_false_iff`: for a fixed `f`, soundness stays true when the
  postcondition is replaced by `False` exactly when no input satisfies the precondition.
  This is vacuity in the sense of Beer et al., [Efficient Detection of Vacuity in Temporal
  Model Checking](https://research.ibm.com/publications/efficient-detection-of-vacuity-in-temporal-model-checking),
  for the one formula `pre → post` (no temporal operators).
- `Spec.decideVacuous_iff`: on a finite domain (`Enum`), enumerating inputs and outputs
  decides vacuity, so the kernel proves either answer.

## Three kinds of evidence, kept apart

Non-vacuity does not mean that the specification says what was intended. A certificate
(`Certificate s D`) has three parts, each with its own status in evident-std's order
(`Evident.Verification.Assurance.Status`):

| Part | How it is established | Status |
|---|---|---|
| witness | a Lean term: values and proofs that the kernel checks (`decide` for concrete 32-bit values) | always present, `proven` |
| coverage of `D` | `Coverage.proven`: a proof of `Spec.Covers s D` | `proven` |
| | `Coverage.sampled`: a non-empty list of inputs, each in `D` and accepted | `tested` |
| | `Coverage.none` | `unknown` |
| adequacy | `Review.reviewed`: a named (non-empty) reviewer judged that `D` and the postcondition are the intended ones | `assumed` |
| | `Review.none` | `unknown` |

Adequacy has no proof constructor: whether a specification is the one meant is not a
proposition about the specification. `Review.status_ne_proven` proves that it is never
`proven`, and `Coverage.covers_of_status` that only a proof of coverage is.

The constructors close the empty forms: a sample must be non-empty, so `tested` coverage
implies an input of `D` that the precondition accepts (`Coverage.exists_of_tested`;
`unsatPre_no_tested_coverage` shows that a specification with an unsatisfiable
precondition can have no tested coverage at all), and a review must name a reviewer
(`Review.named_of_assumed`). Beyond that, the size of a sample and who the reviewer is are
not judged: one input is enough for `tested`, and any non-empty name for `assumed`. A
profile that needs more must say so outside this model.

Where the kernel decides and where a proof is needed:

- finite domains: vacuity itself is decided by enumeration (`Spec.decideVacuous`). The
  examples over `BitVec 6` (`ContractVacuity/Finite.lean`) enumerate up to 64 × 64 pairs;
- `BitVec 32`: the enumeration is not feasible. Non-vacuity is shown by a witness, whose
  facts are decided for concrete values; vacuity and coverage need a proof (for example
  `omega` on `BitVec.toNat`);
- adequacy: neither; at most reviewed.

## The contracts of evident-std

evident-std's `Contract` is a pair of predicates from a closed vocabulary over `BitVec 32`.
`ContractVacuity/Vocabulary.lean` reads a contract as a specification with the same
soundness (`Contract.sound_iff`) and proves that no contract of the vocabulary is vacuous
(`Contract.not_vacuous`), with an explicit witness for each (`Contract.witness`): every
predicate has a state that satisfies it and one that does not (`StatePred.holds_yes`,
`StatePred.not_holds_no`), proven by cases on the predicate. A predicate added to the
vocabulary does not compile there until it has both states.

The vocabulary has one predicate, `nonzero`, so it has one contract,
`⟨.nonzero, .nonzero⟩` (`Contract.all_eq`), the contract of the xorshift32 step. Its
witness is the input 1 and the output 0 (`stepWitness_eq`); its certificate
(`stepCertificate`) has proven coverage of the intended domain "every nonzero state" and
no review.

## Policies

`ContractVacuity/Policy.lean`. The *default policy* is evident-std's
`Evident.Verification.Assurance.check`, unchanged; an empty profile is met by every set of claims
(`default_empty`). The *strict policy* (`strictFailures`) checks a `StrictProfile`: the
same requirements, an explicit flag `allowEmpty`, and an explicit list of non-vacuity
requirements (`VacuityRequirement`: a claim id and the statuses required of coverage and
adequacy; `unknown` requires nothing). It returns every failure, and accepts when there is
none.

Proven:

- `strictFailures_eq_nil_iff`: the strict policy accepts exactly when the default
  accepts, the profile is non-empty or marked intended, and every non-vacuity requirement
  names a required claim and is met by a certified specification with that claim id;
- `strict_default`: whatever the strict policy accepts, the default accepts;
- `strict_empty_iff`: the strict policy accepts an empty profile exactly when it is
  marked intended and requires no non-vacuity;
- `strict_rejects_vacuous`, `strict_not_vacuous`: a non-vacuity requirement is met only
  when the certified specifications given to the policy include one with that claim id
  that is not vacuous. The link between the claim and the specification is the id (see
  "What is outside the model");
- `strict_covers`: a requirement of proven coverage is met only with a proof of coverage;
- `strict_adequacy_proven`: a requirement of proven adequacy is never met;
- `strict_mono`: strengthening the claims and adding certified specifications never turns
  "met" into "unmet".

evident-std is not modified, so its proven invariants (`check_met_iff`, `check_mono` and
the rest) hold as they are; the strict policy is built on them.

## Negative controls

`ContractVacuity/Controls.lean` and `ContractVacuity/Profiles.lean` (the policies), over `BitVec 32` with the intended contract "nonzero in,
nonzero out" and the intended domain "every nonzero state". Each claim below is `proven`
(a soundness proof exists; for the vacuous ones even for the constant 0, `*_sound_zero`),
and the default policy accepts all of them (`controls_default`). (`others_sound` proves
soundness for the rest; `offByOnePost` is sound for the constant 0, which breaks the
intended contract.)

| Specification | Defect | Proof of the defect | Strict policy, coverage `proven` required |
|---|---|---|---|
| `unsatPre` | precondition `x > 2^32 - 1` | `unsatPre_vacuous` | rejected; no certificate can exist (`unsatPre_no_certificate`) |
| `truePost` | postcondition `True` | `truePost_vacuous` | rejected; no certificate can exist (`truePost_no_certificate`) |
| `emPost` | postcondition `y ≠ 0 ∨ ¬ y ≠ 0` | `emPost_vacuous` | rejected; no certificate can exist (`emPost_no_certificate`) |
| `preImplied` | postcondition `x ≠ 0`, implied by the precondition | `preImplied_vacuous` | rejected; no certificate can exist (`preImplied_no_certificate`) |
| `narrowPre` | precondition `x ≥ 2` misses the input 1 | `narrowPre_not_covers` | rejected (no coverage) |
| `halfPre` | precondition `x < 2^31`: a sample of 256 states passes, `2^31` does not | `halfPre_sample`, `halfPre_not_covers` | rejected; accepted when only `tested` coverage is required (`controls_strict_tested`) |
| `offByOnePost` | postcondition `y ≠ 1` in place of `y ≠ 0` | none possible: not vacuous, coverage proven | accepted; rejected until reviewed when a review is required, and accepted after any review (`controls_strict_reviewed`) |
| `step` | none | `Contract.not_vacuous` | accepted |

The exact output of the strict policy on these claims is a theorem:

```lean
theorem controls_strict : strictFailures claims certified profile =
    ["unsatPre", "truePost", "emPost", "preImplied", "narrowPre", "halfPre"].map
      fun id => .noCertificate ⟨id, .proven, .unknown⟩
```

The empty profile: the default accepts it (`empty_default`), the strict policy reports
`emptyProfile` (`empty_strict`) unless it is marked intended (`empty_strict_intended`). A
non-vacuity requirement on a claim that the profile does not require is reported
(`controls_not_required`). Over `BitVec 6` (`ContractVacuity/Finite.lean`), the kernel decides that the contract is not
vacuous (`smallSpec_not_vacuous`) and that an unsatisfiable precondition and a trivial
postcondition are vacuous (`smallUnsat_vacuous`, `smallTrivial_vacuous`).

`offByOnePost` is the boundary: a certificate proves that a specification constrains the
function and covers a stated domain, not that it is the intended one.

## Mutants

`mutants.py` checks that the theorems have teeth. Each mutant changes the text of the
package (and once of evident-std's vocabulary) and must be rejected by Lean inside the
declarations it is meant to break, with the same file unmutated compiling:

| Mutant | Declarations that must fail |
|---|---|
| the strict policy ignores certificates | `vacuityFailures_eq_nil_iff`, `strict_rejects_vacuous`, `strict_adequacy_proven`, `controls_strict`, `controls_strict_reviewed` |
| the strict policy no longer reports an empty profile not marked intended | `strictFailures_eq_nil_iff`, `empty_strict` |
| the strict policy no longer reports a non-vacuity requirement on a claim that is not required | `vacuityFailures_eq_nil_iff`, `controls_not_required` |
| a sample may be empty | `Coverage.exists_of_tested` |
| a review may be anonymous | `Review.named_of_assumed` |
| a review counts as `proven` | `Review.status_ne_proven` |
| a sampled coverage counts as `proven` | `Coverage.covers_of_status` |
| `unsatPre` made satisfiable (`x > 2^32 - 2`) | `unsatPre_vacuous`, `unsatPre_post_false`, `unsatPre_no_tested_coverage` |
| the trivial postcondition over `BitVec 6` made non-trivial | `smallTrivial_vacuous` |
| a predicate that every state satisfies added to evident-std's vocabulary | `StatePred.not_holds_no`, `Contract.all_eq` |

## What is outside the model

- A claim is linked to a certified specification by its id, a string. Nothing checks
  that the specification is the one that the claim's evidence proves, as in evident-std,
  where a claim's evidence is text.
- The guarantees hold for a `Certified` value built in Lean, which cannot exist without a
  witness. A record of a certificate written as data outside Lean carries none of them.
- Coverage is relative to the stated intended domain `D`; that `D` is the intended one is
  part of adequacy.
- Only the implication form `pre → post` is treated. Vacuity of temporal formulas, and
  vacuity with respect to individual subformulas of a larger postcondition, are not.

## Reproduce

```sh
bash experiments/contract-vacuity/check.sh
```

The checks: evident-std on its own; the dependency boundary (the package requires
evident-std only and imports only Lean core, evident-std and its own modules); `lake build`
under a bound of 3 GiB of resident memory (`scripts/lean-mem.py`); the axioms of the 65
theorems in `Axioms.lean` (only `propext`, `Classical.choice` and `Quot.sound`; none trusts
`Lean.ofReduceBool`); and the ten mutants.
