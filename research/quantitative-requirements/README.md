# Quantitative requirements: when does one numeric guarantee meet another?

A research record with a minimal Lean prototype, `Quantities.lean`. The prototype imports Lean
core only and is compiled on its own; it is not part of a library, an experiment or a
placement unit of this repository, and it is kept on a research branch.

```sh
lean research/quantitative-requirements/Quantities.lean | python3 -I scripts/check-axioms.py check --count 34
```

Lean 4.36.0 (the repository's `lean-toolchain`) accepts the file without a warning. Its 34
`#print axioms` reports name `propext`, `Classical.choice` and `Quot.sound` only; there is no
`sorry` and no `native_decide`.

## Question

In the assurance model (`std/Evident/Verification/Assurance.lean`), a claim is an id with a
status, and a requirement names an id and a status. The model does not read a number. So a
guarantee "within 1 ULP" does not meet a requirement "within 2 ULP" unless a second claim is
derived by hand.

Can "same subject, same input range, same error measure, same assumptions: 1 ULP meets 2 ULP"
be stated and proved sound, without conflating different measures and without promoting a
measured result to a proof?

**Answer, for the toy setting of the prototype: yes.** One theorem covers every pair of bounds
of every measure (`bound_le_implies`), a decidable procedure is proved sound
(`Spec.implies_sound`, `impliesBy_sound`, `meets_sound`), and each conflation listed below is
refused with a counterexample that Lean's kernel checks. What this does not show is under
[Not examined](#not-examined).

## What the repository expresses today

| Where | What it expresses |
| --- | --- |
| `std/Evident/Verification/Assurance.lean:193` (`Claim`), `:226` (`derive`), `:306` (`Requirement`), `:321` (`Requirement.Satisfied`) | A claim is `id`, `status`, `evidence`, `scope`, `premises`, `assumptions`, all strings but the status. A requirement is met when the claims with its id reach its status. A number can appear in the id or in the scope text only; neither is read. |
| `experiments/exp-f32/Main.lean:111-112` (`bounded_numeric_error`), `:131`, `:137` | The bound (`6·u` relative, `u = 2^-24`) is in the scope text. The proven bound and the measured maximum (`1.7242·u`, exhaustive over the stated inputs) are two claims with two ids and two statuses; the text of each says which it is. |
| `experiments/assumed-ops/AssumedOps/Claims.lean:52-57` | Two assumed bounds in ULP "of e^x". The second depends on the input (`3 + 2·|x|` ULP), and its text records that the Lean reading of a ULP over-approximates the specification's by up to about a factor of two at the bottom of a binade. |
| `Evidentc/Backend/Capability.lean:75-85` (`Relation`), `:128` (`Relation.accepts`), `:137` (`Relation.satisfies`), `:745` (`Relation.satisfies_iff_accepts`) | At the level of a backend's capability, not of claims, a typed quantity already exists: `boundedUlps n`, with `boundedUlps n` satisfying `boundedUlps m` when `n ≤ m` (or `m` is at least the whole line), proved equivalent to inclusion of the accepted pairs. This is design B below, for one measure. |
| `Evidentc/Backend/Capability.lean:97-106` (`F32.key`, `F32.ulpDist`, `F32.maxUlps`) | That measure is a number of steps between two bit patterns on the ordered line of binary32 values. It compares two representable values; it is neither of the two ULP measures of the prototype, which compare a computed value with an exact real value. |
| `Evidentc/Backend/Capability.lean:682`, `:694`, `:705`, `:716`, `:724` | `boundedUlps` accepts `(+∞, +∞)` at every `n` and the largest finite value with `+∞` at every `n ≥ 1`, so it does not imply a finite result (finite only with a margin, `:705`); it rejects every NaN, so `exact`, which accepts two equal NaN patterns, does not satisfy it; `+0` and `-0` are 0 apart, accepted by every `boundedUlps` and rejected by `exact` and `upToNaN`. |
| `Evidentc/Backend/Open.lean:297`, `:338` | The open adapters, which declare `exact`, reject a required `boundedUlps n`; an offer of `boundedUlps n` by the open Rust adapter is refuted by a NaN passed through. |
| `tests/conformance-harness/ConformanceHarness/Contract.lean:39`, `:112` | The same step distance as a comparator contract, with monotonicity in the bound (`withinUlps_mono`). |
| `tests/reference-realization/ReferenceRealization/Compare.lean:62` (`ulpOf`) | The ULP of the computed result, used to report a measured error. |

A search of the Lean, JSON and text files for ids containing `ulp`, `error_le`, `within`,
`abs_err` or `rel_err` found no claim id that carries a number: in the claims found, the bound
is in the scope text. The problem is the same either way, since the model reads neither.

Three readings of "ULP" are thus already in use in the repository: steps between bit patterns,
the ULP of the exact value, and the ULP of the computed value.

## The prototype

**Setting and simplifications.** A mathematical value is an `Int`; the exact function is
`Int → Int` and has no special values; the implementation returns a `Result` (`finite v`,
`negZero`, `posInf`, `negInf`, `nan`). `ulp v` is the unit in the last place of a toy binary
format with a 3-bit significand and smallest unit 1 (1 below 8, 2 below 16, 4 below 32, ...);
magnitudes below 4 play the part of the subnormal range. Bounds are natural numbers: whole
units, whole ULPs, or parts of 1024 for a relative bound. A domain is an interval of integers
or a finite sample. Nothing in the file is a statement about binary32.

**Definitions.**

- `Measure`: `exactBits`, `exactValue`, `absolute`, `relative`, `ulpExact`, `ulpComputed`.
- `close m b e c`: `|c - e| · scale m ≤ b · unit m e c`, where the unit is 0 for the two exact
  measures, 1, `|e|`, `ulp e` or `ulp c`.
- `Policy := { nanOk, infOk }`: what the specification says about results that are not finite.
  `accepts m b pol e r` applies `close` to a finite result (and to `-0` as 0), and the policy to
  an infinity or a NaN; `exactBits` accepts the one result `finite e`.
- `Domain`: `interval lo hi` or `sample xs`. A statement over a sample is what a measurement
  gives.
- `Spec := { measure, bound, domain, policy }` and
  `Spec.Holds s exact impl := ∀ x ∈ s.domain.points, accepts … (exact x) (impl x) = true`.
- `Range := { lo, hi, magLo, magHi }` with `Range.Valid k exact`: a fact about the magnitude of
  the exact function on an interval, the side condition of the conversions.
- `Rule := { applies : Range → Spec → Spec → Bool, sound : … }`: a decision procedure together
  with its proof of soundness.
- `Guarantee := { spec, status, assumptions }`, `Requirement := { spec, required, allowed }`,
  `meets k g r := required ≤ status ∧ assumptions ⊆ allowed ∧ impliesBy rules k g.spec r.spec`.
  `Status` repeats the order of the assurance model.

**Main theorems.**

| Theorem | Statement |
| --- | --- |
| `Spec.implies_sound` | `s.implies t = true → s.Holds exact impl → t.Holds exact impl` (design B). |
| `bound_le_implies` | For every measure, domain and policy, `b ≤ b'` transfers `Holds` from bound `b` to bound `b'`. |
| `impliesBy_sound`, `impliesVia_sound` | For every list of rules: if a rule applies (or two apply through a named intermediate specification) and the fact is valid, `Holds` transfers (design C). |
| `meets_sound` | If `meets k g r`, the fact is valid, the guarantee is sound under its assumptions and the allowed assumptions hold, then the required specification holds. |
| `meets_tested_not_proven`, `meets_proven_only` | A requirement for `proven` is met by a `proven` guarantee only, whatever the specifications, bounds and facts. |
| `meets_assumption_not_allowed` | An assumption outside the allowed ones is refused, whatever the rest. |
| `measured_never_implies_bound`, `measured_never_implies_bound_by_rules`, `meets_sample_not_interval` | No specification over a sample implies one over an interval, whatever the measures and bounds. |

## Sound rules

| Rule | Side condition | Proof |
| --- | --- | --- |
| 1. Same measure, larger bound | none | `close_mono`, `bound_le_implies` |
| 2. An exact guarantee gives any bound of any measure | a bitwise requirement needs a bitwise guarantee | `close_of_exact` |
| 3. Narrower domain: interval in interval, sample in interval, sample in sample | decided inclusion | `Domain.subset_sound` |
| 3'. Stricter policy for a laxer one | `Policy.le` | `Spec.transfer` |
| 4a. Absolute `a` to relative `r/1024` | the fact covers the requirement's domain and `a·1024 ≤ r·magLo` | `Rule.absToRel` |
| 4b. Relative `r/1024` to absolute `a` | the fact covers the domain and `r·magHi ≤ a·1024` | `Rule.relToAbs` |
| 4c. `n` ULP of the exact value to relative `r/1024` | the fact covers the domain, `4 ≤ magLo` (outside the subnormal range) and `256·n ≤ r` | `Rule.ulpExactToRel`, `ulp_mul_four_le` |

Rules 1 to 3' are design B (`Spec.implies`). Rules 4a to 4c exist only as `Rule`s of design C.
The procedure is incomplete on purpose: for example, it does not derive `exactValue` from an
absolute bound of 0, does not search for an intermediate specification, and never finds an
interval inside a sample.

## Refused rules

Each row is a theorem `Refused k s t exact impl`: the fact `k` is valid, `s` holds, `t` does
not, and the rules refuse the pair. The exact function is the identity unless stated.

| Refused | Counterexample | Theorem |
| --- | --- | --- |
| A smaller bound from a larger | exact 4, computed 6: 2 ULP, not 1 | `refused_smaller_bound` |
| ULP of the exact value as ULP of the computed value | binade boundary: exact 8 (unit 2), computed 6 (unit 1), error 2 | `refused_ulpExact_to_ulpComputed` |
| ULP of the computed value as ULP of the exact value | exact 6 (unit 1), computed 8 (unit 2), error 2 | `refused_ulpComputed_to_ulpExact` |
| The same with the bound doubled | exact 16 (unit 4), computed 0 (unit 1): 4 ULP of the exact value, 16 of the computed one | `refused_ulpExact_to_twice_ulpComputed` |
| Absolute to relative near zero | exact 0, computed 1: no relative bound at all | `refused_abs_to_rel_at_zero`, `refused_abs_to_rel` |
| Relative to absolute without a bound on the magnitude | for every `a`: exact `a + 1`, computed 0, relative error 100 %, absolute error above `a` | `refused_rel_to_abs_unbounded`, `refused_rel_to_abs` |
| ULP to relative in the subnormal range | exact 1, computed 2: 1 ULP and 100 %, not 25 % | `refused_ulp_to_rel_subnormal` |
| A measured maximum as a bound | sample `[0, 1, 2]` shows no error; the implementation is wrong at 3 | `refused_measured_as_bound` |
| A bound on a smaller domain for a larger | right on `[0, 2]`, wrong at 3 | `refused_wider_domain` |
| A laxer policy for a stricter | an implementation that returns a NaN (or `+∞`) meets every bound under a policy that allows it | `refused_laxer_policy`, `refused_laxer_policy_inf` |
| The exact value as the exact bits | `-0` for an exact zero | `refused_value_as_bits` |
| A tested guarantee for a proven requirement | by the status order, whatever the bounds | `meets_tested_not_proven` |
| An assumption the requirement does not allow | a guarantee under a false assumption promises nothing; without the check it would be accepted for a requirement with no assumption | `assumption_crossing_unsound` |

The counterexamples of the fourth and seventh rows show that the side conditions are needed
and not only convenient: there is no fixed factor between the two ULP measures once an error
spans several binades, and a ULP is not a fixed fraction of the value in the subnormal range.

## The distinctions kept

| Distinction | Where it lives in the prototype |
| --- | --- |
| Exact value | `Measure.exactValue`: `-0` counts as zero |
| Exact bits | `Measure.exactBits`: the canonical encoding only; no special value, whatever the policy (`exactBits_finite`) |
| Absolute error | `Measure.absolute` |
| Relative error | `Measure.relative`, relative to the exact value |
| ULP of the exact value | `Measure.ulpExact` |
| ULP of the computed value | `Measure.ulpComputed` |
| Measured maximum | a `Spec` whose domain is a `sample`; says nothing outside the sample |
| Proven bound | a `Spec` whose domain is an `interval`, in a guarantee of status `proven` |

A measured maximum and a proven bound differ twice, and the two barriers are independent:
the domain (a sample does not cover an interval) and the status (`tested` does not reach
`proven`). An exhaustive test is the case where only the second barrier remains: the model can
state it as a `tested` guarantee over an interval, and it still does not meet a requirement for
a proof.

## Special values

- **A bound says nothing about a result that is not finite.** Under a policy that allows them,
  a NaN and both infinities meet every bound of every measure that is not bitwise
  (`bound_silent_on_special`); under the strict policy none does (`strict_rejects_special`).
  The policy is therefore part of the specification, and a guarantee under a laxer policy is
  refused for a stricter requirement.
- **The reading of `boundedUlps`.** `Line` reproduces it on a line of unit steps with a largest
  finite value: an infinity is one step beyond it, so `+∞` is accepted for `+∞` at every bound
  and for the largest finite value at every bound of at least one step (`Line.accepts_inf`),
  and a NaN is never accepted, even for itself (`Line.rejects_nan`). The consequence is the one
  `Capability.lean` already states: such a bound does not imply a finite result, and a
  requirement that needs one says so separately. In the prototype that is `Policy.strict`.
- **Signed zero.** `-0` for an exact zero has error 0 under every measure that is not bitwise
  and is rejected by `exactBits` (`negZero_error_zero`). "Exact" must say which of the two.

## The three designs

| | A. Opaque ids, a rule per pair | B. Typed quantities | C. Rules with side conditions |
| --- | --- | --- | --- |
| Expressiveness | Anything a person writes as a rule | Order of bounds within a measure, exact for anything, narrower domain, stricter policy | B, and conversions between measures under facts about the subject |
| What is proved | Nothing about the rule: the converse rule (1 ULP from 2 ULP) yields a `proven` claim in the same way (`DesignA.converse_rule_accepted`) | Soundness, once (`Spec.implies_sound`) | Soundness for every list of rules; a rule cannot be built without its proof (`Rule.sound`) |
| Cost | One rule per pair of bounds, per subject, domain and policy: 6 for four bounds, 28 for eight (`DesignA.rulesFor`); or a chain with a deeper derivation | One structure and one procedure; each new claim states its measure, bound, domain and policy as data | B, a proof per rule, and the facts must be supplied and themselves supported |
| Risk of silent conflation | High: two ids that differ in a digit, or `ulp` under two readings, are told apart by a reader only | Low within the listed measures: different measures never compare, except from an exact one | Each conversion is a place where a wrong side condition would conflate; the proof obligation is what prevents it |
| Impact on ids and manifests | None | Claims and requirements gain a structured field; a requirement can no longer be only an id and a status | As B, and facts about the subject become claims |
| New measures | A new family of ids and rules | A constructor, its unit, and the proofs again | A constructor and its unit; conversions are added one rule at a time without touching existing ones |

`Evidentc.Backend.Relation.satisfies` is design B already, for one measure, where a backend's
capability is compared with a request. The gap is at the level of claims.

## Recommendation

Design B as the core, and design C as the form in which conversions are admitted:

1. Keep ids for what a claim is about, and move the measure, the bound, the domain and the
   policy for special values out of the id and the scope text into data, compared by a
   procedure with one soundness theorem. Within one measure nothing else is needed.
2. Admit a conversion between measures only as a rule with a soundness theorem and an explicit
   fact about the subject. No conversion between the two ULP measures is offered.
3. Keep status and assumptions as separate, independent conditions, as `meets` does: no bound
   compensates for either.

Alternatives. Design A stays adequate while a subject has a single bound that nothing
compares; if it is kept, the rule must be backed by a theorem named among the premises, since
the derivation checks nothing. Design B alone is enough until a requirement in one measure has
to be met by a guarantee in another; the first such case in the repository is a ULP bound read
as a relative one, which needs rule 4c and its side condition.

This is a result on a toy model. It is not a proposal of an API, of a manifest format or of a
change to the assurance model.

## Open questions

- **Facts have a status too.** `meets_sound` takes the validity of the `Range` as a hypothesis.
  A fact that is only tested or assumed must lower the status of the conclusion and add its
  assumptions, as a premise does in `derive`; otherwise a conversion launders a tested fact
  into a proven guarantee. Not modelled.
- **Bounds that depend on the input** (`3 + 2·|x|` ULP) and bounds that are not whole numbers
  (half a ULP, `1.7242·u`) need a richer type of bound and its order.
- **The step distance of `boundedUlps`** compares two representable values and treats an
  infinity as a point. How it relates to the two ULP measures against an exact real value
  (within a binade, across one, at the largest finite value) is not stated here.
- **Multiple records for one subject.** The assurance model lets the weakest record with an id
  decide. How several guarantees with different bounds, domains or measures for one subject
  combine with a refuting record on part of the domain is not modelled.
- **Subject identity.** "Same subject" is modelled by using the same `exact` and `impl`; a
  product needs the subject as data, and equal subjects under different spellings.
- **Domains** beyond intervals and samples (unions, conditions on several inputs, equivalent
  ranges written differently) and a complete inclusion test.
- **Completeness.** The procedure is sound and incomplete; whether a complete one exists for a
  useful fragment (as `Relation.satisfies_iff_accepts` shows for one measure) is open.

## Not examined

- **No prior-art survey.** A survey of external tools and standards was not possible: there
  was no network access to the sources. Nothing is asserted here about any external tool or
  standard. The definitions of ULP used are the two in `Quantities.lean` (`ulpExact`,
  `ulpComputed`), over the toy format described above.
- **Not binary32.** No theorem here is about IEEE 754 formats, rounding modes, overflow to
  infinity, real subnormals, or NaN payloads. The exact function has no special values, so an
  exact infinity or an undefined exact value is outside the model.
- **Not connected** to `Evident`, `Evidentc`, any manifest, generator or check. `Status` is a
  copy. No existing claim was rewritten in the typed form.
- **The counterexamples are refusals by the rules of this file.** They show that accepting the
  pair would be unsound; they do not show that the list of refused rules is complete.
- **The `#guard` lines** are evaluated by Lean's compiler-side evaluator, not checked by the
  kernel; every item of the tables above is a theorem, not a `#guard`.
- **Repository checks.** `scripts/lint-experiments.py --strict` and
  `scripts/experiments-matrix.py` were run with these files present and report nothing about
  them. `governance/check.sh` and the library suite build Lean packages and were not run. On a
  pull request, a change under `research/` falls under "anything else" of the selection rules
  and selects every experiment.
