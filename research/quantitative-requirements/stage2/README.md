# Stage 2: a minimal structure for quantitative requirements

`Quant2.lean` is research code; no library imports it. It asks what is the least that must be checked to decide that a guaranteed quantity meets a required one. It reuses the existing definitions instead of redefining them:

- `bits` and `steps` are the relations `exact` and `boundedUlps` of `Evidentc/Backend/Capability.lean`.
- The value of a finite pattern is `Binary32.signedUnits`.
- Ranges are `Interval` of `Evident.Verification.Assurance`.

The only new numeric definition is `ulpUnits`. No ULP function existed in `std/` or `Evidentc/`.

Run it from the repository root, after `lake build`:

```bash
QUANT_ROOT=$PWD bash research/quantitative-requirements/stage2/run.sh research/quantitative-requirements/stage2/Quant2.lean
QUANT_ROOT=$PWD python3 -I research/quantitative-requirements/stage2/mutate.py
```

`run.sh` checks the 42 axiom reports with `scripts/check-axioms.py`. `mutate.py` applies 18 mutations of the definitions, and each must make some theorem or guard fail. `prereg.md` is the pre-registration, with its dated deviations.

## Structure

A guarantee (`Spec`) and a requirement each carry:

- a measure: `bits`, `steps`, `absolute` or `relative`;
- a bound;
- a subject;
- an input range;
- assumptions. On a requirement, these are the assumptions it allows.

The requirement also lists the kinds of evidence it accepts: `proof`, `exhaustive` or `sampled`.

`satisfies` checks six things and converts nothing between measures. `satisfies_sound` states that an accepted pair with `proof` or `exhaustive` evidence implies that the requirement holds. The check is not complete. It is not sound when the requirement accepts `sampled` evidence (`sampled_accepted_unsound`).

## Results

| question | answer | how |
|---|---|---|
| within 1 ULP meets within 2 ULP | yes, for every measure | `within_mono`, `one_satisfies_two` |
| within 2 ULP meets within 1 ULP | no | `two_not_one`, in agreement with Capability |
| the same measure with another subject, range or assumptions | no; each of the six checks is necessary | `each_check_necessary` |
| exact equality and error 0 | error 0 means an equal value, not equal bits | `abs_zero_iff`, `rel_zero_iff`, `steps_zero_iff`, `negZero_error_zero` |
| absolute and relative error | a conversion needs a bound on the magnitude, stated as a hypothesis | `abs_to_rel`, `rel_to_abs`; counterexamples `abs_not_rel_at_zero`, `rel_not_abs` |
| error in ULPs and distance between bit patterns | equal for non-negative patterns in one binade, subnormals included; they differ at a binade boundary | `sameBinade_error_eq_steps`, `boundary_steps_vs_error` |
| NaN, ±∞, subnormals | only `bits` accepts NaN; `steps` puts the largest finite value 1 from +∞; 1 step at the smallest subnormal is a relative error of 100 % | `special_nan`, `special_inf`, `special_subnormal` |
| sampled, exhaustive and proof | no function turns sampled evidence into proof or exhaustive evidence | `no_promotion`, `no_promotion_exhaustive` |
| | an exhaustive run gives the bound only under an environment premise | `exhaustive_sound` with `hsame`; `exhaustive_needs_same_env` |

## Limits

- `no_promotion` is weak. Sampled evidence with no points exists for every spec (`emptySampled`), and sampled evidence records no count and no coverage.
- The premise of `exhaustive_sound` is `hsame`: the implementation behaves alike in every admitted environment. No run can observe it. A run here is kernel evaluation of the model's `impl`, not execution of generated code.
- The facts behind a conversion, such as a magnitude bound, are bare hypotheses. Their own status is not modelled.
- Item 6 relates two bit patterns. It equals an error in ULPs of the exact value only when that value is representable. The negative side is not proved.
- The model has no refutations, no multiple variables and no exact values outside the grid of 2^-149.
- Kinds map to the statuses of the assurance model as follows: `proof` → proven, `exhaustive` and `sampled` → tested (`Kind.status`). The status order cannot tell exhaustive from sampled (`Kind.status_not_reflect`). A requirement that accepts only `proof` rejects exhaustive evidence that would give the bound (`proof_only_rejects_exhaustive`). Connecting this model to the assurance model needs either a status above `tested` for exhaustive runs, or an accepted list that is closed upwards. That choice is open.
