# Pre-registration: quantitative requirements, stage 2 (`Quant2.lean`)

Written 2026-12-19, before `Quant2.lean` exists. Deviations are appended at the end with a
date; this part is not rewritten.

## Setting fixed in advance

- Inputs: one integer variable, ranges are `Evident.Verification.Assurance.Interval` (reused,
  with `Interval.sub` and `Interval.sub_sound`). Multi-variable `Domain` is not used.
- Values: binary32 bit patterns as `UInt32` with `Evidentc.Backend.F32` (`isNaN`, `key`,
  `ulpDist`, `isFinite`) and `Relation.accepts` reused; the value of a finite pattern is
  `Evident.Numerics.Binary32.signedUnits` (units of 2^-149), reused. The exact value of a
  subject is an integer in the same units (a dyadic rational on the 2^-149 grid), a stated
  restriction.
- Measures: `bits` (Relation.exact), `steps` (Relation.boundedUlps, the bit-pattern distance),
  `absolute` (units of 2^-149, finite results only), `relative` (numerator over 2^24, finite
  results only).
- Requirement and guarantee carry measure, bound, subject (a label interpreted by a
  function `String → Sem`), range, assumptions (guarantee) / allowed assumptions
  (requirement), evidence kind (guarantee) / accepted kinds (requirement).

## Expected answers

| # | Question | Expected | Refuted by | Established by |
|---|---|---|---|---|
| 1 | 1 ULP satisfies 2 ULP | holds, for every measure, every bound pair b ≤ b' | a pair accepted at b and rejected at b' ≥ b | proof (`within_mono`, `satisfies_sound`) |
| 2 | 2 ULP satisfies 1 ULP | fails in general | a proof that 2 implies 1 | counterexample, kernel `decide` (1.0 vs 1.0+2 steps) |
| 3 | different subject / range / assumptions | not satisfied; each field check necessary | a sound decision that drops one field | one counterexample per field: guarantee valid, other fields agree, requirement false; `decide` on `satisfies` |
| 4 | exact equality vs error 0 | absolute and relative: error 0 iff equal VALUE (so +0/-0 have error 0 and differ in bits); steps 0 iff (same bits or both zeros) and no NaN; bits accepts equal NaNs, steps 0 rejects them; relative at exact 0: every bound forces value 0 | an iff that fails on some pattern | proofs (`abs_zero_iff`, `rel_zero_iff`, `steps_zero_iff`, `rel_at_exact_zero`) and Capability's existing counterexamples |
| 5 | absolute vs relative | abs ≤ e and |exact| ≥ m > 0 on the range gives rel ≤ e/m; fails near 0 without m | a pair abs-small, rel-unbounded with m present | proof `abs_to_rel`; counterexample exact 0 / computed 1 unit |
| 6 | error in ULP of the exact value vs bit-step distance | equal within one binade of the same sign (including the subnormal range with spacing 1); differ across a binade boundary in both directions (steps 2 with 3 ULP of exact; steps 2 with 1 ULP of exact) | a proof of equality without the binade condition | proof `sameBinade_error_eq_steps`; counterexamples by `decide` at 1.0 |
| 7 | NaN, ±inf, signed zero, subnormals | NaN: bits accepts equal NaN bits, steps rejects any NaN, value measures reject NaN results (exact NaN not expressible: policy must be explicit); +inf: steps accepts (inf,inf) and (maxFinite, inf) at 1, value measures reject non-finite; -0/+0: steps 0 accepts, bits rejects, value measures 0 error; subnormal: 1 step is 100 % relative error at the smallest subnormal | any listed cell computing otherwise | `decide` theorems on concrete patterns; reuse Capability lemmas |
| 8 | exhaustive vs sampled vs proof | sampled evidence cannot be turned into proof-level evidence for the same spec by ANY function (not just in the module), since a false spec has sampled evidence; exhaustive over a finite interval yields the bound | a function `Guarantee sampled → Guarantee proof` preserving the spec | proof `no_promotion` (counterexample-based); proof `exhaustive_sound` (enumeration of an interval) |

## Mutations planned (each must fail a theorem or a guard)

M1 drop the subject check; M2 range inclusion the other way; M3 assumptions inclusion the
other way; M4 no measure check (cross-measure comparison); M5 the sampled constructor
produces proof-level evidence; M6 bound comparison reversed; M7 value measures accept a
non-finite result; M8 accept every evidence kind.

## Deviations

### 2026-12-19 (after the runs)

- Item 6 is proved for NON-NEGATIVE finite patterns only (`sameBinade_error_eq_steps`); the
  negative side (by symmetry) is not proved. Its expected answer otherwise held.
- Item 8: exhaustive evidence needed a premise not foreseen here: the run happens in one
  environment, so it gives the bound only together with `hsame` (the implementation behaves
  in every environment its assumptions admit as in the run's). Without it the rule is false
  (`exhaustive_needs_same_env`); mutation M9 (drop `hsame`) breaks `Evidence.holds`.
- Item 5: the converse rule `rel_to_abs` (needs an upper bound on |exact|) was added.
- Mutation M9 added to the eight planned.
- Every other expected answer held as written; none was refuted.

### 2026-12-19 (after the independent review)

- Item 8, `no_promotion`: true, but weaker than it reads. Sampled evidence records no count
  and no coverage, and sampled evidence with zero points exists for every spec
  (`emptySampled`), so the theorem holds as soon as one false spec exists
  (`promotion_refuted_by_empty`). It says the type never carries `Spec.Holds`, not that a
  given sample is too small.
- `satisfies` is sound only for non-sampled evidence, and not complete: a requirement that
  accepts `sampled` is met by a false spec (`sampled_accepted_unsound`), and a proof-only
  requirement rejects exhaustive evidence that gives the bound
  (`proof_only_rejects_exhaustive`). Mapping to Assurance's `Status` (`Kind.status`) cannot
  tell exhaustive from sampled (`Kind.status_not_reflect`).
- The bound of `bits` is no longer compared (`bits_bound_ignored`); mutation M10 added.
- Item 6 relates two bit patterns: it is the error in ULPs of the exact value only when the
  exact value is representable. The negative side is still not proved.
