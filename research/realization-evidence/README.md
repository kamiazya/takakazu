# Realization and assurance: separating a realization from the evidence about it

Research record. It asks whether a candidate implementation of a model can be adopted on the
evidence a user requires (for example `tested`), without a Lean proof of its accuracy, while:

- every existing proven `Realization` stays as strong as it is;
- the assurance judgement is still the product's one (`Assurance.checkAllowing` / `check`).

The prototype is a Lake package in this directory. It imports the product libraries `Evident`
and `Evidentc` and changes neither. Design documents of the study:

- [INVENTORY.md](INVENTORY.md): what exists today.
- [PREREG.md](PREREG.md): the pre-registration.
- [PREREG-AMEND.md](PREREG-AMEND.md): its amendment after an independent review. Where the two
  differ, the amendment governs.

Labels:

- **[proof]**: a Lean theorem, its axioms checked.
- **[exh]**: exhaustive over a stated finite set, by the kernel or by a compiled run (said
  which).
- **[meas]**: a measured run.
- **[eval]**: a `#guard` evaluated by Lean's interpreter (not a proof).
- **[code]**: read from source.
- **[hyp]**: a hypothesis.

All of it is research. None of it is product code.

## Results in short

1. **Adopting tested evidence works with the product's judgement.** A candidate without a proof
   (`CandidateRealization`, design B) can be adopted at `tested` by a call of
   `Assurance.checkAllowing` and nothing else [proof: `adopts_iff`, `adopts_iff_check`]. No
   research definition decides an assurance level by itself (grep in §8).
2. **The proven path is not weakened.**
   - Asking `proven` needs the `Realizes` proof as a field: `Adopted.proof`, `Link.proof`, and
     `kindOk` in D.
   - At `proven`, an adopted candidate *is* the product `Realization` [proof:
     `e1B_realization`, `ofSub_toSub`, `ofD_toD`, all `rfl`].
   - Its accuracy conclusion comes from the product's `Fit.meets` [proof:
     `Adopted.meets_of_proven`].
3. **Tested evidence never yields the statement.** For B, C and D, a keyed tested adoption of a
   false statement exists [proof: `P9B`, `P9C`, `P9D`]. Any promotion of tested to `Realizes`
   is inconsistent [proof: `M6_inconsistent`].
4. **Range and subject must be bound, as `Plan` binds them.**
   - Each design's ask takes its range from the product `Bounds` (proved to contain every input
     the use supplies) and its subject from the implementation's field.
   - The calling convention had to be a parameter of the record, not a field. A free convention
     can pass every input as one fixed word and make the bounds say nothing (found while
     proving `no_full_from_tiers`; deviation D1).
5. **Every pre-registered refusal list was observed** [proof, `decide +kernel`]: the E3 tier ×
   level table, the P8 single-event table and the E4 refusal. The P3 and P4 limits and their
   conditions are as predicted.
6. **A limit not in the original refutation rules (P10).**
   - Under one claim id, tested evidence for a weaker contract (`within 2`) adopts a stronger
     one (`exact`, false) [proof: `P10_limit`].
   - Ids computed from the contract (`contractId`) remove this [proof: `P10_fixed`]. This was
     shown on asks only and not built into the records (deviation D6).
7. **Exhaustive and sampled results are the same `Status`.** They stay apart only by a claim-id
   convention (`…/exhaustive`, `…/kernel`) that nothing checks.
8. **Binary32 (E2) from the product's exact rational semantics.**
   - The prediction that the relative ULP error exceeds 1 failed: the maximum observed was 2/3.
   - Every other E2 prediction held, including the reviewer's count of inputs one step off:
     2,796,202 of 8,388,608.
9. **Recommendation, by the pre-registered rule:** design **B with S2**, as a new module beside
   `Realization`, adding declarations and changing none, with claim ids computed from the
   contract (§11). Reaching generated code from a tested candidate needs a change in the plan
   (S1, 133 copied lines here). That is a separate proposal for the plan's owners.

## Files

| File | Content |
|---|---|
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `.gitignore` | package (requires `evidentc` at `../..`; Lean core only, no mathlib) |
| `RealizationEvidence/Common.lean` | `Ask`, `adopts` (= `checkAllowing`), `rangeOf`, `Ask.refusals`; `adopts_iff`, `adopts_one_iff_refusals`, `adopts_iff_check` |
| `RealizationEvidence/DesignB.lean` | `CandidateRealization`, `Statement`, `toCandidate`, `withProof`, `toSub`/`ofSub`, `CFit`, `Adopted` |
| `RealizationEvidence/DesignC.lean` | `Impl`, `Property`, `accuracyProperty`, `Link`, `Assured`, `implOf`, `propertyOf` |
| `RealizationEvidence/DesignD.lean` | `Kind`, `Warrant`, `RealizationD`, `toD`/`ofD`, `AdoptedD` |
| `RealizationEvidence/Small.lean` | S1 `CPlan`/`CLowering` (copy of the plan's generation and check), S2 metrics and `Valued` |
| `RealizationEvidence/Fixtures.lean` | needs, bounds, candidates and claims of the u32 examples |
| `RealizationEvidence/F32.lean` | binary32 model and implementations (E2/E4), kernel subset proof |
| `RealizationEvidence/Accuracy.lean` | `Contract` fields; toy format and binary32 points |
| `RealizationEvidence/Properties.lean` | P1–P10, P5n, I3, I6, I7 |
| `RealizationEvidence/Mutants.lean` | negative controls M1–M17 |
| `RealizationEvidence/Examples.lean` | E1–E6 in the designs, P8 tables |
| `Main.lean` | `lake exe measure`: compiled runs of E2, E3, E6 |
| `records/measure.json`, `RealizationEvidenceCheck/Records.lean` | what the run observed; both generated by `lake exe measure` |
| `RealizationEvidenceCheck.lean` | `#guard`s: claims against the records |
| `Axioms.lean` | `#print axioms` for every theorem (98) |
| `NegAxiom.lean` | control H (a `sorry`), not part of any library |
| `check.sh` | the whole check; exits nonzero on any failure |

Run from this directory: `bash check.sh`.

- **Checks.** It greps for `native_decide`/`bv_decide`, `sorry` and `axiom`, then builds the
  package, runs `measure`, builds the record checks, checks 98 axiom reports with the product's
  `scripts/check-axioms.py`, and requires the script to reject control H.
- **Last run.** `check.sh` exited 0; the run of `measure` took 48.7 s.
- **Toolchain and host.** Lean `v4.36.0`, on an x86_64 Linux host; the run of `measure` is on
  this host only.

## 1. Designs compared

| | A status quo | B candidate above Realization | C impl / property / evidence | D Realization by kind | S0 selection as is | S1 proof-free plan | S2 metric provenance |
|---|---|---|---|---|---|---|---|
| New types | none | `CandidateRealization`, `CFit`, `Adopted` | `Impl`, `Property`, `Link`, `Assured` | `Warrant`, `RealizationD`, `AdoptedD` | none | `CPlan`, `CLowering` | `Valued`, three metrics |
| Proof at `proven` | type field `realizes` | `Adopted.proof` | `Link.proof` | `kindOk` + `Warrant .proof` | none (claims only) | hypothesis of the meets theorem | `proven` values only from a `Realization` |
| Adoption judgement | `Plan.check` → `Assurance.check` | `adopts` = `checkAllowing` | `adopts` | `adopts` | `Assurance.check` | `Assurance.check` | `Assurance.check` via `selectWith` |
| Range bound to the need | `Bounds` (proved) | product `Bounds` | `Bounds` per link | product `Bounds` | no | `Bounds` | no |
| Subject | printed code | field | `Impl.subject` | field | field | printed code | field |
| Range tiers of one implementation | no | one candidate per tier (same implementation) | one `Link` per tier | as B | no | one plan per tier | no |
| Environment | none on the plan path | assumption names + `allowed` | the same, per link | the same | no allowance | none | — |
| Reach | code (proven only) | adoption | adoption | adoption | selection | code (u32 frontend) | selection |
| Product declarations changed | 0 | 0 | 0 | ≈60 if made product [code] | 0 | 0 here; a product S1 is a plan change | 0 |
| Prototype size (non-comment lines) | — | 73 (+49 shared) | 46 (+49 shared) | 56 (+49 shared) | 0 | 133 (copied from the plan) | ≈40 |

The D count is the declarations of `Realization.lean`, `Plan.lean`, `Examples.lean` and
`Negative.lean` whose signature names `Realization`, `Plan`, `Lowering` or `Fit`. It is an
awk count over the source: 4 + 22 + 16 + 18 [code]. Each of them would change type if
`Realization` took a kind parameter.

## 2. Never-conflate categories, as realized

| Category | How the prototype keeps it apart | Evidence |
|---|---|---|
| (1) proof of accuracy | a `Realizes` proof as a field, required at `proven` | `Adopted.proof`, `e1B_realization`, `M7_caught` [proof] |
| (2) finite set, exhaustive | kernel over a stated subset: `proven` over that subset only. Compiled run over all inputs: `tested`, id `…/exhaustive`, assumption `tool:lean-compiled-evaluation` | `e2a_kernel_points` (256 points, `decide +kernel`) [proof]; `e2a_needs_tool` [proof] |
| (3) sampling | a separate claim id (`…/sampled`) by convention | not exercised: no sampled run was made |
| (4) external / environment | assumption names carried by the claim, accepted only through `allowed` | `e4_refused_without_env`, `e4Adopted`, `e4C` [proof] |
| (5) implementation ↔ model | `Statement` / `Property.holds` / `Warrant`, a proposition proved or not | `falseB_not`, `P9*` [proof] |
| (6) IR ↔ implementation | `Lowering.agrees` (product); `CLowering.agrees` in S1. Not represented in B, C, D | `CPlan.toWgsl?_meets_of_statement` [proof] |

Limit [code]: `Status` has no evidence kind. Exhaustive and sampled are both `tested`. The
claim-id convention distinguishes them only as far as the issuer writes the id truthfully.

## 3. Worked examples

| # | What was built | Outcome |
|---|---|---|
| E1 exact u32 with proof | product `split` + `split_realizes`, product claims and `boundsFull`; `e1B` (B), `e1C` (C), `e1D` (D) | adopted at `proven` [proof]; `e1B.realization rfl = split` by `rfl` [proof]; product `Plan.toRust?_meets` unchanged |
| E2a binary32, Lean model | `mulThird x = Binary32.mul x 0x3EAAAAAB` against `third x = Binary32.ofRat false (units x) 3` (exact RNE of `x/3`, independent of `div`), over the 2^23 inputs of `[1, 2)`, read through product `F32.key` | kernel: `within 1` on the first 256 patterns [proof, `e2a_kernel_points`, `e2k_meets`]. Compiled, all 8,388,608 inputs: max 1 step, 2,796,202 inputs at 1 step, 0 over [exh, compiled; record]. Reference = `Binary32.div x three` on every input [exh, compiled]. Adopted at `tested` only with `tool:lean-compiled-evaluation` allowed [proof] |
| E2b / E4 host `Float32` | `hostMulThird` with Lean core `Float32`, which compiled code runs as C externs; the claim carries `env:float32-extern-matches-model` | host = Lean model, bit for bit, for `*` and `/` on all 8,388,608 inputs [exh, compiled, this host]. Refused without the environment name (`[assumptions [env…]]`), adopted with it, in B and C [proof]. Lean-model evidence does not adopt the host implementation, and the host evidence does not adopt the Lean model [proof, `e2_subjects_apart`] |
| E3 range tiers | `fixedImpl`: `c1` proven `[0, 65535]` (product `fixed_realizes`), `c2` tested `[65536, 93623]` (compiled run: max error 1, 0 over 2), `c3` refuted at 93624 (`fixedImpl 93624 = 0`, `scale 93624 = 65536`, kernel). C: one `Impl`, links T1 proven, T2 tested (`e3C`). B: second candidate `fixedWideB` (`e3B`). E3′: T2 proven by `omega` (`fixedWide_realizes`) | tier table below, all as predicted [proof] |
| E5 several realizations | product `direct`, `split`, `fixed` with product claims; adoption per need (`e5_matrix`); a tested-only `fixed` (`e5_tested_only`); C links (`e5C`) | `split` adopted for every word, `direct` only below 65536, `fixed` for the approximate need; tested-only `fixed` refused at `proven`, adopted at `tested` [proof]. The choice among the adopted ones stays the product `selectWith` (its own `#guard`s, unchanged) |
| E6 proven / observed / estimated | S2 `Valued` for `fixedImpl`: proven bound 2 from `fixed`, observed maximum 1 (compiled run over `[0, 65535]`), estimate 1 | bound on `maxErrorProven ≤ 1`: excluded (`violates`, value 2). `maxErrorObserved ≤ 1` with the tested claim: admitted; without the claim: excluded. `maxErrorEstimated ≤ 1`: admitted with no evidence [eval] |

**E3 tier table** [proof, `e3_tiers`], refusals of the `tested` and `proven` asks:

| Ask range | proven | tested |
|---|---|---|
| T1 `[0, 65535]` | `[]` | `[]` |
| T2 `[65536, 93623]` | `[level tested]` | `[]` |
| T3 `[93624, 2^32−1]` | `[noCover, level refuted]` | `[noCover, level refuted]` |
| spanning `[0, 93623]` | `[noCover]` | `[noCover]` |
| every word | `[noCover, level refuted]` | `[noCover, level refuted]` |

The product has no union of ranges, so an ask spanning two tiers is refused even though each
tier is covered.

**S1** [eval]: the tested tier T2 reaches WGSL code through `CPlan.toWgsl?`, printing the
product's text `fixedWgsl`. The same plan is refused at `proven`. Its accuracy theorem
`CPlan.toWgsl?_meets_of_statement` [proof] takes the statement as a hypothesis. A tested
check gives only `CPlan.check_claim` [proof].

## 4. Properties × designs

"holds" is a theorem; "limit" is a counterexample by the kernel, with the condition that
removes it.

| Property | Shared form | B | C | D | Outcome vs prediction |
|---|---|---|---|---|---|
| P1 proven not adopted on tested alone | `P1`, `P1'` | holds (via ask) | holds | holds | as predicted |
| P2 refutation never ignored | `P2` | holds | holds | holds | as predicted; a refutation under another subject or a disjoint range does not apply (intended) |
| P3 deletion | `P3` (inventory) / `P3_limit` | holds with inventory; limit without | same | same | as predicted |
| P4 other implementation | `P4` / `P4_limit` | holds by subject; limit: two implementations under one subject share evidence | same (`Impl.subject` is written) | same | as predicted |
| P5r other range | `P5r` | holds | holds | holds | as predicted |
| P5e other environment | `P5e` (with `hone`) / `P5e_limit`, `P5e_unnamed` | holds with `hone`; limit without; a claim naming no environment is usable everywhere | same | same | as predicted |
| P5n evidence bound to the need | `Adopted.inside`, `no_full_from_tiers` | holds (no `Adopted` of the tier evidence for every word, whatever the candidate, params, bounds, level) | `Bounds` per link | as B | holds, after deviation D1 |
| P6 disallowed / assumed | `P6` | holds | holds | holds | as predicted |
| P7 strict realization preserved | `P7B`, `P7C`, `P7D` | round trip `rfl`, `Fit ↔ CFit` | `propertyOf_holds`, `propertyOf_iff` | `ofD_toD`, `toD_ofD` `rfl` | as predicted; product theorems untouched (diff empty) |
| P8 explainable changes | `adopts_one_iff_refusals` (lemma), `p8_events`, `e3_tiers` | every expected list observed | — | — | as predicted (all 7 events, all 10 tier cells) |
| P9 no promotion | — | `P9B` | `P9C` | `P9D` | as predicted |
| P10 contract not reused for a stronger contract | `P10_limit` / `P10_fixed` | limit as designed; holds with `contractId` | same | same | as predicted (counterexample exists) |
| I1 | = P2 | | | | holds |
| I2 | = P3 | | | | holds with inventory |
| I3 weaker record decides | `I3` | holds | | | as predicted |
| I4 completeness named | `adoptsComplete` vs `adopts`; `hinv` in `P3` | by naming | | | holds by naming only |
| I5 no wildcard | `allowed` is a list of names; M5 | holds | | | as predicted |
| I6 allowed ≠ holds | `I6` | limit: adopted with no record of the name | | | as predicted |
| I7 conditional kept | `I7`, `Adopted.evidence` | holds | | | as predicted |
| I8 one judgement | grep (§8) | 0 decisions on `Status` outside theorem statements and mutants | | | as predicted |
| I9 unknown record grounds nothing | — | not covered (the strict check is not in the product) | | | as predicted (not covered) |

**Vacuity rule.** Every safety property above is falsified by at least one mutant (next
table). P6's registered control was M5, which does not change the status route. A dedicated
mutant M17 (`assumed` counted as `tested`) was added in phase 2 (deviation D9). The control of
I7 (M15) checks a list fact, which makes it weak; it is reported as such. P8's lemma form is not
counted as a property check, as registered.

## 5. Negative controls

All caught as predicted, each a theorem on the exact witness of the amendment.

| M | Mutation | Witness | Prototype | Mutant |
|---|---|---|---|---|
| M1 | level ignored | `[tested k s]`, proven ask | refused | adopted |
| M2 | refuted filtered | `[tested, refuted]` same range | refused | adopted |
| M3 | subjects erased | same id, subjects `directImpl` / `splitImpl` | refused | adopted |
| M4 | ranges erased | `[c1, c2]`, ask `[65536, 2^32−1]` | refused | adopted |
| M5 | allow every carried name | env claim, `allowed = []` | refused | adopted |
| M6 | promotion of tested | `falseAdopted` | — | `False` |
| M7 | B′ without `proof` | forged proven claim, `falseB` | no record exists | record built, statement false |
| M8 | count ignored | `[refuted, tested]` → `[tested]`, inventory 2 | both refused | sublist adopted while whole refused |
| M9 | free range | E3 claims, every word | no record exists | record built |
| M10 | weaker same-range record dropped | `[proven, tested]` same range, proven ask | refused | adopted |
| M11 | constant refusal reason | P8 events | expected lists | differ |
| M12 | hand-written proven metric | `(maxErrorProven, 1)` | product selection: **not caught**; wrapper `Valued`: caught (`Valued.proven_sound`) | as predicted |
| M13 | embedding forgets accuracy | `split` | `rfl` | `.exact ≠ .within 0` |
| M14 | I6 perturbation | allowance removed | adopted | refused |
| M15 | allowed forgotten | E4 claim | carried ⊆ allowed | fails |
| M16 | hand-written claim id | P10 | `P10_fixed` refuses | counterexample |
| M17 | `assumed` counted as `tested` | `[assumed k s]` | refused | adopted |
| H | `sorry` promotion | `NegAxiom.lean` | `check-axioms.py`: `sorryAx`, rejected | — |

## 6. Accuracy semantics: what a contract must state

`Contract` (data, `Accuracy.lean`) names what today's `Accuracy` fixes implicitly:

- **reference**: true value, rounded reference, or another implementation;
- **distance**: absolute, relative, steps by order key, ULP with its unit (of the true value,
  of the result, of a specification), bitwise, or bitwise up to NaN;
- **special values**: finite only, or the key line where `±∞` is one step from the largest
  finite value;
- **input encoding of ranges**: unsigned bits or order key.

The ULP definition used is the binade spacing of the value the unit names. Relative error is a
field only: no example and no counterexample was built.

**Toy format** [proof, kernel, exhaustive over `t ∈ {j/4 : 4 ≤ j ≤ 112}`, values with 3
significant bits, ties to the even significand]:

- `steps_not_ulp`: `t = 31/4`, `v = 10` is 1 step from `round t = 8` but 9/4 ULP of `t`.
- `ulp_not_steps`: `t = 8`, `v = 6` is 1 ULP of `t` but 2 steps.
- `steps_bound`: within `k` steps means within `2k + 1/2` ULP of `t`, attained at `t = 15/2`
  (`k = 1, 4`).
- `steps_bound_binade`: within one binade the bound is `k + 1/2`, attained.

**Binary32 points** [proof, `decide +kernel`, product `Binary32.ofRat` and `F32.ulpDist`]:

- `f32_point1`: `t = 1 − 2^-25` rounds to `1.0` by a tie. `0x3F800004` is 4 steps from it,
  `17/2` ULP of `t` and `17/4` ULP of the result.
- `f32_point2`: for the tie-free `t = 1 − 2^-26` the figure is `33/4`.
- `raw_bits_not_steps`: raw bit difference `2^31` vs 2 steps (subnormals of both signs);
  `±0` are 0 steps apart.
- `within_key_nan`: `within 1` on keys accepts a NaN next to `+∞`, which `boundedUlps 1`
  rejects.

**E2, true value** [exh, compiled]: the maximum over `[1, 2)` of `|mulThird x − x/3|` in ULP of
`x/3` is **2/3**, at `0x3F800002`. A float64 cross-check with numpy outside the repository
gave 0.6666666660 at the same input [meas]. The contract E2 checks is "1 step of the rounded
reference" (`e2Contract`). The run shows that, on this input set, it also implies "2/3 ULP of
the true value". That holds on this set only and is not a theorem.

None of B, C, D distinguishes these semantics by itself: each reuses `Accuracy`. C's
`Property.holds` is where a contract with these fields can be stated, and E2's key model is the
one instance built.

## 7. Predictions, outcomes and deviations

Predictions of PREREG and PREREG-AMEND, by outcome:

- **Held, with exact numbers:**
  - P1–P10 and I1–I9 as in §4;
  - M1–M16 and H as in §5;
  - every P8 and E3 refusal list;
  - E2: max steps 1, 2,796,202 inputs at one step, 0 mismatches, reference = `div`, host = model
    with 0 differences, kernel subset of 256 (no halving needed);
  - E3: tier `within 2` on every input, wrap at 93624;
  - E6: observed maximum 1, and the selections;
  - the toy maxima;
  - the f32 points.
- **Failed:**
  - "the true-value ULP maximum of E2 is > 1" [hyp]: observed 2/3. The bound "≤ 5/2" held.
  - "S1 needs about 40 copied lines": it needed 133. The proofs `check_ok_iff` and
    `code?_checked` also had to be copied, and `CPlan.check_claim` replaces the full analogue of
    `Plan.check_evidence`.
- **Held for C, not tested for C:** PREREG predicted that "C is the one that expresses E3 and
  E6 without duplicating the implementation". C expressed E3 with one `Impl` (B needed a second
  candidate sharing `fixedImpl`). E6 was expressed with S2 in every design; C adds nothing there.
- **Not exercised:** "sampled" evidence (no sampled run).

Deviations from the registration:

- **D1.** The calling convention is a parameter of `Adopted`, `AdoptedD`, `Link` and
  `Assured`, not a field. A free convention defeats the binding of A1: the record could pass
  every input as one word. Found while proving `no_full_from_tiers`.
- **D2.** C's `Link` carries `space` and a product `Bounds` over `tierNeed` (accuracy `.exact`,
  every site) rather than a `need` index. The accuracy and domain are in the `Property`.
- **D3.** D was built for E1 and P9 only. It is structurally B with a kind index, and its
  comparison is its product cost.
- **D4.** Statements over the product's printed texts needed `decide +kernel` (the elaborator's
  recursion limit). The E6 selections are `#guard` [eval], because the selection did not reduce
  under `decide`.
- **D5.** S1 copies only the WGSL entry (`toWgsl?`), not `toRust?`.
- **D6.** `contractId` was checked on asks (`P10_fixed`) but not made a field invariant of the
  records.
- **D7.** The P8 lemma is kept as a lemma, not counted as a property check (as amended).
- **D8.** The 16-principle mapping (§10) was added after the amendment, at the author's request.
- **D9.** Mutant M17 was added for P6, whose registered control did not reach the status route.
- **D10.** The refutation rule R4 lists P1, P2, P5, P6 and P9. The amendment added P10 but not
  to R4, so P10's counterexample is reported as a limit, not as a refutation of H0 (§9).
- **D11.** C was additionally built for E2a, E4 and E5 so that the comparison is made on the
  same examples.

## 8. Measures

**Lines a user writes per example** (non-comment lines of the example's own declarations;
claims and the product's needs and bounds excluded, being the same in every design):

| Example | A | B | C | D | S2 |
|---|---|---|---|---|---|
| E1 | 0 (product `split`, `planFull`) | 9 | 10 | 11 | — |
| E2a | not expressible | 17 | 15 | not built | — |
| E4 | not expressible | 11 | 4 (reuses E2a's link) | not built | — |
| E3 | not expressible (tested tier) | 10 (+8 need/bounds) | 21 | not built | — |
| E5 | 0 for proven; tested-only not expressible | 3 + asks | 15 | not built | — |
| E6 | not expressible (values are bare `Nat`) | — | — | — | 10 |

**Theorems and axioms** [proof]:

- 98 theorems, each listed in `Axioms.lean` (`check.sh` fails when the count differs), all
  accepted by `scripts/check-axioms.py check --count 98`.
- 21 depend on no axiom, 77 on a subset of `propext`, `Classical.choice`, `Quot.sound`
  (71 on all three, 3 on `propext` and `Quot.sound`, 3 on `propext` alone). None on `Lean.ofReduceBool`, `sorryAx` or another
  axiom.
- `native_decide`/`bv_decide`: 0. `sorry`: only in `NegAxiom.lean`, which the check rejects.

**Product**:

- the product diff against `e810e5f` is empty under `std/`, `Evidentc/`, `Evidentc.lean`,
  `scripts/`, `governance/`, `.github/`, `docs/`, `tests/`, `experiments/` and the root
  manifests;
- product theorems touched: 0.

**One judgement (I8)**: `grep` for decisions on `Status` (`Status.ble`, comparisons and matches
on a claim's status) finds 3 lines outside `Mutants.lean`, all in theorem statements
(`P1`, `P1'`, `P6`) and none in a definition [code].

## 9. Main hypothesis

H0: *B or C separates realization from evidence without weakening any existing proven path and
without a second implementation of the assurance judgement.*

Checked against R1–R5:

- R1: the product diff is empty.
- R2: adoption is `checkAllowing`, with no `Status` decision in a definition.
- R3: P7 holds, and `proven` requires the proof (M7).
- R4: P1, P2, P5, P6 and P9 hold for B and C, and their limits are those of the product path.
- R5: E1–E6 are expressed without product changes (E6 through S2).

**H0 is not refuted for B or for C.** Two qualifications:

1. **The P10 limit.** It is new with tested adoption: with a proof, a shared id was harmless. It
   is not in R4's list, so by the registered rule it is a limit and not a refutation (D10).
   Without contract-derived ids, B and C let tested evidence for one contract adopt a stronger
   one.
2. **The binding of D1.** Without it, H0 would have failed P5n.

## 10. Mapping to the design principles

Added after the amendment (D8). The author's principles, summarised; the ones this study does
not reach are marked "not reached".

| Principle | How the designs relate | Shown by |
|---|---|---|
| Arbitrary Lean types as model values; generability per representation, operation and path | not changed: every design keeps `m : α → Nat` and `Accuracy` on `Nat`. C's `Property.holds` is an arbitrary proposition and is the place to lift it | E2 had to encode binary32 through `F32.key` [code] |
| Result representation derived by default, explicit option | not reached | — |
| Math value / numeric realisation / machine representation / public type distinct | the model (`m`), the implementation (`impl` / `Impl.run`), the representation (`Interface`, `Convention`) and the evidence (claims) are separate objects; B and C separate the realization from its evidence | §2 rows (1), (5), (6) |
| Optimisation scope fn → graph → library | not reached | — |
| One registry / check for std and user extensions | one judgement, `checkAllowing`, for every design and level | I8, `adopts_iff_check` |
| Several evidence kinds kept distinct, allowed vs used assumptions recorded | proof, kernel finite check, compiled exhaustive run and environment assumption are distinct (§2). `Adopted` keeps `allowed`, and `Adopted.evidence` gives the used names ⊆ allowed. Exhaustive and sampled are not distinct at `Status` level | §2, I7, M15 |
| Search swappable, results through a common check | selection stays `selectWith`; S2's values are computed; adoption is the common check | E5, E6, M12 |
| Staged extensible IR, no universal IR | S1 reuses the u32 frontend; binary32 has no lowering, so E2 cannot reach code in any design | S1, E2 |
| Execution site per library / function / subcomputation | `site` kept, checked by `CFit.site` | E1–E5 |
| Output language, placement and execution site separate | not reached | — |
| Transfer, sync and memory placement optimisable | not reached | — |
| Explicit state I/O | not reached | — |
| Public name, type, visibility and error specifiable; std and hand-written API mixable; compatibility is downstream's | not reached | — |
| Reasons for failure and alternatives; no implicit relaxation | refusals are the product's (`Ask.refusals`). `proven` is never met by `tested` (P1), tested never gives `Realizes` (P9), an ask spanning tiers is refused, not split | P8, E3 table |
| Budgets | not reached | — |
| Selection time (generation / build / run) | not reached | — |
| Dependency allowance by requirement | not reached; no dependency added | — |

## 11. Migration, API impact, recommendation

**Migration from `Realization`** [proof]:

- every existing `Realization` value converts with one line, `toCandidate r subject` (B),
  `implOf r subject` + `propertyOf r` (C) or `toD r subject` (D);
- it converts back by `rfl` (`ofSub_toSub`, `ofD_toD`);
- `Fit need r ↔ CFit need (toCandidate r s)` (`fit_iff`).

Nothing has to migrate: B, C and S2 are additive.

**Impact on existing API and theorems** [code]:

- B, C, S2 as new modules: no existing declaration, theorem, shard entry or `#guard` changes.
- D as a product change: every declaration naming `Realization`, `Plan`, `Lowering` or `Fit`
  changes type, about 60 by the awk count of §1, among them `Plan.toRust?_meets` and the
  pinned `#guard_msgs` of the negative examples.
- S1 as a product change: a candidate-indexed plan, which today needs a copy of the plan's
  generation and check (133 lines here) or a change of `Plan.chosen`. Both are in the plan
  owners' lane.

**The pre-registered rule, applied.**

1. Not refuted, safety properties non-vacuous: B, C, D, S1, S2.
2. Reach (b) for E1–E6: none, since binary32 has no lowering. So the smallest at reach (a)
   that expresses E1–E6 is chosen:
   - B + S2 expresses all six;
   - C + S2 does too, after D11;
   - D was not built for all six.
   - Declarations: C 9 definitions + 3 theorems, B 11 + 8. The lines users write are lower in B
     for E1, E3 and E5, and lower in C for E2a and E4. Summed over E1–E5: B 50 (+8), C 65.
   - The rule's size criterion (declarations added plus changed) is close: C has fewer. The
     tie-break (user lines) favours B.
   - **Pre-registered reading: B + S2**, since the declaration counts differ by two definitions
     while the user lines differ by about 15. This judgement on the size criterion is stated
     here rather than hidden.

**Recommended minimal product change** (a proposal):

- a new module beside `Evident.Computation.Realization` with `CandidateRealization`,
  `Statement`, `toCandidate`/`withProof`, `CFit` and an adoption record whose:
  - range comes from `Bounds`,
  - subject is a field,
  - convention is a parameter,
  - `proven` requires the proof;
- adoption by `Assurance.checkAllowing`;
- claim ids computed from the contract (P10);
- S2's three metrics with values computed from their sources.

No existing declaration changes.

**Author decisions.** These stay with the author:

- merging any of this into the product;
- treating a `tested` adoption as enough to generate code (S1, the plan owners' lane);
- any change to what an assurance level means (for example an evidence kind beside `Status`);
- any change to a protected evaluator;
- whether P10 should count as a refutation condition.

## 12. Not established

- the integrity of a claim inventory or of a claim's evidence text;
- that a claim id labelled `/exhaustive` covered its range;
- the agreement of printed code with the IR (the printer is trusted);
- a real-valued semantics of binary32 beyond the rational one used;
- relative error;
- sampled evidence;
- the strict assumption check (I9);
- the tested runs on any host other than the one that ran them.
