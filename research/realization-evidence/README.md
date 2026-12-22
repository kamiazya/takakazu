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

Both pre-registration files are frozen. Where they say "main's lane", they mean the existing
plan and code-generation modules (`Plan`, `Lowering`, the printers, the frontend); this record
calls them **the plan modules**.

Labels:

- **[proof]**: a Lean theorem, its axioms checked.
- **[exh]**: exhaustive over a stated finite set, by the kernel or by a compiled run (said
  which).
- **[meas]**: a measured run.
- **[eval]**: a `#guard` evaluated by Lean's interpreter (not a proof).
- **[code]**: read from source.
- **[hyp]**: a hypothesis.
- **post-hoc**: made after the results were first reported, in response to a review of them
  (deviations D12–D21, §7).

All of it is research. None of it is product code.

## Results in short

1. **Adopting tested evidence works with the product's judgement.** A candidate without a proof
   (`CandidateRealization`, design B) can be adopted at `tested` by a call of
   `Assurance.checkAllowing` and nothing else [proof: `adopts_iff`, `adopts_iff_check`]. No
   research definition computes an assurance decision by itself (grep in §8).
2. **The proven path is not weakened in B, C′ and D. It is weakened in C as first built.**
   - In B, C′ and D, asking `proven` needs the `Realizes` proof as a field (`Adopted.proof`,
     `Link'.proof`, `kindOk` with `Warrant .proof`), at an accuracy from which the need's
     accuracy follows. The need's accuracy conclusion comes from the product's
     `Accuracy.implies_sound` / `Fit.meets` [proof: `Adopted.meets_of_proven`,
     `Link'.meets_of_proven`, `AdoptedD.meets_of_proven`].
   - At `proven`, the adopted record gives back the product `Realization` [proof:
     `e1B_realization`, `ofSub_toSub`, `ofD_toD`, `realizationOf_implOf'`, all `rfl`].
   - **C as first built fails R3** (post-hoc, D12). Its `Link.proof` proves a free proposition
     `Property.holds`, and a link is bound to no user need. The product's own claims adopt a
     `proven` link of `fixedImpl` for an exact use of `[0, 65535]` whose property is `True`,
     while `fixedImpl` is not exact there [proof: `C_unbound`]. C′ (post-hoc, D16) indexes the
     link by the need and derives what the property states. In C′ that record cannot be built
     [proof: `C'_bound`].
3. **Tested evidence never yields the statement.** For B, C, C′ and D, a keyed tested adoption
   of a false statement exists [proof: `P9B`, `P9C`, `P9C'`, `P9D`]. Any promotion of tested to
   `Realizes` is inconsistent [proof: `M6_inconsistent`].
4. **Range and subject must be bound, as `Plan` binds them.**
   - In B, C′ and D, the ask's range comes from the product `Bounds` of the user's need (proved
     to contain every input the use supplies), and its subject from the implementation's
     field. In C as built, the bounds are of a need the link states itself (`tierNeed`).
   - The calling convention had to be a parameter of the record, not a field. A free convention
     can pass every input as one fixed word and make the bounds say nothing (found while
     proving `no_full_from_tiers`; deviation D1).
5. **Every pre-registered refusal list was observed** [proof, `decide +kernel`]: the E3 tier ×
   level table, the P8 single-event table and the E4 refusal. The P3 and P4 limits and their
   conditions are as predicted.
6. **A limit not in the original refutation rules (P10).**
   - Under one claim id, tested evidence for a weaker contract (`within 2`) adopts a stronger
     one (`exact`, false) [proof: `P10_limit` for B, `P10_limit_C'` for C′; not built for C
     and D].
   - Ids computed from the contract (`contractId`) remove this on asks [proof: `P10_fixed`].
     It was not built into the records (deviation D6).
7. **Exhaustive and sampled results are the same `Status`.** They stay apart only by a claim-id
   convention (`…/exhaustive`, `…/kernel`) that nothing checks.
8. **Binary32 (E2) from the product's exact rational semantics.**
   - The prediction that the relative ULP error exceeds 1 failed: the maximum observed was 2/3.
   - Every other E2 prediction held. That includes the count of inputs one step off,
     2,796,202 of 8,388,608, which an independent computation gave before the run and the
     amendment recorded as a prediction.
9. **Recommendation** (§11; a proposal).
   - The registered rule, applied to the designs as first built, gives **B with S2**: C is
     removed at step 1 by `C_unbound`. The first report reached B by weighing user lines
     against the size criterion, which was not the rule (D21).
   - Applied post-hoc with C′, the same rule gives **C′ with S2**. C′ has 14 declarations, B
     has 19. Both are new modules beside `Realization`, and both change no existing
     declaration.
   - S2's proven values are now bound to the candidate's implementation (D13), and its observed
     value to the range that was run (D14).
   - Reaching generated code from a tested candidate needs a change in the plan modules (S1).
     That is a separate proposal (§11).

## Files

| File | Content |
|---|---|
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `.gitignore` | package (requires `evidentc` at `../..`; Lean core only, no mathlib) |
| `RealizationEvidence/Common.lean` | `Ask`, `adopts` (= `checkAllowing`), `rangeOf`, `Ask.refusals`; `adopts_iff`, `adopts_one_iff_refusals`, `adopts_iff_check` |
| `RealizationEvidence/DesignB.lean` | `CandidateRealization`, `Statement`, `toCandidate`, `withProof`, `toSub`/`ofSub`, `CFit`, `Adopted` |
| `RealizationEvidence/DesignC.lean` | C as first built: `Impl`, `Property`, `accuracyProperty`, `Link`, `Assured`, `implOf`, `propertyOf` |
| `RealizationEvidence/DesignC2.lean` | C′ (post-hoc): `Impl'`, `Contract'` with derived `Holds`, need-indexed `Link'`, `Assured'`, `implOf'`, `contractOf`, `realizationOf` |
| `RealizationEvidence/DesignD.lean` | `Kind`, `Warrant`, `RealizationD`, `toD`/`ofD`, `AdoptedD` |
| `RealizationEvidence/Small.lean` | S1 `CPlan`/`CLowering` (copy of the plan's generation and check), S2 metrics and `Valued` |
| `RealizationEvidence/Fixtures.lean` | needs, bounds, candidates and claims of the u32 examples |
| `RealizationEvidence/F32.lean` | binary32 model and implementations (E2/E4), kernel subset proof |
| `RealizationEvidence/Accuracy.lean` | `Contract` fields; toy format and binary32 points |
| `RealizationEvidence/Properties.lean` | P1–P10 in shared form, P5n, P7, P9 and P10 for B/C/D, I3, I6, I7 |
| `RealizationEvidence/PerDesign.lean` | `SharedProps` (P1, P2, P4, P5r, P5e, P6) and one instance per design (post-hoc) |
| `RealizationEvidence/Mutants.lean` | negative controls M1–M17 |
| `RealizationEvidence/Examples.lean` | E1–E6 in B, C and D, P8 tables, M11, M18 |
| `RealizationEvidence/ExamplesC2.lean` | `C_unbound`; E1–E5 in C′; P5n, P7, P9, P10 for C′ (post-hoc) |
| `Main.lean` | `lake exe measure`: compiled runs of E2, E3, E6 |
| `records/measure.json`, `RealizationEvidenceCheck/Records.lean` | what the run observed; both generated by `lake exe measure` |
| `RealizationEvidenceCheck.lean` | `#guard`s: claims against the records |
| `Axioms.lean` | `#print axioms` for every theorem (122) and for 28 proof-carrying definitions |
| `NegAxiom.lean` | control H (a `sorry`), not part of any library |
| `check.sh` | the whole check; exits nonzero on any failure |

Run from this directory: `bash check.sh`.

- **Checks.** It greps for `native_decide`/`bv_decide`, `sorry` and `axiom`. Then it builds the
  package, runs `measure`, builds the record checks, and checks 150 axiom reports with the
  product's `scripts/check-axioms.py`. It requires the theorem section of `Axioms.lean` to list
  exactly the declared theorems, by name, and requires the script to reject control H.
- **Last run.** `check.sh` exited 0. The records it regenerated are identical to the previous
  run's.
- **Toolchain and host.** Lean `v4.36.0`, on an x86_64 Linux host. The run of `measure` (about
  49 s) is on this host only.

## 1. Designs compared

| | A status quo | B candidate above Realization | C impl / property / evidence, as first built | C′ C bound to the need (post-hoc) | D Realization by kind | S0 selection as is | S1 proof-free plan | S2 metric provenance |
|---|---|---|---|---|---|---|---|---|
| New types | none | `CandidateRealization`, `CFit`, `Adopted` | `Impl`, `Property`, `Link`, `Assured` | `Impl'`, `Contract'`, `Link'`, `Assured'` | `Warrant`, `RealizationD`, `AdoptedD` | none | `CPlan`, `CLowering` | `Valued`, three metrics |
| Proof at `proven` | type field `realizes` | `Adopted.proof` (`Realizes`) | `Link.proof` of a free `Property.holds`: **no `Realizes` proof needed** (`C_unbound`) | `Link'.proof` (`Realizes`, derived from the contract) | `kindOk` + `Warrant .proof` | none (claims only) | hypothesis of the meets theorem | `proven` values only from a realization of the candidate's implementation |
| Adoption judgement | `Plan.check` → `Assurance.check` | `adopts` = `checkAllowing` | `adopts` | `adopts` | `adopts` | `Assurance.check` | `Assurance.check` | `Assurance.check` via the selection |
| Bound to the user's need (range, accuracy, site) | `Bounds`, `Fit` | product `Bounds`, `CFit` | no need index: `Bounds` of `tierNeed` (accuracy `.exact`, every site), stated by the link | product `Bounds` of the need, with `covers`, `accuracy` and `site` fields | product `Bounds`, `covers`, `accuracy`, `site` | no | `Bounds` | observed value: range of the run (D14); proven value: the realization's domain |
| Subject | printed code | field | `Impl.subject` | `Impl'.subject` | field | field | printed code | field |
| Range tiers of one implementation | no | one candidate per tier (same implementation) | one `Link` per tier, one record | one record per tier need, one `Impl'` | not built [hyp: as B] | no | one plan per tier | no |
| Environment | none on the plan path | assumption names + `allowed` | the same, per link | the same, per link | not built [hyp: as B] | no allowance | none | — |
| Reach | code (proven only) | adoption | adoption | adoption | adoption | selection | code (u32 frontend) | selection |
| Declarations (research) [code] | — | 11 defs + 8 theorems = 19 | 9 + 3 = 12 | 9 + 5 = 14 | 7 + 6 = 13 | 0 | 12 (copied) | 7 defs + 1 theorem |
| Existing product declarations changed | 0 | 0 | 0 | 0 | ≤ 69 for the replacement route [code]; the abbreviation route not counted [hyp] | 0 | 31 `Plan.*`/`Lowering.*` declarations copied or changed (below) | 0 |
| Prototype size (non-comment lines) | — | 73 (+49 shared) | 46 (+49 shared) | 60 (+49 shared) | 64 (+49 shared) | 0 | 133 (copied from the plan) | ≈40 |

**D's count** [code] is the number of declarations in four product files whose header (from
the keyword to `:=`, `where` or the first `|`) names `Realization`, `Plan`, `Lowering` or `Fit`
as a word. The command, from the repository root:

```sh
for f in std/Evident/Computation/Realization.lean Evidentc/Realization/Plan.lean \
         Evidentc/Realization/Examples.lean Evidentc/Realization/Negative.lean; do
  awk '/^(private |protected |noncomputable |@\[[^]]*\] )*(def|theorem|lemma|structure|abbrev|instance|inductive|class) /{h=1; s=""}
       h{s=s" "$0; if ($0 ~ /:=|[[:space:]]where([[:space:]]|$)|^[[:space:]]*\|/) {
         if (s ~ /(^|[^A-Za-z.])(Realization|Plan|Lowering|Fit)([^A-Za-z]|$)/) n++; h=0 } }
       END{print n+0}' "$f"
done
```

It gives 4 + 31 + 16 + 18 = **69**. The first report gave ≈60 from an earlier form of the
command that was not recorded. An independent recount by another method gave 69 as well.

- The figure is an **upper bound for the replacement route**, in which `Realization` itself
  takes a kind parameter. Each of these declarations would then change type.
- **Abbreviation route** [hyp, not built]: with
  `abbrev Realization κ m I := RealizationD .proof κ m I` and an accessor for `realizes`, most
  of these signatures might keep their types. Neither the route nor its count was tried.

**S1's count** [code], on the same basis as D's: `grep -cE '^(def|theorem|structure|abbrev)
(Plan|Lowering)([. ]|$)' Evidentc/Realization/Plan.lean` gives 31 declarations. A
candidate-indexed plan copies these or changes them (for example by generalising `Plan.chosen`).
The research copy holds 12 of them, for the WGSL path only (`CPlan.*`, `CLowering`).

## 2. Never-conflate categories, as realized

| Category | How the prototype keeps it apart | Evidence |
|---|---|---|
| (1) proof of accuracy | a `Realizes` proof as a field, required at `proven` (B, C′, D). In C as built, a proof of a free proposition | `Adopted.proof`, `e1B_realization`, `M7_caught`, `C'_bound` [proof]; `C_unbound` [proof] for C |
| (2) finite set, exhaustive | kernel over a stated subset: `proven` over that subset only. Compiled run over all inputs: `tested`, id `…/exhaustive`, assumption `tool:lean-compiled-evaluation` | `e2a_kernel_points` (256 points, `decide +kernel`) [proof]; `e2a_needs_tool` [proof] |
| (3) sampling | a separate claim id (`…/sampled`) by convention | not exercised: no sampled run was made |
| (4) external / environment | assumption names carried by the claim, accepted only through `allowed` | `e4_refused_without_env`, `e4Adopted`, `e4C`, `e4C'`, `e4C'_refused_without_env` [proof] |
| (5) implementation ↔ model | `Statement` / `Contract'.Holds` / `Warrant`: the realization relation, proved or not. C's `Property.holds` is free | `falseB_not`, `P9*` [proof] |
| (6) IR ↔ implementation | `Lowering.agrees` (product); `CLowering.agrees` in S1. Not represented in B, C, C′, D | `CPlan.toWgsl?_meets_of_statement` [proof] |

Limit [code]: `Status` has no evidence kind. Exhaustive and sampled are both `tested`. The
claim-id convention distinguishes them only as far as the issuer writes the id truthfully.

## 3. Worked examples

| # | What was built | Outcome |
|---|---|---|
| E1 exact u32 with proof | product `split` + `split_realizes`, product claims and `boundsFull`; `e1B` (B), `e1C` (C), `e1C'` (C′), `e1D` (D) | adopted at `proven` [proof]; `e1B.realization rfl = split` by `rfl` [proof]; product `Plan.toRust?_meets` unchanged |
| E2a binary32, Lean model | `mulThird x = Binary32.mul x 0x3EAAAAAB` against `third x = Binary32.ofRat false (units x) 3` (exact RNE of `x/3`, independent of `div`), over the 2^23 inputs of `[1, 2)`, read through product `F32.key` | kernel: `within 1` on the first 256 patterns [proof, `e2a_kernel_points`, `e2k_meets`]. Compiled, all 8,388,608 inputs: max 1 step, 2,796,202 inputs at 1 step, 0 over [exh, compiled; record]. Reference = `Binary32.div x three` on every input [exh, compiled]. Adopted at `tested` only with `tool:lean-compiled-evaluation` allowed, in B, C and C′ [proof]. D: not built |
| E2b / E4 host `Float32` | `hostMulThird` with Lean core `Float32`, which compiled code runs as C externs; the claim carries `env:float32-extern-matches-model` | host = Lean model, bit for bit, for `*` and `/` on all 8,388,608 inputs [exh, compiled, this host]. Refused without the environment name (`[assumptions [env…]]`), adopted with it, in B, C and C′ [proof]. Lean-model evidence does not adopt the host implementation, and the host evidence does not adopt the Lean model [proof, `e2_subjects_apart`]. D: not built |
| E3 range tiers | `fixedImpl`: `c1` proven `[0, 65535]` (product `fixed_realizes`), `c2` tested `[65536, 93623]` (compiled run: max error 1, 0 over 2), `c3` refuted at 93624 (`fixedImpl 93624 = 0`, `scale 93624 = 65536`, kernel). C: one `Impl`, links T1 proven, T2 tested (`e3C`). C′: one `Impl'`, one record for `needApprox` (T1, proven) and one for `needT2` (T2, tested) (`e3C2`). B: second candidate `fixedWideB` (`e3B`). E3′: T2 proven by `omega` (`fixedWide_realizes`) | tier table below, all as predicted [proof]. D: not built |
| E5 several realizations | product `direct`, `split`, `fixed` with product claims; adoption per need (`e5_matrix`); a tested-only `fixed` (`e5_tested_only`); C links (`e5C`); C′ records (`e5C'`, `e5TestedC'`) | `split` adopted for every word, `direct` only below 65536, `fixed` for the approximate need; tested-only `fixed` refused at `proven`, adopted at `tested` [proof]. The choice among the adopted ones would be the product `selectWith`; this package does not run it (its own `#guard`s are in the product, unchanged). D: not built |
| E6 proven / observed / estimated | S2 `Valued` for `fixedImpl`: proven bound 2 from `fixed` (a realization of `fixedImpl`, by `rfl`), observed maximum 1 (compiled run over `[0, 65535]`, claim and requirement over that range), estimate 1 | bound on `maxErrorProven ≤ 1`: excluded (`violates`, value 2). `maxErrorObserved ≤ 1` with the tested claim: admitted; without the claim: excluded; with a profile that asks every word (`fixedVFull`): excluded. `maxErrorEstimated ≤ 1`: admitted with no evidence [eval]. The observed claim meets the `[0, 65535]` requirement and not the full-range one [proof: `observed_small_met`, `observed_full_refused`] |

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
removes it. "shared form only" means the property is proved on asks and not instantiated for
that design.

| Property | Shared form | B | C as built | C′ | D | Outcome vs prediction |
|---|---|---|---|---|---|---|
| R3 `proven` requires `Realizes` | — | holds (`Adopted.proof`, `meets_of_proven`) | **fails** (`C_unbound`) | holds (`Link'.meets_of_proven`, `C'_bound`) | holds (`AdoptedD.meets_of_proven`) | C as built: not predicted (D12) |
| P1 proven not adopted on tested alone | `P1`, `P1'` | holds (`sharedPropsB`) | holds (`sharedPropsC`) | holds (`sharedPropsC'`) | holds (`sharedPropsD`) | as predicted |
| P2 refutation never ignored | `P2` | holds (`sharedPropsB`) | holds (`sharedPropsC`) | holds (`sharedPropsC'`) | holds (`sharedPropsD`) | as predicted; the disjoint-range case is exercised (`e3_tiers`, T1), the other-subject case is not |
| P3 deletion | `P3` (inventory) / `P3_limit` | shared form only | shared form only | shared form only | shared form only | as predicted |
| P4 other implementation | `P4` / `P4_limit` | holds by subject (`sharedPropsB`); limit: two implementations under one subject share evidence | the same (`sharedPropsC`) | the same (`sharedPropsC'`) | the same (`sharedPropsD`) | as predicted |
| P5r other range | `P5r` | holds (`sharedPropsB`) | holds (`sharedPropsC`) | holds (`sharedPropsC'`) | holds (`sharedPropsD`) | as predicted |
| P5e other environment | `P5e` (with `hone`) / `P5e_limit`, `P5e_unnamed` | holds with `hone` (`sharedPropsB`); limit without; a claim naming no environment is usable everywhere | the same (`sharedPropsC`) | the same (`sharedPropsC'`) | the same (`sharedPropsD`) | as predicted |
| P5n evidence bound to the need | `sub_inputs_of_within` | holds: no `Adopted` of the tier evidence for every word, whatever the candidate, params, bounds, level (`Adopted.inside`, `no_full_from_tiers`) | not expressible: no need index | holds (`no_full_from_tiers'`) | `AdoptedD.inside` proved; the analogue of `no_full_from_tiers` not written | holds for B and C′, after D1 |
| P6 disallowed / assumed | `P6` | holds (`sharedPropsB`) | holds (`sharedPropsC`) | holds (`sharedPropsC'`) | holds (`sharedPropsD`) | as predicted |
| P7 strict realization preserved | — | `P7B`: round trip `rfl`, `Fit ↔ CFit` | `P7C`: `propertyOf_holds` | `P7C'`: round trip `rfl` (`realizationOf_implOf'`), `Holds` is `Realizes` | `P7D`: `ofD_toD`, `toD_ofD` `rfl` | as predicted; product theorems untouched (diff empty) |
| P8 explainable changes | `adopts_one_iff_refusals` (lemma), `p8_events`, `e3_tiers` | every expected list observed | shared form only | shared form only | shared form only | as predicted (all 7 events, all 10 tier cells) |
| P9 no promotion | — | `P9B` | `P9C` | `P9C'` | `P9D` | as predicted |
| P10 contract not reused for a stronger contract | `P10_limit` / `P10_fixed` | limit (`P10_limit`); holds with `contractId` on asks | not built | limit (`P10_limit_C'`) | not built | as predicted (counterexample exists) |
| I1 | = P2 | | | | | holds |
| I2 | = P3 | | | | | holds with inventory |
| I3 weaker record decides | `I3` | holds | | | | as predicted |
| I4 completeness named | `adoptsComplete` vs `adopts`; `hinv` in `P3` | by naming | | | | holds by naming only |
| I5 no wildcard | `allowed` is a list of names; M5 | holds | | | | as predicted |
| I6 allowed ≠ holds | `I6` | limit: adopted with no record of the name | | | | as predicted |
| I7 conditional kept | `I7`, `Adopted.evidence` | holds | | `Link'.evidence` | `AdoptedD.evidence` | as predicted |
| I8 one judgement | grep (§8) | no decision on `Status` in a definition that computes a value | | | | as predicted |
| I9 unknown record grounds nothing | — | not covered (the strict check is not in the product) | | | | as predicted (not covered) |

The `sharedProps*` instances were added post-hoc (D17). Each is the shared form applied to the
design's own record and ask, so it adds no power beyond the shared proof. What it does show is
that every record of the design exposes an ask the shared forms apply to.

**Vacuity rule.** Every safety property above is falsified by at least one mutant (next
table). P6's registered control was M5, which does not change the status route, so a dedicated
mutant M17 (`assumed` counted as `tested`) was added in phase 2 (D9). The control of I7 (M15)
checks a list fact, which makes it weak; it is reported as such. P8's lemma form is not counted
as a property check, as registered. C as built is itself the mutant of C′ that frees the
property: it is caught by `C_unbound` against `C'_bound`.

## 5. Negative controls

All are caught, each by a theorem. The witnesses:

- M3, M4, M6, M7, M9 and M11–M16 use the amendment's witnesses.
- M1, M2, M5, M8 and M10 use toy witnesses of the same shape (`cl "k" … "s" 0 9`) instead of
  the registered ids, subjects and ranges (D15).
- M17 and M18 were added after the registration (D9, D13).

| M | Mutation | Witness | Prototype | Mutant |
|---|---|---|---|---|
| M1 | level ignored | toy: `[tested k s]`, proven ask | refused | adopted |
| M2 | refuted filtered | toy: `[tested, refuted]` same range | refused | adopted |
| M3 | subjects erased | same id, subjects `directImpl` / `splitImpl` | refused | adopted |
| M4 | ranges erased | `[c1, c2]`, ask `[65536, 2^32−1]` | refused | adopted |
| M5 | allow every carried name | toy: env claim, `allowed = []` | refused | adopted |
| M6 | promotion of tested | `falseAdopted` | — | `False` |
| M7 | B′ without `proof` | forged proven claim, `falseB` | no record exists | record built, statement false |
| M8 | count ignored | toy: `[refuted, tested]` → `[tested]`, inventory 2 | both refused | sublist adopted while whole refused |
| M9 | free range | E3 claims, every word | no record exists | record built |
| M10 | weaker same-range record dropped | toy: `[proven, tested]` same range, proven ask | refused | adopted |
| M11 | constant refusal reason | every refused row: the 6 of the P8 table and the 7 of the E3 table | expected lists | differ on all 13 |
| M12 | hand-written proven metric | `(maxErrorProven, 1)` | product selection: **not caught**. Wrapper `Valued`: caught, now up to the implementation as well. `Valued.proven_sound` gives a realization *of the candidate's implementation* whose bound is the value and which realizes the model on its domain (D13) | as predicted for the product; the wrapper's first form was not caught for another implementation's realization (M18) |
| M13 | embedding forgets accuracy | `split` | `rfl` | `.exact ≠ .within 0` |
| M14 | I6 perturbation | allowance removed | adopted | refused |
| M15 | allowed forgotten | E4 claim | carried ⊆ allowed | fails |
| M16 | hand-written claim id | P10 | `P10_fixed` refuses | counterexample |
| M17 | `assumed` counted as `tested` | toy: `[assumed k s]` | refused | adopted |
| M18 | another implementation's realization listed as proven | `{ fixedV with proven := [split] }` (bound 0 for `fixedImpl`) | does not typecheck: `proven` holds realizations with a proof of `r.impl = fixedImpl`, and `split.impl ≠ fixedImpl` (`M18_caught`, `M18_caught'`) | admitted by the first form of `Valued` |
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

In `f32_point1` and `f32_point2`, the rounding and `ulpDist` are the product's. The unit counts
of the bit patterns are written by hand and are not computed by `Binary32.units`, so the ULP
ratios are arithmetic on hand-written figures [code].

**E2, true value** [exh, compiled]: the maximum over `[1, 2)` of `|mulThird x − x/3|` in ULP of
`x/3` is **2/3**, at `0x3F800002`. A float64 cross-check with numpy outside the repository
gave 0.6666666660 at the same input [meas]. The contract E2 checks is "1 step of the rounded
reference" (`e2Contract`). The run shows that, on this input set, it also implies "2/3 ULP of
the true value". That holds on this set only and is not a theorem.

None of B, C, C′, D distinguishes these semantics by itself: each reuses `Accuracy`. A contract
with these fields would replace `Contract'.accuracy` in C′ (or `accuracy` in B). E2's key model
is the one instance built.

## 7. Predictions, outcomes and deviations

Predictions of PREREG and PREREG-AMEND, by outcome:

- **Held, with exact numbers:**
  - P1–P10 and I1–I9 as in §4, for B;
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
  - "B and C both supported" (H0): **failed for C as built** (R3, `C_unbound`; found post-hoc,
    D12). It holds for C′, which was built after the results (D16).
- **C and the duplication of the implementation.** PREREG predicted that "C is the one that
  expresses E3 and E6 without duplicating the implementation".
  - C as built expressed E3 with one `Impl` and one record. B needed a second candidate sharing
    `fixedImpl`.
  - C′ keeps one `Impl'` but needs one record per tier need, since each tier is a different
    need.
  - E6 was expressed with S2 in every design. C adds nothing there.
- **Not exercised:**
  - "sampled" evidence (no sampled run);
  - P2's case of a refutation under another subject;
  - the product `selectWith` on E5 (the adoption matrix only).

Deviations from the registration. D1–D11 were reported with the first results. D12–D21 are
post-hoc and follow a review of those results.

- **D1.** The calling convention is a parameter of `Adopted`, `AdoptedD`, `Link`, `Link'` and
  `Assured`, not a field. A free convention defeats the binding of A1: the record could pass
  every input as one word. Found while proving `no_full_from_tiers`.
- **D2.** C's `Link` carries `space` and a product `Bounds` over `tierNeed` (accuracy `.exact`,
  every site) rather than the `need` index the amendment specified. The accuracy and domain are
  in the `Property`. Its consequence is D12.
- **D3.** D was built for E1 and P9 only (post-hoc: plus `AdoptedD.evidence` and
  `AdoptedD.inside`). It is structurally B with a kind index. Its cells for E2–E6 are not built,
  and statements about them are [hyp].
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
- **D12** (post-hoc). **C as built fails R3.** `C_unbound` [proof]: the product's claims adopt
  a proven link of `fixedImpl` whose property is `True`, for an exact use of `[0, 65535]`,
  while `fixedImpl 10 = 6 ≠ 7 = scale 10`. C is therefore removed at step 1 of the
  recommendation rule. The first report said H0 was not refuted for C. That was wrong.
- **D13** (post-hoc). S2's `Valued` gained the field `impl`, and `proven` holds realizations
  with a proof of `r.impl = impl`. `Valued.proven_sound` now concludes that the implementation
  realizes the model at the listed bound. Mutant M18, a probe from the review of the results,
  was added. It no longer typechecks, and `M18_caught` proves why.
- **D14** (post-hoc). The observed requirement and claim of E6 state the range of the run,
  `[0, 65535]`. They previously stated none, so the observed value would also have been
  admitted for a full-range use, where the error of `fixedImpl` reaches 65536 at 93624.
  Checked by `observed_full_refused` [proof] and the `fixedVFull` `#guard` [eval].
- **D15** (post-hoc). The controls M1, M2, M5, M8 and M10 use toy witnesses, not the registered
  ones. Their power argument is unchanged. M11 was extended from 2 rows to every refused row (13).
- **D16** (post-hoc). **C′** (`DesignC2.lean`, `ExamplesC2.lean`) builds C as the amendment
  specified it:
  - a need index with `covers`, plus the `accuracy` and `site` fields of B's `CFit`;
  - the property's statement derived from its contract (`Contract'.Holds` = `Realizes`), not
    written;
  - a name on `Impl'`, so that the round trip to `Realization` is `rfl`.

  C′ was built on E1–E5, with E6 through S2 as in every design.
- **D17** (post-hoc). Per-design instances:
  - `SharedProps` collects P1, P2, P4, P5r, P5e and P6, and `sharedPropsB/C/C'/D` instantiate
    it;
  - P3 and P8 stay in shared form only;
  - P10 is built for B and C′, not for C and D;
  - P5n is built for B and C′. D has `AdoptedD.inside` but no analogue of
    `no_full_from_tiers`.

  The first report's "same" cells for C and D were not backed by per-design theorems.
- **D18** (post-hoc). Cost basis.
  - D's count is now given with its command: 69, an upper bound for the replacement route. The
    abbreviation route is [hyp].
  - S1 is now also counted in declarations, on D's basis: 31 in `Plan.lean`, 12 copied here.
    The first report compared D's declarations with S1's lines.
- **D19** (post-hoc). Layout differs from the amendment's file plan:
  - no `Valued.lean` (S2 is in `Small.lean`);
  - no separate E2a/E2b files (`F32.lean`, `Examples.lean`);
  - the records are under `RealizationEvidenceCheck/`, not `RealizationEvidence/`;
  - no `Examples/Check.lean` (`RealizationEvidenceCheck.lean`);
  - `params.length` is not a field. Wrong or empty parameter names only cause refusals.
- **D20** (post-hoc). `Axioms.lean` also lists 28 proof-carrying definitions (the adopted
  records of the examples, the false records, M7's and M9's records, `fixedV`). `check.sh`
  compares the theorem list by name, not by count.
- **D21** (post-hoc). The recommendation was re-derived by the registered rule (§11). The first
  report chose B because its user lines were lower, although C had fewer declarations. The rule
  breaks ties by user lines only on equal size, so that choice was not the rule.

## 8. Measures

**Lines a user writes per example** (non-comment lines of the example's own declarations;
claims and the product's needs and bounds excluded, being the same in every design):

| Example | A | B | C as built | C′ | D | S2 |
|---|---|---|---|---|---|---|
| E1 | 0 (product `split`, `planFull`) | 9 | 10 | 12 | 11 | — |
| E2a | not expressible | 17 | 15 | 15 | not built | — |
| E4 | not expressible | 11 | 4 (reuses E2a's link) | 13 | not built | — |
| E3 | not expressible (tested tier) | 10 (+8 need/bounds) | 21 | 23 | not built | — |
| E5 | 0 for proven; tested-only not expressible | 3 + asks | 15 | 16 (reuses E1 and E3) | not built | — |
| E6 | not expressible (values are bare `Nat`) | — | — | — | — | 10 |
| sum E1–E5 | — | 50 (+8) | 65 | 79 | — | — |

**Theorems and axioms** [proof]:

- 122 theorems, each listed by name in `Axioms.lean` (`check.sh` fails when the list differs
  from the declared theorems), and 28 proof-carrying definitions: 150 reports, all accepted by
  `scripts/check-axioms.py check --count 150`.
- The 122 theorems:
  - 24 depend on no axiom;
  - 3 on `propext` alone;
  - 5 on `propext` and `Quot.sound`;
  - 90 on `propext`, `Classical.choice` and `Quot.sound`.
- The 28 definitions all depend on those three.
- None depends on `Lean.ofReduceBool`, `sorryAx` or another axiom.
- `native_decide`/`bv_decide`: 0. `sorry`: only in `NegAxiom.lean`, which the check rejects.

**Product**:

- the product diff against `e810e5f` is empty under `std/`, `Evidentc/`, `Evidentc.lean`,
  `scripts/`, `governance/`, `.github/`, `docs/`, `tests/`, `experiments/` and the root
  manifests;
- product theorems touched: 0.

**One judgement (I8)**: `grep -nE 'Status\.ble|\.status\b|toStatus'` outside `Mutants.lean`
finds [code]:

- 6 lines in theorem statements: `P1`, `P1'`, `P6`, `Adopted.evidence`, `Link'.evidence`,
  `AdoptedD.evidence`;
- 2 lines in the proposition `SharedProps`;
- 1 line in a proof step of `P1`;
- 2 lines that pass a level to the product as the required `Status` (`Ask.toReq`,
  `CPlan.claimRequirement`, through `Level.toStatus`);
- 2 theorems about that map (`Ask.toReq_required`, `level_ne_refuted`).

No definition computes an assurance decision from a `Status`.

## 9. Main hypothesis

H0: *B or C separates realization from evidence without weakening any existing proven path and
without a second implementation of the assurance judgement.*

Checked against R1–R5:

- R1: the product diff is empty.
- R2: adoption is `checkAllowing`, with no `Status` decision in a definition.
- R3: P7 holds for B, C, C′ and D, and `proven` requires the proof in B (M7), C′ and D. **In C
  as built it does not** (`C_unbound`, D12).
- R4: P1, P2, P5, P6 and P9 hold for B, C, C′ and D (`sharedProps*`, `P9*`). Their limits are
  those of the product path.
- R5: E1–E6 are expressed without product changes in B, C and C′ (E6 through S2).

**H0 is not refuted for B. It is refuted for C as built (R3). C′, built post-hoc, meets R1–R5
on the examples built.** Two qualifications:

1. **The P10 limit.** It is new with tested adoption: with a proof, a shared id was harmless. It
   is not in R4's list, so by the registered rule it is a limit and not a refutation (D10).
   Without contract-derived ids, B and C′ let tested evidence for one contract adopt a stronger
   one.
2. **The binding of D1.** Without it, H0 would have failed P5n.

## 10. Mapping to the design principles

Added after the amendment (D8). The author's principles, summarised; the ones this study does
not reach are marked "not reached".

| Principle | How the designs relate | Shown by |
|---|---|---|
| Arbitrary Lean types as model values; generability per representation, operation and path | not changed: every design keeps `m : α → Nat` and `Accuracy` on `Nat`. C′'s `Contract'` is the place to lift it | E2 had to encode binary32 through `F32.key` [code] |
| Result representation derived by default, explicit option | not reached | — |
| Math value / numeric realisation / machine representation / public type distinct | the model (`m`), the implementation (`impl` / `Impl'.run`), the representation (`Interface`, `Convention`) and the evidence (claims) are separate objects; B and C′ separate the realization from its evidence | §2 rows (1), (5), (6) |
| Optimisation scope fn → graph → library | not reached | — |
| One registry / check for std and user extensions | one judgement, `checkAllowing`, for every design and level | I8, `adopts_iff_check` |
| Several evidence kinds kept distinct, allowed vs used assumptions recorded | proof, kernel finite check, compiled exhaustive run and environment assumption are distinct (§2). `Adopted` keeps `allowed`, and `Adopted.evidence` gives the used names ⊆ allowed. Exhaustive and sampled are not distinct at `Status` level | §2, I7, M15 |
| Search swappable, results through a common check | selection stays the product's; S2's values are computed from their sources; adoption is the common check | E5, E6, M12, M18 |
| Staged extensible IR, no universal IR | S1 reuses the u32 frontend; binary32 has no lowering, so E2 cannot reach code in any design | S1, E2 |
| Execution site per library / function / subcomputation | `site` kept, checked by `CFit.site` (B), `Link'.site` (C′) | E1–E5 |
| Output language, placement and execution site separate | not reached | — |
| Transfer, sync and memory placement optimisable | not reached | — |
| Explicit state I/O | not reached | — |
| Public name, type, visibility and error specifiable; std and hand-written API mixable; compatibility is downstream's | not reached | — |
| Reasons for failure and alternatives; no implicit relaxation | refusals are the product's (`Ask.refusals`). `proven` is never met by `tested` (P1), tested never gives `Realizes` (P9), an ask spanning tiers is refused, not split | P8, E3 table |
| Budgets | not reached | — |
| Selection time (generation / build / run) | not reached | — |
| Dependency allowance by requirement | not reached; no dependency added | — |

## 11. Migration, API impact, recommendation

**Migration from `Realization`, per value** [proof where named, else code]:

| Value or consumer | Under C′ (post-hoc rule outcome) | Under B (registered rule on the designs as built) |
|---|---|---|
| `Examples.split`, `direct`, `fixed` | unchanged; `implOf' r subject` and `contractOf r`, back by `realizationOf` (`realizationOf_implOf'`, `rfl`) | unchanged; `toCandidate r subject`, back by `ofSub` (`ofSub_toSub`, `rfl`) |
| `Negative.halfRealization`, `impostor` and the other `Realization` values of `Negative` | unchanged; convert as above [code, not built] | unchanged; convert as above [code, not built] |
| `Fit`, `Fit.meets` | unchanged; `Link'` carries the three fields of `Fit` for the contract, and `Link'.meets_of_proven` ends in `Accuracy.implies_sound` | unchanged; `fit_iff : Fit need r ↔ CFit need (toCandidate r s)` |
| `Plan`, `Lowering`, `Plan.check`, `Plan.toRust?_meets` | unchanged (additive module) | unchanged (additive module) |
| the `#guard_msgs` of `Negative` | unchanged | unchanged |
| Draft `Offer` | no Lean declaration of that name was found under `std/` or `Evidentc/` [code: grep]; not mapped | the same |

Nothing has to migrate: B, C′ and S2 are additive.

**Impact on existing API and theorems** [code]:

- B, C′ and S2 as new modules: no existing declaration, theorem, shard entry or `#guard`
  changes.
- D as a product change by replacement: up to 69 declarations change type (§1), among them
  `Plan.toRust?_meets` and the pinned `#guard_msgs` of the negative examples. The abbreviation
  route is [hyp].
- S1 as a product change: a candidate-indexed plan. It copies or changes the 31 `Plan.*` and
  `Lowering.*` declarations of `Plan.lean` (12 copied here, WGSL path only). That is a change to
  the plan modules.

**The pre-registered rule, applied** [code: counts of §1 and §8]:

1. Not refuted, with safety properties that are not vacuous.
   - As first built: B, D, S1, S2. C is removed by R3 (`C_unbound`, D12).
   - Post-hoc: C′ as well. It meets R1–R5 on E1–E5 (§9), and its safety properties are those
     of the shared forms, whose mutants apply to its asks.
2. Reach (b) for E1–E6: none, since binary32 has no lowering. So the rule takes the smallest
   product change at reach (a) that expresses E1–E6:
   - B + S2 expresses all six;
   - C′ + S2 does too (post-hoc);
   - D was not built for all six and does not qualify.
   - Declarations added (none changed): B 19, C′ 14. S2 is common to both.
3. Tie-break: not reached, since the sizes differ. (User lines E1–E5 for reference: B 50 (+8),
   C′ 79.)

- **Outcome on the designs as first built: B + S2.**
- **Outcome post-hoc, with C′: C′ + S2.**

C′ was designed after the results were known, from the amendment's own specification of C. So
the outcome that includes it is post-hoc and is not reported as the registered result. Which of
the two to take is an author decision.

Two cautions on this outcome, added after the re-review [code]:

- The margin is small (14 against 19 declarations), and most of it is the convenience theorems
  B carries. Counted differently, the size step could go either way.
- In S2, a proven value is tied to the implementation but carries no range. A `Valued` for
  `directImpl` gets a proven maximum error of 0 and is admitted under a bound of 0, although
  `direct` is wrong at the top word (429496728 against 3006477106). A product version must
  require that the proven realization's domain covers the use, as the observed value already does.

**Recommended minimal product change** (a proposal; C′ + S2, the post-hoc rule outcome):

- a new module beside `Evident.Computation.Realization`, with:
  - `Impl'` (name, subject, site, implementation);
  - `Contract'` (claim id, domain, accuracy) and its derived `Holds`;
  - `Link'`, indexed by the need and the convention, with:
    - `covers`, `accuracy` and `site` against the need,
    - the range from the need's `Bounds`,
    - the subject from the implementation,
    - `proof` required at `proven`;
  - `Assured'`, `realizationOf`;
- adoption by `Assurance.checkAllowing`;
- claim ids computed from the contract (P10; not built into the records, D6);
- S2's three metrics:
  - proven values only from realizations of the candidate's implementation;
  - observed values with a requirement over the range that was run.

The registered alternative, B + S2, has the same shape with `CandidateRealization`, `CFit` and
`Adopted` in place of `Impl'`, `Contract'` and `Link'`. No existing declaration changes in
either.

**Author decisions.** These stay with the author:

- whether to take the registered outcome (B + S2) or the post-hoc one (C′ + S2);
- merging any of this into the product;
- treating a `tested` adoption as enough to generate code (S1, a change to the plan modules);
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
- the tested runs on any host other than the one that ran them;
- D on E2–E6, the abbreviation route for D, and P10 for C and D;
- C′ beyond E1–E5: it was not run through S1;
- that S2's proven value covers the use: it is tied to the implementation, not to a range (see §11);
- the f32 ratios as computed in Lean: they use hand-written unit counts;
- links and bounds outside the 28 listed definitions are covered by the axiom check only
  through the theorems and definitions that use them;
- that the subject string of a `Valued` candidate names its `impl` (S2 binds the proven values
  to `impl`, and the observed claim to the subject; nothing ties the two);
- the strength of the record checks: they use `mentions`, a substring test, and E3's range is
  written both in `Main.lean` and in `Fixtures.lean` with no cross-check.
