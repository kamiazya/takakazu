# Pre-registration COMPOSE: guarantees of a composed computation, and claims of a derived candidate

Status: pre-registered. Nothing has been built or run. Written against branch
`research/evidence-contracts` at f62a7b44 (study) and the product pinned at fee578ce (everything
outside `research/` is unchanged against fee578ce in this worktree [code]). Research only. The
product and every existing file of this study stay unchanged. This file is frozen at the commit
that adds it; a change after review goes to an amendment file, as for S2SET, WEAKEST and LOCATION.

Labels: **[proof]** a Lean theorem whose axioms are printed and checked; **[exh]** exhaustive over
a stated finite set, by the kernel; **[eval]** `decide +kernel` on a stated instance; **[code]** a
reading of the code; **[hyp]** a design hypothesis. Every prediction below is [hyp] until the run.
"Structure checked", "compiled" and "executed" are kept apart in the results, as in README-S2SET.
The fixture values of §5 were worked out by hand and re-added by a throwaway design script during
the design, which is not part of the study. They remain [hyp] until the kernel checks them.

## 0. Scope

**In scope.** How a guarantee travels through a computation of several stages: stage `g` run on
the result of stage `f`, and a plan of stages. Proven error bounds, observed values and estimates
are kept apart throughout. The study also asks when a claim may be issued for a **derived
candidate**, a candidate built from parts that each carry their own evidence: which kind the
derived claim may carry, over which scope, and what a refutation of a part or of the whole does.

**Out of scope, and owned elsewhere.**

- Making the execution location part of a soundness result, as in a plan theorem that quantifies
  over locations. Another lane owns that, as in LOCATION §0. Here a location is a recorded fact
  (the per-stage record of `location/`), and the study asks only how such records combine.
- Correspondence between a whole generated library, or its dependencies, and the evidence for
  its functions. Another lane owns that. A "part" here is a stage of one computation, never a
  module of a library.
- Numerics itself: rounding error of real formats, ULP conversions, and error budgets of
  arithmetic operations. These belong to the error-budget lane (§1.3), and this study cites its
  results without re-proving them over `Rat`.
- Any product change, record integrity (a record whose label or value is false), and identifier
  schemes other than scheme D's `cidR`.

**The word "derived".** In `claude/realization-trial-offer` (#850), a "derived candidate" is a
selection candidate computed from one realization (`Offer.toCandidate`), with its own requirement
(the realization's claim id, `proven`, its subject and range). Here a derived candidate is built
from **several** parts, each with evidence. The two meet at one point: the own requirement of a
candidate built from parts has to be met by a claim, and this study asks which claim may be issued
for it (§1.3, Q3). The vocabulary choice is left to the author (§12).

## 1. What the questions rest on

### 1.1 Product [code], at fee578ce

- `Realization κ m I` holds one implementation `I.ρ → I.σ`, one `site`, one `accuracy` and one
  `domain` (`std/Evident/Computation/Realization.lean` 120–137). The module defines no
  composition of realizations. `Interface.readOut : σ → Nat` reads only the final result, so the
  intermediate value between two stages has no reading in the product. `Accuracy.within t` is an
  absolute natural bound (`Holds`, 80–83), and "there is no error that depends on the input"
  (63–64).
- `Fit.meets` gives the need's accuracy for the realization that was chosen (167–172). Nothing
  states the accuracy of a computation made of two realizations.
- `Quality.Metric` is a name and a direction (`std/Evident/Computation/Quality.lean` 38–44). The
  product does not compute any value of a composite.
- `deriveAbout subject domain id … ps` (`Assurance.lean` 1079–1088) concludes a claim about
  `subject` over `domain` from premise claims. Its status is the meet of the premises' statuses
  (`combineStatus`, 1031) when `domainWithin domain ps` holds, and at most `unknown` otherwise.
  The docstring says (1077–1078): "The range is the author's statement and is checked only in that
  way: the ranges of the premises are not intersected."
- `domainWithin` compares the conclusion's range with each premise's range through `Domain.sub`
  (1057–1062). `Domain.sub` compares constraints **variable by variable, by name** (701–703).
  So a premise over the intermediate variable `y` does not cover a conclusion over the input `x`
  (prediction `prod_range_intermediate`, §5.3).
- `deriveFromAbout` reads every record under a premise key, whatever its range. A refuted record
  makes the conclusion refuted (`deriveFromAbout_refuted`, docstring 1112–1117). The product
  propagates refutation from a premise to a conclusion. It does not propagate refutation from a
  conclusion back to a premise: `Requirement.Refutes` reads id, subject, status and range
  (1716–1721), and a derived claim has its own id.
- `Status` puts `proven` above `tested` and `tested` above `unknown`. `tested` does not tell an
  exhaustive run from a sampled one. The quantitative-requirements branch proves that
  (`Kind.status_not_reflect`, §1.3), and this study's fixtures issue both run kinds at `tested`
  (`runE`, `EvidenceContracts/Fixtures.lean` 63–65).

### 1.2 This study [code]

- **S2** (`ValuedS2.lean` 46–50): `metricOf` maps `proof ↦ maxErrorProven'`,
  `exhaustiveRun ↦ maxErrorObserved`, and both `sampledRun` and `estimate ↦ maxErrorEstimated`.
  Below, **proven, observed and estimated** name these three metrics. An `Evid` carries
  `proven_kind` (a `proven` status only for proof kind) and `estimate_unknown` (`Core.lean`
  200–201). Exhaustive and sampled runs are `tested`.
- **S2SET**: over a relation (a set of allowed results), a proven value bounds every allowed
  result (`RForAsk.proven_sound`). An observed value is the largest error over the recorded runs:
  a lower bound, never a bound (`N8_max`). An existential reading is unsound (M1). A run value is
  served only to a deployment on the same environment.
- **LOCATION**: a measured value applies to a request only under a per-stage location record on
  both sides (L1), or on agreement over a proved dependency set (L2), or across a proved transfer
  (L3) (`app1_sound`, `app2_sound`, `app3_sound`). A summary location (L0) is unsound for every
  summary function (`L0_unsound_any_summary`). Proofs carry an explicit scope, `all` or
  `only σ` (`Scope`, P-ALL). The location plan's `exec σ` is itself the composition
  `f2 σ.s2 ∘ f1 σ.s1 ∘ f0 σ.s0`. Its `maxErr` is 0 when (s1, s2) = (C, G), 1 when (G, G), and 4
  when s2 = C (`maxErr_table`).
- **WEAKEST**: W2o blocks on a refutation of a contract the ask implies, over a range that
  overlaps the ask's (`ImplO.overlap`, `farFrom`). The registered decision order picks W2o.

### 1.3 Prior work on other branches, and what is new here [code]

Each branch was read at the SHA given; none is merged into this study.

| branch (PR) | SHA | what it establishes | what this study adds |
|---|---|---|---|
| `research/error-budget` (#811) | 43d77202 | Over `Rat`: forward and backward error rules per operation. For `f ∘ g`: `comp_fwd` and `comp_round` (`L·ex + δ`) under a Lipschitz premise on a range that contains the approximation (`comp_needs_range_of_approx`). Also `comp_two`, `comp_naive_fails`, `sq_not_lipschitz`, and a sufficient but not necessary budget (`comp_budget_not_necessary`) | No arithmetic rule is re-derived as a result. The new part is the **record level**. Evidence kinds of the parts and of the sensitivity premise. Scope, meaning run conditions and per-stage location, and the input range transported into the composite's inputs (the pullback). The issuing of a derived claim. Refutation. Set-valued stages. A plan of n stages. The Nat analogue `comp_sound` is restated over this study's `dist`, because the product's models are `Nat`-valued, and it is labelled as the analogue of `comp_round` |
| `research/quantitative-requirements` (#803) | 60b9fdee | One guarantee against one requirement: measure, bound, domain, policy and assumptions. `measured_never_implies_bound`, `no_promotion`. `exhaustive_sound` holds only under an environment premise `hsame` that no run observes | Composition of several guarantees. The separability premise of §3.3 plays the part `hsame` plays there, for the composite rather than the environment |
| `claude/f32-realization-path` (#825) | 1f0ed074 | One binary32 path from a model through a plan with **one** chosen realization at **one** site. It keeps three kinds of claim apart; real-number correctness is not proven in the library | Plans of several stages, each with its own record |
| `claude/realization-trial-offer` (#850) | 19d68802 | Candidates derived from one realization, the own requirement as one claim id at `proven`, and `Offer.check` | Which claim may meet the own requirement of a candidate built from parts (Q3). The sense of "derived" differs (§0) |
| `claude/realization-metrics` (#851) | f33f1d83 | `Metrics.maxError` is the proved bound that a realization's accuracy states | Whether a composed value may populate a proved-bound metric. Predicted: only in the proven ∘ proven cell (§5.3) |

Within this study, LOCATION already answers when an **end-to-end** measured value applies:
`maxErr σ` read at another assignment. That result is cited for Q2's first half, not re-proved.

## 2. Questions

- **Q1 (composition of proven bounds).** From a proven bound of `f` over `X`, a proven bound of
  `g` over `Y`, and a proven sensitivity premise of `g`'s model, what bound for `g ∘ f` follows,
  and over which inputs? Two sensitivity premises are compared: Lipschitz and monotone. What
  breaks without the sensitivity premise, or with a premise or range checked on the exact image
  instead of the approximation's? A plan of n stages is covered too.
- **Q2 (measured values do not compose into a proven bound).** An end-to-end measured value
  applies only to the run conditions measured. That is cited from LOCATION. Is a composition of
  per-stage measurements ever a proven bound? When is it an upper bound at all? Predicted: it is
  at most an estimate. It is an upper bound only under named assumptions that no run observes.
- **Q3 (the issuing condition for a derived candidate).** Given each part's kind (proof,
  exhaustive run, sampled run, estimate) and the kind of the sensitivity premise, which metric may
  the derived claim carry? Over which scope: the intersection of the parts' scopes, transported
  into the composite's inputs? How does the product's `deriveAbout` compare?
- **Q4 (refutation).** Does a refutation of a part block the derived claim? This is read with
  W2o's overlap test, and the question is which range is compared for a downstream part. Does a
  refutation of the whole refute a part?
- **Q5 (set-valued stages and per-stage location, composed).** Does a composition of relational
  stages (S2SET) keep "a proven bound covers every allowed result"? How do per-stage location
  records (LOCATION) combine along a plan, given that an upstream stage's location changes the
  inputs a downstream stage receives?

## 3. The model to build (research, new package `compose/`)

Namespace `EvidenceContracts.Compose`. Every definition is new, and nothing existing is redefined.
These are reused unchanged from LOCATION: `Loc`, `Stage`, `Assign` and its eight abbreviations,
`Scope`, `dist` and its lemmas, `lmax`, `R`, `model`, `f0`, `f1`, `f2`, `exec` and `maxErr`. From
the parent: `Kind`, `metricOf`, the three metric names, and the product's `Claim`, `deriveAbout`,
`deriveFromAbout` and `Domain`. From WEAKEST: the rules `W0, W5, W1, W2o, W2` and `toDs`.

### 3.1 Stages, bounds and sensitivity (Q1)

- Ranges are finite lists of `Nat` (`Rng := List Nat`), so membership and inclusion are
  decidable. `ball y e := List.range' (y - e) (y + e + 1 - (y - e))` is the set of values within
  `e` of `y`, truncated at 0.
- `BoundOn impl m X e := ∀ x ∈ X, dist (impl x) (m x) ≤ e`.
- `LipOn m S L := ∀ a ∈ S, ∀ b ∈ S, dist (m a) (m b) ≤ L * dist a b`.
- `MonoOn m S := ∀ a ∈ S, ∀ b ∈ S, a ≤ b → m a ≤ m b`, with the local modulus
  `ω m y e := max (m (y + e) - m y) (m y - m (y - e))`.
- A two-stage computation: models `mf mg : Nat → Nat`, implementations `fI gI : Loc → Nat → Nat`
  (indexed by the location of their stage), and the composite. In the two-stage fixtures `f` is
  stage `s1` and `g` is stage `s2` of LOCATION's `Stage`; `s0` is unused there, and its location
  never enters a condition. The composite is `gI l₂ (fI l₁ x)` against the
  composite model `mg (mf x)`. **The sensitivity is of `g`'s model `mg`**, not of `gI`: the
  bound splits as
  `dist (gI (fI x)) (mg (mf x)) ≤ dist (gI y) (mg y) + dist (mg y) (mg (mf x))`, with `y = fI x`.
- **The pullback.** `pull X mf e Y := X.filter (fun x => (ball (mf x) e).all (· ∈ Y))`. It is the
  inputs whose every value within `e` of the exact intermediate lies in `Y`. It needs only `f`'s
  bound, not `fI`. The derived range is `pull X_f mf e_f (Y_g ∩ S_L)`, where `S_L` is the set on
  which the sensitivity premise is proven.
- A plan: `Plan := List StageSpec`, with `StageSpec := ⟨m, impl, e, L⟩`. The bound is
  `planBound [] = 0` and `planBound (s :: rest) = s.e + s.L * planBound rest`, with the composite
  applied innermost first.

### 3.2 Part records, scopes and the derived claim (Q3)

- A part record: `Part := ⟨kind : Kind, value : Nat, range : Rng, cond : Cond⟩`. Here
  `Cond := Assign → Bool` is the set of run conditions the record speaks for:
  - a proof: `all`, or the **cylinder** `cyl s l := fun σ => σ.at s = l` of its stage's location;
  - a run: the cylinder of the location in its **per-stage** record. A run without a per-stage
    record has `cond := fun _ => false`, as under L1 in LOCATION.
- **Truth of a part** at its stage `s` (decided by the fixtures, never by a rule):
  - proof: `∀ σ, cond σ → BoundOn (impl (σ.at s)) m range value` (a field, as `Evid.sound`);
  - exhaustive run: `value = lmax (range.map …)` at its one location;
  - sampled run, at points `P ⊆ range`: `value ≤` that maximum (a lower bound, as S2);
  - estimate: no truth condition.
- A sensitivity premise: `Sens := ⟨kind : SensKind, L : Nat, S : Rng⟩`, with
  `SensKind := proven | measured | absent`. A proven premise carries `LipOn mg S L`. A measured
  premise is the largest observed ratio over sampled pairs, a lower bound on the least valid `L`.
- **The issuing rule `issue pf pg sn sep : Option DClaim`**, with
  `DClaim := ⟨metric : Quality.Metric, value, range, cond, assumptions : List String⟩`:
  - refused (`none`) when `sn.kind = absent`, when the derived range is empty, or when the derived
    condition set is empty over the 8 assignments;
  - `value := pg.value + sn.L * pf.value`;
  - `range := pull pf.range mf pf.value (pg.range ∩ sn.S)`;
  - `cond := fun σ => pf.cond σ && pg.cond σ` (**the intersection**);
  - `metric := KD pf.kind pg.kind sn.kind`, by the table of §5.3;
  - `assumptions := ["tool:separable"]` exactly when a run kind is a part, otherwise `[]`.
- **`Separable`** (named `tool:separable`). On the composite's run conditions, the executed
  composite equals the composition of the stages as each was run alone:
  `∀ σ, ∀ x ∈ X, execC σ x = gI σ.s2 (fI σ.s1 x)`. `execC` is the executed composite, an opaque
  fixture like LOCATION's `execT`. A proof is about the model's composition, so for proofs
  `Separable` is definitional. For runs, nothing observes it. The product allows reassociation
  and fusion in WGSL (`Evidentc/Target/Wgsl.lean` 325–328 [code]), so a fused composite need not
  be the composition of the stages run alone.

### 3.3 Measured values (Q2)

- A per-stage exhaustive record states the maximum over **its measured range** at **its
  location**. The composed value `pg.value + L * pf.value` is compared against the composite's
  truth, `maxErrC σ X := lmax (X.map fun x => dist (execC σ x) (mg (mf x)))`.
- An end-to-end exhaustive record of the composite at σ is a LOCATION `MRec`, and applies by L1–L3
  (cited).

### 3.4 Refutations (Q4)

- **(b) Toy rules.** A part refutation is `PRef := ⟨part : f | g, at : Nat, b : Nat⟩`. It is
  genuine when the part's error at `at` exceeds `b`. It is about the part's contract when
  `b ≥` the part's value. A derived request is `DReq := ⟨range : Rng, bound⟩`. The rules, by what
  blocks:
  - `Blind`: every part refutation about a part's contract blocks, whatever its point. This is the
    product's `deriveFromAbout` reading, which ignores range.
  - `OverlapX`: W2o's overlap test with the refutation's point compared to the request's range
    **as a number**, for `f` and `g` alike. This is the naive reading.
  - `Transport`: W2o's overlap test after transport. An `f` refutation blocks when `at ∈ range`.
    A `g` refutation blocks when `at ∈ img range`, where `img X := X.flatMap (ball (mf ·) e_f)`.
    That set is computable from `f`'s bound alone.
- A whole refutation is `WRef := ⟨at : Nat, out : Nat⟩`. It is genuine when
  `dist out (mg (mf at)) >` the derived value. It is a record about the composite's subject.
- **(a) Encoded, through WEAKEST's rules as built.** Parts and composite are scheme D records with
  different subjects: the part ask uses the parent's `hFixed`, and the composite refutation uses
  `hSplit` as the stand-in subject. `cidR` contains the subject, so the rules do not read the
  whole's refutation for a part's ask.

### 3.5 Set-valued stages and plans with locations (Q5)

- A relational stage: `RStage := ⟨m, rel : Loc → Nat → List Nat⟩`, with the allowed results
  listed. `RBoundOn rel m X e := ∀ x ∈ X, ∀ y ∈ rel x, dist y (m x) ≤ e`, plus `rel x ≠ []`
  (S2SET's `Nonempty`). The composition is `relComp G F x := (F x).flatMap G`.
- The location plan, made relational: at gpu, s1's allowed set is `[7x/10, (7x+9)/10]` (both
  roundings, the shape of §1.1 of LOCATION); at cpu it is `[7x/10]`. s0 and s2 are LOCATION's
  functions, as singletons. LOCATION's `f1 .gpu` is one pick of the gpu relation.
- The per-stage models are `m0 = id`, `m1 x = 7x/10` and `m2 = id`, so `m2 ∘ m1 ∘ m0 = model` on
  `R`. The sensitivities are `L1 = 1` (floor of 7y/10 is 1-Lipschitz on `Nat`) and `L2 = 1`.
- **The per-stage input range depends on the upstream location.** A proof for s2 at cpu over
  `Y` covers s1's output only when `img` of s1 **at its own location** lies in `Y`. The issuing
  rule for a plan reads the per-stage record σ to choose the upstream image.

## 4. Hypotheses, predictions, refutation conditions

| id | hypothesis | prediction | refuted if |
|---|---|---|---|
| H1a | proven bounds compose under a proven Lipschitz premise over the approximation's ball | `comp_sound` [proof]: `BoundOn fI mf X e_f`, `BoundOn gI mg Y e_g`, `LipOn mg S L` and `x ∈ pull X mf e_f (Y ∩ S)` give `dist (gI (fI x)) (mg (mf x)) ≤ e_g + L * e_f` | it needs a premise beyond these, or a §5.1 positive control fails |
| H1b | the monotone premise gives a pointwise bound | `comp_sound_mono` [proof]: with `MonoOn mg S` in place of `LipOn`, the bound is `e_g + ω mg (mf x) e_f`. `lip_imp_modulus` [proof]: `LipOn` gives `ω ≤ L * e` on the ball | either fails as stated |
| H1c | the pullback is computable from `f`'s bound alone | `cover_of_bound` [proof]: `x ∈ pull …` and `BoundOn fI mf X e_f` give `fI x ∈ Y`. `pull_sound` [proof] | needs `fI` itself |
| H1d | without a sensitivity premise, no bound exists | `no_bound_without_sensitivity` [proof]: for every `B : Nat → Nat → Nat` there are stages with `e_f = 1`, `e_g = 0` and a composite error `> B 1 0` (a step of height `B 1 0 + 1`) | some `B` bounds every instance |
| H1e | a plan of n stages composes by `planBound` | `plan_comp_sound` [proof], by induction | fails, or needs a premise beyond the per-stage ones |
| H1f | the bound is attained, not just sound | `compok_attained` [eval]: COMPOK's bound 4 is reached at x = 1 | not attained |
| H2a | a composition of per-stage exhaustive values is an upper bound only under `Separable`, matching per-stage conditions, and coverage of the measured range | `measComp_sound_under` [proof] | provable without one of the three |
| H2b | each of the three is needed | `sep_needed` (FUSE), `cond_needed` (STAGECOND), `runcover_needed` (RUNCOVER) [eval] | a control is admitted while true |
| H2c | a composed value is not the composite's observed maximum, nor a lower bound on it | `cancel_not_observed` [eval]: the composed value is 6, and the composite's exhaustive maximum is 0 | equal |
| H2d | a sampled part gives no upper bound | `sampled_not_bound` [eval] (SAMPF): composed 1, actual 4 | sound |
| H3a | no derived claim is observed | `observed_never_derived` [proof]: `KD` never returns `maxErrorObserved` | some cell returns it |
| H3b | the derived kind is the table of §5.3 | 16 cells `cell3_<kf>_<kg>` and 3 sensitivity cells [eval/proof] | a cell differs |
| H3c | the condition scope is the intersection; the range scope is the intersection **after transport** | `scope_inter_sound` [proof]. `kill_Mwide` (SCOPECOND) shows a wider condition set is unsound. `kill_MnaiveRange` (SCOPEX) shows the numeric intersection of ranges is unsound | either mutant survives |
| H3d | `KD` never strengthens | `kind_monotone` [proof]: weakening a part's kind (proof ≥ exhaustive ≥ sampled ≥ estimate) never raises the derived metric | a weakening raises it |
| H3e | the product's `deriveAbout` cannot read a downstream premise over the intermediate variable | `prod_range_intermediate` [eval]: at most `unknown`. `prod_range_pulled` [eval]: `proven` when `g`'s claim is restated over `x` | other outcomes |
| H3f | the product's status meet gives `tested` to every cell without an estimate and with a run part | `prodStatus_table` [eval] | another pattern |
| H4a | a part refutation that reaches the derived range blocks under `Transport` | `transport_blocks_reaching` [proof]; `OverlapX` misses GREF-IN | `Transport` misses one, or `OverlapX` blocks GREF-IN |
| H4b | `Transport` refuses no more than `Blind` | `chain_Transport_Blind` [proof], strict on FREF-OUT and GREF-OUT | not a chain |
| H4c | a whole refutation implies that some premise is false, and names none | `whole_ref_some_premise` [proof] (contrapositive of `comp_sound` under `Separable`); `whole_ref_not_attributable` [eval] (ATTR-F, ATTR-G share one whole refutation) | a rule reading only the whole refutation picks the false part on both |
| H4d | a whole refutation does not refute a part | WHOLE: both parts true, the whole refuted under a fused `execC`. Real rules admit the parts' asks; `MblameParts` refuses them. Encoded: W0–W2 admit (subjects differ) | a real rule refuses a part ask |
| H5a | relational stages compose: a proven bound covers every allowed composite result | `rel_comp_sound`, `plan_rel_sound` [proof] | fails |
| H5b | per-stage choices combine | `choice_fixture` [eval]: CHOICE's composite worst over allowed results is 4; recorded composite runs reach 3 (a lower bound, S2SET's Q2 per composite); the composed proven bound 4 is attained | other values |
| H5c | on LOCATION's plan, the composed bound is sound at all 8 assignments and loose exactly where s1 = gpu and s2 = cpu | `plan_bound_table` [exh]: B = 1, 0, 6, 4 for (s1, s2) = (G, G), (C, G), (G, C), (C, C). `plan_allowed_table` [exh]: the allowed maximum is 1, 0, 4, 4. `plan_loose_GC` [eval] | another table |
| H5d | the upstream location decides the downstream range | `range_depends_upstream` [eval]: s1's image over R is `[0, 45]` at gpu and `[0, 44]` at cpu. `cell5_issue_table` [exh]: an s2 proof over `[0, 44]` with value 4 and `cond = cyl s2 cpu` is issued for GCC and CCC. It is refused for GGC and CGC, where s1's gpu bound 1 widens the ball to 45, and for the four with s2 = gpu, by the condition | other pattern |

Pre-registered decision: H1a, H2a and H3a are the gates of their questions. If a soundness theorem
needs a hypothesis beyond the registered ones, it is reported as unsound as stated, and the
needed hypothesis is recorded. The rule is not patched in place.

## 5. Controls and predicted values

### 5.1 Q1 fixtures (two stages, `X_f = [0, 15]`)

Common: `mf x = x/2`, `fI .gpu x = (x+1)/2` (`e_f = 1`), `fI .cpu x = x/2` (exact). `mg y = 3y`,
`gI .gpu y = 3y + y % 2` (`e_g = 1`), `gI .cpu y = 3y` (exact). `LipOn mg S 3` on every `S`.

| control | stages that differ from the common ones | evidence | prediction under the registered rule | truth |
|---|---|---|---|---|
| COMPOK (positive) | none | `f` proof 1 over `[0, 15]`, `cond = all`; `g` proof 1 over `[0, 8]`, `cond = all`; `L = 3` proven on `[0, 8]` | issued: proven, value 4, range `[0, 15]`, `cond = all` | T at all four (s1, s2) locations: maxima 4, 3, 1, 0 for (G, G), (G, C), (C, G), (C, C); 4 attained at x = 1 |
| STEP | `mg' y = if y ≥ 5 then 100 else 0`, `gI = mg'` (`e_g = 0`) | `L = 1` declared | refused: `LipOn mg' [0, 8] 1` is false (`step_not_lip1`); with `L = 100` proven (`step_lip100`), value 100 | composite error 100 at x = 9 |
| RANGE | `gr y = if y ≤ 7 then 3y else 3y + 50` | `g` proof 0 over `[0, 7]`; `L = 3` on `[0, 8]` | issued over `pull = [0, 13]`, value 3 (`range_pull_fixture`) | T on `[0, 13]`; error 53 at x = 15 |
| LIPRANGE | model `mg'' = gr`, `gI = mg''` | `g` proof 0 over `[0, 8]`; `L = 3` proven on `[0, 7]` only | issued over `[0, 13]` (the ball must lie in `S`) | T on `[0, 13]`; error 53 at x = 15 |
| SCOPEX | `gx y = if y ≥ 8 then 3y else 3y + 20` | `g` proof 0 over `[8, 15]` | refused: `pull = []` (`scopex_pull_empty`) | error 23 on `[8, 15]` |
| NONMONO | `fn x = x/2 + x % 3` (`e_f = 2`), `mgn y = if y = 6 then 100 else y`, `gI = mgn`; request range `[10, 11]` (so `mf x = 5`) | monotone premise claimed | refused: `MonoOn mgn` fails on the ball `[3, 7]` | error 95 at x = 10 (`fn 10 = 6`) |
| MONO (positive) | `mq y = y²`, `gI = mq`, `fI .gpu` | `MonoOn mq [0, 8]` proven | issued via `comp_sound_mono`, value `max ω = 15` (`mono_fixture`) | T; max error 15 |
| SCOPECOND | `f` proof 1 with `cond = all`; `g` proof 0 with `cond = cyl s2 cpu` | | issued with `cond = cyl s2 cpu`, value 3 | T at (·, cpu), with errors 3 and 0; F at (gpu, gpu), error 4 |

Mutants of Q1, each beside the real rule, with one `kill_` theorem stating both results:

| mutant | change | killed by |
|---|---|---|
| `Mnaive` | value `e_g + e_f`, with no sensitivity | COMPOK: value 2 issued, actual 4 |
| `MLdecl` | `L` declared without its proof | STEP: value 1 issued, actual 100 |
| `Mimage` | `g`'s range checked against the exact image `mf X` | RANGE: range `[0, 15]`, error 53 at 15 |
| `MlipImage` | sensitivity set checked against the exact image | LIPRANGE: range `[0, 15]`, error 53 at 15 |
| `MnaiveRange` | derived range `X_f ∩ Y_g` as numbers | SCOPEX: range `[8, 15]` issued, error 23 |
| `Mendpoint` | the monotone premise dropped; ω still computed at the ball's endpoints | NONMONO: value 2 (endpoints 3 and 7 around 5), actual 95. Over the whole of `[0, 15]` the endpoint ω reaches 96 at `mf x = 4` and the mutant would survive, which is why the request range is `[10, 11]` |
| `Mwide` | derived `cond := pf.cond ‖ pg.cond` (or the first part's) | SCOPECOND: admitted at (gpu, gpu), false |

### 5.2 Q2 fixtures

| control | records | composed | truth | kills |
|---|---|---|---|---|
| STAGECOND | LOCATION plan. Exhaustive per-stage records at gpu: s0 0, s1 1, s2 0 over s1's gpu image `[0, 45]`; `L1 = L2 = 1` proven | 1, with `cond = {GGG}` | `maxErr GGC = 4` (`maxErr_table`, cited) | `Mcond` (per-stage conditions dropped) admits it at GGC |
| FUSE | the same records; `execC GGG 10 = exec GGG 10 + 2`, equal elsewhere | 1 at GGG | the composite's error at x = 10 is 2; `¬ Separable execC` | `MsepDrop` (no `tool:separable`) gives an upper bound that is false |
| RUNCOVER | Q1 RANGE stages: `g` exhaustive 0 measured over `[0, 7]`; `f` exhaustive 1 | 3 | error 53 at x = 15 | `MrunImage` issues over `[0, 15]` |
| CANCEL | `fc x = x/2 + 1` (exhaustive 1); `gc y = 3y − 3` (exhaustive 3 over `[1, 8]`) | 6 | the composite's exhaustive maximum is 0 | `Mobs` labels 6 as the observed maximum, which is false |
| SAMPF | `f` sampled at even x: 0 (a true lower bound); `g` proof 1; `L = 3` | 1 | COMPOK's maximum is 4 | `MsmpAsObs` (sampled read as exhaustive) gives a false upper bound |
| inst_measComp (positive) | STAGECOND's records, with `execC = exec` | 1 at GGG | `maxErr GGG = 1`: tight | |

### 5.3 Q3: the issuing table

Rows: the kind of `f`'s record. Columns: the kind of `g`'s record. The sensitivity is proven, and
ranges and conditions are as issued by §3.2. Each cell gives the predicted metric, then the
answer to "upper bound sound?": **yes**; **sep** (sound under `tool:separable` and the per-stage
conditions, `measComp_sound_under`); or **no** (a counterexample is named).

| f \ g | proof | exhaustive | sampled | estimate |
|---|---|---|---|---|
| **proof** | **proven**; yes (`issuePP_sound`) | estimated; sep | estimated; no (SAMPF, mirrored) | estimated; no (any estimate) |
| **exhaustive** | estimated; sep | estimated; sep | estimated; no | estimated; no |
| **sampled** | estimated; no (SAMPF) | estimated; no | estimated; no | estimated; no |
| **estimate** | estimated; no | estimated; no | estimated; no | estimated; no |

Sensitivity cells, with both parts proofs: `cell3_sens_proven`, proven (= the P∘P cell);
`cell3_sens_measured`, estimated and no (STEP with pairs sampled away from the step: observed
ratio 0); `cell3_sens_absent`, refused.

Predicted reading:
- A derived claim is **proven** only when every part and the sensitivity are proofs. Only then
  may it populate a proved-bound metric (`maxErrorProven'`, or #851's `Metrics.maxError`).
- **No derived claim is observed** (H3a). An observed value is the maximum of an exhaustive run
  of that candidate, so the only source of an observed value for a composite is an end-to-end run
  (LOCATION).
- The three **sep** cells are a stronger estimate: a sound upper bound **under a named assumption
  that no run observes**. Whether they get a metric of their own is an author decision (§12). The
  registered rule keeps them `estimated`.
- **Scope.** The condition set is `pf.cond ∩ pg.cond` (H3c, `scope_inter_sound`). The range is
  `X_f ∩ pull(Y_g ∩ S_L)`: the intersection of the parts' ranges **after transport into the
  composite's inputs**. Without transport it is unsound (`MnaiveRange`). If either set is empty,
  no claim is issued.

Product comparison (`prodStatus_table` [eval]). The product's statuses for the parts are proof
`proven`, exhaustive and sampled `tested`, estimate `unknown`. `deriveAbout` over premises restated
over `x` gives: P∘P `proven`; any cell with an estimate `unknown`; every other cell `tested`. So
the product's meet agrees with `KD` on P∘P and on estimates. On the sampled cells it says `tested`
where no bound exists, which is the existing S2 point that `tested` does not tell exhaustive from
sampled. `prod_range_intermediate`: with `g`'s claim over the variable `y` and the conclusion over
`x`, `domainWithin` is false and the conclusion is at most `unknown`. `prod_range_pulled`: with
`g`'s claim restated over `x` on the pullback, it is `proven`.

Mutant of Q3: `MobsKeep`, `KD` as the meet in the order proven > observed > estimated, so that
P∘O is observed. It is killed by CANCEL with `f` as a proof of 1: "the observed maximum is 6" is
false, because the maximum is 0.

### 5.4 Q4 controls (Q1's common stages at (gpu, gpu); derived value 4)

Here the parts are records at status `tested`, value 1 each, with `L = 3` proven, so `issue`
computes the value 4. Their truth is not assumed: a refuted part is a false record, and its
refutation is a separate record. Q4 asks only whether issuing is blocked, not which metric the
issued claim carries.

| control | refutation | derived request | genuine | truth of the request | Blind | OverlapX | Transport |
|---|---|---|---|---|---|---|---|
| FREF-IN | `f` at x = 3 (`fI' 3 = 6`) | `[0, 15]`, 4 | yes | F (error 15 at x = 3) | B ✓ | B ✓ | B ✓ |
| FREF-OUT | `f` at x = 12 | `[0, 7]`, 4 | yes | T (max 4) | B (true refused) | — ✓ | — ✓ |
| GREF-IN | `g` at y = 5 (`gI' 5 = 25`) | `[10, 15]`, 4 | yes | F (error 10 at x = 10) | B ✓ | — ✗ (5 ∉ [10, 15]) | B ✓ (img = [4, 8]) |
| GREF-OUT | `g` at y = 6 (`gI' 6 = 28`) | `[0, 7]`, 4 | yes | T (img = [0, 4], max 4) | B (true refused) | B (true refused) | — ✓ |

Product column (`prod_part_refuted` [eval]): `deriveFromAbout` with the refuted record among a
premise key's records gives `refuted` in all four. That is `Blind`.

Whole against parts:
- **WHOLE.** Both parts are true (COMPOK). `execC` fuses so that x = 1 gives 9: a genuine whole
  refutation, with error 9 > 4. The part asks (`f` at 1 over `[0, 15]`, `g` at 1 over `[0, 8]`)
  are admitted by every real rule and refused by `MblameParts`. Encoded:
  `cell4enc_WHOLE_<W0, W5, W1, W2o, W2>`, with the part ask `ct hFixed (.within 2) 0 65535`
  tested over `[r4E]` plus a refuted record about `hSplit`, is predicted **A** under all five.
- **ATTR-F / ATTR-G.** One whole refutation `⟨at = 4, out = 12⟩` (mg (mf 4) = 6). In ATTR-F,
  `fI' 4 = 4` is false (error 2 > 1) and `g` is true. In ATTR-G, `f` is true and `gI' 2 = 12` is
  false (error 6 > 1). A function of the whole refutation alone gives the same answer on both,
  so it names the wrong part on one of them.

Mutants of Q4:

| mutant | change | killed by |
|---|---|---|
| `MpartIgnored` | derived claims issued without reading part refutations | FREF-IN admitted, false |
| `Mnumeric` | `OverlapX` used as the rule | GREF-IN not blocked, false |
| `MblameParts` | a whole refutation blocks every part's ask | WHOLE: true part asks refused |

### 5.5 Q5 controls

- `plan_bound_table`, `plan_allowed_table`, `plan_loose_GC` (H5c). The 8 assignments are reported.
  s0 never changes a value on R, as LOCATION's `dep_fixture` already records.
- `range_depends_upstream` and `cell5_issue_table` (H5d).
- CHOICE: `F x = [x/2, (x+1)/2]` and `G y = [3y, 3y + 1]`. The relational proof of `F` has bound
  1, that of `G` has bound 1, and `L = 3`, so the composed bound is 4. The worst allowed composite
  result has error 4. Two recorded composite runs (`3·(x/2)` and `3·((x+1)/2)`) reach 3.
- Mutants:
  - `MownLoc`: s2's proof range is checked against the exact image `[0, 44]` whatever s1's
    location. It issues for GGC with a premise instance that is false at y = 45 (error 5 > 4).
    The conclusion happens to hold there (4 ≤ 5), so the kill is the false premise, not a false
    conclusion. That is stated as such.
  - `MrelSome`: a relational part's bound holds for **some** allowed result (S2SET's M1, composed).
    It is killed by CHOICE: it gives 0 + 3·0 = 0 while the worst is 4.
  - `MrelPick`: the composed bound computed from one pick per stage. It is killed by CHOICE: the
    picks (ceil, 3y) give 3 < 4.

## 6. Properties (named)

- Q1 [proof]: `comp_sound`, `comp_sound_mono`, `lip_imp_modulus`, `cover_of_bound`, `pull_sound`,
  `plan_comp_sound`, `no_bound_without_sensitivity`, `issuePP_sound`.
- Q2 [proof]: `measComp_sound_under`.
- Q3 [proof]: `observed_never_derived`, `kind_monotone`, `scope_inter_sound`.
- Q4 [proof]: `transport_blocks_reaching`, `chain_Transport_Blind`, `whole_ref_some_premise`.
- Q5 [proof]: `rel_comp_sound`, `plan_rel_sound`, `stageScope_inter` (the intersection of
  cylinders is the set of assignments that agree with each part's per-stage record).

A universal property counts only if a mutant row flips (WEAKEST §6 (5)). `issuePP_sound` and
`measComp_sound_under` are flipped by `Mnaive`, `MLdecl`, `Mimage`, `MlipImage`, `MnaiveRange`,
`Mwide`, `Mcond`, `MsepDrop` and `MrunImage`. `observed_never_derived` is flipped by `MobsKeep`.
`transport_blocks_reaching` is flipped by `Mnumeric`. `rel_comp_sound` is flipped by `MrelSome`.
`chain_Transport_Blind`, `scope_inter_sound` and `stageScope_inter` follow largely from the
definitions. They stay registered to pin the definitions, and are reported as "[proof], by
definition" (LOCATION amendment N1).

## 7. Decision orders

**Q1 and Q3 (the issuing rule).** Applied in order. Tiers 1–3 drop a rule, tier 4 ranks, tier 5
breaks ties.

1. Soundness of the value under its metric: proven means a bound at every condition in the scope
   and every input in the range; observed means the exhaustive maximum of a run of that
   candidate; estimated asserts nothing. Every Q1–Q3 mutant is killed.
2. No promotion: no derived claim is stronger than its weakest part (`kind_monotone`), and none is
   observed.
3. No vacuous claim: an empty range or condition set is refused.
4. Fewest true composites refused, compared on RANGE, LIPRANGE and SCOPECOND.
5. Simplicity: the record fields and proofs the rule needs.

Predicted pick: the registered `issue` with `KD`. Every mutant stops at tier 1. Tier 4 is reached
only by the registered rule, with no rival.

**Q4.** Applied in order:

1. Never miss a part refutation that reaches the derived range (`transport_blocks_reaching`).
   `OverlapX` stops here (GREF-IN).
2. A whole refutation never blocks a part (WHOLE). `MblameParts` stops here.
3. The author's reading of "reaches" (below).
4. Fewest true derived asks refused (FREF-OUT, GREF-OUT).
5. Simplicity. `Blind` is what the product does today and needs nothing new; `Transport` needs
   the part's bound at issuing time.

| reading of "a part refutation applies to the derived claim" | predicted pick |
|---|---|
| any refuted record under a premise key, wherever its point (the product's `deriveFromAbout`) | `Blind`: FREF-OUT and GREF-OUT are refused |
| a refutation whose point can be reached from the derived range, transported through the upstream bound (W2o's overlap, lifted) | `Transport` |

**Q2 and Q5** are not ranked. Every cell must be backed by a soundness theorem, a soundness
theorem under its named assumption, or a counterexample.

## 8. Vacuity

- `inst_plan`: LOCATION's plan instantiates `plan_comp_sound` with three stages, and one
  per-stage bound nonzero at every assignment where s1 = gpu or s2 = cpu.
- `inst_transport`: in GREF-IN, `img [10, 15] = [4, 8]` is disjoint from `[10, 15]`, so
  transport is what decides.
- `inst_scope`: in SCOPECOND, the condition intersection is nonempty and strictly smaller than
  each part's set.
- COMPOK's bound is attained (`compok_attained`). RANGE's pullback is nonempty and strictly
  smaller than `X_f` (`range_pull_fixture`).
- No fixture counted for H1–H5 has an empty range, except where emptiness is the subject (SCOPEX).
- Truth comes from the stage functions, `execC` or `exec`, never from a rule.
- Every product-level prediction is an exact status or an exact list.

## 9. Registered theorem names and count: 128

| family | names | count |
|---|---|---|
| Q1 universal | `comp_sound`, `comp_sound_mono`, `lip_imp_modulus`, `cover_of_bound`, `pull_sound`, `plan_comp_sound`, `no_bound_without_sensitivity`, `issuePP_sound` | 8 |
| Q1 fixture facts | `compok_attained`, `step_not_lip1`, `step_lip100`, `range_pull_fixture`, `scopex_pull_empty`, `mono_fixture` | 6 |
| Q1 cells | `cell1_<ctl>`, ctl ∈ {COMPOK, STEP, RANGE, LIPRANGE, SCOPEX, NONMONO, MONO, SCOPECOND} | 8 |
| Q1 truths | `truth1_<ctl>` for the same 8 | 8 |
| Q1 kills | `kill_Mnaive`, `kill_MLdecl`, `kill_Mimage`, `kill_MlipImage`, `kill_MnaiveRange`, `kill_Mendpoint`, `kill_Mwide` | 7 |
| Q2 universal | `measComp_sound_under` | 1 |
| Q2 counterexamples and positive | `sep_needed`, `cond_needed`, `runcover_needed`, `cancel_not_observed`, `sampled_not_bound`, `inst_measComp` | 6 |
| Q2 truths | `truth2_<FUSE, STAGECOND, RUNCOVER, CANCEL, SAMPF>` | 5 |
| Q2 kills | `kill_MsepDrop`, `kill_Mcond`, `kill_MrunImage`, `kill_Mobs`, `kill_MsmpAsObs` | 5 |
| Q3 cells | `cell3_<kf>_<kg>`, kf, kg ∈ {P, O, S, E} | 16 |
| Q3 sensitivity cells | `cell3_sens_<proven, measured, absent>` | 3 |
| Q3 properties | `observed_never_derived`, `kind_monotone`, `scope_inter_sound` | 3 |
| Q3 product | `prodStatus_table`, `prod_range_intermediate`, `prod_range_pulled` | 3 |
| Q3 kills | `kill_MobsKeep` | 1 |
| Q4 (b) cells | `cell4_<FREF-IN, FREF-OUT, GREF-IN, GREF-OUT>_<Blind, OverlapX, Transport>` (hyphens dropped in Lean names) | 12 |
| Q4 (b) truths | `truth4_<the 4>`, `truth4_WHOLE` | 5 |
| Q4 whole | `cell4_WHOLE_f`, `cell4_WHOLE_g`, `whole_ref_not_attributable` | 3 |
| Q4 (a) encoded | `cell4enc_WHOLE_<W0, W5, W1, W2o, W2>` | 5 |
| Q4 properties | `transport_blocks_reaching`, `chain_Transport_Blind`, `whole_ref_some_premise`, `prod_part_refuted` | 4 |
| Q4 kills | `kill_MpartIgnored`, `kill_Mnumeric`, `kill_MblameParts` | 3 |
| Q5 universal | `rel_comp_sound`, `plan_rel_sound`, `stageScope_inter` | 3 |
| Q5 fixture facts | `plan_bound_table`, `plan_allowed_table`, `plan_loose_GC`, `range_depends_upstream`, `cell5_issue_table`, `choice_fixture` | 6 |
| Q5 truths | `truth5_CHOICE` | 1 |
| Q5 kills | `kill_MownLoc`, `kill_MrelSome`, `kill_MrelPick` | 3 |
| vacuity | `inst_plan`, `inst_transport`, `inst_scope` | 3 |

Totals:

- Q1: 8 + 6 + 8 + 8 + 7 = 37
- Q2: 1 + 6 + 5 + 5 = 17
- Q3: 16 + 3 + 3 + 3 + 1 = 26
- Q4: 12 + 5 + 3 + 5 + 4 + 3 = 32
- Q5: 3 + 6 + 1 + 3 = 13
- vacuity: 3

**Total: 37 + 17 + 26 + 32 + 13 + 3 = 128.** A missing or extra registered name is a reported
deviation. Helper lemmas and post-hoc theorems are listed apart in `Axioms.lean`, as in LOCATION.

## 10. Files and checks

All new; no existing file is edited.

| file | content |
|---|---|
| `compose/lakefile.toml` | package `evidence-contracts-compose`, `defaultTargets = ["Compose"]`, requires `evidence-contracts-location` at `../location` (which brings `weakest` and the parent transitively) |
| `compose/lean-toolchain` | equal to the parent's |
| `compose/lake-manifest.json` | tool-generated |
| `compose/Compose.lean` | the root |
| `compose/Compose/Stage.lean` | §3.1, the Q1 fixtures, Q1 theorems and mutants |
| `compose/Compose/Measure.lean` | §3.3, Q2 |
| `compose/Compose/Issue.lean` | §3.2, Q3, the product comparison |
| `compose/Compose/Refute.lean` | §3.4, Q4 |
| `compose/Compose/Plan.lean` | §3.5, Q5, vacuity |
| `compose/Axioms.lean` | `#print axioms` for every theorem, in the sections Registered / Helpers / Post hoc |
| `compose/check.sh` | below |
| `README-COMPOSE.md` | results, written after the run, at the study root |

`compose/check.sh`, modelled on `location/check.sh` (with `root=../../..`), in order:

1. Bans in `compose/`: `native_decide`, `bv_decide`, a line-leading `axiom`, and the keyword for
   an unfinished proof. The keyword is assembled at run time, so no file of this study spells it.
2. The product (everything outside `research/`) is unchanged against fee578ce.
3. Pins against f62a7b44: the parent's Lean inputs (`EvidenceContracts/`,
   `RealizationEvidence/`, top-level `*.lean`, `lakefile.toml`, `lake-manifest.json`,
   `lean-toolchain`); `weakest/`'s modules and Lake files; `location/`'s modules, Lake files,
   `Axioms.lean` and `check.sh`. `PREREG-COMPOSE.md` is pinned against the commit that adds it,
   and an amendment, if one is added, against its own commit; `README-COMPOSE.md` records both.
   Documents of other studies are not compared.
4. No untracked file among these inputs, among the registration files, or in `compose/`.
5. `lake build`, compiling no product module, with the product `.olean` hashes unchanged.
6. `check-axioms.py check --count <total>`. The 128 registered names, enumerated in the script,
   are all declared and listed in `Axioms.lean`'s Registered section. The listed theorems equal
   the declared ones. Axioms within `propext`, `Classical.choice` and `Quot.sound`.
7. Negative control: a temporary file outside the tree (`mktemp -d`, removed by a `trap`) states
   `forged_compose : BoundOn (fun x => gI .gpu (fI .gpu x)) (fun x => mg (mf x)) X_f 2`. It is
   false (COMPOK's maximum is 4) and closed by the assembled keyword. The script requires the
   exact `'forged_compose' depends on axioms: [… sorryAx …]` line, with the axiom name assembled
   too, and requires `check-axioms.py` to reject it.
8. `../location/check.sh` is run once, unchanged. It runs `../weakest/check.sh`, which runs the
   parent's four checks. Each result is reported, and any failure fails this check.

Heavy jobs: one at a time, under the theme's lock and thread and arena limits. No Mathlib. A
`maxHeartbeats` option, if needed, is recorded per theorem as a deviation.

## 11. Threats

- **Toy semantics.** Stages are functions on `Nat`, and `dist` truncates at 0. Every universal
  theorem is about the model. The link to lowered code at a real location is [hyp]. Nothing here
  is [meas]: no GPU or CPU run is made, and the "runs" are records whose truth the fixtures decide.
- **Duplication with the error-budget lane.** `comp_sound` is the `Nat` analogue of
  `comp_round`, and it is registered only as the base of the record-level results. The `Rat`
  results, cancellation, ULPs and division are not re-studied. If the reviewer judges
  `comp_sound` a duplicate, it moves to the helpers and the count drops by one; no prediction
  depends on that.
- **Sensitivity of the model or of the implementation.** The split of §3.1 uses `mg`'s
  sensitivity. The other split uses `gI`'s sensitivity and `g`'s bound at `mf x`. It is equally
  valid and needs a different coverage set. It is not built. A rule that accepts either premise
  would be wider than the registered one.
- **`Separable` is unobservable.** It is a named assumption, like `hsame` on the
  quantitative-requirements branch and `tool:order-invariant` in LOCATION. The "sep" cells are
  sound only relative to it, and FUSE shows only that the cells need it, not that a real
  toolchain fuses.
- **Fixture choice.** The fixtures could be tuned to the predictions. Mitigation: they are fixed
  here before the build, and the run does not change them. LOCATION's plan is reused unchanged,
  so Q5 inherits its shapes. Its s2 clamp happens to cancel the upstream error, which is why
  `MownLoc` is killed by a false premise rather than a false conclusion (§5.5).
- **Relational stages are local definitions.** They do not use S2SET's `RContract` types, to
  avoid a second path dependency in Lake. The link to S2SET is a citation, plus the matching
  mutant `MrelSome`. If the reviewer asks for S2SET's types, `compose/` also requires
  `../s2set`, and that is recorded as a deviation.
- **Product comparison.** Only `deriveAbout`, `deriveFromAbout` and statuses are evaluated. The
  selection (`selectWith`, own requirements of #850) is not, because no Draft is merged into this
  study.
- **Lake.** Requiring `location` brings `weakest` and the parent transitively. If that fails, a
  direct `require` of each is added and recorded as a deviation.
- **Kernel cost.** The pullback and image computations over `[0, 63]` are `decide +kernel` on
  lists. If one needs `maxHeartbeats`, it is recorded per theorem.

## 12. What stays the author's decision

- Whether the three **sep** cells (proof ∘ exhaustive, exhaustive ∘ proof, exhaustive ∘
  exhaustive) stay `estimated`, or get a metric of their own: "a tested upper bound under
  `tool:separable`". Without one, a composite of measured parts never meets an observed or proven
  bound, even when the bound is sound under that assumption.
- Where the transport of a downstream range happens. The generator can restate `g`'s claim over
  the composite's inputs (`prod_range_pulled`), or the product's derivation can gain a range
  transport. Today `deriveAbout` compares variables by name.
- `Blind` (today's `deriveFromAbout`) or `Transport` for part refutations (Q4, tier 3).
- Whether a sensitivity premise is a claim of its own, with an id and a status that a requirement
  reads, or a proof obligation inside the derivation.
- The vocabulary: "derived candidate" in #850's sense (from one realization) and in this study's
  sense (from parts) are different things. One of them may need another name.
- Whether a derived candidate's own requirement, in #850's sense, names the derived claim, or
  names every part claim.

## 13. Not studied

- The location inside a soundness result. Whole-library and dependency correspondence (§0).
- Binary32, ULP measures, relative error, rounding of real formats (the error-budget lane), NaN,
  infinities, flushing, signed zero.
- Error that depends on the input inside a part's claim. `Accuracy.within` is a constant, and
  only the composite's pointwise modulus (H1b) varies.
- P2 routes (`SPlan`) over derived asks. Selection over derived candidates.
- Transfers between assignments (L3) along a plan. Dependency sets (L2) along a plan beyond
  `dep_fixture`, which is cited.

## 14. What would be reported

For each hypothesis: proved, refuted or not built, with the theorem names. Also the filled tables
of §5, the mutant table with its kill results, the axiom list, the registered count against 128,
and the parent checks' results. Every claim is labelled.
