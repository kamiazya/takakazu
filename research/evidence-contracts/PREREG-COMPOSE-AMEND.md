# Amendment to PREREG-COMPOSE, registered before any build

Status: registered after the independent review of `PREREG-COMPOSE.md`, and before anything is
built or run. The pre-registration is committed at 27345373 and frozen; this amendment does not
edit it. Where the two differ, this amendment wins. The review's verdict was "accept after
fixes", with 3 blocking findings (B1–B3), 9 should-fix (S1–S9) and 8 nits. Each finding is
answered below by its id. Labels are those of the pre-registration. Every prediction is still
**[hyp]**. As before, the new fixture values were worked out by hand and re-added by a throwaway
design script that is not part of the study.

Where a prediction changes, this amendment says so. Each such change is a correction made before
any build, not a refuted result.

## 1. B1: `inst_scope` and SCOPECOND

**The finding is correct.** With `f`'s condition `all`, the intersection `all ∩ cyl s2 cpu` is
`cyl s2 cpu`, which is `g`'s own set. So "strictly smaller than each part's set" is false, and
`inst_scope` as registered is false.

**SCOPECOND, restated.**

- `f`: proof, value 1 over `[0, 15]`, `cond = cyl s1 gpu`.
- `g`: proof, value 0 over `[0, 8]`, `cond = cyl s2 cpu`.
- `L = 3`, proven on `[0, 8]`.

**Predictions.**

- `cell1_SCOPECOND`: issued, proven, value 3, range `[0, 15]`, `cond = cyl s1 gpu ∩ cyl s2 cpu`.
  That is the two assignments with (s1, s2) = (G, C), with s0 free.
- `truth1_SCOPECOND`: at (G, C) the maximum error is 3 ≤ 3, so T.
- `inst_scope`: the intersection has 2 of the 8 assignments; each part's set has 4. It is
  nonempty and strictly smaller than both.
- **`Mwide` rechecked.** `pf.cond ‖ pg.cond` admits (G, G), whose error is 4 > 3, so it is still
  killed (`kill_Mwide`). The union also admits (C, G), error 1, and (C, C), error 0. Both are true
  and are stated for information only.

## 2. B2: plans defined fully

**The finding is correct.** The pre-registration did not define:

- a range on `StageSpec`;
- how the plan's issuing rule chooses the upstream image from σ;
- when a plan claim is refused.

So `cell5_issue_table`, `inst_plan` and `plan_bound_table` did not follow from the definitions.
Under the registered two-stage `issue` alone, the s2-at-cpu proof over `[0, 44]` at GGC and CGC
would be **issued** over the pullback `[0, 62]` (63 of R's 64 inputs), with value 4 + 1 = 5. The
pre-registration predicted "refused". That prediction did not follow from the rule as written. It
is corrected here by defining the plan rule, and is not a refuted result.

### 2.1 Definitions

- **A plan is a list in application order:** `p = [t₀, t₁, …, tₙ]`, and `t₀` is applied first.
  This also answers the nit on "innermost first".
- **A stage** is `StageSpec := ⟨st : Stage, m : Nat → Nat, impl : Loc → Nat → Nat,
  recs : Loc → List PRec', L : Nat, S : Rng⟩`. `PRec' := ⟨value : Nat, range : Rng, cond : Cond⟩`
  is a proof record of this stage at a location, with `sound : ∀ σ, cond σ → BoundOn (impl
  (σ.at st)) m range value`. A stage may carry several records at one location. `LipOn m S L` is
  a field.
- `M_k := m_k ∘ … ∘ m_0` is the exact intermediate, with `M_{-1} = id`.
- **The plan issuing rule `planIssue p σ X : Option Nat`**, for a required range `X`, folds over
  the stages with an accumulated bound `B`, starting at `B_{-1} = 0`. For stage `k` at location
  `l = σ.at t_k.st`:
  - A record `r ∈ t_k.recs l` is **usable** when `r.cond σ` holds, and for every `x ∈ X`,
    `ball (M_{k-1} x) B_{k-1} ⊆ r.range ∩ t_k.S`.
  - If no record is usable, the rule refuses (`none`).
  - Otherwise `B_k := min over usable r of (r.value + t_k.L * B_{k-1})`.
  - The result is `B_n`.
- **σ chooses the upstream image through the bound.** The ball around `M_{k-1} x` has radius
  `B_{k-1}`, which depends on the records chosen at the upstream stages' locations under σ.
- **The refusal condition is to cover the required range.** A plan claim is issued for `X` only
  when every `x ∈ X` passes the ball test at every stage. Unlike the two-stage `issue`, nothing is
  pulled back to a smaller range. A plan claim for `R` covers `R`, or it is not issued.
- **The two-stage `issue` keeps its pullback.** A request for a range `X` against an issued
  two-stage claim is admitted only when `X ⊆` the issued range. This is `issueFor`, defined on
  `issue` and used by the Q4 requests. No registered two-stage prediction changes.

### 2.2 LOCATION's plan as stage records

The functions are LOCATION's `f0`, `f1` and `f2`, unchanged.

| stage | m | records at gpu | records at cpu | L, S |
|---|---|---|---|---|
| s0 | id | value 0 over `[0, 63]`, `cond = cyl s0 gpu` | value 0 over `[0, 63]`, `cond = cyl s0 cpu` | 1, `[0, 63]` |
| s1 | `y ↦ 7y/10` | value 1 over `[0, 63]`, `cond = cyl s1 gpu` | value 0 over `[0, 63]`, `cond = cyl s1 cpu` | 1, `[0, 63]` |
| s2 | id | value 0 over `[0, 63]`, `cond = cyl s2 gpu` | **P44**: value 4 over `[0, 44]`; **P45**: value 5 over `[0, 45]`; both `cond = cyl s2 cpu` | 1, `[0, 63]` |

`plan_records_true` [eval] (new): every record above is true. The maxima are 0, 1, 0, 0, 4 and 5,
and s1's 7y/10 is 1-Lipschitz on `[0, 63]`.

### 2.3 Recomputed predictions

- The s1 bound at gpu is 1, so the s2 ball is `[43, 45]` at `M₁ 63 = 44`. At cpu it is `{44}`.
- **`plan_bound_table` [exh], with `recs` as in §2.2.** For (s1, s2) = (G, G), (C, G), (G, C),
  (C, C), the issued bound is 1, 0, 6, 4 at every s0.
  - (G, C): only P45 is usable, giving 5 + 1.
  - (C, C): P44 and P45 are both usable, and the minimum is 4.
  - **The values are unchanged** from the pre-registration. They now follow from the
    definitions.
- **`cell5_issue_table` [exh], with s2's cpu records restricted to P44.**
  - Issued, value 4: GCC and CCC.
  - Refused: GGC and CGC, because x = 63's ball `[43, 45]` is not inside `[0, 44]`.
  - Refused: the four assignments with s2 = gpu. P44's condition fails, and with the restricted
    record set there is no gpu record.
  - The outcome matches the pre-registration's wording, but under the rule defined here. Under
    the two-stage `issue`, the same inputs would issue at GGC and CGC (above).
- **`inst_plan` [eval], restated.** At GGC, `planIssue` uses all three stages, with per-stage
  values (0, 1, 5) and `L = 1` at each. Two of the per-stage values are nonzero. It issues 6, and
  `maxErr GGC = 4 ≤ 6`.
- **`planIssue_sound` [proof] (new).** If `planIssue p σ X = some B`, then
  `∀ x ∈ X, dist (impl_n (… (impl_0 x))) (M_n x) ≤ B`, with each `impl_k` at `σ.at t_k.st`. It is
  proved from `plan_comp_sound` and the ball test. `plan_comp_sound` keeps its statement, with
  per-stage `BoundOn` and `LipOn` premises and `planBound` now written as the fold above.
- The plan's relational form is `plan_rel_sound`. Its s1 gpu record is the relation
  `[7x/10, (7x+9)/10]`, with value 1 over `[0, 63]`. The bounds are the same, and
  `plan_allowed_table` stays 1, 0, 4, 4.

## 3. B3: declared sensitivity and the monotone path

**The finding is correct.** `SensKind` had no case for "L declared without proof", and `issue`
had no monotone path. So STEP, NONMONO, MONO, `MLdecl` and `Mendpoint` could not be expressed.

**Definitions.**

- `Sens := lip (kind : SensKind) (L : Nat) (S : Rng) | mono (kind : SensKind) (S : Rng)`.
- `SensKind := proven | declared | measured | absent`.
  - A proven `lip` carries `LipOn mg S L`. A proven `mono` carries `MonoOn mg S`.
  - A **declared** premise states `L`, or monotonicity, with no proof.
  - A **measured** premise is the largest observed ratio over sampled pairs, as registered.
- The issuing rule is `issue mf mg pf pg sn : Option DClaim`. It now takes `mf` and `mg`, and the
  undefined `sep` argument is dropped (nit; §11). Separability is never an argument. It is the
  named assumption `tool:separable`, which the issued claim carries.
- The range is `pull pf.range mf pf.value (pg.range ∩ S)` on both paths.
- The value:
  - `lip`: `pg.value + L * pf.value`, as registered.
  - `mono`: `pg.value + lmax (range.map fun x => ω mg (mf x) pf.value)`, taken over the issued
    range.
- The metric by sensitivity kind:
  - `proven`: `KD` of §5.3.
  - `measured`: `maxErrorEstimated`.
  - `declared` and `absent`: refused.

**Predictions.**

| control | sensitivity | real `issue` | mutant | truth |
|---|---|---|---|---|
| STEP | `lip declared 1 [0, 8]` | refused (`cell1_STEP`) | `MLdecl` treats declared as proven: proven, value 1 | error 100 at x = 9: killed |
| STEP, proven | `lip proven 100 [0, 8]` (`step_lip100`) | proven, value 100, range `[0, 15]` | | max error 100: T, attained |
| NONMONO | `mono declared [0, 15]`. `f` proof 2 over `[10, 11]`; `g` proof 0 (`gI = mgn`) over `[0, 15]` | refused (`cell1_NONMONO`; `MonoOn mgn [0, 15]` is false) | `Mendpoint` treats declared `mono` as proven: value 0 + ω(5, 2) = 2 over `[10, 11]` | error 95 at x = 10: killed |
| MONO | `mono proven [0, 8]`. `f` proof 1 over `[0, 15]`; `g` proof 0 over `[0, 8]` | proven, value 15, range `[0, 15]` (`mono_fixture`, `cell1_MONO`) | | max error 15: T, attained |

- New cell: `cell3_sens_declared`, refused. Under `MLdecl` it is proven, which STEP kills.
- `Mendpoint` is now one clause away from the monotone path: the `MonoOn` proof is not required.

## 4. S1: `MownLoc`

A variant control is added, so that `MownLoc` is killed by a false conclusion.

- **OWNLOC.** LOCATION's plan, with s2 at cpu replaced by `f2v y := if y = 45 then 0 else min y 40`.
  The s2 cpu record set is `{P44v}`, value 4 over `[0, 44]`. That record is true, because `f2v`
  equals `f2 .cpu` on `[0, 44]`.
- `truth5_OWNLOC` [eval] (new): at GGC the error is 44 at x = 63 (s1 gpu gives 45, and `f2v 45 = 0`
  against `model 63 = 44`). At GCC and CCC the maximum is 4.
- **`kill_MownLoc`, restated.** `MownLoc` checks s2's range against the exact image `[0, 44]`,
  whatever s1's location. It issues 4 + 1 = 5 at GGC, and that is false (44 > 5). The real
  `planIssue` refuses GGC. The original observation on `f2 .cpu` is kept inside the same theorem:
  there the mutant issues 5, which is true (4 ≤ 5), and the premise instance at y = 45 is false
  (error 5 > 4). So on the unmodified plan the mutant gives the right answer for the wrong reason,
  and is killed only on OWNLOC.

## 5. S2: §7's tier-1 criterion, restated

Tier 1 of the Q1/Q3 order now reads as follows. **Soundness of every issued claim under its
metric and under the assumptions it names.**

- A proven claim is a true upper bound at every condition in its set and every input in its
  range.
- An observed claim is the exhaustive maximum of a run of that candidate.
- An estimated claim that carries `tool:separable` (a **sep** cell) is a true upper bound at every
  condition in its set, whenever `Separable` holds.
- An estimated claim that names no assumption asserts nothing.

So a Q2 mutant drops at tier 1 because it issues a sep claim that is false while `Separable`
holds, or a claim that omits the assumption and is false:

- `Mcond` (STAGECOND), `MrunImage` (RUNCOVER) and `MsmpAsObs` (SAMPF) issue a claim that carries
  `tool:separable` and is false although `Separable` holds.
- `MsepDrop` (FUSE) issues the claim without the assumption, so it asserts the bound
  unconditionally, and FUSE makes it false.

The pre-registration's "estimated asserts nothing" did not let these mutants drop. Each was only
a counterexample to `measComp_sound_under`. This restatement is what lets them drop.

## 6. S3: every universal property with its flipping mutant, and the citation

The rule is **WEAKEST §6 (2)**, "a holding property counts only if its mutant row flips". The
pre-registration cited §6 (5), which was wrong.

| property | flipped by | control |
|---|---|---|
| `comp_sound` | `Mnaive`, `Mimage`, `MlipImage` | COMPOK, RANGE, LIPRANGE |
| `comp_sound_mono` | `Mendpoint` | NONMONO |
| `cover_of_bound`, `pull_sound` | `Mimage`, `MnaiveRange` | RANGE (`fI 15 = 8 ∉ [0, 7]`), SCOPEX |
| `no_bound_without_sensitivity` | `Mnaive`, `MLdecl` | COMPOK, STEP |
| `plan_comp_sound`, `planIssue_sound` | `Mnaive` on COMPOK read as a two-stage plan (a plan of length 2 is `comp_sound`); `MownLoc` | COMPOK, OWNLOC |
| `issuePP_sound` | `Mnaive`, `MLdecl`, `Mimage`, `MlipImage`, `MnaiveRange`, `Mwide` | the Q1 controls |
| `measComp_sound_under` | `Mcond`, `MsepDrop`, `MrunImage`, `MsmpAsObs` | §5.2 |
| `observed_never_derived` | `MobsKeep` | CANCEL |
| `kind_monotone` | **`MkindMax`** (new): `KD` returns the stronger part's metric | P∘E with ESTG (§7): proven 3, truth 4 |
| `scope_inter_sound` | `Mwide` | SCOPECOND |
| `transport_blocks_reaching` | `Mnumeric` | GREF-IN |
| `whole_ref_some_premise` | the statement without its `Separable` premise is false on WHOLE (all premises true, whole refuted); `MblameParts` rests on that statement | WHOLE |
| `rel_comp_sound`, `plan_rel_sound` | `MrelSome`, `MrelPick` | CHOICE (as a two-stage plan) |
| `chain_Transport_Blind`, `stageScope_inter` | by definition (LOCATION amendment N1) | strictness: FREF-OUT, GREF-OUT |

`lip_imp_modulus` relates two premises and is flipped by no mutant. It moves to the helpers. It is
still proved and printed, but no longer counted.

## 7. S4: the "no" cells, by name, and "mirrored"

Four part fixtures are added over COMPOK's stages (gpu, gpu), whose truth is 4.

- **SAMPF**: `f` sampled at even x, value 0 (a true lower bound).
- **SAMPG**: `g` sampled at even y in `[0, 8]`, value 0 (true: `gI .gpu` is exact at even y).
  "Mirrored" in the P∘S cell meant exactly this, and is now defined so.
- **ESTF**: an estimate for `f`, tolerance 0.
- **ESTG**: an estimate for `g`, tolerance 0.

`truth3_parts` [eval] (new): SAMPF and SAMPG are true lower bounds, and COMPOK's maximum is 4.
The proof and exhaustive parts are those of COMPOK, with value 1 each and `L = 3`.

Each "no" cell's theorem states the composed value and the truth 4:

| f \ g | sampled (SAMPG) | estimate (ESTG) |
|---|---|---|
| proof | 0 + 3·1 = 3 | 3 |
| exhaustive | 3 | 3 |
| sampled (SAMPF) | 0 | 0 |
| estimate (ESTF) | 0 | 0 |

| f \ g | proof | exhaustive |
|---|---|---|
| sampled (SAMPF) | 1 + 3·0 = 1 | 1 |
| estimate (ESTF) | 1 | 1 |

Each value is below 4, so no "no" cell is an upper bound.

`measComp_sound_under` is stated over per-stage `BoundOn` premises at the run's location. A proof
supplies such a premise at every location in its condition set, and a true exhaustive record
supplies it at its one location. So the theorem covers the mixed cells P∘O and O∘P as well as O∘O.

## 8. S5: Q4, made precise

- **About.** `PRef := ⟨part, at, b⟩` is about the part's contract when `b ≥` the part's value. All
  three rules read only refutations about a part's contract, so aboutness is common to all three.
- **Reaches.** `Reaches X r` holds when:
  - `r.part = f` and `r.at ∈ X`; or
  - `r.part = g` and `∃ x ∈ X, fI x = r.at`. This is the composite's own intermediate, at the
    request's location.
- **Transport and OverlapX**, as registered:
  - `Transport` blocks an `f` refutation with `at ∈ X`, and a `g` refutation with
    `at ∈ img_{pf.value} X`.
  - `OverlapX` blocks when `at ∈ X`, for both parts.

**The controls, completely.** Every `b = 1`.

| control | part, at | modified implementation | error at `at` | genuine | request |
|---|---|---|---|---|---|
| FREF-IN | f, 3 | `fI' 3 = 6` | 5 | yes | `[0, 15]`, 4 |
| FREF-OUT | f, 12 | `fI'' 12 = 11` (`mf 12 + 5`), else `fI .gpu` | 5 | yes | `[0, 7]`, 4: T, max 4 |
| GREF-IN | g, 5 | `gI' 5 = 25` | 10 | yes | `[10, 15]`, 4: F, error 10 at x = 10 |
| GREF-OUT | g, 6 | `gI' 6 = 28` | 10 | yes | `[0, 7]`, 4: T, max 4 |

**`transport_blocks_reaching`, restated with `f`'s bound as a premise.** If
`BoundOn fI mf X pf.value`, `r` is about its part, and `Reaches X r`, then `Transport` blocks `r`.
Without the premise the statement is false, since `pf.value` may understate `f`'s error.
FREF-IN is such a case: there `f` itself is refuted inside `X`, and `Transport` blocks it on the
`f` clause anyway.

## 9. S6: novelty against the error-budget branch, restated

The sentence "No arithmetic rule is re-derived as a result" is withdrawn. Four registered items
restate results of `research/error-budget` (#811) over `Nat`:

| here | there |
|---|---|
| `comp_sound` | `comp_budget`; its range hypotheses `hlo`/`hhi` are this study's ball condition |
| `plan_comp_sound` | generalises `comp_two` to n stages |
| `kill_Mnaive` | `comp_naive_fails`, on COMPOK |
| `kill_MlipImage` | `comp_needs_range_of_approx` |

They stay registered as the base of the record-level results, labelled "restated from #811, on
`Nat`".

**What is new:**

- the coverage of the downstream bound's own range `Y` by the pullback (`pull`, `cover_of_bound`,
  `Mimage`, `MnaiveRange`);
- the monotone modulus (`comp_sound_mono`, `Mendpoint`);
- the record layer: kinds of parts and of the sensitivity premise, condition sets, issuing,
  refutation, plans with per-stage locations, and relational stages.

## 10. S7: why whole-assignment quantification is not "location in soundness"

`issuePP_sound`, `planIssue_sound` and `plan_bound_table` quantify over the assignments σ in a
claim's condition set. Here σ only indexes a finite family of fixture implementations, and a
condition set is read from records (cylinders). This is the same way LOCATION's `Scope.Holds`
quantifies over assignments.

No theorem states what a product site computes. None changes `Realization`, `Plan` or any
soundness result of the product. None proves that a location's behaviour follows from the site.

The out-of-scope item of §0 is a soundness theorem of the product's realization or plan that
quantifies over the execution location. These theorems are statements about recorded facts over
toy semantics.

## 11. S8: FUSE no longer cites the WGSL text

`Evidentc/Target/Wgsl.lean` 325–328 allows fusion when "the result is at least as accurate".
Whether "at least as accurate" also governs reordering is not settled by the text [code: not
resolved]. A fusion that increases the error, as FUSE does, cannot rest on that passage, so the
citation is withdrawn.

FUSE is kept only as the witness that `measComp_sound_under` needs `Separable`. It makes no claim
that any toolchain violates `Separable`, and that stays [hyp]. The same holds for WHOLE's fused
`execC`.

## 12. S9: the name "derived candidate"

The term clashes with "derived candidate" in the open #850 (a candidate computed from **one**
realization). This amendment proposes **"composite candidate"** for a candidate built from
parts, and "composite claim" for its claim. The results would use these words.

No theorem name contains either word, so the count is unaffected. The choice stays the author's
(§12 of the pre-registration). "Assembled candidate" is the second proposal.

## 13. Nits

1. `issue` takes `mf` and `mg`, and `sep` is gone (§3).
2. **Exhaustive truth, written out.** A run at location `l` over `range` is true when
   `value = lmax (range.map fun x => dist (impl l x) (m x))`.
3. **H3e predicts exactly `unknown`.** `deriveAbout`'s status is `(combineStatus ps).meet
   .unknown` when `domainWithin` is false. That is `unknown` for proven or tested premises, which
   matches §8.
4. **H2b's refutation condition, corrected.** H2b is refuted if a control's composed value is not
   false at the stated point, or if the real rule issues a sep claim on it.
5. **Metric order.** `rank maxErrorProven' = 2`, `rank maxErrorObserved = 1`,
   `rank maxErrorEstimated = 0`, and a refusal is below all three. `kind_monotone` and `MobsKeep`
   use this order. The part kinds are ordered proof > exhaustive > sampled > estimate.
6. **SCOPEX's 23.** It holds at (s1 gpu) for odd x in `[9, 13]`. Even x gives 20, x = 15 gives 3,
   and with s1 at cpu the maximum is 20. `kill_MnaiveRange` states the witness x = 9, at gpu.
7. **`planBound` order.** The plan is in application order (§2.1).
8. **The encoded WHOLE.** The `cell4enc_WHOLE_*` cells check only that scheme D's `cidR`
   separates the subjects of part and whole. They do not test composition. They are reported as
   "encoded subject check".

## 14. Checks, amended

Step 3 of `compose/check.sh` pins:

- `PREREG-COMPOSE.md` against 27345373;
- this amendment against the commit that adds it, which `README-COMPOSE.md` records;
- the Lean inputs against f62a7b44, as registered.

Step 6 counts the names below. Step 7's forged statement is unchanged. COMPOK's maximum is still
4 > 2.

## 15. Registered theorem names and count: 133

**Changes against the pre-registration's 128:**

- Removed to the helpers: `lip_imp_modulus` (−1, §6).
- Added, 6 in all:
  - `plan_records_true` and `planIssue_sound` (§2);
  - `cell3_sens_declared` (§3);
  - `truth5_OWNLOC` (§4);
  - `kill_MkindMax` (§6);
  - `truth3_parts` (§7).
- Restated, with the same names: `cell1_SCOPECOND`, `truth1_SCOPECOND`, `inst_scope`,
  `kill_Mwide` (§1); `plan_bound_table`, `cell5_issue_table`, `inst_plan`, `plan_comp_sound` (§2);
  `cell1_STEP`, `cell1_NONMONO`, `cell1_MONO`, `kill_MLdecl`, `kill_Mendpoint` (§3); `kill_MownLoc`
  (§4); the 12 "no" cells of `cell3_*` (§7); `transport_blocks_reaching` (§8).

| family | names | count |
|---|---|---|
| Q1 universal | `comp_sound`, `comp_sound_mono`, `cover_of_bound`, `pull_sound`, `plan_comp_sound`, `no_bound_without_sensitivity`, `issuePP_sound` | 7 |
| Q1 fixture facts | `compok_attained`, `step_not_lip1`, `step_lip100`, `range_pull_fixture`, `scopex_pull_empty`, `mono_fixture` | 6 |
| Q1 cells | `cell1_<COMPOK, STEP, RANGE, LIPRANGE, SCOPEX, NONMONO, MONO, SCOPECOND>` | 8 |
| Q1 truths | `truth1_<the same 8>` | 8 |
| Q1 kills | `kill_Mnaive`, `kill_MLdecl`, `kill_Mimage`, `kill_MlipImage`, `kill_MnaiveRange`, `kill_Mendpoint`, `kill_Mwide` | 7 |
| Q2 universal | `measComp_sound_under` | 1 |
| Q2 counterexamples and positive | `sep_needed`, `cond_needed`, `runcover_needed`, `cancel_not_observed`, `sampled_not_bound`, `inst_measComp` | 6 |
| Q2 truths | `truth2_<FUSE, STAGECOND, RUNCOVER, CANCEL, SAMPF>` | 5 |
| Q2 kills | `kill_MsepDrop`, `kill_Mcond`, `kill_MrunImage`, `kill_Mobs`, `kill_MsmpAsObs` | 5 |
| Q3 cells | `cell3_<kf>_<kg>`, kf, kg ∈ {P, O, S, E} | 16 |
| Q3 sensitivity cells | `cell3_sens_<proven, declared, measured, absent>` | 4 |
| Q3 properties | `observed_never_derived`, `kind_monotone`, `scope_inter_sound` | 3 |
| Q3 product | `prodStatus_table`, `prod_range_intermediate`, `prod_range_pulled` | 3 |
| Q3 truths | `truth3_parts` | 1 |
| Q3 kills | `kill_MobsKeep`, `kill_MkindMax` | 2 |
| Q4 (b) cells | `cell4_<FREFIN, FREFOUT, GREFIN, GREFOUT>_<Blind, OverlapX, Transport>` | 12 |
| Q4 (b) truths | `truth4_<the 4>`, `truth4_WHOLE` | 5 |
| Q4 whole | `cell4_WHOLE_f`, `cell4_WHOLE_g`, `whole_ref_not_attributable` | 3 |
| Q4 (a) encoded subject check | `cell4enc_WHOLE_<W0, W5, W1, W2o, W2>` | 5 |
| Q4 properties | `transport_blocks_reaching`, `chain_Transport_Blind`, `whole_ref_some_premise`, `prod_part_refuted` | 4 |
| Q4 kills | `kill_MpartIgnored`, `kill_Mnumeric`, `kill_MblameParts` | 3 |
| Q5 universal | `rel_comp_sound`, `plan_rel_sound`, `stageScope_inter`, `planIssue_sound` | 4 |
| Q5 fixture facts | `plan_records_true`, `plan_bound_table`, `plan_allowed_table`, `plan_loose_GC`, `range_depends_upstream`, `cell5_issue_table`, `choice_fixture` | 7 |
| Q5 truths | `truth5_CHOICE`, `truth5_OWNLOC` | 2 |
| Q5 kills | `kill_MownLoc`, `kill_MrelSome`, `kill_MrelPick` | 3 |
| vacuity | `inst_plan`, `inst_transport`, `inst_scope` | 3 |

Totals:

- Q1: 7 + 6 + 8 + 8 + 7 = 36
- Q2: 1 + 6 + 5 + 5 = 17
- Q3: 16 + 4 + 3 + 3 + 1 + 2 = 29
- Q4: 12 + 5 + 3 + 5 + 4 + 3 = 32
- Q5: 4 + 7 + 2 + 3 = 16
- vacuity: 3

**Total: 36 + 17 + 29 + 32 + 16 + 3 = 133.** There are 20 mutants (19 + `MkindMax`), each with
one `kill_` theorem. A missing or extra registered name is a reported deviation.

**The decision orders are unchanged except for §5** (tier 1 restated). The predicted picks
stand:

- Q1/Q3: the registered `issue` with `KD` and the plan rule of §2.
- Q4: `Transport` against `Blind`, left to the author's reading at tier 3.

## Re-review response (registered before any build)

The re-review found no blocking item. Four corrections and one nit:

- **cell5_issue_table (B2 follow-up).** The prediction "refused" holds only when s2's whole record set
  is `{P44}`. "s2's cpu records restricted to P44" would leave s2's gpu records, and the four
  assignments with s2 = gpu would issue (1 at GGG/CGG, 0 at GCG/CCG). The fixture is registered as
  s2's record set = `{P44}`; nothing else changes.
- **MsepDrop (S2 follow-up).** A claim built from run parts that does not name `tool:separable` is
  read as an unconditional upper-bound claim, not as an estimate asserting nothing. Under this
  reading MsepDrop's output is a false unconditional bound on KD and is killed at tier 1.
- **kind_monotone vs MkindMax (S3 follow-up).** MkindMax is monotone in each argument and so does not
  flip `kind_monotone`. The property it flips is registered in its place as `kind_no_promotion`: a
  composite's kind is never stronger than its weakest part's. `kind_monotone` stays, as a helper.
  The registered count is unchanged.
- **H2b's falsification condition.** It reads: H2b is refuted if the rule as built issues a
  separable claim whose assumption holds, with the failing point inside its condition set and range.
  STAGECOND, FUSE and RUNCOVER issue no such claim by design.
- **Nit.** `plan_records_true` lists seven maxima: 0, 0, 1, 0, 0, 4, 5.

The registered count stays 133 (Q1 36, Q2 17, Q3 29, Q4 32, Q5 16, vacuity 3), with 20 mutants.
This amendment is pinned at the commit that adds this section.
