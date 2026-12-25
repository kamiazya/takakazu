# Staging the mandatory conditions of a request

Status: design note for `docs/assurance-policy.md` (One assurance policy from candidate to generated code)
(design (C) of [A selection that allows assumptions can choose a plan that `Plan.check` refuses](https://github.com/kamiazya/takakazu/issues/849)).
Not built. Every reference below is to the implementation of stage 2 used by the trial,
`T` = `f6dfa9c` (files under `Evidentc/Realization/` unless a path is given), or to `main` at
`e810e5f` where marked. Line numbers are those of `git show f6dfa9c:<path>`.

## 1. The stages

A condition that a request makes mandatory is checked at the earliest stage at which its
answer is known, and only there:

| Stage | What exists | Entry today |
| --- | --- | --- |
| offer | a realization, its lowering and its fit decision, as terms | `Offer` (`Offer.lean:111`), `FitDecision` (`Offer.lean:104`) |
| selection | the derived candidates and their static values | `Offer.selectUnder` (`Feasible.lean:631`) |
| plan | the generated function as a syntax tree and its printed text | `Plan.checkUnder` (`Plan.lean:482`), `Plan.check` (`Plan.lean:501`) |
| generation | the plan's result handed out with what it rests on | `Offer.generateUnder` (`Feasible.lean:645`), `Plan.toRustUnder?` / `toWgslUnder?` (`Plan.lean:754`, `:766`) |
| build | the printed text compiled by a target toolchain | none in the library |
| run / measurement | the built artifact executed on inputs, on some machine | none in the library |

"Plan (before generation)" in what follows is the plan check: `Plan.checkUnder` both prints the
function (`Plan.code?`) and judges the claims, so the text is known at plan time, but nothing
has been compiled or run.

## 2. The conditions and where each is checked

"none" means no check exists at that stage at T. "type" means the condition is a proof that a
value cannot be built without, so it is checked by the kernel when the value is written.

| Condition | Offer | Selection | Plan | Generation | Build | Run |
| --- | --- | --- | --- | --- | --- | --- |
| Evidence level of the own claim (`Request.evidence`, `Plan.lean:233`; `Policy.evidence`, `:398`) | — | own requirement built by `Offer.feasibleCandidate` (`Feasible.lean:74`–`81`, via `Offer.toCandidate`, `Offer.lean:200`); judged by `Assurance.checkAllowing` in `selectRecordWith` (`Select.lean:797`–`811`, verdict `allowingVerdict` `:715`), excluded by `assuranceExclusions` (`Select.lean:596`) | `Plan.claimRequirement` (`Plan.lean:368`–`374`) in `Plan.policyRequirements` (`:441`), judged at `Plan.lean:490` | not re-judged; `generateUnder` calls `checkUnder` once (`Feasible.lean:656`) | none | none |
| Further assurance (`Request.further`, `Plan.lean:235`; `AllowingFurther`, `:389`) | — | appended to `own` at `Feasible.lean:79`; lists by `Policy.allowOwn` (`Feasible.lean:610`) | `Plan.policyRequirements` (`Plan.lean:443`), judged at `:490` | as above | none | none |
| Own requirements of a candidate (`Candidate.own`, `Select.lean:516`) | — | asked strictly by every selection entry; on the policy path they are the plan's requirements (`Offer.feasibleCandidate_spec`, `Feasible.lean:179`–`188`) | the same requirements (`Offer.ownRequirement_eq`, `Offer.lean:215`) | as above | none | none |
| Allowed assumptions, per requirement (`Policy.ownAllowed`, `AllowingFurther.allowed`) | — | `Policy.allowOwn` (`Feasible.lean:610`–`614`), judged by `checkAllowing` (`std/Evident/Verification/Assurance.lean:4391`) | `Plan.policyRequirements` (`Plan.lean:441`–`444`) and `checkAllowing`; text-free test `Plan.admitsUnder` (`Plan.lean:685`) | recorded in `Generated.adopted` (`Plan.lean:466`) | none | none |
| … that an allowed assumption holds, on the requirement's subject and range | — | none | none | none (recorded as adopted, never judged) | none | none (left to the stricter check of #816; not staged here, section 3.4) |
| Quality hard constraints (`Quality.Requirement.hard`, `std/Evident/Computation/Quality.lean:101`) | — | `hardExclusions` (`Select.lean:587`–`591`) in `exclusions` (`:603`–`609`), on `Offer.values` (`Offer.lean:182`) | none | none | none | none |
| Accuracy and fit (`Need.accuracy`, `Fit`, `std/Evident/Computation/Realization.lean:142`–`160`) | type: `FitDecision.fits` carries `Fit` (`Offer.lean:104`–`106`); decided by whoever offers | an `unfit` offer gives no candidate (`Offer.code?`, `Offer.lean:175`); `maxError` is a ranking value (`Offer.lean:182`) | type: `Plan` carries `Fit` (`Plan.lean:240`–`245`); the generated tree meets the need (`Plan.toRust?_meets`, `Plan.lean:860`; strict entries only) | `generateUnder` matches the fit (`Feasible.lean:654`) | none | none: that the printed text means the tree's value in the target language is not proved (`Plan.lean:147`–`149`) |
| Site of the need (`Need.sites`) | type: `Fit.site` | as above | type | — | none | none |
| Site available (`available : List Site`) | — | `Feasible.lean:78` | `Plan.lean:483` (`siteUnavailable`) | via `checkUnder` | none | none |
| Lowering (name, checked program, printer) | type: `Lowering.agrees` (`Plan.lean:303`–`313`) | `Offer.code?` → `Plan.code?` | `Plan.code?` (`Plan.lean:345`–`362`), called at `:485` | via `checkUnder` | none | none |
| Target capability other than the site | — | none ("The product has no model of capabilities other than the site", `Feasible.lean:18`–`19`) | none | none | none | none |
| Dependency policy (which crates, packages or glue the generated code may use) | — | none | none | none | none | none. On `main`, the generation request states no dependencies between generated items (`Evidentc/GenerationRequest.lean:49` at `e810e5f`) |
| Execution-level evidence (measured latency, agreement of two targets bit for bit, a GPU run) | — | none as a check. It can enter only as a claim (status `tested`) about a subject, read by `checkAllowing` like any claim | as at selection: read only if such a claim is already in the list and is about the same printed text | none | none | none |

Two observations:

- Every row that is checked at all is decided at offer, selection or plan time (the fit also by a
  match at generation, `Feasible.lean:654`), and every assurance
  row is decided by the one judgement, `Assurance.checkAllowing`, on the one requirement list
  `Plan.policyRequirements pol`. Nothing is checked at build or run time by the library.
- Execution-level evidence is circular at plan time: its subject is the printed text, which
  `Plan.checkUnder` computes, and a measurement needs that text compiled and run. A claim about
  the text can only be issued after the text exists, so it is either brought back to a later
  plan check (the same text is printed again for the same plan, name and lowering), or the
  condition stays open at generation. Today nothing records that it is open.

## 3. Conditions that can only be checked later

`Plan.check` stays the strict default entry: same signature, same result type `Code`, same
meaning, every list empty. `Policy` keeps its fields at T. No entry that exists at T, strict or
under a policy, changes its signature or its meaning, and no theorem at T changes its statement.
Build and run conditions are carried by a separate value that only the staged entries take.

### 3.1 What is never deferred

A condition decidable at the offer, selection or plan stage is decided there and is never an
obligation: the assurance rows of section 2, the site, the lowering, the name, and hard
constraints on static values. An entry that defers a condition decidable earlier is a design
error, not an option.

### 3.2 The mandate and the open obligations

```lean
/-- A mandatory condition that no step up to generation can decide. It is judged only by the
assurance model, on a requirement about the generated text. -/
structure Obligation where
  /-- The id of the claim that must hold, for example `scale.latency.p99`. -/
  claim : String
  /-- The level the claim must reach. -/
  level : Level
  /-- What the claim must be about: the generated text alone, or the text over the function's
  input range (`Lowering.range` of the bounds). Nothing else is written: the subject and the
  range are computed when the obligation is opened. -/
  about : Obligation.About
  /-- The assumptions a claim read for it may carry. Empty unless written, as in `Policy`. -/
  allowed : List String := []
  /-- Where its claim is expected to come from (`build` or `run`). Printed only; no judgement
  and no theorem reads it. -/
  stage : Stage

/-- **Everything mandatory for a staged use, as one value.** The policy, unchanged, and the
obligations. Only the staged entries take it; every other entry takes a `Policy` or a `Request`
and never sees an obligation. -/
structure Mandate where
  policy : Policy
  obligations : List Obligation := []

/-- What the staged plan check hands out: the result of `Plan.checkUnder m.policy`, and each
obligation as asked of the claims, about the generated text. -/
structure Staged where
  generated : Generated
  asked : List Assurance.AllowingRequirement

/-- **The open obligations, under a claim list.** A function of the claims, not a stored state:
the same judgement as at plan time, on the obligations only. -/
def Staged.openUnder (cs : List Assurance.Claim) (s : Staged) : List Assurance.AllowingRequirement :=
  Assurance.checkAllowing cs s.asked

/-- The result as complete, under a claim list: `.ok` exactly when nothing is open. -/
def Staged.complete? (cs : List Assurance.Claim) (s : Staged) :
    Except (List Assurance.AllowingRequirement) Generated :=
  match s.openUnder cs with
  | [] => .ok s.generated
  | rs => .error rs
```

- **Opening.** `Plan.checkStaged (m : Mandate) …` is `Plan.checkUnder m.policy …`, and on success
  builds `asked` from `m.obligations`: requirement id `claim`, level `level.toStatus`, subject
  `subject p.chosen.site g.code.print`, range `some (l.range b.intervals)` when
  `about = .textOverInputs` and `none` when `about = .text`, allowed list `allowed`. On refusal
  it returns the refusals of `checkUnder` unchanged. `Offer.generateStaged (m : Mandate)` is
  `Offer.selectUnder m.policy` followed by `Plan.checkStaged m` on the chosen offer: the
  selection is given `m.policy` and nothing else.
- **No stored discharge.** Whether an obligation is open is computed from the claim list that is
  passed when the result is read, every time. A later list that refutes the same text, or no
  longer holds the claim that met it, makes it open again. Results judged under different
  claim lists are not merged. A history of readings may be printed as an output and is never
  read back.
- **Who issues the claims.** The claims for a build or run obligation are issued by whoever
  builds or runs the text, about that text. How and in which format is out of scope here, as in
  the design.
- **Reading.** The only way to read a `Staged` as complete is `Staged.complete? cs`.
  `Staged.conditional` returns the code with `openUnder cs` beside it, and says so by its name.
  No staged entry returns `Code` or `Generated` alone.
- **Printing.** A record printed by a staged entry always writes the key `open`, an empty list
  included, together with the claim list it was judged under (or its hash). A staged record
  without the key is read as "not known" and refused. Records of the non-staged entries keep
  their format: the rule applies to the staged format only, from its first version on.

**Premise, beside the issuing of claims.** The subject of an obligation is the printed text and
nothing else. A claim made with another toolchain, on another machine, or under a different
load is read for it. The obligation's id has to name the environment (for example
`scale.latency.p99.lavapipe`), or the issuer's contract has to bind it. The design binds
neither.

### 3.3 What must be provable

- `Staged.complete?_ok_iff : s.complete? cs = .ok g ↔ Assurance.checkAllowing cs s.asked = [] ∧
  g = s.generated`, and with `Assurance.checkAllowing_eq_nil_iff`: complete exactly when every
  asked obligation is `SatisfiedAllowing` under `cs`.
- Reopening: for every requirement `r` of `s.asked` and every claim list in which a claim that `r`
  reads refutes it, `r ∈ s.openUnder cs`. This follows from `Plan.checkUnder_not_refuted`'s
  argument (`Further.asks_guarantee`), since `level` is an `Evidentc.Level`.
- `Plan.checkStaged_asked : Plan.checkStaged m … = .ok s → s.asked = m.obligations.map
  (Obligation.open p l b s.generated.code)`, where `Obligation.open` is the opening of section 3.2
  (id `claim`, level `level.toStatus`, subject `subject p.chosen.site code.print`, range by
  `about`, list `allowed`). Every obligation of the mandate is asked, in its order, and nothing
  else is.
- `Plan.checkStaged_generated : (Plan.checkStaged m …).map (·.generated) = Plan.checkUnder
  m.policy …`. Opening obligations changes nothing that the plan check decides.
- `Plan.checkStaged_nil : m.obligations = [] → ∀ cs s, Plan.checkStaged m … = .ok s →
  s.complete? cs = .ok s.generated`. With `m.policy = req.strict` this is the strict case.
- `Offer.generateStaged_select : (Offer.generateStaged m …).map (·.1) = …` the selection of
  `Offer.selectUnder m.policy`. It holds by definition, because the selection is given
  `m.policy` only. So obligations cannot change a selection (property (viii)).
- No theorem at T changes. `Policy.eq_strict_of_Strict` and `Offer.selectUnder_profile` keep their
  statements, because `Policy` is unchanged.

### 3.4 Conditions of section 2 and their place in this scheme

| Condition | Where it is decided under this scheme |
| --- | --- |
| evidence level, further assurance, own requirements, allowed lists, site, lowering | plan (unchanged); never an obligation |
| hard constraints on static values | selection; kept true after it by a theorem, with `q` recorded (section 4) |
| that an allowed assumption holds | not staged here: left to the separate stricter-check work (#816); recorded only as adopted in `Generated.adopted` |
| printer faithfulness, target capability, dependency policy | build obligations (a validator or compiler run on the text issues the claim) |
| measured latency, agreement of targets, GPU run | run obligations |

A measured value is a ranking input (`Quality` value) only when it was measured before the
selection, on the same text. Otherwise it is a run obligation and does not enter the selection.

Why "an allowed assumption holds" is not an obligation here, beyond the decision to leave it to
#816: an obligation's subject is the generated text, while a record of an assumption `h` is about
whatever `h` is about. `reads` compares the id and the subject only
(`std/Evident/Verification/Assurance.lean:1677`–`1678`). Such a record would never be read, and
the obligation would stay open for the wrong reason.

## 4. Hard constraints after selection

**Where they are checked today.**

- Selection: `hardExclusions` (`Select.lean:587`–`591`), step 1 of `exclusions`
  (`Select.lean:603`–`609`), applied to the survivors in `selectSorted` (`Select.lean:666`–`676`),
  reached on the policy path through `selectRecordWith` (`Select.lean:797`). The values are
  `Offer.values` (`Offer.lean:182`–`186`), copied into the candidate
  (`Offer.feasibleCandidate_spec`: `c.values = o.values`, `Feasible.lean:187`).
- Plan: none. `Plan.checkUnder` takes no `Quality.Requirement`.
- Generation: none. `Offer.generateUnder` passes `q` only to `selectUnder`, and neither
  `Offer.PolicySelected` (`Feasible.lean:616`, which keeps `tieRule` only) nor `Generated` records `q`.

**What is proved.** On the strict path, `Offer.selectFeasible_ok` (`Feasible.lean:385`–`397`)
states `exclusions q (c.facts p) = []` for the chosen candidate, and `selectWith_chosen_meets`
(`Select.lean:1706`) states `∀ b ∈ q.hard, (c.facts p).Meets b`. On the policy path nothing
states it: `selectRecordWith_decided` (`Select.lean:2937`) keeps only the assurance verdict, and
neither `Offer.selectUnder_check` (`Feasible.lean:774`), nor the private `Offer.selectUnder_spec`
(`Feasible.lean:701`), nor `Offer.generateUnder_adopted` (`Feasible.lean:870`) mentions `q.hard`.
The trial did not test them either: its fixture's `accuracyFirst` has `hard := []`
(`OfferExamples.lean:91`–`92` at T).

**The minimum.** The values are a function of the offer (`Offer.values`), and generation uses
the same offer, so they cannot change between selection and generation. What is missing is the
statement and the record, not a second check:

1. Strengthen `selectRecordWith_decided` with `exclusions q facts = []` for the decided
   candidate. For a decision `chosen`, the private `select_chosen_meets` (`Select.lean:1412`)
   already gives it for `select`. A decision `tieBroken` needs its own lemma, from the private
   `select_tieBroken` (`Select.lean:1450`), as `selectWith_tieBroken` (`Select.lean:1719`) does on
   the strict path.
2. Add `Offer.selectUnder_hard (h : Offer.selectUnder pol q … = .ok s) : ∀ b ∈ q.hard,
   (Selection.Facts.mk s.offer.chosen.name s.offer.values .met).Meets b`. Written with
   `Facts.Meets` (`Select.lean:449`–`450`), so it uses the one meaning of a bound. Carry it to the
   `s` that `Offer.generateUnder` returns.
3. `Offer.PolicySelected` records the whole quality requirement: a field `quality :
   Quality.Requirement`, set by `Offer.selectUnder` to the `q` it was given, with the theorem
   `Offer.selectUnder_quality (h : … = .ok s) : s.quality = q` beside `Offer.selectUnder_policy`.
   It is a record of preferences. No assurance function reads it, so the assurance check is not
   duplicated. The field changes the result type of `Offer.selectUnder` and
   `Offer.generateUnder`, both of which return `Offer.PolicySelected`. These entries, the
   structure and their theorems are new at T (stage 2), so no statement of the B0 scope of P1b
   changes. The theorems at T that build or destructure a `PolicySelected` (`selectUnder_spec`,
   `selectUnder_check`, `selectUnder_profile`, `generateUnder_adopted`) have to be re-proved,
   with their statements unchanged.

This keeps one test (`hardExclusions`, by `Bound.admits`) and adds no runtime check. A hard
constraint on a value that is not static is not a hard constraint of the selection
(section 3.4).

## 5. The eight properties and what the trial established

**Source.** The eight properties (i) to (viii) are those named in the request for this note on
the research pull request #856. They map to the design's P1 to P6 (`docs/assurance-policy.md`,
section 7) as follows:

| Property | Design |
| --- | --- |
| (i) | P1 |
| (ii) | P2 |
| (iii) | P3 |
| (iv) | P3 (premise: derived candidates) and section 4.5 (`Policy.shaped`) |
| (v) | P5 |
| (vi) | P6 |
| (vii) | P4 |
| (viii) | no P. It is sections 4.5 and 6 (diagnostic fields of `AllowingRecord`) and stage 1's "diagnostic" reading of `selectWithAllowing` (section 5) |

Kinds:

- **proof**: a theorem at T. The trial's axiom report found no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`. Only the author has reviewed what the theorems state.
- **definition**: holds by `rfl`.
- **grid**: no failing cell on the 637,632-cell grid and the 1,000-cell subset, for the product
  and the zero copy, in run 3 (supplementary).
- **detection**: a mutant aimed at the check was caught by it.

The registered verdict of the trial is incomplete, and nothing was refuted. Every grid row below
is from the supplementary run 3 and changes no registered row.

| Property | Proof or definition at T | Grid | Detection power shown | Status |
| --- | --- | --- | --- | --- |
| (i) empty policy ≡ strict check | definition: `Plan.check` is the strict case (`Plan.lean:501`). Proof: `Plan.check_eq` (`:509`); `AssurancePolicyTrial.Plan.checkUnder_strict` (trial package, `Theorems.lean:19`, against `PlanV0`); `Plan.checkUnder_strict_adopted` (`Plan.lean:1007`); `Policy.eq_strict_of_Strict` (`:427`); `selectWith_eq` (`Select.lean:2868`); `Offer.selectUnder_strict` (`Feasible.lean:806`) | P1d (i), (ii) | M12 caught by P1d (i); P1d (ii) never failed for any path | established at plan time; at selection only for the offer and the refusal |
| (ii) unallowed assumptions excluded | `Plan.checkUnder_adopted_allowed` (`Plan.lean:1024`), `Plan.checkUnder_own_adopted` (`:1036`), `Plan.checkUnder_evidence` (`:1083`) | P2b | not shown: M1's P2 not observed, M2 and M4 not elaborated; no recorded failure is "an adopted name outside its requirement's list" | established by proof; the grid check has no shown power |
| (iii) shared assurance conditions preserved from selection to plan | `Offer.selectUnder_check` (`Feasible.lean:774`), `Offer.feasibleCandidate_no_unmetAssurance` (`:788`), private `Offer.feasibleCandidate_allowOwn` (`:672`) | P3b | M3, M13, M14 caught on P3 | established, under premises |
| (iv) candidate-specific requirements preserved | `Offer.feasibleCandidate_spec` (`Feasible.lean:179`, `c.own = Plan.requirements …`), `Offer.ownRequirement_eq` (`Offer.lean:215`), private `Offer.feasibleCandidate_allowOwn` | P0, P3b | M9, M14 caught (both remove or reshape own or further requirements) | established for derived candidates |
| (v) evidence subject and input range preserved | `Plan.checkUnder_evidence` (`Plan.lean:1083`), `Plan.checkUnder_foreign` (`:1116`), `Offer.toCandidate_subject` (`Offer.lean:255`) | P5b | not shown by the mutants aimed at it: M10 and M11 not elaborated; P5 failed on M9 (not predicted) | established by proof; grid power only incidental |
| (vi) refutation or missing evidence never success | `Plan.checkUnder_not_refuted` (`Plan.lean:1131`), `Plan.checkUnder_no_claim` (`:1148`, own requirement only), `Plan.checkUnder_adopted_allowed` (`:1024`, second conjunct: every requirement, further ones included, is `SatisfiedAllowing`, which needs a claim it reads), `Plan.checkUnder_level` (`:1159`), `Further.asks_guarantee` (`:205`) | P6b | M8, M9 caught on P6 | established, under premises |
| (vii) adopted assumptions not lost from the generated result | `Offer.generateUnder_adopted` (`Feasible.lean:870`), `Plan.toRustUnder?_adopted` (`Plan.lean:1052`), `Plan.toWgslUnder?_adopted` (`:1067`) | P4b | M5, M7 caught on P4; M6's P4 shown only on the subset; M13's P4 not observed | established up to `Generated`; not beyond it |
| (viii) adding diagnostics does not change the selection | definition: `selectWithAllowingWith_record` (`Select.lean:2882`, `rfl`). The diagnostic fields `refusals` and `adopted` are computed beside `selectRecordWith`, and the record is that function | none | none | holds by definition for the fields of `AllowingRecord`; not covered by any prediction |

### Premises and counterexamples, where a property does not hold as stated

- **(i).** Holds as stated at plan time. At selection, `Offer.selectUnder_strict` compares
  `.map (·.offer)`: the offer and, through `Except.map`, the refusing decision. It does not state
  that the records are equal (they have different types: `Record` and `AllowingRecord`), or that
  the tie rule is the same. At generation there is no single theorem that
  `Offer.generateUnder req.strict` is `Offer.selectFeasible req … []` followed by `Plan.check`. It
  follows from `Offer.selectUnder_strict`, the definition of `Plan.check` and
  `Plan.checkUnder_strict_adopted`, but it is not stated. The accuracy theorems
  (`Plan.toRust?_meets`, `Plan.lean:860`) exist for the strict entries only. No `…Under?_meets` is
  stated, although `Plan.code?` does not read the policy.
- **(ii).** Holds relative to `Claim.carried`. Minimal counterexample (limit L2 of the trial): a
  `proven` claim with `assumptions := []` whose premise rests on `h`, accepted under the empty
  policy with nothing adopted. Premise: every claim's assumption list is complete, recursively.
- **(iii).** Holds when one policy, one claim list, one name, one set of bounds and one list of
  sites are used, and the candidates are those of `Offer.feasibleCandidate pol.request`. Minimal
  counterexamples:
  - the hand composition of #849 (limit L3): `selectWithAllowing` with `reviewModel` allowed in a
    caller profile, then the strict `Plan.check`, so the offer is chosen and then refused;
  - the silent case (mutant M13);
  - a claim list that differs between the steps (#843).
- **(iv).** Holds for derived candidates. For a hand-written candidate whose `own` does not have
  the shape of the plan's requirements, `Policy.allowOwn` falls back to empty lists
  (`Feasible.lean:613`), and an own requirement that the plan does not have is asked at selection
  only. Premise: the candidates on the policy path are derived. `Offer.selectUnder` builds them
  itself, so this holds by construction there.
- **(v).** Holds for the realization's own claim. It does not hold for:
  - the id, which is a convention (limit L5, the impostor of `OfferExamples`; premise: the issuer
    binds the id to the realization);
  - the range over which an allowed assumption holds (limit L5; premise: the caller's contract or
    the stricter check of #816);
  - further requirements, which are not bound to the code (out of scope).
- **(vi).** Holds for the mandatory levels, which are `Evidentc.Level`. It does not hold for:
  - a deleted refuted record (`Requirement.satisfied_of_refutation_deleted`; premise: complete
    claims or an inventory, `checkAllowingComplete`);
  - an allowed name with no record, or with a refuted record (limit L6; premise: the caller's
    contract or the stricter check of #816).

  A refuted claim over a disjoint range does not apply and is not a counterexample.
- **(vii).** Holds up to `Generated`. The converse of the conjunct "nothing adopted ⇒ the plain
  check is met" does not hold (limit L4): `D(proven, [h], direct, half)` beside
  `D(proven, [], direct, full)`, under `ownAllowed = [h]`, gives adopted own `[h]` while the plain
  check is met. Beyond `Generated`, the property depends on the printed form (section 6 of the
  design). The strict entries return `Code` only. They lose nothing, because nothing is adopted
  there.
- **(viii).** For the diagnostic fields, it holds by definition. One reading needs a
  clarification rather than a counterexample: "a diagnostic requirement may be passed to the
  selection to see what it would refuse". Any added mandatory requirement can change a selection,
  so a diagnostic must not be passed as one. Exact term, on the trial fixture (E11's policy
  `pol = P(proven, [], fur [r])` and claims `cs = base ++ [D(proven, [], direct, full),
  R(proven, [r])]`, offers `os = [splitOffer, fixedOffer, directOffer]`):

  ```lean
  -- in `Feasible.lean`, where the private `Policy.allowOwn` is visible. A sketch: `cs` and
  -- `os` stand for the fixture's lists, and the term has not been elaborated.
  #guard (selectWithAllowingWith (Policy.allowOwn pol) [] accuracyFirst
      (Offer.feasibleCandidates pol.request boundsBoth cs [.rust, .wgsl] "scale" os)).record.decision
    == .chosen "direct" (some Metrics.divisions)
  #guard (selectWithAllowingWith (Policy.allowOwn pol)
      [{ toRequirement := reviewedAbout.requirement, allowed := [] }] accuracyFirst
      (Offer.feasibleCandidates pol.request boundsBoth cs [.rust, .wgsl] "scale" os)).record.decision
    == .refused
  ```

  The added entry has the subject `review`, so `retargetAllowing` leaves it unchanged
  (`Select.lean:697`–`699`). It reads `R(proven, [r])`, which carries `r`, and its list `[]`
  does not allow `r`. The public `selectWithAllowing` (own lists empty) already refuses E11 on the
  own copy of `reviewedAbout`, so the term uses `Policy.allowOwn`. Premise: a diagnostic is
  computed from the record, the candidates, the claims and the policy, and is never passed as a
  requirement. `Offer.selectUnder` has no caller-profile parameter, so the premise holds by its
  signature on the policy path. The public `selectWithAllowingWith` takes any profile, so off that
  path it does not. Obligations (section 3) fall under the same premise: the selection is given
  `m.policy` only.

## 6. Decisions taken

1. **One mandatory value, as a wrapper.** `Mandate { policy; obligations }` is taken only by the
   staged entries. `Policy`'s fields are unchanged, and no theorem at T becomes false. The
   non-staged entries never see obligations (section 3.2).
2. **`Offer.PolicySelected` records the whole `q`**, with `Offer.selectUnder_quality : s.quality
   = q` (section 4, item 3).
3. **No "an allowed assumption holds" obligation here.** It is left to the separate stricter-check
   work (#816) (section 3.4).

## 7. Changes after review

An independent review asked for these changes before the note is used.

- A1, A2: build and run obligations moved out of `Policy` into `Mandate`, which only the staged
  entries take. The note no longer claims that a selection "does not take" obligations because
  of `Policy`. It now holds because the selection is given `m.policy` only. Section 3.3 lists
  that no theorem at T changes.
- A3: the three decisions are recorded (section 6). The opt-in obligation is removed from 3.4,
  from the premises of (vi) and from the questions, and the reason against it is stated (3.4).
  `PolicySelected.quality` and its theorem are added (section 4).
- A4: the stored `discharged` state is dropped. `open` is the function `Staged.openUnder cs`, so a
  later refutation reopens an obligation, and results from different claim lists are not merged.
- A5: the (viii) case is stated as an exact term, with `Policy.allowOwn`, and called a
  clarification of a reading. The source of the eight properties and their map to P1–P6 are
  given.
- A6:
  - (vi) cites `checkUnder_adopted_allowed` for further requirements;
  - "offer, selection or plan time";
  - a separate lemma for `tieBroken`;
  - `Obligation.about` replaces the convention on the subject and range;
  - the toolchain and machine premise is stated;
  - `stage` is printed only.
- A7: citations corrected (`Feasible.lean:18`–`19`, `Plan.lean:233` and `:235`, `Plan.lean:398`).
  `selectWithAllowingWith_record` is listed as a definition.
- A8: the key `open` is required in the staged record format only.
- Re-review R-A1: `Plan.checkStaged_asked` is added to section 3.3. It states that `asked` is
  exactly the opening of each obligation of the mandate.
- Re-review R-A2: section 4 states that the field `quality` changes the result type of
  `Offer.selectUnder` and `Offer.generateUnder`, and names the stage-2 theorems that have to be
  re-proved.
