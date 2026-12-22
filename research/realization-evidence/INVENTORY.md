# Realization and assurance: inventory of the existing types, proofs and evidence

Research record, deliverable 1 of the theme "separate a mathematical realization from the
evidence available about it". Read-only inventory; no product file was changed.

- Product: `main` at `e810e5f` (branch
  `research/realization-evidence`). Every `file:line` without a prefix is at `e810e5f`.
- Drafts read (not modified): #816 `feat/strict-check` at `218ff30`; #856
  `claude/assurance-policy-design` at `1759daf`; the integration branch of #848
  `claude/integration-828-829-834` at `04d801f` (the only place `Offer` / `Feasible` exist).
- Labels: **[code]** read from source; **[proof]** a Lean theorem that exists at the cited
  place (its existence and statement were read, nothing was re-checked here); **[hyp]** a design
  hypothesis or inference of this inventory. **Product** = merged `main`; **Draft** = an open
  PR branch; **research** = `experiments/`, `tests/` fixtures or research directories.
- Pre-registration: this deliverable runs no experiment. No `lake build` or `lake env lean`
  was run; every statement is from reading source and issues. Statements that would need a run
  to confirm are marked [hyp].

## 0. Summary of the findings that shape the design

1. [code] `Evident.Computation.Realization` is a structure with a **mandatory proof field**
   `realizes : Realizes m I.readIn I.readOut domain accuracy impl`
   (`std/Evident/Computation/Realization.lean:139`). A candidate without that proof cannot be
   a value of the type, so it can never be `Plan.chosen`, have a `Lowering`, or (on the Draft)
   be an `Offer`. The exclusion is by type, before any assurance check.
2. [code] The model of a `Realization` is `m : α → Nat` and `Interface.readOut : σ → Nat`
   (`Realization.lean:59-60,100,115`). Accuracy is `exact` or an absolute natural tolerance
   `within t` (`:70-82`). A real-valued "true value" (e^x) cannot be the model; an f32
   realization can only be stated against a Nat-encoded, hence representable, model value: the
   rounded-reference case by construction.
3. [code] The level of evidence is decided in exactly one function family,
   `Evident.Verification.Assurance.check` / `checkAllowing` (`Assurance.lean:2681,4391`).
   `Plan.check` (`Plan.lean:386`) and `Selection.Candidate.facts` (`Select.lean:497`) call
   `check`; `Evidentc.requirementMetOver` (`Claim.lean:1209`) calls the allowing form.
   `Plan.admits` (`Plan.lean:545`) restates part of it and is tied back by `Plan.check_admits`
   (`:554`). A second, independent assurance scale exists in `Evidentc.Backend.Capability`
   (`Assurance` = none < assumed < tested < proven, a **total** order, `Capability.lean:144-157`),
   which disagrees with the Status lattice (tested and assumed incomparable,
   `Assurance.lean:552,586`).
4. [code] `Plan.check` already accepts `tested` evidence (`Request.evidence : Level`,
   `Plan.lean:229-233`; `Negative.lean:761` evaluates `checkSmall [directAt .tested] askTested`
   as passing). But the theorem that the generated code meets the need
   (`Plan.toRust?_meets`, `Plan.lean:661`) is proven from `p.chosen.realizes` through
   `Fit.meets` (`Realization.lean:167-171`), not from the claim. So today a `tested` request is
   a gate on top of a proof, never a substitute for it.
5. [code] Selection (`Select.lean`) on `main` does **not** import `Realization`: a
   `Selection.Candidate` is plain data (name, subject, values, claims; `Select.lean:468-482`). A
   tested-only candidate is admitted by selection when the profile asks `tested`, and excluded
   when it asks `proven` (`SelectControls.tested_never_chosen`, `SelectControls.lean:186`). No
   product path goes from a selection to a plan (#843, #849); on the Draft `04d801f` the bridge
   `Offer` holds a `Realization` and so re-imposes the proof.
6. [code] Metric values carry no provenance. `Select.Example.maxError` is documented as "A
   proved bound of the error" (`Select.lean:1872-1873`) but is a hand-written `Nat`; on the
   Draft it is `errorBound o.chosen.accuracy` (Offer.lean@04d801f:182-186). A proven bound, an
   observed maximum and an estimate are indistinguishable as `(Metric × Nat)`.

## 1. Definitions

### 1.1 `Evident.Computation.Realization` (product, unit `computation-realization/relation`)

File `std/Evident/Computation/Realization.lean` (181 lines; imports nothing).

| Declaration | Line | Signature | Notes |
|---|---|---|---|
| `Accuracy` | 70 | `inductive Accuracy | exact | within (t : Nat)` | `DecidableEq, Repr` |
| `Accuracy.Holds` | 80 | `Accuracy → Nat → Nat → Prop`; `exact: v = m`, `within t: v ≤ m+t ∧ m ≤ v+t` | absolute, symmetric, Nat |
| `Accuracy.implies` | 85 | `Accuracy → Accuracy → Bool` | `within s ⇒ exact` iff `s == 0` |
| `Accuracy.implies_sound` | 91 | `p.implies q = true → p.Holds m v → q.Holds m v` | [proof] |
| `Realizes` | 100 | `(m : α → Nat) (readIn : ρ → α) (readOut : σ → Nat) (domain : α → Prop) (g : Accuracy) (impl : ρ → σ) : Prop` = surjectivity onto `domain` ∧ ∀ x, `domain (readIn x) → g.Holds (m (readIn x)) (readOut (impl x))` | a Prop; names the model as a term |
| `Interface` | 107 | `structure Interface (α) where ρ σ : Type; readIn : ρ → α; readOut : σ → Nat` | the use's readings |
| `Realization` | 120 | `structure Realization (κ : Type) {α} (m : α → Nat) (I : Interface α)` | indexed by model and interface |
| `.name` | 122 | `String` | reports only, not identity |
| `.site` | 124 | `κ` | compute site |
| `.claim` | 130 | `String` | id of the assurance claim that "records the evidence for `realizes`"; binds nothing by itself |
| `.domain` | 132 | `α → Prop` | inputs where accuracy is stated |
| `.accuracy` | 134 | `Accuracy` | |
| `.impl` | 136 | `I.ρ → I.σ` | |
| **`.realizes`** | **139** | **`Realizes m I.readIn I.readOut domain accuracy impl`** | **mandatory proof field**; listed as a theorem in the axiom shard `tests/library/axioms/Evident.Computation.Realization.txt:7` |
| `Need` | 142 | `structure Need (κ α) where interface; space : α → Prop; accuracy; sites : κ → Bool` | "asks nothing of the evidence" |
| `Fit` | 153 | `structure Fit (need) (r : Realization κ m need.interface) : Prop` with `covers`, `accuracy`, `site` | |
| `Fit.meets` | 167 | `Fit need r → need.space (readIn x) → need.accuracy.Holds (m (readIn x)) (readOut (r.impl x))` | [proof] uses `r.realizes.2` |
| `Fit.serves` | 175 | `∃ x, readIn x = a ∧ …` | [proof] uses `r.realizes.1` |

Constructors of a `Realization` value [code]: only structure literals. Product:
`Examples.direct`, `split`, `fixed` (`Evidentc/Realization/Examples.lean:92,101,110`, proofs
`direct_realizes :64`, `split_realizes :71`, `fixed_realizes :82`); controls
`Negative.halfRealization` (`Negative.lean:123`, proof `half_realizes :117`), `Negative.impostor`
(`:445`, `{ direct with name, claim }`), `answerInReading` (Negative section 7). No function or
theorem in the product builds a `Realization` from evidence.

Theorems that mention it: unit `computation-realization/relation` lists 3
(`Accuracy.implies_sound`, `Fit.meets`, `Fit.serves`); shard has 7 entries (adds the projections
`Fit.accuracy/covers/site`, `Realization.realizes`).

### 1.2 Plan, check and generation (product, unit `realization-plan/check`, 72 theorems)

File `Evidentc/Realization/Plan.lean` (748 lines). Imports `Evident.Computation.Realization`,
`Evident.Verification.Assurance`, `Evidentc.Claim`, `Frontend.Translate`, `Backend.Split`.

| Declaration | Line | How it consumes Realization / assurance |
|---|---|---|
| `Site` | 156 | `abbrev Site := Backend.Target` (rust, wgsl) |
| `subject site code` | 165 | `siteName site ++ ": " ++ code` — the subject of a claim about generated code |
| `Refusal` | 168 | `siteUnavailable | unmetAssurance r | notLowerable | siteMismatch | invalidName` |
| `Further` | 194 | `requirement : Assurance.Requirement`, `level : Level`, `asks : required = level.toStatus` |
| `Further.asks_guarantee` | 204 | [proof] a further requirement asks `proven` or `tested` |
| `Further.satisfied_witness` | 214 | [proof] |
| `Request` | 229 | `evidence : Level` (level of the chosen realization's claim), `further : List Further` |
| `Plan m need` | 239 | `chosen : Realization Site m need.interface`, `fit : Fit need chosen` |
| `Plan.meets` / `Plan.serves` | 250 / 258 | [proof] from `fit.meets`, hence from `chosen.realizes` |
| `Convention I` | 264 | `args : I.ρ → List (BitVec 32)`, `read : BitVec 32 → I.σ` |
| `wordInterface` / `wordConvention` | 271 / 278 | u32 in, u32 out, read as `toNat` |
| `Within` | 284 | each argument word's **unsigned** `toNat` is in its interval |
| `Bounds need conv` | 293 | intervals + proof that every supplied input's arguments are inside |
| `Lowering conv r` | 302 | `model : Frontend.Model`, `arity`, `agrees : ∀ x, conv.read (model.denote (conv.args x)) = r.impl x` — indexed by `r : Realization` |
| `Lowering.range` | 314 | the claim's required `Assurance.Domain`, on the lowered parameter names |
| `Plan.code?` | 344 | uses `p.chosen.site`; no claim checked |
| `Plan.claimRequirement` | 367 | `claim := p.chosen.claim`, `required := req.evidence.toStatus`, `subject := some (subject site code.print)`, `domain := some (l.range b.intervals)` |
| `Plan.requirements` | 376 | own requirement :: further |
| **`Plan.check`** | **386** | **`Assurance.check claims (p.requirements …)`**; plain check, no assumption allowed |
| `Plan.check_ok_iff` | 403 | [proof] |
| `Plan.check_evidence` | 499 | [proof] passing ⇒ ∃ claim with the id, the computed subject, level reached, `carried = []`, status proven ∨ tested, range covering the arguments of every supplied input |
| `Plan.admits` | 545 | computable restatement (id, subject prefix, `Level.satisfiedBy`, `carried.isEmpty`, `sub`) |
| `Plan.check_admits` / `check_refused` | 554 / 566 | [proof] ties `admits` to `check` |
| `Plan.check_further`, `check_refused_further`, `check_refused_site` | 577, 587, 597 | [proof] |
| `Plan.toRust?` / `toWgsl?` | 604 / 613 | only the code that passed `check` |
| `Lowering.meets` | 623 | [proof] from `l.agrees` and `p.meets` |
| `Plan.toRust?_meets` / `toWgsl?_meets` | 661 / 672 | [proof] **the accuracy theorem of generated code**; its accuracy part comes from `realizes`, not from any claim |
| `Plan.toRust?_name`, `check_invalidName`, … | 684–740 | [proof] |

What the theorems end at [code]: `f.eval` of the target AST (`Plan.lean` module doc, last
paragraph): "that the printed text means that value in the target language is the printer's, and
is not proved". The claim, by contrast, is about the printed text at the site (`subject site
code.print`). So the proof and the claim are about different objects: the proof relates
`impl` to the model and (via `Lowering.agrees`) the IR model to `impl`; the claim names the
printed function.

### 1.3 Quality and selection (product)

`std/Evident/Computation/Quality.lean` (unit `computation-quality/requirement`, 5 theorems):
`Metric` (38: `name`, `lowerIsBetter`), `Bound` (46), `Bound.admits` (52), `Metric.NoWorse`
(57), `TieRule` (91), `Requirement` (99: `hard`, `objectives`, `tie`). Doc (`:25-29`): "A quality
requirement is not an assurance requirement, and holds none". Imports nothing; does not mention
Realization.

`Evidentc/Realization/Select.lean` (unit `realization-selection/select`, 135 theorems incl.
`SelectControls`). Imports `Quality` and `Assurance` only — **not** `Realization`.

| Declaration | Line | Role |
|---|---|---|
| `Selection.Facts` | 405 | name, values, `assurance : Assurance.Verdict` |
| `Exclusion` | 422 | `ambiguousValue | violates | missing | unmetAssurance failing` |
| `Decision` | 444 | `chosen | tieBroken | tie | undetermined | duplicateNames | duplicateSubjects | refused` |
| `Candidate` | 468 | `name`, `subject`, `values : List (Metric × Nat)`, `claims` — no realization, no proof |
| `retarget` / `Candidate.profile` | 484 / 491 | a requirement with no subject is asked about the candidate's subject |
| **`Candidate.facts`** | **497** | **`Assurance.check c.claims (c.profile p)`** — the verdict is computed, never given |
| `assuranceExclusions` | 540 | `.met → []`, `.unmet f → [.unmetAssurance f]` |
| `exclusions` | 547 | steps 0 (ambiguity), 1 (hard bounds), 2 (assurance) |
| `selectWith` | 638 | the one public entry |
| `selectWith_chosen_supported` | 1747 | [proof] chosen ⇒ for every requirement a claim of its own reaches the level without assumption |
| `Candidate.excluded_of_unmet`, `selectWith_excluded_not_chosen` | 1687, 1709 | [proof] |
| `Selection.Admitted` / `admitted` | 1774 / 1783 | candidate + proof of no exclusion |
| `Example.maxError` | 1873 | "A proved bound of the error" — a `Metric`, the value is a literal |
| `Example.realizesProven` | 1896 | `[{claim := "realizes", required := .proven}]` |
| `Example.splitTested` | 1922 | `split` with its claim `tested` |
| `SelectControls.tested_never_chosen` | SelectControls.lean:186 | [proof] `splitTested` never chosen under `realizesProven` |

### 1.4 Offer / Feasible (Draft only, `04d801f`)

[code] `Evidentc/Realization/Offer.lean@04d801f`: `FitDecision need r` (104: `fits h | unfit why
h`), `Offer m need conv` (111: `chosen : Realization …`, `lowering : Lowering conv chosen`, `fit
: FitDecision`), `Metrics.maxError` (122), `errorBound : Accuracy → Nat` (139), `Offer.values`
(182: `(maxError, errorBound o.chosen.accuracy) :: costValues …`), `Offer.ownRequirement` (191,
same fields as `Plan.claimRequirement`), `Offer.toCandidate` (200), `Offer.check` (380),
`Offer.select` (394). `Feasible.lean@04d801f` has `Offer.feasibleCandidate` and
`Offer.selectFeasible`. Main owns these; they are cited only for how they consume
`Realization`: every `Offer` carries a proof, so the Draft bridge selection → plan admits no
unproven realization either.

### 1.5 Assurance model (product, `std/Evident/Verification/Assurance.lean`, 6895 lines, 355 theorems)

| Declaration | Line | Signature / meaning |
|---|---|---|
| `Status` | 552 | `proven | tested | assumed | unknown | refuted`; doc 518-550: proven top, tested ∥ assumed, unknown, refuted bottom |
| `Status.ble`, `LE` | 563, 574 | the lattice order |
| `Status.tested_assumed_incomparable`, `not_total` | ~584, ~588 | [proof] |
| `Status.meet` | 602 | greatest lower bound |
| `Interval` | 634 | `lo hi : Int` |
| `Domain` | 686 | `constraints : List (String × Interval)`; doc: "a binary32 input by an order key" |
| `Domain.sub`, `disjoint`, `same`, `wellFormed` | 701, 709, 793, 824 | sufficient tests; complete on well-formed |
| `Claim` | 954 | `id, status, evidence, scope : String; premises, assumptions : List String; subject : Option String := none; domain : Option Domain := none` |
| `Claim.carried` | 1011 | own id if `assumed`, then `assumptions` |
| `derive`, `deriveFrom`, `deriveAbout`, `deriveFromAbout` | 1097, 1130, 1079, 1118 | derivation; `combineStatus` is the meet |
| `Requirement` | 1662 | `claim : String; required : Status; subject : Option String; domain : Option Domain` |
| `Profile` | 1670 | `List Requirement` |
| `Requirement.Reads` / `Supports` / `Refutes` | 1673 / 1705 / 1720 | id+subject; + covering range; refuted and not provably elsewhere |
| `Requirement.WellRanged` | 1788 | every compared range well-formed |
| `Requirement.Serves` | 1824 | supporting claim meets `good`, and so does every record over the same range |
| `Requirement.SatisfiedWith` | 1896 | serves ∧ no applicable refutation (unless level `refuted`) ∧ well-ranged |
| `Requirement.Satisfied` / `holds` | 2311 / 2315 | `good c := required ≤ c.status ∧ c.carried = []` |
| `Requirement.SatisfiedLevel` | 2260 | level only; not a guarantee |
| `Verdict` | 2663 | `met | unmet failing` |
| **`check`** | **2681** | **the strict check**: no assumption allowed |
| `check_met_iff` / `check_unmet_iff` | 2697 / 2714 | [proof] sound and complete |
| `Strengthened`, `check_mono` | 2757, 2981 | [proof] strengthening never turns met into unmet |
| `ClaimInventory`, `checkComplete` | 3026, 3047 | count per (id, subject) |
| `Requirement.SatisfiedComplete.of_sublist`, `checkComplete_of_sublist` | 3078, 3086 | [proof] against a matching inventory, deletion never turns unmet into met |
| `Requirement.satisfied_of_refutation_deleted` | 3094 | [proof] **without** an inventory, deleting a refutation can turn unmet into met |
| `Support`, `Conclusion`, `SupportRequirement`, `checkSupports(Complete)` | 3165, 3229, 3398, 3550, 3918 | conclusions with several supports, keyed by id |
| `Requirement.SatisfiedAllowing` | 4122 | `good c := required ≤ status ∧ ∀ a ∈ carried, a ∈ allowed` |
| `AllowingRequirement` / `AllowingProfile` | 4377 / 4382 | `extends Requirement` + `allowed : List String := []` |
| **`checkAllowing`** | **4391** | the allowing check (failing list) |
| `checkAllowing_nil`, `check_met_iff_checkAllowing_nil` | 4472, 4480 | [proof] empty lists = `check` |
| `Requirement.SatisfiedAllowing.mono_allowed` | 4206 | [proof] |
| `Requirement.not_satisfiedAllowing_of_not_allowed` | 4256 | [proof] |
| `Requirement.not_satisfiedAllowing_of_assumed` | 4353 | [proof] allowing a name never lowers `proven`/`tested` to accept `assumed` |
| `checkAllowingComplete(_of_sublist)` | 4438, 4462 | inventory form |
| `Refusal` / `Requirement.refusals` | 4493 / 4541 | `noClaim | noCover | level | assumptions | illFormedRange`; `refusals_eq_nil_iff` 4586 |
| `deriveUnder`, `deriveFromUnder`, `Claim.flatStatus` | 5114, 5144, 5157 | assumptions as names, not as a level |

Selected theorems a new design must keep [proof]: `Requirement.not_satisfiedWith_of_refutes`
(1961), `not_serves_of_not_good` (1969), `SatisfiedWith.cons_of_other_range` (2079),
`not_satisfiedWith_of_no_claim_over` (2161), `not_satisfiedWith_of_only_claims_over` (2182),
`SatisfiedWith.exists_covering` (2192), `SatisfiedWith.narrow` (2210),
`not_satisfied_of_assumed` (2368), `not_satisfied_of_refuted` (2410), `satisfied_perm` (2431),
`not_satisfied_of_no_claim_about` (2634), `not_satisfiedWith_of_illFormed_claim` (1931),
`no_silent_weakening` (1184), `deriveFromAbout_refutation_deleted` (1527).

What the model explicitly does not contain (module doc, `Assurance.lean:481-515`) [code]:
"whether a claim's evidence is what its status says (that a theorem exists, that a test ran)";
the meaning of `scope`; the integrity of an inventory; whether an allowed assumption holds.

### 1.6 Evidentc's claim layer, levels, manifest (product, `Evidentc/Claim.lean`, 133 theorems)

| Declaration | Line | Meaning |
|---|---|---|
| `Status` | 191 | `abbrev` of the model's |
| `Claim` (manifest) | 201 | `id, status, evidence, scope` only — no subject, range, premises, assumptions |
| `Claim.toStd` | 209 | `assumptions := []`, no subject, no range |
| `Claim.ofStd` | 271 | writes `unknown` for a proven/tested claim that carries names, a subject or a range (`ofStd_established` 303; `ofStd_status_le_flatStatus` 417) |
| `AssumptionTable` | 464 | `String → Option (List String)`; `none` = not known, refused |
| `DomainTable` | 514 | `String → Option Domain` |
| `Claim.toStdWithAboutOver` | 538 | manifest claim + three tables → model claim |
| `Claim.json`, `claimsJson` | 597, 619 | what the manifest records: `claim, status, evidence, scope` |
| `BuildProfileClaim` | 604 | `extends Claim` + `buildProfile`; id must end with `_<profile>` |
| `claimsWellFormed` | 639 | unique ids, no `@ = ,` in ids (a `#guard` convention) |
| `Level` | 716 | **`proven | tested`** — the only levels a request can ask |
| `Level.toStatus`, `satisfiedBy` | 731, 737 | |
| `parseAllowingProfile` | 882 | `claim@subject=level/a+b` |
| `parseAllowingProfile_domain` | 1060 | [proof] every spec requirement asks no range |
| `requirementMetOver` / `unmetProfileOver` | 1209 / 1253 | the product's call of `SatisfiedAllowing` with all three tables |
| `unmetRequirementsWithAbout` | 1559 | the CLI check (`--require`) |
| `runCheck` | 1971 | `claim=level` CLI |

`Evidentc/Report.lean`: `Target` (37: shared/rust/wesl), `Layer` (52: model, lowering,
printing, linking, execution), `ManifestClaim` (77) with supports — recorded, never read by a
requirement (#784).

### 1.7 Backend capability assurance and binary32 distances (product, `Evidentc/Backend/Capability.lean`)

| Declaration | Line | Meaning |
|---|---|---|
| `Level` (backend) | 59 | `native | emulated | libraryBacked | conditional | unsupported` |
| `Relation` | 75 | `exact | upToNaN | boundedUlps (n : Nat)` |
| `F32.isNaN` / `key` / `ulpDist` / `maxUlps` / `isFinite` | 93 / 97 / 101 / 106 / 112 | `key w` = `2^31 − (w & 0x7fffffff)` for sign 1, `2^31 + w` otherwise (both zeros at `2^31`); `ulpDist` = `|key a − key b|` |
| `Relation.accepts` | 128 | `boundedUlps n a b := !isNaN a && !isNaN b && ulpDist a b ≤ n` on (expected, observed) bit patterns |
| `Relation.satisfies` | 137 | |
| `Assurance` (backend) | 144 | `none | assumed | tested | proven` |
| `Assurance.rank` | 152 | total order 0<1<2<3 — **tested above assumed**, unlike `Status` |
| `Capability` | 159 | `level, relation, prerequisites, assurance, evidence, assumptions` |
| `Request` (backend) | 186 | `op, relation, assurance` |
| `legalize` | 388 | takes `env : List String` granted assumptions |
| `legalize_rejects_assurance`, `legalize_rejects_missing_assumption` | 475, 499 | [proof] |
| `Relation.boundedUlps_accepts_inf`, `_maxFinite_inf`, `_finite_of_margin` | 687, 699, 710 | [proof] infinities are ordinary points |
| `Relation.exact_nan_not_boundedUlps`, `_signed_zeros` | 721, 729 | [proof] |
| `Relation.satisfies_iff_accepts` | 750 | [proof] |

Duplicates of the same key/ulpDist: `tests/conformance-harness/ConformanceHarness/Contract.lean:31-41`
(`key`, `ulpDist`, `withinUlps`, contract `ulps k`), `tests/gpu-conformance/src/bin/wave.rs:84`
(signed-integer key, finite values).

`std/Evident/Numerics/Binary32.lean` (1194 lines): bit-level model `rne`, `isFinite` (141),
`units` (149), `signedUnits` (311), rounding `ofRat` (283), `Rounding` (287),
`KeepsRepresentable` (303). **No ULP, no distance and no real-valued semantics** [code]. The
real reading is research: `experiments/binary32-real/Binary32Real/Basic.lean:54`
(`toReal x := signedUnits x / 2^149`, mathlib), `u := 2^-24` (`:51`).

### 1.8 Strict check of allowed assumptions (Draft #816, `218ff30`; research record, not to be merged)

[code] In `std/Evident/Verification/Assurance.lean@218ff30`: `Requirement.groundedName` (4788),
`Requirement.SatisfiedAllowingStrict` (4803), `checkAllowingStrict` (4824),
`checkAllowing_eq_nil_of_checkAllowingStrict` (4852, strict ⇒ allowing), the five
responsibilities `AssumptionAllowed` (5320), `AssumptionRecorded` (5325),
`Requirement.AssumptionCovered` (5330), `AssumptionUnrefutedAcyclic` (5335),
`satisfiedAllowingStrict_iff_responsibilities` (5378), and the limit
`satisfiedAllowingStrict_of_unknown_record` (5422: an `unknown` record of "1 = 0" grounds a
name). Maintainer decision 2026-12-20 (#797, #816): stays a Draft; re-evaluate when a generation
path uses allowed assumptions, when an assumption's range cannot be established by the caller,
or when cycles/refutations of assumptions must be checked.

### 1.9 Assurance policy (Draft #856, `1759daf`; design (C) of #849)

[code] `docs/assurance-policy.md@1759daf`: `Policy` (116: `evidence : Level`, `ownAllowed`,
`further : List AllowingFurther`), `Request.strict`, `Plan.policyRequirements` (§4.2),
`adoptedBy` (179), `Generated` (198: code, policy, adopted), properties P1–P6 (§7, 474-654).
Its counterexamples to P5/P6 (§7) restate the invariants of section 5 below. Out of scope (§8,
655-668): "Preferences that read evidence, such as prefer proven to tested". The registered
trial verdict is **incomplete** (review comment of 2026-12-21 on #856). It does not touch
`Realization.realizes`: every candidate on its path is an `Offer` and carries a proof.

## 2. Dependency graph from `Realization` outward

```
Evident.Computation.Realization  (std; imports nothing)
│  fields used:  realizes ──► Fit.meets/serves ──► Plan.meets/serves ──► Lowering.meets
│                                                         └─► Plan.toRust?_meets / toWgsl?_meets
│                                                               └─► Examples.planFull_rust_meets,
│                                                                   planSmall_rust_meets,
│                                                                   planApprox_wgsl_meets,
│                                                                   scale_plan_nonvacuous
│                 claim ──► Plan.claimRequirement, Plan.admits, Plan.check_evidence,
│                           Examples.ownClaim/check_ownClaim, Negative.impostor_*
│                 site  ──► Plan.code?, claimRequirement, check, admits, check_refused_site
│                 impl  ──► Lowering.agrees (type of every Lowering), Fit.meets
│                 domain, accuracy ──► Fit ──► every `Plan.fit`, Negative.*_not_fit_*
│                 name  ──► (not read by Plan; Offer@04d801f uses it as candidate name)
├─► Evidentc.Realization.Plan       (unit realization-plan/check: 72 theorems over Plan,
│     ├─► Examples                    Examples, Negative; shards Plan 31, Examples 13,
│     └─► Negative                    Negative 41 lines)
├─► Draft 04d801f: Offer, Feasible, OfferExamples, FeasibleExamples, SelectChecks
│     └─► Draft 1759daf (#856): Policy, Plan.checkUnder, Generated (research copy Copy/Path.lean)
└─✗ NOT reached: Evident.Computation.Quality, Evidentc.Realization.Select,
                 SelectControls (unit realization-selection/select, 135 theorems),
                 Evident.Verification.Assurance, Evidentc.Claim, Backend.Capability,
                 Evidentc.GenerationRequest (imports only `Lean`), all experiments/ and tests/
                 (grep: no other importer of Evident.Computation.Realization; the
                 `Realizes` in Outcomes/Batch/Aggregate.lean:271 and
                 Outcomes/Execution/Certify.lean:14 are unrelated definitions).
```

Import facts [code]: `std/Evident.lean:8` imports `Evident.Computation.Realization`;
`Evidentc/Realization/Plan.lean:1` imports it; `Select.lean:1-2` imports only `Quality` and
`Assurance`; `lakefile.toml` globs `Evidentc.+`, so every module is in the library build and in
the axiom shards checked by `tests/library/check.sh`.

**If `Realization` changed shape** (e.g. `realizes` made optional or moved) [code/hyp]:

| Affected | Why |
|---|---|
| unit `computation-realization/relation`: `Fit.meets`, `Fit.serves` | use `r.realizes` directly; its `scope` text says "holding an implementation and its proof" |
| shard `Evident.Computation.Realization.txt` | lists `Realization.realizes` |
| unit `realization-plan/check`: `Plan.meets/serves`, `Lowering.meets`, `toRust?_meets`, `toWgsl?_meets`, the three `Examples.*_meets`, `scale_plan_nonvacuous` | their accuracy conclusion is derived from `realizes` |
| every `Realization` literal (`Examples` 3, `Negative` ≥3) | field list |
| `Negative` section 1 `#guard_msgs` (the pinned type-mismatch of `half_realizes` into a `scale` realization) | pins the elaborator's error on the field |
| Draft `Offer`, `Feasible`, #856 `Policy` path, `Offer.values` (`errorBound o.chosen.accuracy`) | hold a `Realization` |
| docs: `Plan.lean`/`Realization.lean` module docs, `governance/units/*/` scope strings | describe the proof field |
| not affected | `Select`, `SelectControls`, `Quality`, `Assurance`, `Claim`, `Capability`, experiments, tests |

**If a NEW type were added beside it** (Realization unchanged) [hyp]: no existing theorem,
unit, shard entry or `#guard` changes. What a new module adds: a new axiom shard file under
`tests/library/axioms/`, a new governance unit (placement policy v7, `#821`/`#846`), and a
`std/Evident.lean` import if it lives in Evident. An embedding `Realization → NewType`
(forgetting the proof into a `proven` property) is additive. The one existing value that would
be re-read is `Select.Example.maxError`'s docstring ("A proved bound"), which a new type could
make true by construction.

## 3. Where a tested-only candidate is excluded, and where status is decided

### 3.1 The exact places of exclusion

| # | Path | Place | Mechanism |
|---|---|---|---|
| E1 | any path that needs a `Realization` | `Realization.lean:139` (`realizes` field) | **type**: no value without a proof of `Realizes …`. Not an assurance judgement; no claim is read |
| E2 | plan | `Plan.lean:241` (`Plan.chosen : Realization …`), `:302` (`Lowering … (r : Realization …)`) | inherits E1 |
| E3 | plan, level | `Plan.check` (`:386`) → `Assurance.check` on `Plan.claimRequirement` with `required := req.evidence.toStatus` (`:369`) | a `tested` claim fails a `proven` request: `Negative.small_tested` (`Negative.lean:242`); passes a `tested` request (`Negative.lean:761`, `#guard`) |
| E4 | selection | `Candidate.facts` (`Select.lean:497`) → `assuranceExclusions` (`:540`) | `splitTested` never chosen under a `proven` profile (`SelectControls.lean:186`); admitted under a `tested` one |
| E5 | Draft bridge | `Offer.chosen : Realization` (Offer.lean@04d801f:113) | inherits E1 |
| E6 | backend capability | `legalize` → `requestDiagnostics` (`Capability.lean:374`) | `assuranceTooLow` by `Assurance.rank` (separate scale) |

So the requirement-driven path excludes a tested-only implementation at **E1**, not at an
assurance check. The assurance check (E3/E4) can already accept `tested`; it never gets the
chance because no `Realization` exists.

### 3.2 Where the status is decided (to be reused, not re-implemented)

- One judgement: `Assurance.Requirement.SatisfiedWith` (`Assurance.lean:1896`) with three
  instances — `Satisfied` (2311, used by `check` 2681), `SatisfiedAllowing` (4122, used by
  `checkAllowing` 4391), `SatisfiedLevel` (2260, not a guarantee). Inventory forms
  `checkComplete` (3047), `checkAllowingComplete` (4438).
- Callers in product: `Plan.check` (`Plan.lean:386`), `Candidate.facts` (`Select.lean:497`),
  `requirementMetOver` (`Claim.lean:1209`), `unmetRequirementsWithAbout` (`Claim.lean:1559`).
- Restatement tied by theorem: `Plan.admits` (`Plan.lean:545`) ↔ `Plan.check_admits` (`:554`).
- Mandatory levels are `Evidentc.Level` = `proven | tested` (`Claim.lean:716`), so `refuted`,
  `unknown`, `assumed` cannot be asked on the plan path (`Further.asks_guarantee`, `Plan.lean:204`).
- Independent second scale, not routed through the model: `Backend.Assurance.rank`
  (`Capability.lean:152`). A design that claims "one judgement" must either leave it out of scope
  or map it [hyp].

### 3.3 What a `tested` claim means on the plan path today [code]

The claim's subject is the printed text at the site (`Plan.claimRequirement`, `Plan.lean:371`),
its range the bounds on the lowered parameters (`:372`). The accuracy theorem
(`toRust?_meets`) is about `f.eval` and comes from `realizes`. The module doc (`Plan.lean`
"What this binding does not establish") states that the id is a convention: "Whoever issues a
claim with the id of a realization about the text generated for another one makes that plan
pass". Hence [hyp]: on the plan path a claim is evidence about the *generated text*, and the
proof is the evidence about *the implementation against the model*; the two coordinates are
already separate in fact, only the second is mandatory and typed.

## 4. Existing concrete realizations for the six worked examples

| # | Wanted | Existing asset | Status / where | What is missing |
|---|---|---|---|---|
| 1 | exact u32 realization with Lean accuracy proof | `Examples.split` (`Examples.lean:101`), `split_realizes` (`:71`), `planFull` (`:147`), `scale_plan_nonvacuous` (`:325`); also `direct` exact on `7a < 2^32` | product, [proof] | nothing |
| 2 | f32 approximation, exhaustive finite-input error check, no general proof | (a) `experiments/assumed-ops` `rust_exp_exhaustive` (`AssumedOps/Claims.lean:79`): Rust `f32::exp` on all 2 237 399 042 f32 with `|x| ≤ 87`, 0 outside 1 ULP, max 0.5016 ULP, one machine, by hand; no proof (`rust_exp_within_bound` is `assumed`, :55). (b) `experiments/posterize-f32` `cpu_exhaustive`: all 2^32 patterns, bit equality up to NaN (`tested-claims.txt`). (c) `f32-transcendentals` `sin(ln x)`: relative bound "unknown — not proven", exhaustive test within the *absolute* proven bound on `[1/16,16]` (README claims table) | research, tested | no `Realization` (f32 has no Nat-valued model in product); the exhaustive results are manifest claims with free-text scope, not a `Domain` over an order key; no u32 instance of "exhaustive but unproven" |
| 3 | range-dependent: small proven, wider tested, rest unknown | `exp`: proven `6·u` on finite `|x| ≤ 87` (`binary32-real/Binary32Real/Exp.lean:620`, `exp_f32_error`); Rust native `tested` on the same domain; `other_platforms` `unknown` (`Claims.lean:131`). `log`: proven on positive normals; outside the domain documented wrong values; subnormals not covered (f32-transcendentals README). u32: `Examples.fixed` proven within 2 on `a < 65536` | research (f32), product (u32) | no single realization in product with three range tiers. [hyp] cheapest fixture: `fixedImpl` is still within 2 up to `x < 93623` (no wrap of `x * 45875`), so `[65536, 93623)` could be **tested** exhaustively and `[93623, 2^32)` left unknown (or refuted, it wraps) — not done, needs a run |
| 4 | realization assuming a specific environment, adoptable only if allowed | `assumed-ops`: `channel_error_bound_rust` derived `assumed` from `rust_exp_within_bound`, `rust_f32_is_ieee_binary32`, `target_semantics_faithful` (`Claims.lean:136-150`); `refuses_assumed_for_proven` (`:158`); `lavapipe_exp_within_wgsl_bound` **refuted** for one driver (`:100`). Retained `exp-realization-choice` (governance record only) selected proven polynomial vs assumed native exp from granted assumptions | research; retained | not a `Realization`; environment is free text in `evidence`/`scope` and in the subject prefix `rust:`/`wgsl:`; no environment field in `Claim` |
| 5 | several realizations of one model (exact, fast approximate); requirement changes the choice | `Examples.split` (exact), `direct` (exact on a smaller range), `fixed` (within 2, no division); `Select.Example` `accuracyFirst` → `direct`, `fewestDivisionsFirst` → `fixed` (`Select.lean:1925-1951`, `#guard`); f32: native exp (assumed 1 ULP) vs proven polynomial exp (6u) in `assumed-ops` | product (u32) + research (f32) | on `main` the selection candidates are hand-written data, not derived from the three `Realization`s (the derivation is Draft `Offer.toCandidate`) |
| 6 | one implementation: proven bound vs observed max vs estimated error | `f32-transcendentals` `log`: **proven** `5.5·u` (`ExpF32.LogBound.log_f32_error`), **observed** max `2.9476·u` on every positive normal (tested, against `f64::ln`), **estimate** `5.26·u` "from the proof, not a theorem" (README "Against the pre-registration", H1/H2). `exp`: proven `6·u`; observed brackets in `tests/reference-realization` against a proven enclosure of the true value (`measureWith_brackets`) on 2533 + 100 000 sampled inputs and the `[1,2)` binade sweep | research | none of the three is a typed value: all are numbers in prose/scope; `Metric × Nat` cannot say which one it is; the observed max is against `f64::ln` (a reference with its own error), except `reference-realization` (against an enclosure of `e^x`) |

## 5. Refutation and evidence-completeness issues

| Issue | What it was | Fixed? | Invariant to keep |
|---|---|---|---|
| #774 (open) | (1) `check` read the first claim with an id: `[x refuted, x proven]` met after deleting the refutation; (2) supports failed closed but deletion upgraded | (1) fixed by #785 (merged): every record with the id is read, a refuted record that is not provably elsewhere fails (`not_satisfied_of_refuted` 2410, `satisfied_perm` 2431); inventory added (`checkComplete` 3047, `of_sublist` 3078). Deletion monotonicity **without** inventory is false (`satisfied_of_refutation_deleted` 3094). Research Drafts #826 (refutation as a fact) and #833 (inventory per id over every subject) stay records; product relies on `scripts/claims-pin.py` (`!! refuted record removed`) | I1: a refutation that applies is never outweighed. I2: removing evidence may only turn met into met under a matching inventory; otherwise the limit is stated, not hidden. I3: the weaker record over the same range decides (`not_serves_of_not_good` 1969) |
| #789 (open) | the inventory has no issuer and no trust path; a count does not detect a replacement | open; the 2026-12-19 study recommends a pinned per-manifest record checked against base (`PinAuthentic` residual assumption); `claims-pin.py` (#809, #819) pins claim records, assumption, subject and range tables | I4: completeness is a premise named in the verdict, never assumed silently |
| #784 (open) | no single assurance policy; status floor cannot express "tested under named assumptions"; `proven` has no provenance; target/layer recorded and never read | partly: plain `check` strict (#796), `deriveUnder` (#800), subjects (#756/#795) and ranges (#775) merged; provenance, axioms, layer floors open | I5: no wildcard allowance; a refuted support is never outweighed; the verdict states the policy |
| #797 (open) | strict `check` integrated with plan/selection drafts; "to adopt a proof under named assumptions a `Need` must carry the allowed assumptions" | decision: #816 stays a record | I6: "the assumption is allowed" ≠ "the assumption holds on the subject and range" |
| #804 (open) | names of assumptions lost when the status is read alone (`Claim.toStd` writes `[]`; manifest has no field) | `Claim.ofStd` writes `unknown` for a narrowed/conditional claim (#818); format open | I7: a conditional guarantee is never emitted as an unconditional one |
| #849 / #856 (open) | selection that allows assumptions can choose a plan `Plan.check` refuses; silent case: allowance only in caller profile | design (C) proposed; trial verdict incomplete | I8: one judgement (`checkAllowing`, strict = empty lists); mandatory requirements shared between selection and plan; ranking kept apart |
| #816 (Draft) | strict check: allowed name must be recorded, cover the range, be unrefuted and acyclic | record only | I9: an `unknown` record does not establish an assumption (design direction); refutations read with subject and range |
| #843 (open, cited) | selection and plan need different claim sets; no product path from choice to code | open | — |

Invariants a new design must keep (consolidated) [hyp, derived from the above]: I1–I9, plus
from the task: tested evidence never yields a `Realizes` proof; evidence about another subject
(another implementation's printed text) or another range is not reused
(`not_satisfied_of_no_claim_about` 2634, `not_satisfiedWith_of_no_claim_over` 2161); missing
evidence never strengthens a verdict except where a stated inventory premise is absent.

## 6. Accuracy semantics present today

| Semantics | Where defined | Product? | Notes |
|---|---|---|---|
| exact equality of model value (Nat) | `Accuracy.exact` (`Realization.lean:72,81`) | product | the only exact notion on Realization |
| absolute error, symmetric, Nat | `Accuracy.within t` (`:74,82`) | product | doc `:61-62`: "no relative error, no error that depends on the input, and no one-sided bound" |
| relative error | `|z − e^x| ≤ 6·u·e^x` (`binary32-real/Binary32Real/Exp.lean:620`); log `5.5·u·|ln x|`; channel `21·u` | research (mathlib) | not expressible in `Accuracy`; not in `Relation` |
| true (real) value | `toReal` (`binary32-real/.../Basic.lean:54`), `Real.exp`; enclosures `lo ≤ e^x ≤ hi` (`tests/reference-realization`, `enclose_sound`) | research | product `Binary32.lean` has no real semantics |
| rounded reference / representable distance | `Relation.boundedUlps n` on (expected, observed) bits via `F32.key` (`Capability.lean:84,97-101,131`); conformance `ulps k` (`ConformanceHarness/Contract.lean:35-41`) | product (backend) / tests | distance between two **representable** values; no theorem relates it to the real value. [hyp] with expected = round(f(x)), `ulpDist ≤ n` gives at most `n + 1/2` ulp from f(x) (round-to-nearest), and the ulp changes across a binade — the "4.5 steps" case. Also a `Realization` over f32 must encode the model as Nat, so its model **is** a rounded reference |
| ULP of the result vs ULP of the true value vs WGSL's ULP | `ulpOf z` of the result (`reference-realization/Compare.lean:62`, a definition, tested by a one-ulp control); WGSL ULP of e^x read as `≤ 2^-23·e^x`, over-approximating up to ~2× (`assumed-ops` `wgsl_exp_within_bound` scope) | research | three different "ULP" units in use, none in Evident |
| bitwise equality | `Relation.exact` (`Capability.lean:79,129`); `upToNaN` (`:81,130`) | product (backend) | posterize `cpu_exhaustive` uses up-to-NaN |
| signed / NaN / inf handling | `key` orders negatives correctly and puts ±0 together; NaN rejected; ±∞ ordinary points (`boundedUlps_accepts_inf` 687, `_maxFinite_inf` 699) | product | no raw bit-difference distance was found in product or tests; the key-based one is correct for negatives but accepts `(+∞, +∞)` and `(max finite, +∞)` at `n ≥ 1` |
| input ranges over f32 | `Domain` doc: "a binary32 input by an order key" (`Assurance.lean:686` doc); but `Plan.Within` reads argument words as **unsigned `toNat`** (`Plan.lean:284-288`) | product | [hyp] for an f32 argument the plan's range would be on raw bits, which is not an interval of reals for negative values; harmless today because the plan path is u32-only |

What a contract must make explicit [hyp, for the design]: the reference (true value / rounded
reference / another implementation), the distance (absolute, relative, representable steps,
bitwise), the unit of a ULP (of the result, of the true value, of a spec), the treatment of
NaN/±0/±∞, and the input encoding of a range.

## 7. Facts needed to design the comparison (A–D and smaller changes)

- [code] `Realization`'s only consumer is `Plan` (product) and `Offer` (Draft). Selection is
  already realization-free. So design B (a higher candidate type without the proof, with
  `Realization` as its proven special case) touches no product theorem if it is a new type
  plus an embedding; design D (type parameters on `Realization`) changes the type of every
  literal and of `Plan.chosen`, `Lowering`, `Fit`.
- [code] The accuracy coordinate is typed only in `Realization` (`Accuracy` + `realizes`);
  everywhere else (claims, metrics) it is text or a `Nat`. A design C (implementation,
  property, evidence separated) needs a typed property identity; today the property is named by
  the claim id string, "a convention" (`Plan.lean` module doc; #816 case 7: one name, two
  propositions, accepted).
- [code] Subject already separates implementations (printed text at a site), range already
  separates input regions (`Domain`), and the model reads both. Environment has no coordinate:
  it is either the site prefix of the subject, a build-profile id suffix, an assumption name
  (`checkAllowing`), or free text.
- [code] `Plan.check` can already be asked `tested`; the change needed for "tested-only
  realization" is to let the plan's accuracy theorem be conditional on which evidence was
  adopted, rather than unconditional from `realizes` [hyp].
- [code] `Further.asks_guarantee` / `Evidentc.Level` keep `refuted`/`unknown`/`assumed` from
  being asked; a policy that adopts tested evidence keeps that floor.
- [hyp] Smaller change candidates to evaluate: (i) a `Plan` variant whose `chosen` is a
  proof-free candidate and whose meets-theorem is replaced by `check_evidence` (existing) —
  no new judgement; (ii) make `Select.Example.maxError` and Offer's `maxError` carry its
  source by using distinct metrics (`maxErrorProven`, `maxErrorObserved`), which `Quality`
  already supports as data (`Metric` is name + direction).

## 8. Worktrees and files

No worktree was created by this inventory. Read: this branch at
`e810e5f`, and `git show` of `218ff30`, `1759daf`, `04d801f` (fetched
`feat/strict-check`, `claude/assurance-policy-design`, `claude/integration-828-829-834`). Issues
read over REST: #604, #774, #784, #789, #797, #804, #816, #849, #856, #861. Written: this file
only.
