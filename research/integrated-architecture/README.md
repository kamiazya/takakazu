# From a requirement to generated code: the integrated architecture of the Offer feature

Design document, 2026-12-22.

**What this is.** It places the Offer feature, which is still a Draft, inside the product's
architecture. It also places the maintainer's decisions of 2026-12-22 in one requirement-driven
pipeline and fixes the interfaces that the other areas of responsibility can rely on. Everything under the heading
**Proposal** is a proposal and has not been adopted. Every public name marked *(proposed)* is new
or changed relative to the API that the maintainer approved as a design at 1805fe4.

## 0. Pinned inputs and conventions

| Ref | Commit | What it is |
|---|---|---|
| `main` | `fee578ce` | the product |
| `claude/generate-entry` | `1805fe4` | the Offer feature, Draft PRs #828 → #844 → #847 → #866 (stacked). The integrated public API was approved as a design on 2026-12-22. Placement, unit changes and merging are separate decisions, and F9 and F14 are on hold (#866 body) |
| `claude/derive-examples` | `b70b6ea` | research Draft #868, `DeriveExamples.lean` (offers derived from an implementation and its proof) |
| `research/evidence-contracts` | `44c4ddc` | research on evidence contracts (`README-P0.md`, `README-P2.md`), at product base `fee578ce`. These are research results and have not been adopted |

**Citations**

- `[main]` and `[D]` mark lines of `main` and of `1805fe4`. `[X]` marks lines of `b70b6ea`.
- Paths without a prefix are under `Evidentc/Realization/`.
- `Realization.lean` is `std/Evident/Computation/Realization.lean`, and `Assurance.lean` is
  `std/Evident/Verification/Assurance.lean`.
- **Fact** means something read in the code or the docs. **Proposal** means a design choice. The
  two are kept in separate paragraphs or columns.

---

## 1. Responsibilities

### 1.1 What each part owns (facts)

| Part | Where | Owns | Inputs → outputs | Invariants | Theorem that states it |
|---|---|---|---|---|---|
| **Model** | [main] `Realization.lean:6`, `:100` | The meaning: `m : α → Nat`. No codomain other than `Nat` (`:59-60`). | written by the model author | A proof about another model is not a proof about this one: the model is a term in `Realizes`'s statement (`:12-13`). | — (it is the reference) |
| **Realization** (Evident) | [main] `Realization.lean:120-139`. `Need` `:142-150`. `Fit` `:153-160` | An implementation on representations, with a proof that it realizes `m` on `domain` with `accuracy`. Also the need (interface, `space`, accuracy, `sites`) and the fit | the provider writes `impl` and `realizes`; the requirer writes `Need` | The type is indexed by `m` and by the interface (`:117-120`). `name` is for reports only, and the term identifies the realization (`:121`). `claim` is free text and binds nothing (`:125-130`). `site` is a field (`:124`) | `Fit.meets` `:167`, `Fit.serves` `:175` |
| **Plan** (Evidentc) | [main] `Plan.lean:239` (`Plan`), `:264` (`Convention`), `:293` (`Bounds`), `:302` (`Lowering`), `:344` (`code?`), `:367` (`claimRequirement`), `:386` (`check`) | One chosen realization with its fit proof; its lowering through the `u32` frontend; the check that binds the claim to the printed text and the range | `Request`, claims, available sites, plan, lowering, bounds, name → `Except (List Refusal) Code` | No plan without a `Fit` proof. No code is returned without a passed check (`toRust?` and `toWgsl?`, `:604`, `:613`). The subject is computed from `code.print`, not written (`:61-79`). The check is the plain `Assurance.check`, which allows no assumption (`:123-131`) | `check_ok_iff` `:403`, `check_evidence` `:499`, `toRust?_meets` `:661`, `check_admits` `:554` |
| **Selection** (Evidentc) | [main] `Select.lean:468` (`Candidate`), `:504` (`Record`), `:638` (`selectWith`). Draft adds `own` [D] `Select.lean:509` and changes `Candidate.profile` `:522` | Choosing one candidate by a `Quality.Requirement`, with every verdict computed by `Assurance.check`, and the record of the choice | `p`, `q`, candidates → `Record` (`Decision`: chosen, tieBroken, tie, undetermined, duplicateNames, duplicateSubjects, refused; [main] `:444`) | The caller supplies no verdict. Candidates are identified by `name`, and a repeated name or subject refuses the whole selection | `selectWith_perm` [main] `:1421`, `selectWith_chosen_supported` `:1747`, `selectWith_chosen_best_first` `:1474`, `selectWith_duplicateNames_iff` `:1624` |
| **Offer** (Draft) | [D] `Offer.lean:97`. `FitDecision` `:90`. `values` `:169`. `toCandidate` `:187` | A realization, its lowering and a proved fit decision. It derives the candidate's name, subject, values and own requirement | provider → `Offer m need conv` | It has no name, claim id or value field of its own (`:94-96`). Its own requirement is equal to `Plan.claimRequirement` (`:202`, by `rfl`). `Fit` is a `Prop`, so the provider supplies the decision (`:13-15`) | `claimRequirement_eq` `:202`, `toCandidate_spec` `:211`, `chosen_supported` `:322` |
| **Feasible** (Draft) | [D] `Feasible.lean:77` (`feasibleCandidate`), `:149` (`selectFeasible`) | Selecting only among offers whose plan can pass `Plan.check` | the same inputs as `generate` → `Except Record Offer.Selected` | A candidate's own requirements are `Plan.requirements`. An offer at a site that is not available is neither considered nor excluded (`:12-14`) | `selectFeasible_ok` `:445`, `feasible_iff_check` `:228`, `selectFeasible_perm` `:621`, `selectFeasible_further` `:552` |
| **Generate** (Draft) | [D] `Generate.lean:301` | The one entry: code plus a record, or a refusal | `req b claims available name p q offers` → `Except GenerationRefusal Generated` | A refusal holds no `Code` (`:19`). The record holds subjects by digest only (`Offer.report` `:240`). The support is checked against an independent specification (`ServesSpec` `:610`). The library writes no files | `generate_ok` `:671`, `generate_ok_iff` `:739`, `generate_error` `:756`, `generate_perm` `:785`, `generate_meets_profile` `:799`, `generate_foreign_claim_unused` `:846`, `generate_best_first` `:930`, `mem_supportingClaims_iff_spec` `:641` |

### 1.2 main and the Draft (facts)

- **On `main`, selection and plan are not connected.** Candidates for `selectWith` are written by
  hand, and no product entry goes from a decision to a plan (`docs/architecture.md:5`, issue #843).
- **The Draft derives each candidate from an `Offer`.** It selects only among offers that can pass
  the check, and returns the offer with its code. Offers themselves are still written by hand.
  Nothing enumerates realizations (#866 Limits).
- **`b70b6ea` shows which parts of an offer can be computed mechanically.** It computes the
  `Lowering` with `model_frontend`, `domain` and `accuracy` from the type of the `realizes`
  theorem, `FitDecision` with the cover proved by `omega`, `Bounds` from an interval, and copies
  per site ([X] `DeriveExamples.lean:114-200`).
- **Four limits remain**, all inside a scoped prototype:
  - Per-site copies named `name@site` collide or tie ([X] `:331-430`).
  - A cover that holds but that `omega` cannot prove has no product outcome ([X] `:443-461`).
  - `.unfit` on the domain is not derived.
  - None of the derived parts is library API.

---

## 2. The integrated requirement-driven pipeline

### 2.1 The pipeline (proposal; the decisions are marked D1–D8)

The maintainer's decisions of 2026-12-22:

| # | Decision |
|---|---|
| D1 | A candidate is identified by its structure (realization, site, Lowering), not by its name |
| D2 | The site moves to the Offer side (to be validated) |
| D3 | A fit that cannot be proven is unknown, not unfit |
| D4 | The input range is a general predicate together with a machine-processable interval form |
| D5 | Proofs built by a generator are allowed |
| D6 | Issuing `proven` requires correspondence with an independent meaning, correspondence with the generated artifact itself, and checks of axioms, assumptions and scope |
| D7 | The search mechanism is separate from the providers of candidates |
| D8 | The output language and the execution site are separate concepts (part of the 2026-12-22 decision set, raised by a code reading of `Plan.lean:156`; see 2.3) |

```mermaid
flowchart TD
  R["Requirement (requirer)<br/>Model m · Need: interface, space (predicate)<br/>+ interval form (D4) · accuracy · sites<br/>Request · Quality.Requirement · name"]
  E["Environment<br/>available execution sites · output languages"]
  P["Candidate providers (D7)<br/>registered realizations · rewrites · derive_offers<br/>may build proofs at elaboration (D5)"]
  S["Search (search algorithms, D7)<br/>which providers, order, budget<br/>output is untrusted data"]
  O["Offers<br/>realization × site (D2) × Lowering<br/>fit outcome: fits / unfit / unknown (D3)"]
  F["Feasibility (library)<br/>fit · code generated · site available<br/>dropped with reasons; unknown ≠ unfit"]
  I["Issuers (separate from the checker, §3)<br/>generator: proven with conditions (D5, D6)<br/>harness: tested · person: assumed"]
  C["Claims about the printed text<br/>(Assurance.Claim: id, subject, domain, assumptions)"]
  SEL["Selection (selectWith)<br/>name = key, after Offer.dedup (D1)<br/>own requirements = Plan.requirements"]
  PC["Plan.check (checker)<br/>recomputes subject and range<br/>Assurance.check"]
  G["Generated: code + record by reference<br/>or refusal: dropped, selection, search outcome"]
  A["Artifact check (library layout · downstream validation)<br/>written file ↔ subject digest · GenerationRequest layout"]
  R --> P
  R --> F
  E --> F
  P --> S --> O --> F
  F -->|feasible code text| I --> C
  F --> SEL
  C --> SEL --> PC --> G --> A
  C --> PC
```

**Where each decision acts**

- **D1** acts before Selection. A proposed dedup step (C2) merges only identical entries and
  refuses conflicting ones; inside `selectWith` identity is still the name, now holding the key.
- **D2** and **D8** act at Offers. The site becomes a field of the offer, and the language follows
  from the site.
- **D3** acts at Offers and Feasibility. An unknown fit is dropped with its own reason, and it is
  never reported as infeasibility. This keeps #862's distinction between infeasibility and an
  exhausted search.
- **D4** acts at the Requirement and at Feasibility. The interval form gives `Bounds` and decides
  `covers` when the domain also has an interval form.
- **D5** acts at the providers. A generator may build proofs, but only kernel-checked terms: no
  `native_decide` or `bv_decide` in Evident (`docs/security-model.md:91`).
- **D6** acts at Issuers and at `Plan.check` (§3).
- **D7** separates Providers from Search. The library re-checks every proposal, so the search
  stays outside the trust boundary (`docs/architecture.md:50`).

### 2.2 Changes relative to the 1805fe4 API (each one is a proposal)

| # | Change *(proposed)* | Why | What it touches | Risk |
|---|---|---|---|---|
| C1 (D2) | `Offer.site : Site` field; `Offer.realization` *(proposed)* := `{ chosen with site := o.site }`; `FitDecision` indexed by that realization | One proof per realization, which needs no copy and no name mark ([X] `atSite` `:142`). `Realizes` does not depend on the site | `Offer` [D] `:97` only. `Realization.site` [main] `Realization.lean:124` stays: removing it retires a field of the placed unit `computation-realization/relation` (maintainer, §5) | Two sources of truth while `Realization.site` exists. A theorem would have to state that only `Offer.site` is read |
| C2 (D1) | `Offer.key` *(proposed)*: the identity of the `realizes` theorem (its declaration name), a domain marker, accuracy, `Offer.site`, and the digest of the printed text (`Offer.subjectRef (subject site code.print)`). A pre-selection step `Offer.dedup` *(proposed)* merges only entries that are identical in every component and **refuses** the call on entries with equal keys but different components (no silent drop). `Offer.label` *(proposed)* carries the realization's name for reports | Copies of one realization at two sites get different keys. A key of claim, site, accuracy and model alone conflates different realizations: different `realizes` theorems or domains can share a claim id and a model | **Not identity in `Selection`.** The key is a mapping of D1 packed into `Candidate.name`, so identity at the selection boundary is still the name: equal keys give `duplicateNames` and equal site and text under different keys give `duplicateSubjects`, each refusing the whole selection ([main] `Select.lean:444-461`; #866 E5). Hence the dedup step before selection | Risks: the declaration name of `realizes` cannot be read from the proof value; it can only be captured when the offer is built (as a derivation macro does), so an offer built by hand must state it, and nothing checks that the stated name is the theorem used. The claim id (`Realization.lean:125-130`) is free text that binds nothing, so it is not part of the key. `leastName` then orders by key, changing the meaning of the `#guard`s pinned on `name@site`. `Frontend.Model` derives only `Repr` ([main] `Evidentc/Frontend/Term.lean:59`, `:65`), so the key uses the printed text. `domain` is a `Prop`, so only a marker can enter the key (Q2) |
| C3 (D3) | `FitDecision.unknown` *(proposed)* (no proof either way) and `DropReason.fitUnknown` *(proposed)*, with `dropReason?_fitUnknown` *(proposed)* | [X] control 4: a cover that holds but that the tactic does not prove | `Offer.lean:90`, `Generate.lean:180` | Adding a constructor changes exhaustive matches. Every existing theorem must keep its statement for `fits` and `unfit` |
| C4 (D4) | `IntervalForm need` *(proposed)*, in Evidentc: intervals on the model's inputs, with `sound : ∀ a, need.space a → inside a`, and optionally `complete`. It is used to build `Bounds` (`IntervalForm.bounds` *(proposed)*) and to decide `covers` against a realization's interval domain by `Assurance.Domain.sub` | `Need.space` stays a predicate. Its machine form is checked against it, not substituted for it | No change to Evident at first. Putting the form inside `Need` would change the placed unit `computation-realization/relation` | `complete` is needed to derive `unfit` on the domain. Without it, a failure is `unknown` (C3) |
| C5 (D8) | `Language` *(proposed)*, the output language (Rust, WGSL), kept apart from `ExecSite` *(proposed)*, where the code runs (host CPU, GPU device). `Offer.site : ExecSite` and `Offer.language` *(proposed)* | Today `Site` is an alias of `Backend.Target` ([main] `Plan.lean:156`), so a Rust host that dispatches GPU work cannot be stated. `docs/architecture.md:65` says that an output language does not determine an execution site | `Plan.Site`, `subject` (`siteName`, [main] `:159-165`), `Refusal.siteUnavailable` | The subject must name both, or a claim about the WGSL text would count for either device. Every `Plan` theorem is stated over `Site`, so this is the largest change (§5) |
| C6 (D7) | `Provider m need conv` *(proposed)* (produces offers); `SearchOutcome` *(proposed)*: `complete` over a named list, or `stopped` (budget) with the visited keys; `GenerationRefusal.search` *(proposed)* | #862: a stopped search must not read as infeasibility; the best candidate visited is not a global optimum | `Generate.lean:272` | The search remains outside the library. `generate_best_first` stays relative to the list it was given |
| C7 (D6) | `IssuedProof` *(proposed)*: a value that a generator can build only from `Plan.check`'s inputs and `Plan.code? = .ok code`, rendered as an `Assurance.Claim` with the trusted printer and semantics assumptions named in `assumptions` (§3) | The issuer's path, separate from the check | new; no existing name changes | Under the plain `check`, a claim that names assumptions is refused (§3.3, gap G1) |
| — | F14, which bundles the eight inputs of `generate` | on hold (maintainer) | — | — |

**What stays as approved at 1805fe4.** `Offer.generate`, `selectFeasible` and their theorems,
the report by reference, `ServesSpec`, and `Candidate.own`. Each of C1–C7 must keep the
statements of the existing theorems for inputs that were valid before the change.

### 2.3 Output language and execution site (fact, then proposal)

**Fact.** `Site := Backend.Target`, which is `rust | wgsl` ([main] `Plan.lean:156`;
`Evidentc/Backend/Split.lean:44-47`). `Plan.code?` picks the printer from `p.chosen.site`
(`Plan.lean:349`). `Fit.site` reads `need.sites r.site` (`Realization.lean:160`). The type of
sites `κ` in Evident is a parameter (`Realization.lean:29-30`), so Evident needs no change.

**Proposal.** In Evidentc, take `κ := ExecSite`, and let the offer choose a `Language`, with a
legality relation `ExecSite → Language → Bool` *(proposed)*. The subject of a claim becomes
`(ExecSite, Language, text)`. Moving the site to the Offer side (C1) is the precondition: the
pair (site, language) belongs to the offer and not to the realization, whose `realizes` depends on
neither of them. Validate C1 with the current `Site` first, then C5.

---

## 3. The subject that issues evidence, and the subject that checks it

### 3.1 What the product already provides (facts)

- **`Assurance.Claim`** has an `id`, a `status`, an `evidence` string, a `scope` string,
  `premises`, `assumptions`, a `subject` and a `domain` ([main] `Assurance.lean:954-964`).
- **The statuses** are `proven`, `tested`, `assumed`, `unknown` and `refuted`, in a partial order
  (`:552`).
- **`Claim.carried`** is the claim's own id when it is `assumed`, plus its named assumptions
  (`:1011`).
- **The checks**
  - `check` allows no assumption (`:2681`, `check_met_iff` `:2697`).
  - `checkAllowing` allows the names that each requirement lists (`:4391`).
  - `checkComplete` compares against the issuer's `ClaimInventory` (`:3026`, `:3047`). That the
    inventory is the one the issuer issued is outside the model (`:3013`).
  - `Requirement.refusals` gives the reasons a requirement is not met (`:4541`).
- **`Requirement.Serves`** has a rule: a claim serves only if every claim that the requirement
  reads over the same range also meets the level (`:1824`).
- **The status is a record, not a guarantee.** It is the generator's record of the evidence
  (`Evidentc/Claim.lean:14`). Nothing in the library issues claims: `ownClaim` is a fixture
  ([main] `Examples.lean:291-292`).
- **What the binding does not establish** ([main] `Plan.lean:115-121`): that the issuer examined
  the text, that the issuer reads a variable of the range as the parameter of that name, and that
  the id means the same guarantee to the issuer as to the realization.
- **Evidence classes in the placement policy**
  (`docs/placement-policy.md:183-187`): mechanical, empirical, and attestation. An attestation
  counts as `assumed`.
- **The axiom shards.**
  - Library theorems are listed with their axioms in `tests/library/axioms/`.
  - In a proven claim, an evidence string that names `Lean.ofReduceBool`, `sorryAx` or
    `Lean.trustCompiler` is read as unknown. This is a string match
    (`docs/security-model.md:34`).
  - Policies do not see the axioms of a proof (#178, `:89`).

### 3.2 Who may issue each level (proposal, using only the above)

| Level | Issuer | Evidence class | What the issuer must hold before issuing |
|---|---|---|---|
| `proven` | The generator, through the issuing path C7 *(proposed)*, and only that path. A person may also issue it, with a theorem name as evidence | mechanical | (a) the `realizes` proof (independent meaning: `m` is the model author's term, not derived by the generator). (b) `Lowering.agrees`. (c) `Plan.code? = .ok code`, with the subject computed from `code.print`. (d) the axioms of (a) and (b) within the allowed set. (e) *awaiting decision Q1 (#849, #856):* whether the trusted printer and target semantics (`rust_printer_faithful`, `rust_semantics_faithful`, or the WGSL pair, `docs/security-model.md:65-67`) are named in `assumptions`. If they are, today's `Plan.check` refuses the claim (G1) |
| `tested` | A test harness that ran the printed text: a test with its tools, platform and counts | empirical | A record that `scripts/tested-claims.py` verifies against observations. The generator never issues `tested` from its own derivation |
| `assumed` | An authorized person (an attestation) | attestation | — |
| `unknown` | Anyone. It is the default: for example, a fit that was not proven (D3), and a proven claim whose axioms fall outside the allowed set | — | — |
| `refuted` | Anyone with a counterexample | mechanical or empirical | It must not be dropped. Only `checkComplete` against an inventory detects a removal (`Assurance.lean:443-444`) |

**What the checker re-verifies** (`Plan.check`, plus the artifact check):

1. **Independent meaning.** The requirement is recomputed from the plan, not taken from the
   issuer: `Plan.claimRequirement` (`:367`), with the subject from `code.print` and the range from
   `Bounds`. The support is checked against `ServesSpec` ([D] `Generate.lean:610`, `:641`).
2. **Correspondence with the artifact.** `Requirement.Reads` compares the subject for equality.
   The file that is written must have the digest `Offer.subjectRef` of the subject. Evidentc writes
   no file, so this comparison belongs to the generator or to the library-layout check (gap G3).
3. **Axioms, assumptions and scope.**
   - Axioms: the library shards and `scripts/check-axioms.py` (mechanical).
   - Assumptions: `Claim.carried`, read by `check` or `checkAllowing`.
   - Scope: `Claim.domain` against `Requirement.domain` (`covers`, `WellRanged`). The scope string
     is not read (`Assurance.lean:446-449`).

### 3.3 Research results on evidence contracts (research, not adopted; `research/evidence-contracts` at 44c4ddc, product base fee578ce)

R1. **Evidence carries its contract (method C).** A piece of evidence states the target
implementation, the convention, the error definition, the accuracy, the input range and the
environment, and the checker matches that structure. A stable identifier (method D) serves only as
a key for external records and caches. The equality of two identifiers is never accepted as the
equality of their contracts. In C and D, identifiers grant nothing (`README-P0.md` result 5). The
C/D choice is a trade between refutation reading and over-refusal, and it is left to the
maintainer (`README-P0.md` §11).

R2. **A weaker record can defeat a stronger one.** Under the product's `Serves` rule
(`Assurance.lean:1824`), a weaker record with the same id, subject and range defeats a stronger
one. An estimate, or a measurement from an environment that is not allowed, filed under the same
id therefore refuses a requirement that a correct measurement or proof would meet (KF1,
`README-P0.md:176`; KENV-S2). Two remedies are possible: split the ids at the issuer, or revise
the checker's rule. Choosing between them is the maintainer's decision.

R3. **A proven error bound must be bound to its whole context.** It must be bound to the
implementation, the contract, the input range, the error definition, the environment and
assumptions, and the kind of evidence. Otherwise it can be reused outside the range it was established on (K8: a bound proven on a narrower range admitted for the full-word ask).
Selection is safe only through the per-requirement entry points (`ForAsk`, `selectFor`). Two paths
bypass them: `toCandidate`, and handing a `ForAsk.candidate` to `exclusions` with another profile
(`README-P0.md:580-582`, `S3_probe_raw`).

R4. **Tested evidence cannot reach a proven requirement.** A tested plan never meets a proven
requirement, and from tested evidence neither a product `Realizes` nor a `Plan` can be built
(P2-2, `README-P2.md:154`).

**How §3.2 aligns with these results (proposal)**

- **R1 is consistent with D1 and D6.** In the product today, the claim id is free text and
  matches by equality (fact, `Plan.lean:115-121`). The structural key C2 is a key, not a contract
  (R1). The check must still recompute the requirement from the structure (point 1 above). An
  equal id or key never admits a claim on its own.
- **R2 forces a choice before generator-issued and harness-issued claims coexist.** With the
  current rule, a generator-issued `proven` claim and a harness-issued `tested` claim with the same
  id, subject and range would let the weaker one decide. As an interim rule for the issuing path
  C7: issue under ids that are distinct per kind of evidence. That leans on the convention that R1
  warns about, and the maintainer's decision on R2 should replace it.
- **R3 constrains the product's derived candidates.** In the Draft, values are derived from the
  offer: `maxError` comes from the realization's accuracy (`Offer.values` [D] `:169`), so the bound
  is tied to the realization and its proof by construction. The raw `Selection.Candidate` remains
  a bypass: a hand-written candidate with an empty `own` (fact, [D] `Offer.lean:61-62`). The
  product path should take candidates only from `Offer` (proposal: `toCandidate` stays internal,
  as the API table already marks it).
- **R4 matches the product path.** `Plan` requires `Fit`, and `Realization` requires `realizes`.
  A `tested` level is reachable only as a claim status at `Request.evidence = .tested`, never as a
  `Realizes`.

### 3.4 Gaps

- **G1. Printer assumptions.** A generator-issued `proven` claim that honestly names the printer
  and semantics assumptions fails `Plan.check`, which uses the plain `check` (`Plan.lean:127`).
  The existing fixtures issue `proven` with none (`Examples.lean:294`). The options:
  - allow those names through the shared policy (#856, Q1);
  - scope the claim to the AST value and not the printed text, which changes the subject;
  - keep the global trusted-printer reading of the security model.
- **G2. Theorem names.** The evidence string names a theorem; nothing checks that the theorem
  proves the intended proposition (#174).
- **G3. No artifact check.** No check compares the written file with the subject. Evidentc writes
  no files.
- **G4. Inventories.** An inventory has no issuer (#774, #733, #789).
- **G5. Test levels.** `tested` is one level, so a sampled record meets it (#185; KSAMP of R1).
- **G6. No issuer field.** `Assurance.Claim` has no field for the issuer, so the separation in
  §3.2 can be enforced only by the path that builds claims (C7), not by the data.

---

## 4. Boundaries for the other areas of responsibility

The stable interface is `main` at `fee578ce` plus the Draft at `1805fe4`, and only the names in
the #866 API table as approved. Work that relies on a *(proposed)* name relies on a proposal. Tests marked *reference* live in unmerged research (b70b6ea, #850, #855, 44c4ddc) and are not stable interfaces; the stable tests are those on main or 1805fe4.

| Responsibility | May rely on (fixed commit, names) | Must not assume | Contract tests that would detect a break |
|---|---|---|---|
| **Search algorithms** | 1805fe4: `Offer.generate`, `generate_perm`, `generate_ok`, `generate_error`, `generate_best_first` (optimal only within the list given), `selectFeasible_further`, `Offer.dropped`, `DropReason` | that a name identifies a candidate (D1 changes this); that `FitDecision` has two cases (D3); that a refusal means infeasibility over a domain (no search outcome yet, #862); the location of the site (D2); lazy or streamed input (the input is an eager `List`) | `generate_perm` and `selectFeasible_perm` (1805fe4); *reference:* the permutation `#guard`s of [X] `DeriveExamples.lean:313-314`; a future control: a stopped search is not reported as `refused` (C6) |
| **Generated-library layout, Export, Visibility** | main: `Code`, `Code.print`, `subject`, `Plan.toRust?`/`toWgsl?`, `toRust?_name` `:684`, `Target.validName`, `GenerationRequest` (`Evidentc/GenerationRequest.lean:153-180`, `check` `:323`); 1805fe4: `Offer.Generated.code`, `Offer.subjectRef` | that `generate` writes files; that the function name is free (it is part of the subject, so renaming invalidates every claim); that an output language implies an execution site (C5) | the `#guard`: a claim about the text under another name is refused (`Plan.lean:95-98`, documented there); `toRust?_name`, `toWgsl?_name`; a future control: the written file's digest equals `subjectRef` |
| **Assurance model and evidence** | main: `Assurance.Claim`, `Requirement`, `check`, `checkAllowing`, `checkComplete`, `Plan.claimRequirement`, `Plan.check_evidence`; 1805fe4: `Offer.claimRequirement_eq`, `supportingClaims`, `ServesSpec`, `mem_supportingClaims_iff_spec`, `generate_meets_profile`, `generate_foreign_claim_unused` | that `Plan.check` reads `p` (it does not; `generate_meets_profile` covers the selection only); that a level other than `proven` or `tested` can be asked (`Further.asks_guarantee`, `Plan.lean:204`); that the identifier equality of R1 is accepted; that a choice on R2 or R3 has been made | the fixtures of `Negative.lean` (e.g. `direct_not_fit_full` `:154`, the impostor); `impostor_evidence` ([D] `OfferExamples`); *reference:* the `Candidate.profile` mutants of #853's trials (#850, #855) and R1's controls K1–K7 and KID (44c4ddc) |
| **Lowering and calling conventions** | main: `Lowering` (`model`, `arity`, `agrees`) `:302`, `Convention` `:264`, `wordConvention` `:278`, `Bounds` `:293`, `Lowering.range` `:314`; `Transform.Checked` and `Pass` (`Transform/Pass.lean:51`, `:120`), `u64Native` (`Transform/Repr.lean:107`) | that `Plan.Lowering` is a `Checked` instance (it is not, #373); that conventions with several words reach code (`Code` is a `u32` function, `docs/architecture.md:5`); that parameter names are free (the range is keyed by them, `Lowering.range`) | `Plan.check_evidence` (range on params); `u64Native_loHi_refuted` (`Repr.lean:263`); *reference:* `directM_eq` and the related `rfl`s ([X] `:233-235`) |
| **Downstream validation** | 1805fe4, user tier of the #866 table: `Offer.generate`, `Generated`, `GenerationRecord`, `GenerationRefusal`, `DropReason`, `Offer.report` and its characterization theorems | that the feature is product (it is a Draft); that the record shows the text of excluded offers (it shows digests); that agreement of examples is a theorem (it is `#guard`) | the `#guard`s of `GenerateExamples` (inverting a guard fails, #866); `report_subjects`; the generated text compared with an oracle that does not read Lean (as in #794) |

**What the integrated architecture relies on from the assurance model (aligned with §3.3).**

- Only the product `Assurance` names listed above.
- No adoption of method C or D, of `ForAsk` or `selectFor`, or of `Valued2` until the maintainer
  decides.
- Under R3, `Offer` must stay the only product source of candidates for the derived path. Under
  R2, every design of the issuing path C7 must state which ids it uses.

---

## 5. The path to the product, centred on #866 (current placement rules, no merge assumed)

**Facts**

- `Offer`, `Feasible` and `Generate` belong to no placed unit (#828, #847).
- `Candidate.own` changes the placed unit `realization-selection/select`
  (`governance/units/realization-selection/select.json`). That is change kind 5b
  (`docs/placement-policy.md:287`), proposed by #853. Both of #853's trials are "refuted as
  registered", so #853 stays a Draft for the maintainer.
- The destination `evidentc-core` admits by incubation only: a trial is needed, with an incubation
  record, an independent review and a mapping (`placement-policy.md:46-103`).
- Its semantic-assurance requirement is `proven`, from theorems with axiom reports
  (`:193-201`).
- A pull request that adds more than one unit needs the maintainer's own approval (`:99`).

**Proposed sequence**

| Step | Unit (proposed name) | Change kind | Evidence | Who decides |
|---|---|---|---|---|
| 1 | `realization-selection/select`: responsibility extended to own requirements (#853) | 5b, a change to the policy | a trial that holds, or a decision on the evaluation criterion that #853 raises. Trial results may not loosen a criterion | **maintainer** |
| 2 | `realization-selection/select`: add `Candidate.own` and the changed `Candidate.profile` (from #828) | update (kind 4, plus restated theorems under 5a: `selectWith_claims_perm` and the related theorems keep their meaning for `own = []`) | the placement report at the head; the restated theorems listed with their old and new statements | delegated before 0.1, if the conditions hold |
| 3 | `realization-offer/generate` *(proposed)*: owner `Evidentc.Realization`; modules `Offer`, `Feasible`, `Generate` and their examples. Responsibility: "from offers of realizations to the code of the one offer whose plan passes `Plan.check`, with the record by reference" | new unit in `evidentc-core` | Incubation record `docs/incubation/realization-offer.md`. Trial: code in an experiment or research directory that uses `Offer.generate`, on a branch with a Draft PR (route 3, `placement-policy.md:64`). `DeriveExamples` would have to move into such a directory; leaving it out of the unit's modules is not enough. Theorems with axioms in `propext`, `Classical.choice` and `Quot.sound` (#866 Verification). The `#guard` results are evaluated and are not claims | delegated before 0.1 for one unit per PR; splitting it into three units means three PRs |
| 4 | Decisions D1–D4 and D8 (C1–C5) | Before step 3: new or changed theorems inside the trial. After step 3: kind 4 or 5a if conservative. Changing identity or removing `Realization.site` is a retirement or 5b | a trial of each changed part | the maintainer for any retirement or 5b; C5 touches `Plan` (the placed unit `realization-plan/check`) |
| 5 | F9 (`errorBound` and `supportingClaims` into Evident) | new Evident unit, placed first (`placement-policy.md:97`) | — | on hold (maintainer) |

**Recommendation (proposal).** Settle C1–C3 in the Draft before step 3, so that they do not become
post-placement 5b changes. Keep C4 in Evidentc. Defer C5 to its own trial after C1.

**What needs the maintainer**

- step 1;
- any PR with more than one unit;
- any change to Evident's `Realization` or `Need`;
- the R1, R2 and R3 choices of the evidence-contract research;
- G1 (§3.4);
- F9 and F14.

---

## 6. Open design questions

1. **Q1, printer assumptions.** Do a generator-issued `proven` claim's printer and semantics
   assumptions go in `assumptions`, so that the shared policy (#856) must allow them? Or does the
   subject move to the AST value (G1)?
2. **Q2, the structural key.** What identifies the `realizes` theorem and the domain in the key
   (declaration name, a C4 interval form, or both)? Which differences make two entries
   conflicting (refused) rather than identical (merged)? Is the change of `leastName` order
   acceptable?
3. **Q3, validating D2.** What trial would falsify it? For example: one proof of a realization,
   offered at two sites, must give the same result as two hand copies, minus the name marks.
   `Realization.site` would be read nowhere.
4. **Q4, R2.** Split the ids at the issuer, or revise `Requirement.Serves` (maintainer)?
5. **Q5, R1.** Method C or D for the product, and with it how much over-refusal is acceptable
   (KREF3, KF1, KCONV, KFUN)?
6. **Q6, R3.** Is `Offer` the only exported source of candidates? Does `toCandidate` stay
   internal, and how is a hand-written `Candidate` kept off the product path?
7. **Q7, D3 and #862.** Where is `unknown` reported: per offer (`DropReason.fitUnknown`), in the
   search outcome, or both? Does an unknown fit block a claim of optimality?
8. **Q8, D4.** Is the interval form only sound (it gives `Bounds`), or also complete (it lets the
   library derive `unfit` on the domain)?
9. **Q9, C5.** Does the subject of a claim name both the execution site and the language? Which
   (site, language) pairs are legal, and who states them: the environment, or the request?
10. **Q10, the trial for step 3.** Step 3 needs the trial code in an experiment or research
    directory (`placement-policy.md:64`). Which code goes there: `DeriveExamples` moved as it is, or a
    new trial written against the unit as placed?
11. **Q11, D7.** Does a provider run at elaboration time (the `Fit` proofs are `Prop`s, [X]
    `:36-38`) while the search runs at run time over the offers already built? Or does the search
    also call providers?
