# From a requirement to generated code: the integrated architecture of the Offer feature

Design document, 2026-12-22.

**What this is.** It places the Offer feature, which is still a Draft, inside the product's
architecture. It places the maintainer's decisions of 2026-12-22 in one requirement-driven
pipeline, fixes the interfaces that the other areas of responsibility can rely on, and turns the
rebuild of the Offer API into a plan of Draft PRs (§5). Everything marked **Proposal** or
*(proposed)* is a design choice that has not been adopted as code; the directions that the
maintainer approved are marked **Decided**.

**Decided (maintainer, 2026-12-22 12:03Z).**

- **(a) Rebuild the Offer API to the 12-22 design:** structural identity; the site moved from
  `Realization` to `Offer`; fit / unfit / unknown; identical entries merged and collisions made
  explicit; the range as a predicate plus an interval form. The approval of #866 is kept for its
  responsibility (the generation entry) and its intent; its concrete types and public signatures
  are reconsidered. Changes on the `Realization` side go ahead as Drafts. No types or adapters for
  backward compatibility are kept (nothing is published yet).
- **(b) Assurance scope:** a measured error guarantee is usable only within the execution
  conditions under which its evidence holds; a property proven independent of the environment
  should be shareable across sites and candidates. Generators may build proofs. The conditions
  for issuing `proven` and the treatment of allowed assumptions are decided separately (Gap-1 stays
  open, §3.4).
- **(c)** The findings of other lines of work are research inputs (§7), cited as findings, not as
  merged facts.
- **(d) Constraints:** full API generation from declarations is not required, and neither are
  asynchronous APIs; combining declarations with hand-written code flexibly is fine. The
  generation path is recorded.
- **Identity** is set out in §2.4, from a separate identity analysis accepted after review:
  ImplId, CandidateId and EvidenceId.

## 0. Pinned inputs and conventions

| Ref | Commit | What it is |
|---|---|---|
| `main` | `fee578ce` | the product |
| `claude/generate-entry` | `1805fe4` | the Offer feature, Draft PRs #828 → #844 → #847 → #866 (stacked). The integrated public API was approved as a design on 2026-12-22. Placement, unit changes and merging are separate decisions, and the #866 review items F9 and F14 are on hold (#866 body) |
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
  SEL["Selection (selectWith)<br/>name = CandidateId, after Offer.collect (D1)<br/>own requirements = Plan.requirements"]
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

- **D1** acts before Selection. `Offer.collect` (§5.2 O2) merges offers with one CandidateId,
  keeps their entries paired, and reports contradictory verdicts as collisions; inside `selectWith`
  identity is still the name, now holding the CandidateId.
- **D2** and **D8** act at Offers. The execution site and the output language are both fields of
  the offer. The offer chooses the language, and the pair is admitted only when the legality
  relation between site and language holds (§2.3); neither is a function of the other.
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

### 2.2 Changes relative to the 1805fe4 API

C1–C4 are now decided in direction (decided (a)). Their concrete form is §5, which supersedes the
"Risk" column wherever the two differ; C2 follows §2.4. C5–C7 remain
proposals.

| # | Change *(proposed)* | Why | What it touches | Risk |
|---|---|---|---|---|
| C1 (D2) | `Offer.site` *(proposed)* on the offer, with `Offer.impl` and `Offer.entries` (§5.2 O1); each entry's `FitDecision` is decided from its contract and the offer's site | One proof per realization, which needs no copy and no name mark ([X] `atSite` `:142`). `Realizes` does not depend on the site | `Offer` [D] `:97`; `Realization.site` [main] `Realization.lean:124` is removed (§5.2 E1), which retires a field of the placed unit `computation-realization/relation` (maintainer, §5.1) | Two sources of truth while `Realization.site` exists. A theorem would have to state that only `Offer.site` is read |
| C2 (D1) | Identity by `CandidateId` *(proposed)*: ImplId (the lowered model, `m`, `conv`) + execution site + output language; merging and collisions on it only; contracts kept as paired entries; `duplicateSubjects` kept (§2.4, §5.2 O2). `Offer.label` *(proposed)* for reports | A theorem-name key cannot exist without a proof and puts evidence into identity (§2.4) | `Selection.Candidate` is keyed by CandidateId and `duplicateNames` becomes `duplicateKeys`: a change to the placed Select unit ([main] `Select.lean:457`), with step 4 of §5.4 | `Frontend.Model` derives only `Repr` ([main] `Evidentc/Frontend/Term.lean:59`, `:65`): structural comparison needs `DecidableEq` or a checked comparison; a persistent ImplId names `m` and `conv` by declaration names (Q-i1, Q-i2) |
| C3 (D3) | `FitDecision.unknown` *(proposed)* (no proof either way) and `DropReason.fitUnknown` *(proposed)*, with `dropReason?_fitUnknown` *(proposed)* | [X] control 4: a cover that holds but that the tactic does not prove | `Offer.lean:90`, `Generate.lean:180` | Adding a constructor changes exhaustive matches. Every existing theorem must keep its statement for `fits` and `unfit` |
| C4 (D4) | `RangeForm need conv` *(proposed; §5.2 Rg)*, in Evidentc: intervals on the model's inputs, with `sound : ∀ a, need.space a → inside a`, and optionally `complete`. It is used to build `Bounds` (`RangeForm.bounds` *(proposed)*) and to decide `covers` against a contract's interval domain by `Assurance.Domain.sub` | `Need.space` stays a predicate. Its machine form is checked against it, not substituted for it | No change to Evident at first. Putting the form inside `Need` would change the placed unit `computation-realization/relation` | `complete` is needed to derive `unfit` on the domain. Without it, a failure is `unknown` (C3) |
| C5 (D8) | `Language` *(proposed)*, the output language (Rust, WGSL), kept apart from `ExecSite` *(proposed)*, where the code runs (host CPU, GPU device). `Offer.site : ExecSite` and `Offer.language` *(proposed)* | Today `Site` is an alias of `Backend.Target` ([main] `Plan.lean:156`), so a Rust host that dispatches GPU work cannot be stated. `docs/architecture.md:65` says that an output language does not determine an execution site | `Plan.Site`, `subject` (`siteName`, [main] `:159-165`), `Refusal.siteUnavailable` | The subject must name both, or a claim about the WGSL text would count for either device. Every `Plan` theorem is stated over `Site`, so this is the largest change (§5) |
| C6 (D7) | `Provider m need conv` *(proposed)* (produces offers); `SearchOutcome` *(proposed)*: `complete` over a named list, or `stopped` (budget) with the visited keys; `GenerationRefusal.search` *(proposed)* | #862: a stopped search must not read as infeasibility; the best candidate visited is not a global optimum | `Generate.lean:272` | The search remains outside the library. `generate_best_first` stays relative to the list it was given |
| C7 (D6) | `IssuedProof` *(proposed)*: a value that a generator can build only from `Plan.check`'s inputs and `Plan.code? = .ok code`, rendered as an `Assurance.Claim` with the trusted printer and semantics assumptions named in `assumptions` (§3) | The issuer's path, separate from the check | new; no existing name changes | Under the plain `check`, a claim that names assumptions is refused (§3.3, gap Gap-1) |
| — | F14, which bundles the eight inputs of `generate` | on hold (maintainer) | — | — |

**What is kept of the 1805fe4 approval.** Only its responsibility (the generation entry) and its
intent (decided (a)). Its types and signatures are replaced in §5 without adapters, and the
theorems that §5.2 lists are restated on the new types.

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

### 2.4 Identity (from the accepted identity analysis; proposal)

The source is a separate design analysis of implementation, candidate and evidence identity,
accepted after an independent review. It read main fee578c, 1805fe4, and the Drafts #870
(`f8f6586`, `DeriveStructureExamples.lean`) and #867 (`8884eb3`, read only). Its statements about
Drafts are cited as findings.

**Why a theorem-name key does not work (finding)**

- **It cannot exist without a proof.** A key component that is the name of the `realizes`
  theorem exists only when the proof is a global constant. A candidate that has only tested
  evidence has no such name (#870 `proved_of` resolves an identifier).
- **It is not identity even with a proof.**
  - Proofs are irrelevant to the kernel, so two realizations that differ only in their proof are
    the same value.
  - An inline proof has no name.
  - A literal with a changed domain and the old name is merged silently (#870).
- **It puts evidence into the candidate's identity.** Two theorems about one code give two keys,
  and the selection then refuses with `duplicateSubjects` ([main] `Select.lean:458-460`).
- **The claim id has the same flaw.** Records are read by exact id and subject
  (`Assurance.lean:1673-1674`), and the weakest record under one id, subject and range decides.
  So a free-text id lets a weaker record for another contract decide (#867 `P10_limit`). Ids are
  lookup keys only, and acceptance is decided by contract implication.

**Three identities**

| Identity | Names | Components | Not in it |
|---|---|---|---|
| **ImplId** | the implemented function, as code | the lowered model (`Frontend.Model`, compared structurally), plus `m`, `I` and `conv`, which fix how the model is called (`Lowering.agrees`, [main] `Plan.lean:310`). Persistent records use a digest of a canonical printing plus the names of `m` and `conv`. That digest is elaboration-time text and is not proved injective | proof, theorem name, claim id, domain, accuracy, site, label |
| **CandidateId** | what the selection can choose and generate | ImplId + execution site + output language (D8) + lowering and convention. The subject text `subject site code.print` is computed from it ([main] `Plan.lean:165`, `:344-359`) | contract, evidence, verdict, label |
| **EvidenceId** | what one piece of evidence establishes | **Lookup key:** the subject (an ImplId or a CandidateId) + the *contract kind*, an entry of a closed enumeration (for accuracy, `Realizes`). The ask side computes the kind from structure; no writer types it. A record whose kind is not in the enumeration is reported, and the ask is refused. **Compared after lookup, not in the key:** the contract (domain, accuracy), the input range, the execution conditions (empty when independent of the environment) and the status | the status (proven, tested, …, refuted), which the writer supplies, and the label. A proof's identity is its statement, never its declaration name |

**Rules (proposal)**

1. **Merging and collisions use CandidateId only.** Offers with one CandidateId are one candidate,
   whatever their labels, theorems or claim ids. Contracts and evidence are attributes of the
   candidate, held as paired entries (rule 7), never in its key.
2. **The fit is the contract against the need,** at a site: covers, accuracy implication, site
   admitted. It is decided logic, not evidence.
3. **Support.** An ask (subject S, contract C, range D, conditions E, level L) is supported by a
   record when all of these hold:
   - its subject is S, or ImplId(S) when the record is environment-independent;
   - its range covers D;
   - its contract C' implies C (the domain covers, and the accuracy implies);
   - its conditions contain E;
   - its status is at L or higher.
4. **Refutation.** Refutations are looked up under both S and ImplId(S). A refuted record with
   contract C' blocks the ask when C ⇒ C' and its range overlaps D (that is, it is not provably
   disjoint, as `Requirement.elsewhere`). It blocks whatever status the other records claim
   and whatever its execution conditions. A refutation on a CandidateId (for example, a measurement on one device)
   blocks adopting the ImplId proof at that site.
5. **Which record decides (today's rule kept).** The ask is met when one supporting record
   exists, no refutation blocks (rule 4), and today's rule holds unchanged: the weakest record
   decides over *every* record with the same id, subject and range, whatever its contract
   (`Requirement.Serves`, [main] `Assurance.lean:1824`, `:2298-2302`). The refutation rule is
   added on top of it. Narrowing "weakest decides" to records of one contract would loosen a
   placed guarantee; it is not part of any Draft step and is an open question for the maintainer
   (Q-w, §6).
   - **The status stays out of the key.** Putting it into the key would let a record that
     claims another status escape a refutation. How Rs-2 is finally resolved is the maintainer's
     decision.
   - Whether a kernel proof should override weaker records is the maintainer's decision.
6. **Attachment.**
   - **ImplId proofs.** An environment-independent proof attaches to the ImplId. Every
     CandidateId with that ImplId may use it as one premise.
   - **An ImplId proof alone never makes a CandidateId proven.** Adoption at a site always also
     needs the CandidateId-keyed link that the code at that site corresponds to the model (D6).
     The printer is trusted, not proved ([main] `Plan.lean:146-148`), and the link may depend on
     the environment. `Offer.asks` emits that link on every ask, at the ask's level.
   - **Measured and tested evidence** attaches to a CandidateId and its conditions. It is never
     reused for another CandidateId, range or contract.
   - **Derived conclusions.** A conclusion about a CandidateId may rest on ImplId premises; the
     reverse is not allowed.
7. **Paired entries.** A candidate holds a list of (contract, fit, proof) entries. Requirements
   and `values` are built from the one fitting entry that is used; no entries are flattened into
   one verdict. "One of the contracts" cannot be written as a requirement today, because a
   `Profile` is a conjunction (`Assurance.lean:1670`).
8. **`duplicateSubjects` is kept.** The subject is a function of the CandidateId, but the safety of
   the selection needs the converse, and it fails: the printer is not proved injective, and after
   D8 the same WGSL text at two GPUs gives one subject. The alternative is to put the execution
   site into the subject.

**What #870 must change (finding).**

- `Key` drops `thm` and `claim`, and `accuracy` moves into the contract. `site` and `model` stay,
  and the language is added, so `Key` becomes CandidateId.
- `Proved` is split into an implementation with its lowering, a contract, and an optional proof.
- `collides` stops treating a different name as a collision. A collision is one CandidateId, one
  contract marker and contradictory decided verdicts. `unknown` beside `fits` is not a collision.
- `Placed.same_of_key` is kept, restated on the new key.
- The silent merge of a changed domain is fixed.

**Prerequisites.** The EvidenceId lookup key cannot be built until two things exist:

- a comparable contract tag (Q-i3);
- a vocabulary for execution conditions (Q-i5).

**A limit of names and text.** A key built from a declaration name or from statement text does not
change when a definition it refers to changes. It can then identify an old record with new code or a
new contract (Q-i10, §6).

### 2.5 Constraints on the generated library (decided (d))

- The pipeline does not require that the whole public API be generated from declarations, and it
  does not require asynchronous APIs. A downstream library may combine generated functions with
  hand-written code as it chooses (consistent with `docs/architecture.md:69-75`).
- The generation path is recorded: every result says which stages produced the code (§5,
  `GenerationPath` *(proposed)*).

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
| `proven` | The generator, through the issuing path C7 *(proposed)*, and only that path. A person may also issue it, with a theorem name as evidence | mechanical | (a) the `realizes` proof (independent meaning: `m` is the model author's term, not derived by the generator). (b) `Lowering.agrees`. (c) `Plan.code? = .ok code`, with the subject computed from `code.print`. (d) the axioms of (a) and (b) within the allowed set. (e) *awaiting decision Q1 (#849, #856):* whether the trusted printer and target semantics (`rust_printer_faithful`, `rust_semantics_faithful`, or the WGSL pair, `docs/security-model.md:65-67`) are named in `assumptions`. If they are, today's `Plan.check` refuses the claim (Gap-1) |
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
   no file, so this comparison belongs to the generator or to the library-layout check (gap Gap-3).
3. **Axioms, assumptions and scope.**
   - Axioms: the library shards and `scripts/check-axioms.py` (mechanical).
   - Assumptions: `Claim.carried`, read by `check` or `checkAllowing`.
   - Scope: `Claim.domain` against `Requirement.domain` (`covers`, `WellRanged`). The scope string
     is not read (`Assurance.lean:446-449`).

### 3.3 Research results on evidence contracts (research, not adopted; `research/evidence-contracts` at 44c4ddc, product base fee578ce)

Rs-1. **Evidence carries its contract (method C).** A piece of evidence states the target
implementation, the convention, the error definition, the accuracy, the input range and the
environment, and the checker matches that structure. A stable identifier (method D) serves only as
a key for external records and caches. The equality of two identifiers is never accepted as the
equality of their contracts. In C and D, identifiers grant nothing (`README-P0.md` result 5). The
C/D choice is a trade between refutation reading and over-refusal, and it is left to the
maintainer (`README-P0.md` §11).

Rs-2. **A weaker record can defeat a stronger one.** Under the product's `Serves` rule
(`Assurance.lean:1824`), a weaker record with the same id, subject and range defeats a stronger
one. An estimate, or a measurement from an environment that is not allowed, filed under the same
id therefore refuses a requirement that a correct measurement or proof would meet (KF1,
`README-P0.md:176`; KENV-S2). Two remedies are possible: split the ids at the issuer, or revise
the checker's rule. Choosing between them is the maintainer's decision.

Rs-3. **A proven error bound must be bound to its whole context.** It must be bound to the
implementation, the contract, the input range, the error definition, the environment and
assumptions, and the kind of evidence. Otherwise it can be reused outside the range it was established on (K8: a bound proven on a narrower range admitted for the full-word ask).
Selection is safe only through the per-requirement entry points (`ForAsk`, `selectFor`). Two paths
bypass them: `toCandidate`, and handing a `ForAsk.candidate` to `exclusions` with another profile
(`README-P0.md:580-582`, `S3_probe_raw`).

Rs-4. **Tested evidence cannot reach a proven requirement.** A tested plan never meets a proven
requirement, and from tested evidence neither a product `Realizes` nor a `Plan` can be built
(P2-2, `README-P2.md:154`).

**How §3.2 aligns with these results (proposal)**

- **Rs-1 is consistent with D1 and D6.** In the product today, the claim id is free text and
  matches by equality (fact, `Plan.lean:115-121`). The CandidateId (§2.4) is a key, not a contract
  (Rs-1). The check must still recompute the requirement from the structure (point 1 above). An
  equal id or key never admits a claim on its own.
- **Rs-2 forces a choice before generator-issued and harness-issued claims coexist.** With the
  current rule, a generator-issued `proven` claim and a harness-issued `tested` claim with the same
  id, subject and range would let the weaker one decide. As an interim rule for the issuing path
  C7: issue under ids that are distinct per kind of evidence. That leans on the convention that Rs-1
  warns about, and the maintainer's decision on Rs-2 should replace it.
- **Rs-3 constrains the product's derived candidates.** In the Draft, values are derived from the
  offer: `maxError` comes from the realization's accuracy (`Offer.values` [D] `:169`), so the bound
  is tied to the realization and its proof by construction. The raw `Selection.Candidate` remains
  a bypass: a hand-written candidate with an empty `own` (fact, [D] `Offer.lean:61-62`). The
  product path should take candidates only from `Offer` (proposal: `toCandidate` stays internal,
  as the API table already marks it).
- **Rs-4 matches the product path.** `Plan` requires `Fit`, and `Realization` requires `realizes`.
  A `tested` level is reachable only as a claim status at `Request.evidence = .tested`, never as a
  `Realizes`.

### 3.4 Gaps

- **Gap-1. Printer assumptions.** A generator-issued `proven` claim that honestly names the printer
  and semantics assumptions fails `Plan.check`, which uses the plain `check` (`Plan.lean:127`).
  The existing fixtures issue `proven` with none (`Examples.lean:294`). The options:
  - allow those names through the shared policy (#856, Q1);
  - scope the claim to the AST value and not the printed text, which changes the subject;
  - keep the global trusted-printer reading of the security model.
- **Gap-2. Theorem names.** The evidence string names a theorem; nothing checks that the theorem
  proves the intended proposition (#174).
- **Gap-3. No artifact check.** No check compares the written file with the subject. Evidentc writes
  no files.
- **Gap-4. Inventories.** An inventory has no issuer (#774, #733, #789).
- **Gap-5. Test levels.** `tested` is one level, so a sampled record meets it (#185; KSAMP of Rs-1).
- **Gap-6. No issuer field.** `Assurance.Claim` has no field for the issuer, so the separation in
  §3.2 can be enforced only by the path that builds claims (C7), not by the data.

---

### 3.5 The scope of a guarantee (decided (b), with proposals)

**Decided.** A measured error guarantee is usable only within the execution conditions under
which its evidence holds. A property proven independent of the environment should be shareable
across sites and candidates. Generators may build proofs. The conditions for issuing `proven` and
the treatment of allowed assumptions are decided separately.

**Proposal**

- **Measured (tested) guarantees carry their conditions.** A tested claim names its execution
  conditions (target, toolchain, device, build profile) in a machine-read form, and a requirement
  reads it only for an execution site within those conditions. Today the only machine-read
  restriction is the subject (site name and text) and the range; the environment is not read
  (fact: `Claim` fields, `Assurance.lean:954-964`; Rs-1's environment row is "redundant with the
  allowed names" at 44c4ddc). Until an environment field exists, the subject must name the
  execution site (C5), so that a measurement on one site never serves another.
- **Environment-independent proofs are shared, not copied.** The `realizes` proof is about the
  implementation and the model and reads no site (fact, `Realization.lean:100-103`). After the
  site moves to the offer (§5, E1), one proof keyed to the ImplId serves every offer with that ImplId; it alone never makes
  a CandidateId proven: its use at a site needs the CandidateId-keyed code link, and a
  refutation on that CandidateId blocks it (§2.4 rules 4 and 6). Tested evidence is keyed to the
  CandidateId and its conditions and is never reused (rule 6). A claim about the printed text stays per (site, text), because the printer and the target
  semantics are per target (§3.4 Gap-1).
- **Generators may build proofs** (decided). They must be kernel-checked terms: no
  `native_decide` or `bv_decide` in Evident (`docs/security-model.md:91`).
- **Gap-1 stays open**, with the options listed in §3.4.

---

## 4. Boundaries for the other areas of responsibility

**Decided (a) changes what is stable.** Every 1805fe4 name in the table is *temporary*: it remains only until the rebuild
Drafts of §5 land; those in §5.3 are replaced, with no adapter. Work in another area should depend
on the responsibilities and theorems (for example order independence and the report by reference),
which §5.2 keeps, rather than on the 1805fe4 signatures.

The stable interface is `main` at `fee578ce` plus the Draft at `1805fe4`, and only the names in
the #866 API table as approved. Work that relies on a *(proposed)* name relies on a proposal. Tests marked *reference* live in unmerged research (b70b6ea, #850, #855, 44c4ddc) and are not stable interfaces; the stable tests are those on main or 1805fe4.

| Responsibility | May rely on (fixed commit, names) | Must not assume | Contract tests that would detect a break |
|---|---|---|---|
| **Search algorithms** | 1805fe4 *(temporary)*: `Offer.generate`, `generate_perm`, `generate_ok`, `generate_error`, `generate_best_first` (optimal only within the list given), `selectFeasible_further`, `Offer.dropped`, `DropReason` | that a name identifies a candidate (D1 changes this); that `FitDecision` has two cases (D3); that a refusal means infeasibility over a domain (no search outcome yet, #862); the location of the site (D2); lazy or streamed input (the input is an eager `List`) | `generate_perm` and `selectFeasible_perm` (1805fe4); *reference:* the permutation `#guard`s of [X] `DeriveExamples.lean:313-314`; a future control: a stopped search is not reported as `refused` (C6) |
| **Generated-library layout, Export, Visibility** | main: `Code`, `Code.print`, `subject`, `Plan.toRust?`/`toWgsl?`, `toRust?_name` `:684`, `Target.validName`, `GenerationRequest` (`Evidentc/GenerationRequest.lean:153-180`, `check` `:323`); 1805fe4 *(temporary)*: `Offer.Generated.code`, `Offer.subjectRef` | that `generate` writes files; that the function name is free (it is part of the subject, so renaming invalidates every claim); that an output language implies an execution site (C5) | the `#guard`: a claim about the text under another name is refused (`Plan.lean:95-98`, documented there); `toRust?_name`, `toWgsl?_name`; a future control: the written file's digest equals `subjectRef` |
| **Assurance model and evidence** | main: `Assurance.Claim`, `Requirement`, `check`, `checkAllowing`, `checkComplete`, `Plan.claimRequirement`, `Plan.check_evidence`; 1805fe4 *(temporary)*: `Offer.claimRequirement_eq`, `supportingClaims`, `ServesSpec`, `mem_supportingClaims_iff_spec`, `generate_meets_profile`, `generate_foreign_claim_unused` | that `Plan.check` reads `p` (it does not; `generate_meets_profile` covers the selection only); that a level other than `proven` or `tested` can be asked (`Further.asks_guarantee`, `Plan.lean:204`); that the identifier equality of Rs-1 is accepted; that a choice on Rs-2 or Rs-3 has been made | the fixtures of `Negative.lean` (e.g. `direct_not_fit_full` `:154`, the impostor); `impostor_evidence` ([D] `OfferExamples`); *reference:* the `Candidate.profile` mutants of #853's trials (#850, #855) and Rs-1's controls K1–K7 and KID (44c4ddc) |
| **Lowering and calling conventions** | main: `Lowering` (`model`, `arity`, `agrees`) `:302`, `Convention` `:264`, `wordConvention` `:278`, `Bounds` `:293`, `Lowering.range` `:314`; `Transform.Checked` and `Pass` (`Transform/Pass.lean:51`, `:120`), `u64Native` (`Transform/Repr.lean:107`) | that `Plan.Lowering` is a `Checked` instance (it is not, #373); that conventions with several words reach code (`Code` is a `u32` function, `docs/architecture.md:5`); that parameter names are free (the range is keyed by them, `Lowering.range`) | `Plan.check_evidence` (range on params); `u64Native_loHi_refuted` (`Repr.lean:263`); *reference:* `directM_eq` and the related `rfl`s ([X] `:233-235`) |
| **Downstream validation** | 1805fe4 *(temporary)*, user tier of the #866 table: `Offer.generate`, `Generated`, `GenerationRecord`, `GenerationRefusal`, `DropReason`, `Offer.report` and its characterization theorems | that the feature is product (it is a Draft); that the record shows the text of excluded offers (it shows digests); that agreement of examples is a theorem (it is `#guard`) | the `#guard`s of `GenerateExamples` (inverting a guard fails, #866); `report_subjects`; the generated text compared with an oracle that does not read Lean (as in #794) |

**What the integrated architecture relies on from the assurance model (aligned with §3.3).**

- Only the product `Assurance` names listed above.
- No adoption of method C or D, of `ForAsk` or `selectFor`, or of `Valued2` until the maintainer
  decides.
- Under Rs-3, `Offer` must stay the only product source of candidates for the derived path. Under
  Rs-2, every design of the issuing path C7 must state which ids it uses.

---

## 5. The rebuild plan (decided (a); types and signatures are proposals)

### 5.1 Placement facts that still apply

- **Design approval is not placement.** The maintainer approved the direction (a). Placement,
  unit changes and merging still follow the placement policy.
- **Two placed units are affected.** Removing `Realization.site` retires a field of the placed
  unit `computation-realization/relation`. Moving the site into `Plan` restates theorems of the
  placed unit `realization-plan/check`. Each is a retirement or a change of kind 5b, which needs
  the maintainer's own approval (`docs/placement-policy.md:287`, `:272`).
- **`Candidate.own` is still a 5b change** of `realization-selection/select` (#853). Both of its
  trials are "refuted as registered", so it waits for the maintainer.
- **The shared cores admit by incubation only.** The trial code lives in an experiment or research
  directory (route 3, `placement-policy.md:64`). One unit per PR stays inside the delegation
  (`:99`).
- **No compatibility layer.** The 1805fe4 names below are replaced, not kept beside new ones
  (decided (a)).

### 5.2 Proposed types and public signatures, per module

All names below are *(proposed)*. `Site` is today's `Backend.Target`; C5 (execution site apart
from output language) is a later Draft, E5.

**E1. `Evident.Computation.Realization` (Evident; Draft against the placed unit)**

```lean
structure Implementation (I : Interface α) where
  impl : I.ρ → I.σ
  label : String                                   -- reports only
structure Contract (m : α → Nat) (I : Interface α) where
  domain : α → Prop                                -- predicate; interval form in Rg (D4)
  accuracy : Accuracy
def Contract.Holds (c : Contract m I) (f : I.ρ → I.σ) : Prop := Realizes m I.readIn I.readOut c.domain c.accuracy f
structure Realization (m : α → Nat) (I : Interface α) where   -- the proven special case
  impl : Implementation I
  contract : Contract m I
  realizes : contract.Holds impl.impl
-- no `site`, no `claim`, and no site index `κ`

structure Need (κ α : Type) where                  -- unchanged: interface, space, accuracy, sites
structure Fit (need : Need κ α) (c : Contract m need.interface) (s : κ) : Prop where
  covers : ∀ a, need.space a → c.domain a
  accuracy : c.accuracy.implies need.accuracy = true
  site : need.sites s = true
```

- `Fit.meets` and `Fit.serves` keep their meaning. They take a `Realization`, a site and a
  `Fit need r.contract s`.
- New: `Fit.of_le`, a fit for a smaller `space` and a weaker accuracy.
- The proof is about `impl` and reads no site, so it is shared by every offer with the same
  ImplId (§2.4 rule 6); adoption at a site still needs the code link.

**P1. `Evidentc.Realization.Plan` (Draft against the placed unit)**

```lean
structure Lowering (conv : Convention I) (impl : I.ρ → I.σ) where   -- indexed by the function
  model : Frontend.Model
  arity : ∀ x, (conv.args x).length = model.params.length
  agrees : ∀ x, conv.read (model.denote (conv.args x)) = impl x
structure Plan (m : α → Nat) (need : Need Site α) where
  chosen : Realization m need.interface
  site : Site
  claim : String                                                    -- kept until Q-i3
  fit : Fit need chosen.contract site
def Plan.code? (p : Plan m need) (l : Lowering conv p.chosen.impl.impl) (name : String) : Except Refusal Code
def Plan.claimRequirement (req) (p) (l) (b) (code) : Assurance.Requirement   -- subject from CandidateId
```

- One lowering serves every site, and every implementation of the same function: it reads no
  contract, no site and no label.
- `Plan.claim` is kept as a lookup key until contract tags (Q-i3) and an implication check
  exist. Removing it earlier would let a record for a looser contract serve a stricter ask.
- There is no `siteOk`: `Plan.fit` already states that the need admits the site.
- `Plan.code?` reads `p.site`.
- `claimRequirement` builds its subject from the CandidateId and never reads a claim id (on
  [main] it reads `p.chosen.claim`, `Plan.lean:369`). The lookup key is derived from the
  EvidenceId parts.
- Restated theorems: `check_ok_iff`, `check_evidence`, `check_admits`, `check_refused*`,
  `toRust?_meets`, `toWgsl?_meets`, `toRust?_name`, `toWgsl?_name`, `toRust?_checked`,
  `toWgsl?_checked`.
- The generation-path theorem (`code?_path` in an earlier draft) belongs to Gn.

**Rg. `Evidentc.Realization.Range` (new): the range as a predicate plus an interval form**

```lean
structure RangeForm (need : Need Site α) (conv : Convention need.interface) where
  intervals : List Assurance.Interval
  sound : ∀ x, need.space (need.interface.readIn x) → Within intervals (conv.args x)
  complete : Option (∀ x, Within intervals (conv.args x) → need.space (need.interface.readIn x))
def RangeForm.bounds (f : RangeForm need conv) : Bounds need conv

structure DomainForm (conv : Convention I) (c : Contract m I) where   -- over the contract: no proof needed
  intervals : List Assurance.Interval
  sound : ∀ x, Within intervals (conv.args x) → c.domain (I.readIn x)

inductive Cover (need) (c : Contract m need.interface) : Type where
  | covered (h : ∀ a, need.space a → c.domain a)
  | notCovered (h : ¬ ∀ a, need.space a → c.domain a)
  | unknown
def coverCheck (f : RangeForm need conv) (d : DomainForm conv c) : Cover need c
def decideFit (cv : Cover need c) (s : Site) : FitDecision need c s   -- combines cover, accuracy and site
```

- `RangeForm.bounds_intervals`: the bounds have the form's intervals.
- `coverCheck_covered`: on `Domain.sub` it gives `covered`, which is the range part of the fit
  only. That `Realizes` already includes coverage (`Realization.lean:102`) is what lets the
  domain side be stated over words.
- `coverCheck_notCovered`: `notCovered` only when `complete` is present and a witness word lies
  outside; otherwise `unknown`.
- `decideFit_fits_iff`: `fits` exactly when the range is `covered`, the accuracy implies the
  need's (decided) and the site is admitted (decided). An `unknown` cover with a decided accuracy
  and site gives `unknown .domain`. An undecided accuracy or site never occurs, since both are
  `Bool`.

**O1. `Evidentc.Realization.Offer` (rebuilt)**

```lean
inductive FitDecision (need : Need Site α) (c : Contract m need.interface) (s : Site) : Type where
  | fits (h : Fit need c s)
  | unfit (why : FitReason) (h : ¬ Fit need c s)
  | unknown (why : FitReason)                              -- D3: no proof either way

structure Entry (need : Need Site α) (impl : Implementation need.interface) (s : Site) where
  contract : Contract m need.interface
  fit : FitDecision need contract s
  proof : Option (contract.Holds impl.impl)                -- environment-independent proven evidence

structure Offer (m : α → Nat) (need : Need Site α) (conv : Convention need.interface) where
  impl : Implementation need.interface
  lowering : Lowering conv impl                            -- per ImplId
  site : Site                                              -- was Realization.site
  language : Target                                        -- D8, apart from the site (C5)
  entries : List (Entry need impl site)                    -- contract, fit and proof kept paired
  label : String                                           -- reports only

def Offer.implId (o : Offer m need conv) : ImplId            -- from o.lowering.model, m, conv
def Offer.candidateId (o : Offer m need conv) : CandidateId  -- implId, site, language
def Offer.plan? (o : Offer m need conv) (e : Entry need o.impl o.site) : Option (Plan m need)
def Offer.asks (o) (e : Entry …) (req : Request) (b : Bounds need conv) (code : Code) :
    List Assurance.Requirement     -- from the fitting entry e; always includes the D6 link
def Offer.values (o) (e : Entry …) : List (Metric × Nat)
```

- `plan?_some_iff`: a plan exists for an entry exactly when its fit is `fits` and its proof is
  present. A `proven` request requires both the entry's proof and the D6 link, so the proven path
  is not weakened (#867 result 2).
- **A tested-only entry never becomes code.** Without a proof, `plan?` is `none`
  (`plan?_some_iff`), so such an entry is selection data only. That matches Rs-4: tested evidence
  gives no `Realizes` and no `Plan`.
- `asks_link`: `asks` always contains the CandidateId-keyed code-to-model link requirement, at
  the ask's own evidence level (§2.4 rule 6). A tested ask therefore also needs a link record.
  Its content (identifier, subject, range) is provisional until Q-i6.
- `asks_eq`: the remaining requirement equals `Plan.claimRequirement` of `plan? e`, with its subject
  computed from the CandidateId.
- `values_entry`: the values, including the error bound, are read from the same entry's contract.
- `candidateId_subject`: the subject is a function of `candidateId`. The converse is not claimed
  (§2.4 rule 8).

**O2. `Evidentc.Realization.Collect` (new): merging and collisions on CandidateId**

```lean
inductive Collision where
  | contradictory (id : CandidateId) (marker : String)   -- one contract marker, `fits` and `unfit`
def Offer.collect (offers : List (Offer m need conv)) : Except (List Collision) (List (Offer m need conv))
```

- `collect_ok_iff`: the result has one offer per CandidateId. The entries of offers with one
  CandidateId are concatenated: each keeps its contract, fit and proof, and the labels are kept.
  Entries with different contracts are **not** merged into one verdict.
- `mem_collect`: every input entry is in exactly one result offer. Nothing is dropped silently.
- `collect_error_iff`: a collision is reported exactly for one CandidateId with one contract marker
  and contradictory decided verdicts. `unknown` beside `fits` is not a
  collision.
- `collect_perm`: the result does not depend on the order of the input, up to permutation.
- Which fitting entry builds the requirements and `values` is chosen before the selection (Q-i8).
- An evidence record whose contract kind is outside the closed list is not a collision of
  `collect`. It refuses the ask that reads it and is reported, as an exclusion reason
  `unknownContractKind` *(proposed)*. The kind of an entry is computed from its contract
  (`Contract.kind : Contract m I → ContractKind` *(proposed)*, a closed enumeration), so `Entry`
  needs no kind field.
- **Typing note.** Offers with one CandidateId may have different `impl` values with equal models.
  Moving an entry from one offer to the representative needs `impl_eq_of_model_eq` and `funext`,
  to transport its `proof : contract.Holds impl.impl`.
- Changes in `Selection` (placed unit, with step 4):
  - `Selection.Candidate` is keyed by `CandidateId`, and `Decision.duplicateNames` becomes
    `duplicateKeys` ([main] `Select.lean:457`).
  - **`duplicateSubjects` is kept** (§2.4 rule 8).
  - The tie rule orders by key or by a stated order, never by the label.

**Fs. `Evidentc.Realization.Feasible` (rebuilt on O1 and O2)**

```lean
inductive DropReason where
  | unfit (why : FitReason) | fitUnknown (why : FitReason)
  | siteNotAdmitted (s : Site) | siteUnavailable (s : Site) | notGenerated (r : Refusal)
def Offer.selectFeasible (input : GenerationInput m need conv) :
    Except Record (Offer.Selected m need conv)
```

- Kept, restated on the new types: `selectFeasible_ok`, `_error`, `_refuse`, `_further`,
  `_perm`, `feasible_iff_check`.
- New: `dropReason?_fitUnknown`. An `unknown` fit is never reported as `unfit` or as
  infeasibility.

**Gn. `Evidentc.Realization.Generate` (rebuilt; it keeps the responsibility of #866)**

```lean
structure GenerationInput (m) (need) (conv) where   -- F14, now in scope because signatures are reconsidered
  request : Request
  range : RangeForm need conv
  claims : List Assurance.Claim
  available : List Site
  name : String
  quality : Quality.Requirement
  offers : List (Offer m need conv)

structure Stage where
  name : String                             -- e.g. frontend, Model.toChecked, toRust?; a label only
  site : Option Site                        -- where this stage runs; none for a stage with no site
  siteChosenAt : Option String              -- when this stage's site was chosen (§7 Fd-8)

structure GenerationPath where              -- decided (d): the generation path is recorded
  stages : List Stage                       -- in plan order; stage i is `stages[i]` (§7 Fd-11)

structure GenerationRecord where
  selection : Record          -- by reference
  dropped : List (CandidateId × DropReason)
  support : List (Assurance.Requirement × List Assurance.Claim)
  path : GenerationPath

inductive GenerationRefusal where
  | collisions (cs : List Collision)
  | selection (r : Record) (dropped : List (CandidateId × DropReason))

def Offer.generate (input : GenerationInput m need conv) :
    Except GenerationRefusal (Offer.Generated m need conv)
```

- Kept, restated: `generate_ok`, `generate_ok_iff`, `generate_error`, `generate_perm`,
  `generate_meets_profile` (if `p` stays, see Q-p below), `generate_own_support`,
  `generate_foreign_claim_unused`, `generate_refuse`, `generate_tie`, `generate_within`,
  `generate_best_first`, `generate_of_only`, `report_*`, `mem_supportingClaims_iff_spec`.
- New:
  - `generate_collision`: a collision of `collect` gives `collisions`, and no code.
  - `generate_path`: the recorded stages are the stages that produced `code`.
  - `generate_shared_proof`: two offers with one ImplId at two sites rest on one proof; neither is
    proven without its own CandidateId-keyed code link (§2.4 rule 6).
- **A stage's site is looked up by its position in the plan, not by its name.** The path keeps one
  site per stage (§7 Fd-8, Fd-11), so a plan whose stages run on different sites is stated. Names
  are labels: two stages may call the same function at two sites, and a renamed function does not
  change which site a stage has. The site of the code is the site of the last stage (the printer).
  The single `site` of `Offer.GenerationPath` on `origin/claude/generate-offers`
  (`Evidentc/Realization/Generate.lean:356-360`) is replaced.
- The caller's profile `p` is left out of `GenerationInput` until the shared policy (#856) is
  decided. That is Q-p in §6.

### 5.3 What is dropped (no adapters)

- `Realization.site`, `Realization.claim`, the site index `κ` of `Realization`, and `Fit` reading the site of a realization. `Fit` now takes the site.
- In #870: `Key.thm`, `Key.claim` and `accuracy` in `Key`, and name-based `collides`.
- A single `fit` or `proof` per offer: replaced by paired `entries`.
- `Selection.Decision.duplicateNames`, replaced by `duplicateKeys`.
- `Plan.chosen.site` as the source of the site.
- `FitDecision` with two cases, indexed by a realization: restated with three cases and indexed by
  a contract and a site (§5.2 O1).
- `Offer.chosen`, replaced by `impl`, `contract` and an optional `proof`.
- The positional signatures of `generate` and `selectFeasible`, replaced by `GenerationInput`.
- `GenerationRefusal` as a structure, now an inductive.
- `DropReason` keyed by the realization's name, now by `CandidateId`.
- The name marks `name@site` and `atSite` of b70b6ea. They are not needed once the site is a
  field of the offer.
- Public `Offer.code?`, `Offer.toCandidate` and `toCandidate_spec`, which become private (Rs-3:
  `Offer` is the only source of candidates).

### 5.4 Order of the Draft PRs

| # | Draft | Depends on | Must state | Who decides placement |
|---|---|---|---|---|
| 1 | E1 `Realization` without the site | — | `Fit.meets`, `Fit.serves`, `Fit.of_le` | maintainer (retirement in a placed Evident unit) |
| 2 | P1 `Plan` with `site`, `Lowering` by the function | 1 | the restated `Plan.*` theorems | maintainer (restated theorems in a placed unit) |
| 3 | Rg `Range` | 2 | `bounds_intervals`, `coverCheck_*`, `decideFit_fits_iff` | delegated before 0.1 (new unit) |
| 4 | Select: the candidate key (`duplicateKeys`, an explicit `KeyOrder`); `own` (#853, #828 part) separately | — | the `Candidate.profile` theorems of #828; `selectWith_duplicateKeys_iff` | maintainer (5b) |
| 5 | O1 `Offer` | 2, 3, 4, §2.4 | `plan?_some_iff`, `asks_link`, `asks_eq`, `values_entry`, `candidateId_subject` | **maintainer approval of the new public names**, then one unit per PR (with 6–8 as one feature) |
| 6 | O2 `Collect` | 5 | `collect_*` | maintainer approval of the new public names, then one unit per PR |
| 7 | Fs `Feasible` | 6 | the restated `selectFeasible_*`; `dropReason?_fitUnknown` | maintainer approval of the new public names, then one unit per PR |
| 8 | Gn `Generate` | 7 | the restated `generate_*`, `generate_collision`, `generate_path`, `generate_shared_proof` | maintainer approval of the new public names, then one unit per PR |
| 9 | Trial: derived offers and an independent reference, in a research directory | 8 | §7 Fd-9: a reference built without reading the plan | incubation record |
| 10 | E5 / C5: execution site apart from output language | 2 | the subject names both | maintainer (restates `Plan`) |

Drafts so far: 1 is #871, 2 is #872, 3 is #873, and the key part of 4 is #874.

#866, #847, #844 and #828 (the Offer part) are superseded by 5–8. Their review findings and the
#866 API table are the starting checklist for what each new theorem must keep.

---

## 6. Open design questions

1. **Q1, printer assumptions.** Do a generator-issued `proven` claim's printer and semantics
   assumptions go in `assumptions`, so that the shared policy (#856) must allow them? Or does the
   subject move to the AST value (Gap-1)?
2. **Q2, identity.** Proposed in §2.4 (three identities). Its open questions follow as Q-i1 to
   Q-i9, with Q-i10 in item 31.
3. **Q3, validating D2** (the direction is decided). Which trial falsifies the move? For example:
   one realization with one proof, offered at two sites, must give the result of two hand copies,
   and nothing may read a site of the realization (E1 removes it).
4. **Q4, Rs-2.** Split the ids at the issuer, or revise `Requirement.Serves` (maintainer)?
5. **Q5, Rs-1.** Method C or D for the product, and with it how much over-refusal is acceptable
   (KREF3, KF1, KCONV, KFUN)?
6. **Q6, Rs-3.** Is `Offer` the only exported source of candidates? Does `toCandidate` stay
   internal, and how is a hand-written `Candidate` kept off the product path?
7. **Q7, D3 and #862.** It is decided that an unknown fit is its own drop reason
   (`DropReason.fitUnknown`). Still open: does an unknown fit, or a stopped search (§7 Fd-6), block a
   claim of optimality over the list?
8. **Q8, D4** (predicate plus interval is decided). Is `RangeForm.complete` optional, as in §5.2,
   so that `unfit .domain` is derived only when it is given?
9. **Q9, C5.** Does the subject of a claim name both the execution site and the language? Which
   (site, language) pairs are legal, and who states them: the environment, or the request?
10. **Q10, the trial.** Rebuild step 9 needs a research directory with derived offers and a
    reference built without reading the plan (§7 Fd-9). Is `DeriveExamples` moved there, or is the
    trial written anew against the rebuilt API?
11. **Q11, D7.** Does a provider run at elaboration time (the `Fit` proofs are `Prop`s, [X]
    `:36-38`) while the search runs at run time over the offers already built? Or does the search
    also call providers?

12. **Q-p, the caller's profile.** Does `GenerationInput` take a profile `p` beside the request,
    or does the shared policy (#856) replace it? It is left out until then (§5.2 Gn).
    Where a caller's requirements are checked today: the request's `evidence` (the level of the
    chosen entry's claim and of the code link) and `further` (id, subject, range, level), offer by
    offer before selection (Fs step 5), and again by `Plan.check` at generation. Expressible: levels,
    requirements whose subject and range the caller can write in advance, and the quality's hard
    constraints and objectives. Not expressible: a requirement whose subject is the chosen code
    (the caller cannot write it in advance; only the offer's own code link has that subject); a
    requirement that uses allowed assumptions (kept off the product path); metrics other than the
    error bound (Q-c). The first is what a profile would add, and needs the shared policy. No input
    is accepted and ignored: every field of `GenerationInput` and both fields of `Request` take part.
    A study of how `tested` evidence may count connects here: it changes the rule by which
    `Assurance.check` reads levels, not the types of the rebuild.
13. **Q-f, family theorems.** Who issues the claim of each derived candidate from one family
    theorem, and is a claim of that kind per candidate or shared (§7 Fd-7, §3.5)?
14. **Q-g, Gap-1.** The conditions for issuing `proven` and the treatment of allowed assumptions are
    to be decided separately (decided (b)). The options are those of §3.4 Gap-1.

15. **Q-i1, persistent ImplId.** Outside one elaboration, `m` and `conv` can be named only by
    declaration names. Are names of the specification and the convention acceptable there, being
    names of the interface and not of evidence?
16. **Q-i2, model equality.** Should `Frontend.Model` derive `DecidableEq`, or should records use
    a digest of a canonical printing (a trusted assumption against collisions)?
17. **Q-i3, domain marker.** For merging, is contract equality decided by the interval form only,
    or by a declared marker? Two predicates with one interval then share a marker.
18. **Q-i4, Rs-2.** Does the rule of §2.4 (rules 3–5) replace the interim per-kind ids of §3.3? It
    keeps the status out of the key, keeps today's "weakest decides" over every record with one
    id, subject and range unchanged, and adds that overlapping refutations block. Narrowing it is
    Q-w. Should a kernel proof override weaker records?
19. **Q-i5, execution conditions.** Which vocabulary (device, driver, compiler, flags), and which
    containment order allows reuse? Today there are only the `assumptions` names.
20. **Q-i6, the code link.** What evidence of `code ↔ model` at a CandidateId is enough to adopt
    an ImplId proof at `proven`, given that the printer is trusted?
21. **Q-i7, site and language.** With one `Target` for both, can one WGSL text run at two sites
    (two GPUs)? That needs a separate site type (C5), or the execution site in the subject (§2.4
    rule 8).
22. **Q-i8, several entries.** When one candidate has several fitting entries, which entry
    builds the requirements and `values`, and what does the decision report?
23. **Q-i9, prerequisites and unverified points.** The EvidenceId key needs a comparable contract
    tag (Q-i3) and a vocabulary of conditions (Q-i5). Neither the injectivity of the printer nor the
    absence of digest collisions is verified; neither is assumed above.

24. **Q-w, narrowing "weakest decides" (needs the maintainer).** Should "the weakest record
    decides" be narrowed from every record with one id, subject and range to the records of one
    contract (§2.4 rule 5)? It would let a proven record pass beside a same-id tested record for
    another contract, which today's `Requirement.Serves` refuses. It loosens a placed guarantee
    and is in no Draft step.

25. **Q-t, word types beyond `u32`.** `Realization`, `Implementation`, `Contract` and `Fit` are
    generic in the interface, but a lowering uses main's frontend model and a range form is written
    over words, so the generation path is `u32` only, as on main. Extending it (f32, several words)
    needs the lowering widened to a target-relation contract; no Draft step does it.
26. **Q-c, a static cost.** `Offer.values` gives the error bound only, so an objective on an
    operation count (such as the fewest divisions) is refused as `missingObjective`. This is a
    narrowing from the earlier feasible-selection draft, whose offers also carried the static
    counts of their program. Main has those counts (`Program.staticCost`,
    `Evidentc/Backend/Count.lean`, from #806) but no selection metric over them outside the
    examples. Adding the counts to `values` is additive (a longer value list, new metric
    constants); it is deferred until a requirement that needs it is chosen, and is not part of
    the trial 7 candidate.
27. **Q-n, claims by name.** A claim's range names the model's parameters (`Lowering.range`), so the
    claim, the record's subject and the generated code agree, and the argument order of a convention
    does not change a claim. Positional comparison is used only between two forms indexed by the
    same convention (the range check). A check that reads claims by position must convert names to
    positions by the model's parameter order.
28. **Q-o, how collisions are narrowed.** The plan (§5.2 O2) makes a collision one CandidateId, one
    contract marker and `fits` beside `unfit`. Draft step 6 refuses wider: any difference of claim
    id, fit tag, proof presence or accuracy is a collision. Without a contract marker (Q-i3) two
    entries cannot be shown to be one contract, so merging them on a narrower rule would be an
    unchecked judgement. Narrow to the plan's rule once the marker exists; a claim id is not used as
    a marker, since equal ids do not show one contract.
29. **Q-r, the own-requirements extension.** The rebuild checks each offer's asks and further by
    `Assurance.check` before selection and passes the survivors to `selectWith` under an empty
    profile, so the placed selection unit keeps judging under one profile. The earlier proposal to
    widen that unit to a candidate's own requirements is then not needed on this path.
30. **Q-e, the error metric.** `errorMetric` (step 5) is the first product metric named
    `"maxError"`; main's `Selection.Example.maxError` is an example. They are equal, and a theorem
    should tie them so the two cannot drift.
31. **Q-i10, identity under changed definitions.** Identifying a model, a convention or a proof's
    statement by its declaration name (Q-i1) or by its statement text is insufficient: when a
    definition that the name or the text refers to changes and the text stays the same, the key
    stays the same, and an old record is read for the new meaning. What would close it: include in
    the key the hashes of the definitions the name or statement refers to, transitively (for example,
    the hashes of the referenced constants recorded at elaboration), and refuse a record whose hashes
    differ. Which definitions count, and whether the hash is trusted like the digest of Q-i2, is open.
32. **Q-k, two evidence keys.** Two research lines identify evidence by different keys: one by
    (subject, error definition, argument names), the identity analysis of §2.4 by (subject, contract
    kind). They collide: a record keyed one way cannot be looked up the other way, and two records
    that one key separates the other may merge. They must be reconciled into one key, with the other
    components compared after lookup, before either becomes public API.

---

## 7. Research inputs from other lines of work (findings, not merged facts)

Each item is a finding reported by another line of work and is cited as a finding. The column
**Source** says what was checked here. "Reported, not verified here" means it was reported by
another line of research, has no public record that this document can cite, and was not
independently verified here.

| # | Finding | Source | Where it acts in this design |
|---|---|---|---|
| Fd-1 | Plan generation does not apply the proven rewrites: `Plan.code?` calls `toRust?` / `toWgsl?` directly (`Plan.lean:344-359` at main fee578c) | checked here at main fee578c: `Plan.lean:344-359` (357c838, where it was reported, is an ancestor) | `GenerationPath` records that no rewrite stage ran. The `staticCost` values are those of the unrewritten program (consistent with [D] `Offer.lean:58-60`) |
| Fd-2 | `Transform.Checked` (`Pass.lean:120`) is a different thing that shares a name with the plan path's "checked" program, so the two paths give different ASTs | partly checked here: `Transform/Pass.lean:120` defines `Checked`, and `Plan.code?` uses `Model.toChecked` ([main] `Plan.lean:347`). The AST difference is reported, not verified here | P1 and the lowering helpers keep the two names apart. `GenerationPath.stages` names the path taken. Stating `Plan.Lowering` as a `Checked` instance stays the long-term direction (#373) |
| Fd-3 | Target semantics with NaN and rounding is a set of results, not a function (consistent with `Transform/Repr.lean`'s relational `assumedRust`) | reported, not verified here; consistent with `Transform/Repr.lean` (main) | A future float `Lowering` must state refinement into a set (`outRel`), not equality. The `u32` path is unaffected |
| Fd-4 | `Realizes` already includes coverage, i.e. every input of the domain has a representation (`Realization.lean:102`) | checked here: `Realization.lean:102` (main) | Rg's `DomainForm` is stated over words without a separate coverage obligation |
| Fd-5 | Pruning by "lower bound > best" is sound only when ties are refused. With "≥", all 438 ties in 3600 synthetic cases were missed | reported, not verified here | Search algorithms: under `leastName`, pruning must keep candidates whose bound equals the best |
| Fd-6 | An exhausted budget is "unknown": neither optimal nor infeasible. Flat lists of tens of candidates can be enumerated fully | reported, not verified here | `SearchOutcome` (C6) reports `stopped` as unknown. A full enumeration of the given list is the default for small lists, so `generate_best_first` applies to the whole list |
| Fd-7 | Each derived candidate needs its own claim. Who issues a claim from a family theorem (one theorem covering many candidates) is open | reported, not verified here | §3.2 and Gap-1. Proposed as Q-f in §6 |
| Fd-8 | A plan record needs: references to its stages and their order; the site of each stage that has a choice; an index argument when it is ambiguous; the time at which the site was chosen when two sites are possible; the allowed alternatives; and the allowed capabilities (absent means none) | reported, not verified here | `GenerationPath` (Gn). Capabilities absent means none: no capability is assumed by default |
| Fd-9 | Errors in stage order and in indices passed the transforms, and CPU and GPU agreed with each other. Only a reference built without reading the plan caught them | reported, not verified here | Rebuild step 9: the trial must include a reference independent of the plan (`docs/architecture.md:37-39`) |
| Fd-10 | Identifiers are lookup keys only. Acceptance is by contract implication, because today the weakest record with the same id wins (`Requirement.Serves`, `Assurance.lean:1824`; Rs-2) | partly checked here: `Assurance.lean:1824`, `:2298-2302` (main); #867 `P10_limit` (Draft, `8884eb3`) | Lookup keys are derived from the EvidenceId parts (§2.4); `Realization.claim` is removed (§5.3). Acceptance on the product path stays `Assurance.check` until the maintainer decides Rs-1 and Rs-2 (Q4, Q5) |
| Fd-11 | When only some stages of a plan move from GPU to CPU, neither the public type nor the count of sites run shows it | reported, not verified here | `GenerationPath` records the site of each stage (Fd-8), not only of the plan: `stages[i].site`, looked up by the stage's position in the plan, never by the function's name (§5.2 Gn) |
| Fd-12 | With the same function body, adding one `mod` line and an unlisted file to a generated crate changes the values | reported, not verified here | A function's guarantee and a generated library's guarantee are separate subjects; generation records the full file list and checks the files against it |
| Fd-13 | The WGSL linker used downstream orders functions differently between runs. Each function's text is the same; the set of lines of the output is the same only when at most one linked module carries directives (`enable`, `requires`, `diagnostic`), since with directives in several modules the lines can differ beyond their order (how the linker combines directives is not verified here) | reported, not verified here | Records distinguish byte equality, equality after a stated normalisation, and semantic equality, and say which one a check used |
| Fd-14 | Gaps met by downstream users: calling a built-in with two or more arguments (such as `pow`) under an assumption; returning a `vec3`; `smoothstep` with literal edges is refused; the IR has no loop that ends early and no integer square root | reported, not verified here | Frontend and IR coverage, outside the rebuild's steps; each is a separate extension with its own contract |
| Fd-15 | A worked case of choosing a method by input range: one paint computation uses a ratio of absorption to scattering. With the requirement "the 8-bit display is off by at most one step", the default formula meets it for ratios up to about 4,095 (exhaustively over f32, CPU), and a stable formula is needed above. The ratio actually reaching the computation is at most about 55, set by a table of pigments and by mixing in proportions in [0, 1], not by the type | reported, not verified here; CPU f32 only, the GPU path was not measured | The range is a property of the inputs' source, so it belongs in the request's input range (Rg), not in the type; selection picks the default formula for the stated range and must refuse it for a wider one. The error budget is in display steps, not ULP, so the metric must say its unit |
