# Three identities for realization candidates: implementation, candidate, evidence

Read-only design analysis. Refs: main `fee578c`, #866 `1805fe4`, #870 `f8f6586`, design note
`03092c4`, #867 `8884eb3` (not assumed merged). `R`/`A`/`P` = main's `Realization.lean`,
`Assurance.lean`, `Plan.lean`; `O` = #866 `Offer.lean`; `DSE` = #870
`DeriveStructureExamples.lean`; `RE/` = #867 `RealizationEvidence/`; `IA` = the design note.

## 1. Is the theorem-name key compatible with realizations that need no proof?

**No.** The key component `Key.thm` (DSE:185-191) exists only when there is a proof term that is
a global constant. Concretely, with the current types:

1. On main, a `Realization` cannot be built without its proof: `realizes` is a field
   (R:139), and the only identity fields beside it are `name` "for reports" (R:121) and
   `claim`, free text that "binds nothing" (R:125-130). A realization without a proof is
   therefore not a `Realization` at all. In #867 it is a different type: `CandidateRealization`
   with no proof field (RE/DesignB.lean:22-31), or `Impl'` + `Link'` whose `proof` is
   `level = .proven → …` and is vacuous at `tested` (RE/DesignC2.lean:24-28, :42-52; used as
   `proof := fun h => nomatch h` in RE/Properties.lean around P10).
2. #870's `Proved` also requires `realizes` (DSE:227). `prove` takes `h : Realizes …` (DSE:252-257)
   and `proved_of` applies `theorem_id% $h` (DSE:261-266), which calls
   `realizeGlobalConstNoOverloadWithInfo` on an identifier (DSE:212-214). For a tested-only
   candidate there is no `h`, so there is no identifier to resolve. The only remaining routes
   are a placeholder text in `thm` (`prove` accepts any text, DSE:121-123), which makes every
   proof-less candidate share one meaningless component, or the id of an evidence record, which
   puts the evidence's identity into the candidate's identity.
3. Even with a proof, the name is not identity of anything the kernel sees:
   - Proof irrelevance: two proofs of one `Realizes …` are definitionally equal, so two
     `Realization` values that differ only in `realizes` are the same value. A key that differs
     on `thm` separates values that the kernel identifies.
   - A proof written inline (`realizes := by decide`) has no declaration name;
     `theorem_id%` rejects it.
   - The binding of `thm` to the proof is made only by `proved_of`. #870 records this itself:
     a `Proved` literal with a changed domain and the old `thm` is silently merged (DSE:121-125).
4. Using the name puts evidence into the candidate's identity. Two theorems about one code
   give two keys, and the selection then refuses the whole call with `duplicateSubjects`
   (DSE:60-62; `Decision.duplicateSubjects`, `Evidentc/Realization/Select.lean:458-460` on main).
   This is the symptom: one implementation at one site appears as two candidates because it has
   two pieces of evidence.
5. The claim id in the key (DSE:187) is free text too. Records are read by exact `id` and
   `subject` (`Requirement.Reads`, A:1673-1674). Two separate problems follow from that:
   - **Weakest decides.** Among records with one id, one subject and one range, the weakest
     decides, and a refuted record defeats every ask it reads unless its range is provably
     elsewhere (A:2298-2305, A:1114). This rule is a protection: it does not assume ids are
     unique, which nothing checks. It is kept below.
   - **P10.** A record for a *weaker contract* supports an ask for a *stronger* one when both use
     one id. Under one id, tested evidence for `within 2` adopts the false `exact` contract
     (`P10_limit`, RE/Properties.lean:288). Computing the id from the contract (`contractId`,
     :302; `P10_fixed`, :307) blocks this, but only by exact equality: an `exact` record is then
     not read for a `within 2` ask either.
   So ids can only be lookup keys. Whether a record supports or blocks an ask must be decided by
   contract implication (§2).

## 2. Three identities

| Identity | What it names | Components | Decided by | Not in it |
|---|---|---|---|---|
| **ImplId** | the function that is implemented, as code | the lowered model (`Frontend.Model`, compared structurally; today `modelBEq`, kernel-sound by `modelBEq_sound`, DSE:160-180), plus the type indices `m`, `I`, `conv` that fix how the model is called (`Lowering.agrees`, P:310) | kernel, inside one elaboration (model equality gives pointwise equal `impl`: `impl_eq_of_model_eq`, DSE:247-249). For records that persist, a digest of a canonical printed form of the model plus the names of `m` and `conv`: elaboration-time text, not proved injective | proof, theorem name, claim id, domain, accuracy, site, display name |
| **CandidateId** | one thing that the selection can choose and generate | ImplId + execution site + output language (D8: `Site := Backend.Target` today, P:156, Split.lean:44-47) + lowering/convention (the convention is a type index of `Offer`, O:97, so inside one call it is fixed by type) | kernel (`Target` has `DecidableEq`; the model as above). The subject text `subject site code.print` (P:165) is computed from CandidateId by `Plan.code?` (P:344-359), not written by anyone | contract, evidence, verdict, display name |
| **EvidenceId** | what one piece of evidence establishes | lookup key: subject (an ImplId or a CandidateId) + the contract kind, a **closed enumeration** (for accuracy, `Realizes`) that the ask side computes from structure, never text a writer types. A record of unknown kind is not dropped and is not treated as a collision: it is reported and refuses the ask. Compared after lookup, not in the key: the contract (domain, accuracy), the input range (`Assurance.Domain`, A:686), execution conditions (environment, toolchain, device; empty for environment-independent evidence), and the status (proven / exhaustive / measured / tested / assumed / refuted). The status is writer-supplied, so it is **never part of the key** | proven-in-Lean evidence: a kernel term whose identity is its *statement* (its type), never its declaration name. Records (`Assurance.Claim`, A:954-963): text, looked up by key, then judged by the rule below | candidate's display name |

What each identity is used for:

- **Dedup and collision use CandidateId only.** Two offers with one CandidateId are one candidate,
  whatever their names, theorems or claim ids. Contracts and evidence are attributes of the
  candidate. They are never part of its key.
- **The fit uses the contract.** The fit is contract against need: covers, accuracy implication,
  site admissible (R:153-160). It is decided logic and independent of the environment. It is
  not evidence.
- **Acceptance uses EvidenceId through implication, in both directions.** Records are looked up
  by subject and contract kind, never by status. The id string is never compared as proof of
  anything (IA:242-245, R1). An ask (subject S, contract C, range D, conditions E, level L) is
  judged as follows.
  - **Support.** A record supports the ask when all of these hold:
    - its subject is S, or the ImplId of S when the record is environment-independent;
    - its range covers D (`Requirement.covers`, A:1687-1692);
    - its contract C' implies C: the domain covers and the accuracy implies
      (`Accuracy.implies_sound`, R:91-93);
    - its conditions contain E;
    - its status is at L or higher.
  - **Refutation.** Refutations are looked up under both S and ImplId(S), as on the support
    side. A refuted record with contract C' blocks the ask when C implies C' and its range
    overlaps D (it is not provably disjoint, as `Requirement.elsewhere`, A:1697-1701). It blocks
    whatever its execution conditions and *whatever status the other records claim*. A refutation on a CandidateId (for
    example a measurement on one device) blocks adopting the ImplId proof at that site.
  - **Which record decides.** Several records can match by implication. The ask is met when at
    least one supporting record exists and no refutation blocks. Today's rule is kept unchanged on
    top: the weakest decides over *all* records with one id, subject and range, whatever their
    contract (`Requirement.Serves`, A:1824-1826; A:2298-2302). A same-id tested record for another
    contract still stops a proven-only pass. Narrowing this is open (§5.4).
- **R2 is fixed in the rule, not in the key.** Putting the status into the key would let a
  proven ask stop reading tested and refuted records. Because the status is writer-supplied,
  claiming another status would then escape a refutation. The proposed rule is: the ask is met by
  a supporting record at or above its level; today's weakest-decides over id, subject and range
  still applies, whatever the contract; and any refuted record found under S or ImplId(S) whose
  range overlaps blocks, whatever its status or conditions.

## 3. How evidence attaches

- **Proven and environment-independent: keyed to ImplId, shared across sites and candidates.**
  - A proof of `Realizes m I.readIn I.readOut D A impl` mentions neither a site nor a language.
    Once the site leaves `Realization`, the proof applies at every site by its type. The proof
    itself needs no record and no id.
  - Every CandidateId with this ImplId (Rust or WGSL) may use it as *one premise*.
  - **An ImplId proof alone never makes any CandidateId proven.** The proof is about the model's
    value. That the printed text in the target language means that value is the printer's
    responsibility, trusted and not proved (P:146-148). Adoption at a site always also needs a
    CandidateId-keyed link: the code at that site corresponds to the model (D6, IA:77). This link
    may depend on the environment (toolchain, GPU runtime), and a refutation on the CandidateId
    blocks it (§2). `Offer.asks` (§4) must always emit this link requirement, at the ask's
    level, so a tested ask also needs a link record (content provisional until Q-i6).
- **Measured and tested: keyed to CandidateId and execution conditions, never reused elsewhere.**
  - An error bound observed on one device with one driver holds only under those conditions.
  - Reuse requires the use's conditions to lie within the recorded ones (exact match until a
    subsumption order exists), and never another CandidateId, even with the same ImplId.
- **Never across another realization or input range.**
  - Another realization: the subject is structural, not the claim id (cf. P:118-121).
  - Another range: `covers` requires asked ⊆ recorded (A:1687-1692); narrower never serves.
  - Another contract: implication only, in one direction (§2). The P10 gap closes because a
    `within 2` record does not imply `exact`.
- Derived conclusions (`deriveFromAbout`, A:1118-1123) keep their premises' subjects and keys.
  A conclusion about a CandidateId may rest on ImplId premises (environment-independent) and on
  CandidateId premises. The reverse is not allowed.

## 4. Consequences

### On main's `Realization.lean` (proposal; every point here is a kind-5b change or a retirement under IA:325)

- Split the structure into three parts:
  - `Implementation I`: `impl : I.ρ → I.σ` and a display name.
  - `Contract m I`: `domain : α → Prop`, `range` (the predicate with an interval form, D4),
    `accuracy`, and the derived `Contract.Holds impl := Realizes …` (as `Contract'.Holds`,
    RE/DesignC2.lean:37-38).
  - `Realization := Implementation × Contract × proof of Holds`, the proven special case. Keep it
    as it is in meaning, so `Fit.meets` and `Fit.serves` (R:167-179) are unchanged. #867's round
    trips show the existing proven values survive (`realizationOf_implOf'`, RE/DesignC2.lean:103;
    `toSub`/`ofSub`, RE/DesignB.lean:54-60).
- Remove `site` (R:124). `Fit` takes the site as an argument:
  `Fit need (c : Contract m need.interface) (s : κ)` (or `Fit need r s`), with
  `site : need.sites s = true` (R:160).
- Remove `claim : String` (R:125-130). The ask is computed from subject, contract, range,
  conditions and level; the lookup key is derived from subject and contract kind only.
- #867's `Impl'` still carries `site` (RE/DesignC2.lean:27); here the site belongs to
  CandidateId. C′'s `Link'` already checks the site against the need (:47).

### On `Plan.lean`

- Index `Lowering` by the `Implementation`, not the `Realization` (P:302-310): one per ImplId.
- `Plan.code?` takes the site from the plan or offer, not from `p.chosen.site` (P:349).
- `claimRequirement` (P:367-372) builds its subject from CandidateId and its contract from the
  offer's entry. It never reads `p.chosen.claim` (P:369).

### On the Offer API (#866, rebuilt)

```lean
inductive FitDecision (need) (c : Contract m need.interface) (s : Site) : Type where
  | fits (h : Fit need c s) | unfit (why : FitReason) (h : ¬ Fit need c s)
  | unknown (why : FitReason)                         -- D3; today two cases, O:90-92
structure Offer (m) (need : Need Site α) (conv : Convention need.interface) where
  impl     : Implementation need.interface
  lowering : Lowering conv impl                        -- per ImplId
  site     : Site                                      -- was Realization.site (R:124)
  language : Target                                    -- D8, separate from the site
  entries  : List (Entry need impl site)               -- contract, fit, proof, kept paired
  label    : String                                    -- for reports only
structure Entry (need) (impl) (site) where
  contract : Contract m need.interface
  fit      : FitDecision need contract site
  proof    : Option (contract.Holds impl.impl)         -- proven evidence, env-independent
def Offer.implId      (o) : ImplId      -- from o.lowering.model
def Offer.candidateId (o) : CandidateId -- implId, site, language
def Offer.asks (o) (e : Entry …) (req) (b : Bounds need conv) (code) : List Assurance.Requirement
  -- built from the one fitting entry e; always includes the D6 link
```

- **Contracts stay paired.** One candidate holds a list of (contract, fit, proof) entries. A flat
  "fits if any contract fits" would lose which contract, proof and `values` (the accuracy and the
  selection criteria, O:169-173) belong together. Requirements and `values` are built from the
  fitting entry that is used. A `Profile` is a conjunction (A:1670), so "one of the contracts"
  cannot be written as a requirement today. Choosing the entry before building requirements is
  open (§5.8).

- `Offer.toCandidate` (O:187-193) names the selection candidate by `candidateId`, not by
  `o.chosen.name` (O:191).
- `Selection.Candidate` gains a key. `Decision.duplicateNames` becomes `duplicateKeys`
  (Select.lean:457 on main). **Keep `duplicateSubjects`** (Select.lean:458-460). The subject is a
  function of CandidateId, but the safety needs the converse, that distinct CandidateIds give
  distinct subjects. That fails: `subject site code.print` (P:165) depends on a printer that is
  not proved injective, and after D8 the same WGSL text at two GPUs gives one subject.
  Alternatively, put the execution site into the subject.
- `DropReason.undecided why`: an unknown offer is reported. It is never a candidate and never
  dropped as unfit.
- The tie rule orders by key, or by a stated order, never by the display name (IA:347-350).
- An entry's `proof` and the D6 link are both required when the asked level is `proven`. This keeps #867's guarantee that the
  proven path is not weakened (README result 2).

### What #870 must change

- `Key` (DSE:185-191):
  - Drop `thm` and `claim`.
  - Move `accuracy` to the contract.
  - Keep `site` and `model`, and add the language. The result is CandidateId.
  - `theorem_id%` (DSE:212-214) can stay as provenance in the report label. It is not part of
    identity.
- Split `Proved` (DSE:220-230) into an implementation with its lowering (`model`, `arity`,
  `agrees`, `impl`), a contract (`domain`/range and `accuracy`) and an optional proof.
  `proved_of` builds the proof part only.
- `collides` (DSE:433-434) treats a different `name` as a collision. Names become labels, so a
  different name merges and both labels are reported.
  - A collision is one CandidateId with one contract marker and contradictory decided verdicts
    (`fits` and `unfit`). These can arise only because the domain predicate is compared through a
    marker.
  - With one CandidateId and different contracts, the offers are one candidate with several
    entries. Each entry keeps its contract, fit and proof, and none is flattened (§4).
  - `unknown` beside `fits` for one contract is not a collision: `fits` carries a proof. #870
    currently makes the `square` pair collide (DSE:65-68).
- `Placed.same_of_key` (DSE:353-358) already states exactly CandidateId semantics: the same site
  and pointwise the same implementation. Keep it, re-stated on the new key.
- Fix the silent merge of DSE:123-125: once the domain is part of the contract and not hidden
  behind `thm`, a changed domain is a different contract and is never merged by name.

## 5. Open questions

1. **Persistent ImplId.** `m` and `conv` are type indices. Outside one elaboration they can only
   be named by declaration names, which are text again. Is a name of the specification `m` and
   of the convention acceptable there, given that these are names of the interface and not of
   evidence?
2. **Model equality.** `Frontend.Model` derives only `Repr` (`Evidentc/Frontend/Term.lean:59`,
   `:65`). Should it derive `DecidableEq`, or should records use a digest of a canonical
   printing? A digest is a trusted assumption against collisions.
3. **Domain marker (Q2, IA:347-350).** The predicate is a `Prop`. Should contract equality for
   merging use the interval form only, or a declared marker? Two predicates with one interval
   then share a marker.
4. **R2.** Should §2's rule replace the interim per-kind ids (IA:246-250)? Narrowing "weakest
   decides" to one contract (so another contract's tested record no longer weakens) loosens
   `Requirement.Serves` (A:1824): it needs the maintainer. So does a kernel proof overriding.
5. **Execution conditions.** What vocabulary describes them (device, driver, compiler, flags),
   and what containment order allows reuse? Today only `assumptions` names exist (A:960).
6. **The site-correspondence link (D6).** What evidence of `code ↔ model` at a CandidateId is
   enough to adopt an ImplId proof at `proven` there, given that the printer is trusted
   (P:146-148)?
7. **Site and language (D8).** With one `Target` used for both, can one WGSL text run at two
   sites, for example two GPUs? Such a case needs a separate site type.
8. **Several entries.** When one candidate has several fitting entries, which entry builds the
   requirements and `values`, and what should the decision report?
9. **Prerequisites and unverified points.** The EvidenceId lookup key cannot be built until
   contracts have a comparable tag (item 3) and execution conditions have a vocabulary (item 5).
   Two points are unverified: that the printer is injective (assumed nowhere above), and that a
   digest has no collisions (item 2).
