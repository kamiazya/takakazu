# Traceability of the generation record (claude/generate-offers @ 3f695319)

Research notes, not a design decision: an analysis of what the rebuilt generation record traces, read from the draft branch at the commit named; nothing here is implemented.

Source: `git show 3f695319:Evidentc/Realization/{Offer,Collect,Feasible,Generate}.lean` and their
`*Examples.lean`, plus `Plan.lean` (`subject`), `Select.lean` (`Record`), `std/Evident/Verification/
Assurance.lean` (`Claim`, `Requirement`, `Status`). Toolchain file: `leanprover/lean4:v4.36.0`.
Tags: **[F]** fact read in the source, **[I]** my inference.

Result of `Offer.generate input` on success: `Offer.Generated = { chosen : FeasibleOffer, code : Code,
record : GenerationRecord }`. Record fields [F]: `chosen : CandidateId` (lowered model + site),
`claim : String` (entry's claim id), `support : List (Requirement × List Claim)`, `dropped`,
`selection : Record CandidateId`, `tieRule`, `path : GenerationPath`, `merged : List String` (label).
`GenerationRecord` derives nothing (no `Repr`/`DecidableEq`/JSON) [F]; nothing in the repo consumes it
outside `Generate.lean`/`GenerateExamples.lean` [F, `git grep`].

## 1. What a reader can trace

| Item a reader wants | Where in the record / result | Guarantee |
|---|---|---|
| (a) generated text | `g.code` (value). In the record: in clear inside `support`, as the subject `"<site>: " ++ code.print` of the code-link and entry requirements and of their supporting claims | `generate_ok` (code = `Plan.check` = `Plan.toRust?`/`toWgsl?` output), `generate_own_support` (subjects are `subject site g.code.print`) [F] |
| (a) text of dropped / refused candidates | only `sha256:<hex of "<site>: "++text>` in `dropped`, `selection`, refusals; printer messages likewise | `report_subjects`, `reportDrops_subjects`, `reportRequirement_fields` [F] |
| (a) code function name | only inside the printed text; no field | `generate_ok` (printed under `input.name`) [F] |
| (b) claim id of the entry | `record.claim` | `generate_own_support` (claims for entry req. have `id = record.claim`) [F] |
| (b) claim id of the code link | `support[0].1.claim = "code-link"` | `generate_own_support`, `Offer.asks_link` [F] |
| (b) claims that serve each requirement | `support[i].2` (full `Claim`: id, status, evidence, scope, premises, assumptions, subject, domain) | `generate_ok` (non-empty, ⊆ `input.claims`, `Serves`, `ServesSpec`) [F] |
| (b) tested vs proven | requirement level `support[i].1.required = request.evidence.toStatus`; each claim's `status` | `generate_meets_request` [F]. Code is only emitted with an `Entry.proof` present (`plan?_none_of_proof`, `dropReason?_noProof`) [F] |
| (b) the Lean proof / theorem behind the Fit | **not in the record.** Proof is `g.chosen.proof` / `chosen.entry.proof` (a `Prop` value, unnamed); `Fit` is `chosen.entry.fit`. Theorem name exists only if a caller wrote it into free-text `Claim.evidence` (fixtures leave it `""`) | none links `Claim.evidence`/`claim` id to the proof term (Q-i3, stated open) [F] |
| (b) the contract (domain, accuracy) | **not in the record** (predicate; only via `g.chosen.offer`, not printable) | `generate_merged` says it is the only offer with that key [F] |
| (b) axioms of the proof | **not recorded, not visible** to generation | stated in `Generate.lean` doc [F] |
| (c) site Rust / WGSL | `record.chosen.site`, `record.path.site`, subject prefix `rust:`/`wgsl:` | `generate_path`, `generate_own_support` [F] |
| (c) execution path | `record.path.stages = ["Offer.collect","Offer.selectFeasible","Plan.check", printerStage site]`, `siteChosenAt = "offer"` | `generate_path` (equals that constant) [F] |
| (c) concrete device (which GPU / CPU, WGSL language version) | **not recorded**: "one WGSL text at two GPUs is one candidate" (E5/C5 later) | — [F] |
| (d) evidence level asked | `support[*].1.required` | `generate_meets_request` [F] |
| (d) further requirements | `support` entries after the first two | `generate_ok` (`support.map (·.1) = feasibleProfile`), `generate_further` [F] |
| (d) input range | `support[0..1].1.domain = Lowering.range bounds` (lowered form, not the `RangeForm` as written) | `Offer.asks_link` [F]; reconstructing the caller's form needs the lowering [I] |
| (d) available sites | **not recorded** (only indirectly via `siteUnavailable s` drops) | `dropReason?_siteUnavailable` [F] |
| (d) quality requirement | `tieRule`, `selection.comparison`/`decision`; hard bounds and objectives **not recorded** | `generate_meets_hard`, `generate_within`, `generate_tie` [F] |
| (d) profile | `selection.profile` (`some []` on success [I, via `selectWith_profile`]); a non-empty profile refuses, so success implies `[]` | `generate_profile`, `generate_ok_profile` [F] |
| (d) offers considered / dropped | `selection.considered`, `dropped` (by `CandidateId`, sorted), collision labels | `mem_dropped`, `dropped_names`, `generate_collision`, `generate_perm` [F] |
| (e) commit / toolchain / evidentc version | **not recorded** | — [F] |
| (e) link file on disk ↔ record | **not recorded**; no writer in these modules | — [F] |

## 2. Gaps

G1. **Axioms of the proof are invisible.** [F] `Entry.proof` is a value; generation cannot inspect
it. Wrong conclusion: "`status = proven` + a code emitted ⇒ proved from standard axioms", while the
proof might use `sorryAx`, `native_decide` (`Lean.ofReduceBool`) or a local `axiom`. Responsibility:
not the generation step (it only receives a term); belongs to the module stating the proof and to the
build manifest that records `#print axioms` per proof. Smallest change: give `Entry` (or `Claim`) a
field naming the declaration of the proof, and have the manifest writer record that declaration's
axiom list, checked against an allow-list in CI.

G2. **No link between proof term and claim/evidence text.** [F] `Entry.claim` and `Claim.evidence`
are free text; nothing checks they name the contract or the theorem (Q-i3). Wrong conclusion: reading
`evidence = "scale.direct.realizes"` and believing that theorem is the one the plan used. Inside the
generation step's model (it pairs entry and claim). Smallest change: a declaration name on `Entry`
plus a theorem/`#guard` that the selected entry's name equals the supporting claim's evidence.

G3. **Text by digest, and the digest is of the subject, not of the file.** [F] Drops/refusals carry
`sha256(siteName ++ ": " ++ text)`. Wrong conclusion: `sha256sum` of a written `.rs`/`.wgsl` file
should match the reported digest; it never does (prefix, and files may add newline/headers). Also no
collision freedom is assumed. Responsibility: generation (its report format). Smallest change:
document/report the digest of `code.print` alone next to the subject digest, or name the hashed
string's form in the field.

G4. **Successful record holds the text in clear but no file identity.** [F/I] The record has the
text inside `support` subjects, but no path, no file digest, no writer. Wrong conclusion: a file in
the tree whose content looks right is "the" generated, checked code; a hand edit or a later printer
version would go unnoticed. Responsibility: writer of generated files / build manifest. Smallest
change: the writer emits a manifest entry `{path, sha256(file bytes), sha256(code.print),
record.chosen, record.claim}` and a check recomputes it (`Evidentc.Fingerprint` already exists for
layer digests [F]).

G5. **No commit / toolchain / printer version.** [F] Wrong conclusion: two records with the same
`CandidateId` and claim imply the same text across commits; the subject depends on the printer
(`Plan.lean`: "the subject is the printed text, so it changes with the printer"). Responsibility:
build manifest (generation is pure and cannot know its commit). Smallest change: manifest fields
`git rev`, `lean-toolchain`, lake-manifest hash next to each record.

G6. **Printer correctness is trusted.** [F] "that the printed text means that value in the target
language is the printer's, and is not proved"; the code link claim is the stand-in (Q-i6, provisional,
fixtures use empty evidence). Wrong conclusion: `proven` on the entry ⇒ the Rust/WGSL text is proved.
Inside generation's model (it asks the code link); content of that evidence is open.

G7. **Path stages are hand-written labels.** [F] `GenerationPath.at` returns constant strings;
`generate_path` proves equality to that constant, not that those functions ran. Wrong conclusion:
renaming/adding a stage keeps the record truthful automatically. Inside generation. Smallest change:
a `#guard`/test that the names resolve to existing declarations (e.g. via `decl_name%`).

G8. **Caller's requirement only partly recorded.** [F] `available`, quality hard bounds/objectives,
`name` (as a field) and `RangeForm` as written are absent. Wrong conclusion: a reader cannot tell
whether WGSL was dropped because unavailable or never offered when there is no drop entry; or what
hard bound the "within" claim was against. Inside generation. Smallest change: copy those input fields
(they are data, not generated text) into the record.

G9. **Execution site is coarse.** [F] `Site` = language (`rust`/`wgsl`); no device/adapter. Wrong
conclusion: a WGSL proof result applies to a specific GPU's behaviour. Belongs to the later site step
(E5/C5) and to the runtime manifest.

G10. **Record not serialisable.** [F] `GenerationPath` derives `Repr`, but `GenerationRecord` derives nothing and
there is no JSON form. [I] Any written trace today needs hand-written printing, so G4/G5 have no carrier
yet. Smallest change: derive `Repr`/`ToJson` (Code needs one too).

## 3. Theorems that guarantee trace properties, and their limits

- `generate_ok` [F]: code = `Plan.check`/printer output for the chosen plan; record = `recordOf`;
  support requirements = `feasibleProfile`; every listed claim is at hand and serves (`ServesSpec`).
  Not: that the support lists every serving claim beyond the filter; anything about axioms, printer
  semantics, files, versions.
- `generate_path` [F]: path equals the constant for the chosen site. Not: that the stages executed,
  nor any device.
- `generate_own_support` [F]: first two support entries are code link and entry claim, with ids and
  subject = the returned text at the chosen site. Not: that the claim's `evidence` names the proof;
  the levels (see `generate_meets_request`).
- `generate_foreign_claim_unused` [F]: a claim about another text cannot be the support of the
  entry. Not: about the code link claim (stated for entry id only); not that the "same text" claim
  was honestly produced.
- `generate_shared_proof` [F]: the proof holds for every offer with the same `ImplId`, but the code
  link for its own site/text is satisfied. Not: a link for the other sites.
- `generate_meets_request` / `generate_meets_hard` / `generate_further` [F]: levels and further
  requirements hold; hard bounds met. Not: what those bounds were (not in record).
- `generate_merged`, `generate_collision`, `generate_perm`, `sortCollisions_sorted` [F]: one offer per
  key; result independent of offer order. Not: that two keys print different texts
  (`duplicateSubjects` handles that at selection).
- `report_excluded`, `report_decision_eq`, `reportExclusion_eq`, `reportDecision_eq`, `report_same`,
  `reportRequirement_fields`, `reportDrops_keys`, `report_subjects`, `reportDrops_subjects` [F]:
  reports keep keys, ids, levels, domains, order; every subject/printer message there is `sha256:`.
  Not: that the digest is recomputable from a file (G3), collision freedom, or that the success
  `support` is hashed (it is in clear).
- `plan?_none_of_proof`, `dropReason?_noProof` [F]: tested-only evidence never yields code. Not: what
  the proof depends on (G1).
- `Offer.code?_eq_of_candidateId` [F]: same key ⇒ same unchecked text under every name. Not: across
  printer versions/commits (G5).
