# Backend records

The admission records of [the backend lifecycle policy](../backend-lifecycle-policy.md).

**These are records, not design documents.** `AGENTS.md` asks design documents to describe the intended design and not to carry status. A record is different: like the hand assessments in `governance/records/`, it is evidence bound to a pinned revision, and its statuses are statements about that revision only. A record is replaced at a new revision when its evidence changes, not edited to track progress; progress and open questions belong in issues. Records are prose: there is no machine-readable form of them and no evaluator; either is considered separately, once a need is shown.

**Layout.** One directory per backend. Its `README.md` is the backend record; every other file of the directory is the record of one fragment, named after the fragment, and holds that fragment's stage. Adding a fragment adds one file and changes no other record, which is what a delegated fragment addition may do ([Delegated fragment additions](../backend-lifecycle-policy.md#delegated-fragment-additions), condition 9).

| Backend | Backend record | Fragment records |
| --- | --- | --- |
| Rust | [rust/README.md](rust/README.md) | [`u32`](rust/u32.md) |
| WGSL (emitted as WESL) | [wgsl/README.md](wgsl/README.md) | [`u32`](wgsl/u32.md) |

This table is an index for readers; a delegated fragment addition does not update it, and the directory listing is authoritative.

## Statuses and labels

A condition has one status: `met`, `unmet`, `not applicable` or `unknown`. Each piece of evidence has one label:

- **proven**: a Lean theorem, named with its file, whose axiom report is committed; relative to the assumptions the record lists;
- **tested**: a recorded run, with its tools, environment and counts, over finitely many inputs;
- **assumed**: a reading of a specification, or an attestation, that nothing checks;
- **unknown**: no evidence of an accepted kind at the current identity.

`unknown` is never written as `met`, and a reading by an agent is marked as a reading and leaves a judged condition `unknown`.

## Inheritance

Items that every fragment of a backend shares are written once, in the backend record (the directory's `README.md`), and each fragment record states only its delta:

1. **What is inherited.** Consumer requirements and uses, alternatives, benefit of adoption, the maintained surface, external dependencies, verification cost, re-evaluation conditions, the maintainer's attestations with their scope, the delegation scope, the assumptions, the target environments, and the backend's open problems.
2. **Scope.** An inherited item applies to a fragment only where its stated scope covers the fragment. An item whose scope does not cover it is `unknown` for that fragment until the fragment record states it.
3. **Override only with evidence.** A fragment record may narrow an inherited item (fewer environments, a smaller consumer) or replace it with its own evidence. It never raises an inherited `unknown` to `met` without evidence of an accepted kind of its own, and never drops an inherited assumption or open problem.
4. **Open problems propagate.** An open problem of the backend record is an open problem of every fragment it covers; an open problem of a fragment stays with that fragment.
5. **Staleness.** An inherited item is stale for a fragment when any component it depends on is stale ([Revalidation](../backend-lifecycle-policy.md#revalidation-suspension-and-retirement)); the fragment's own evidence keeps its own identity.

## Format

### Backend record

| Field | What it holds |
| --- | --- |
| Backend | The target and what is emitted. |
| Revision | The commit the record was made at. |
| Lifecycle status | Not the stage of each fragment (that is in the fragment's own record); only what applies to the backend as a whole, for example that its existing fragments are *transitional* ([Applying this policy to existing backends](../backend-lifecycle-policy.md#applying-this-policy-to-existing-backends)). |
| Consumer requirements and uses | What consumers need from this backend, and where it is used, with evidence. |
| Alternatives | Other targets or approaches that could meet the same need, and what was compared. |
| Benefit of adoption | The maintainer's attestation, or `unknown`. |
| Maintained surface | The files of the backend, with sizes at the revision. |
| External dependencies | Toolchains, crates and runtimes, with pinned versions and where they are pinned; licences. |
| Verification cost | CI jobs and observed durations, with the run they were read from. |
| Assumptions | What the proofs are relative to and nothing checks. |
| Target environments | The environments stated, and what each was checked or run on. |
| Attestations | The maintainer's attestations: proposition, scope, date, link. |
| Delegation scope | The IR families and property classes for which further fragments may be added under the delegation, written by the maintainer; or none. |
| Open problems | Failed evidence, with its resolution record or marked open. |
| History | Evidence kept but not current, with why it is not current. |
| Re-evaluation conditions | The triggers that make this record stale, and the decisions due. |

### Fragment record

| Field | What it holds |
| --- | --- |
| Fragment | IR families, claimed properties, refused features with their refusal kinds, stated environments. |
| Stage | The fragment's stage (or *transitional*), with `productionReady` where set, and the level requested: admission, support or production. |
| Profile | Every condition: applies, status, evidence (path and theorem name, or record and run), label, identity. |
| Delta | Only what differs from the backend record. |
| Gaps | Each gap, with the blocker or the issue that owns it; nothing relaxed. |
| Review | Reviewer, role, decision, rationale, the evidence snapshot reviewed, date; or *none yet*. For a decision taken under a delegation: the section of the policy used, the delegation scope relied on (the backend record at a stated revision), the head commit reviewed, the pull request and the CI run ([Traceability of delegated decisions](../backend-lifecycle-policy.md#traceability-of-delegated-decisions)). |
| Next review trigger | For a deferred, deprecated or transitional fragment. |
