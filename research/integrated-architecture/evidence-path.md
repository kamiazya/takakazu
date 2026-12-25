# From real proofs and tests to the assurance record (design note, research)

Status: research, not adopted. It designs the smallest path for one requirement under
evaluation (a CRC-16 over six bytes, `u32` words, Rust and WGSL), and separates what must be
general. Marks: **[code]** read from code at the cited commit, **[prop]** a proposal.

Code cited: `main` = `b680e47`; candidate F = `49b2f42` (branch `claude/generate-offers`).

## The gap

Candidate F checks claims; it does not make them. `GenerationInput.claims` is a list given by
the caller, so a record written by hand, `proven` with no proof behind it, passes as well as one
derived from a proof. **[code]** What F does guarantee by type: an offer is generated only with
the kernel proofs it carries (`Lowering.agrees`, `Plan.lean:314-322`; `Entry.proof`,
`Offer.lean:342-355`; an entry without a proof is dropped as `noProof`, `Feasible.lean:29-31`).
So the proof half has real evidence in hand at generation time, and the test half has none.

Two rules bound the design: the candidate must not issue `proven` without a proof, and the
condition must not be met by adding a record written by hand.

## Six stages, kept apart

| Stage | What it is | Today | Smallest step for the requirement under evaluation |
|---|---|---|---|
| 1. Declare | what is required: the level of the code link and of the entry, further requirements, the range | [code] `Request` in F (`evidence`, `further`, range) | none: `evidence = tested`; the proof is required by type |
| 2. Run | prove; run the tests and a negative control | proofs: the Lean kernel, when the offer is built. Tests: none run by the library; downstream runs its own | a test runner downstream: the generated Rust, and the generated WGSL through a comparison program, against an independent reference on the same inputs |
| 3. Collect | turn a run into data | none | a result file per site: the digest of the exact code text tested, the inputs (how chosen, how many, the seed), the digest of the reference's source, the digest of the test program, the environment, the outcome (counts, the first counterexample) and that of the negative control. A commit of the downstream repository is for reproduction only, not for the correspondence |
| 4. Correspond | check that the evidence is about this code, this contract and this range | none | a negative control ran and failed (a deliberately wrong code or reference is caught), since a run that compared nothing also reports no mismatch; the digest in the result equals that of the subject of the code `generate` returns (`Offer.subjectRef`); the site matches; the inputs were drawn from `Lowering.range` of the bounds; the reference is not the generated code (its digest differs and is on a reviewed list); the proofs of the offer use only the standard axioms (`#print axioms`): F requires a proof term by type, not an axiom-free one, and an offer whose proof is `sorry` was reported to generate |
| 5. Derive | make a claim from evidence that corresponds, by a function, not by hand | none | (a) the entry's claim and (b) the code link, both from a corresponding result; the proof and its axioms in a field of their own, not as a claim. Each is `tested` when every case passed, `refuted` with the counterexample when one failed, `unknown` when the run was cut short |
| 6. Judge | check the claims against the requirements | [code] `Plan.check`, `Offer.generate` in F | none |

Stages 1 and 6 exist in F. Stages 3 to 5 are new; stage 2 is downstream for tests.

## The smallest path for the requirement under evaluation [prop]

1. Build the offer as today: the proofs are kernel-checked when it is built.
2. Print the code of each offer before generation (`Offer.code?`), and write each text with
   the digest that `Offer.subjectRef` (`Generate.lean:138`) gives of its subject.
3. Downstream, run the comparison: the Rust on the CPU, and the WGSL on a GPU through a
   comparison program, each against a reference written independently of the model's lowering,
   on inputs drawn from the bounds. Record software Vulkan and a hardware GPU as different
   environments; a run by a comparison program counts as a test, not as product use.
4. Collect one result file per site and per environment.
5. Derive the claims with two functions, in a new module on top of F:
   - the entry's claim, from the same result as the code link: `tested`. Its subject in F is
     the site and the printed text (`Offer.entryRequirement`, `Offer.lean:447-452`), and a
     proof covers the steps up to the syntax tree only, so a `proven` claim about that subject
     would read as a proof of the printed text: the problem of asking `proven` of everything.
     The proof is not lost: an offer is generated only with it, and it stays in the types of the
     offer and of the result. Its presence and the axioms it uses are recorded in a field of
     their own, beside the claims, not as a claim;
   - the code link, from a result file that passed stage 4: `tested`, `refuted` or `unknown` as
     above; a refuted result is kept and reported, never dropped.
   A first version (the earlier draft of this note) derived the entry's claim as `proven` from the
   proof term; both versions are being compared in a prototype.

A test on a sample of the inputs: see decision 9 below.
6. Pass only the derived claims to `Offer.generate`, and keep the result files with the record.

Until the claims list has a type that only stage 5 can build, "no hand-written record" is
checked by comparing the claims given with the claims derived (every claim given is one of
them); that comparison is part of the trial's audit, not of the library.

## Review by an independent survey of the evidence research (decisions)

An independent survey of the existing evidence research and product parts (inventories,
completeness, contracts, refutations) compared its own minimal path with this note at `c15d326`.
Its minimal path is the more complete one and is **adopted as the path for the requirement under
evaluation**, with the decisions below. Points already changed here since `c15d326`: the entry's
claim is derived from the test, not `proven` from the proof term (`18a381e`); the axiom check of
the offer's proofs (`bbec27b`).

1. **Removed refutations (stage 6).** `Plan.check` calls `Assurance.check`, not
   `checkComplete` (`Plan.lean:406` at F), so a caller that drops a refuted record and passes a
   tested one is accepted. Decision: the derivation also builds the inventory of the records it
   derived, and `checkComplete` is applied to the same claims, outside F. A record rebuilt
   together with its inventory still passes; that limit stays, and is the open question of the
   issuer (#789).
2. **What was run is not the digested text.** The Rust is compiled inside a crate and the WGSL
   is linked; neither file is the printed text alone. Decision: the CPU runner compiles the
   printed Rust text alone, as its own file, and checks its digest; the GPU runner wraps the
   printed WGSL function in a fixed compute entry whose digest is recorded apart, and checks that
   the function's text occurs in the text it runs, unchanged.
3. **Independence of the reference.** A different digest does not show independence. Decision:
   the reference is written from the published specification, bit by bit, without the Lean
   model or compiled Lean, and is checked on the published check value; test vectors computed
   from the model are not an independent reference.
4. **A forged result file** moves the hand-written record one step down. Decision: CPU and
   software-Vulkan results are produced by a CI job, as its artifacts, or regenerated in CI and
   compared; the hardware GPU result is a committed record kept as a named assumption.
5. **`Lean.ofReduceBool`.** A proof term may rest on it; the axiom check must reject it (no
   `--native`). A current downstream CRC theorem that rests on it cannot be used for the offer.
6. **The axiom check on the offer itself.** The library's axiom shards list theorems only, not a
   definition holding a proof, nor downstream modules. Decision: `#print axioms` on the offer
   definition (or the generation input) passed through the existing axiom checker, and the
   derivation takes that output as input, so it cannot be called without it.
7. **Environment and CPU/GPU agreement.** F has no environment field. Decision: one result file
   and one derived claim per site and per environment; CPU/GPU agreement is derived from the two
   tested claims and the shared reference, stated in the record beside the claims, not as a
   claim of the library.
8. **What cannot be written as a requirement** (two environments, the remaining assumptions, the
   difference between proven and tested parts) is written as a separate list beside the
   record, and the evaluation of the requirement audits it; it is not hidden in evidence text.
9. **Sampled inputs.** Fixed for the requirement under evaluation only, without changing what a
   claim means: the range field stays the requirement's range, and the evidence text begins with
   the number of inputs and the fact that they were sampled. The general question stays open.
10. **Claims given and claims derived must match both ways.** Every claim given to `generate`
    is one that was derived, and every claim derived is given: a refutation left out must fail
    the audit, not only a claim added by hand.
11. **More than the axioms.** An axiom list can be clean while the code that runs is not what was
    proved: the check also rejects `implemented_by` and `extern` attributes in the dependencies
    of the offer, checks the axioms of the `csimp` theorems the compiled code relies on, and
    re-checks the environment with an independent kernel checker (`leanchecker`). A clean axiom
    list with wrong code was reproduced by another line of work (self-report).

## What must be general, later [prop]

- A type for derived claims whose constructor is private to stage 5, so `generate` cannot be
  given a hand-written claim (a public API change).
- The kind of evidence (a proof, a test against an independent reference, a comparison of two
  outputs, an observation) as a field, not a convention in the evidence text.
- An environment subject for tests (toolchain, device, driver), so a tested claim says where it
  holds.
- Refutations that cannot be lost when evidence is regenerated, and an inventory of the records
  issued that a removal or a replacement does not pass; the open questions of the issue
  "The inventory that detects a removed assurance record has no issuer and no trust path"
  (#789) apply directly: who issues the result files, and why the party that runs the tests
  cannot also rewrite them.
- Records that identify the model and the contract, not only a claim id (Q-i1, Q-i3).
- Libraries of several functions, other word types and float tolerances.

## Is any of this a change to candidate F?

No. Stage 5 reads F's types (`Offer`, `Entry.proof`, `Offer.code?`, `Offer.subjectRef`,
`Lowering.range`) and produces
`Assurance.Claim`s that F already accepts; stages 2 to 4 are outside the library or in a new
module. Each is a later product step with new public names, so it is a Draft for the
maintainer's review, separate from the trial. The type that forbids hand-written claims would
change `GenerationInput`, and is the one item that would change F's API; it is not needed for
the evaluation of the one requirement, where the audit above stands in for it.
