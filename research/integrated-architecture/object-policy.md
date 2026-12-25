# A separate assurance policy for each object of a generation (design note, research)

Status: research, not adopted. It answers one design question for one requirement under
evaluation (a 6-byte CRC-16, the first requirement to be taken end to end), and is not a change
to any default. Marks: **[code]** read from code at the cited commit, **[prop]** a proposal.

Code cited: `main` = `b680e47`; candidate F = `49b2f42` (branch `claude/generate-offers`).

## The question

A generation passes through six objects: the mathematical model, the computation's syntax tree,
the lowering, the target AST, the printed code, and the execution (environment and results).
Does each need its own required level, allowed assumptions and kind of evidence, stated
independently? The condition under evaluation is: the syntax tree equals the model on every
input (proven); the printed Rust and WGSL are tested against an independent reference; the
remaining assumptions are listed; and listing an assumption does not by itself meet a
requirement that allows none.

## What exists

- **[code]** A requirement already carries its own level, subject and domain
  (`Requirement`, `std/Evident/Verification/Assurance.lean:1662-1666` at main). A profile is a
  list of requirements (`:1670`), so several requirements with different levels, one per
  subject, can be stated today.
- **[code]** Allowed assumptions are per requirement: `AllowingRequirement extends Requirement`
  (`:4377`), checked by `Requirement.SatisfiedAllowing` (`:4122`), where a claim's carried
  assumptions must all be in that requirement's list. The plain `check` allows none.
- **[code]** The subject is a free string (`Requirement.subject : Option String`). Nothing ties
  a subject to one of the six objects, or checks that a claim about "the lowering" is about the
  lowering actually used.
- **[code]** Candidate F checks strictly: `GoodSpec` (`Generate.lean:571-572` at F) refuses any
  claim at level `assumed` or with assumptions, and `Plan.check` accepts no assumptions
  (`Generate.lean:84-85`). Its fixed subjects are the code (`subject site code.print`) for the
  code link and the offer's subject for its entry.
- **[code]** There is no subject form for the execution environment or for results, and no
  theorem composing the six steps (model to syntax tree, through lowering and target AST, to
  printed code and to execution).

## Assessment

1. **Levels per object: covered.** One requirement per object, each with its own level and
   subject, is already expressible. No new policy type is needed for this part.
2. **Allowed assumptions per object: covered in the assurance model, not on the generation
   path.** `AllowingRequirement` holds a list per requirement, but F's path uses the strict
   check only. For the requirement under evaluation, which allows no assumption, the strict
   path is the right one, so this is not a blocker.
3. **Evidence kind per object: missing.** A requirement states a level, not what kind of
   evidence (a proof, a comparison against an independent reference, an observation on one
   device) may meet it. `tested` covers both a comparison against an independent reference and
   a comparison of two outputs with each other; nothing tells them apart.
4. **Object identity: missing.** Subjects are strings by convention, so "the printed code" and
   "the syntax tree" are distinguished only if the issuer writes them consistently. This is the
   same gap as the record not identifying the model and the contract (open items Q-i1, Q-i3).
5. **Execution as an object: missing.** No subject form records the environment (device,
   driver, toolchain) or which results were observed, so a tested claim cannot say where it
   holds.
6. **Composition: missing.** Each object's claim is checked alone. Nothing states that a proven
   model-to-syntax-tree step and a tested printed-code step together give the guarantee asked
   for the generated function, or which level that combination has.

7. **Only two objects get separate levels in the candidate.** (Reported by another line of
   research, read from source, not verified here.) In candidate F, a level can be asked
   separately only for the computation's claim and for the code link. The code link bundles the
   lowering, the target AST, the printing, the language semantics and the execution
   environment, so the record cannot show where proof ends and testing begins.
   **Correction (checked here at F):** the proven steps do not go through a claim. An offer is
   generated only with the kernel proofs in its types: `Lowering.agrees`
   (`Plan.lean:314-322`) states that the syntax tree computes the implementation on every
   input, and `Entry.proof` (`Offer.lean:342-355`) that the implementation meets the contract;
   an entry without a proof is dropped as `noProof` whatever level is asked
   (`Feasible.lean:29-31`). So the condition under evaluation can be written with F's parts:
   `request.evidence = tested`, which the code link meets by a test against an independent
   reference, and the proof required by the types. A further requirement for a "proven" claim
   about the syntax tree adds nothing and is weak, since its subject is a free string that a
   proof about another function could match. What F does not do is state in the record that
   the proofs were present; that is in the types of the result, not in a field.
8. **An error bound must reach generation unweakened.** (Reported, not verified here.) A
   bound stated as "within 4 ULP of the real value" can only be passed today as "within 8
   steps of the correctly rounded value", which is weaker and does not meet the original
   requirement. Passing it unweakened needs an extension of the accuracy type. This is a
   blocker for the requirements that state such a bound, not an improvement.

## Proposal [prop]

- Do not add a new policy type now. For the requirement under evaluation, state one requirement
  per object with the existing `Requirement`, with subjects named by a fixed convention, and
  keep the strict check (no assumptions allowed).
- Record as design issues, for the maintainer: (3) an evidence kind on a claim and a
  requirement; (4) typed subjects for the six objects, in place of strings; (5) an execution
  subject (environment and observed results); (6) a composition rule over the six objects.
  Each is a public-API change and is not part of the trial 7 candidate.
- Missing tooling, the largest remaining step for the requirement under evaluation: nothing
  issues the claims the entry asks for (the code link at `tested`, and the entry's own claim).

The check of overlap with the existing assurance model, and the record of design issues, are
done separately; this note gives the design input.
