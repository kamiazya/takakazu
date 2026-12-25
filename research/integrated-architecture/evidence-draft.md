# The product shape of stages 3 to 5 (collect, correspond, derive): a proposal

Status: proposal for a later product Draft, not adopted; no public name here is decided. It
builds on `evidence-path.md` (this directory) and on the research prototype of the evidence
derivation (`tests/research/offer-gate/Evidence.lean` on `research/evidence-gate-x1` at
`0bfc029f`, Draft #886, based on candidate F `49b2f425`). Candidate F is not changed.

## What the prototype settles, and what it leaves

Settled by the prototype (17 theorems, standard axioms; 77 `#guard`, 5 `#guard_msgs`):
the claim's id, subject and range are computed from the offer (`Offer.asks`, the lowering), never
taken as arguments; a failure in a result file always yields a refutation, and `proven` is never
derived (`derive_not_proven`); claims given and claims derived are compared as multisets
(`audit_iff`); the inventory derived from the same claims adds nothing after that audit
(`complete_redundant`), so an inventory from another issuer is accepted (`generateAgainst`);
a reference reviewed for another claim is refused.

Left open by it, each with the product answer proposed below: a hand-written result file with
the right digests passes; that the number compared equals the size of the range is read from
code, not stated by a theorem; the ungated `generateWithEvidence` can be called directly;
look-alike keys from another script are refused without leaving a refutation; an under-reported
count (`planned=1`) is not caught; one offer, one entry, one file only.

And from a review of the gate (self-report, under re-review; see correction 3 below): checking for replacement
attributes (`implemented_by`, `extern`, `csimp`) can be defeated in seven ways (scoped or local
registration, an overriding registration, names that imitate generated ones, removing the
attribute after compilation, redefining the check command). What held against all of them is
comparing the candidate that runs with the candidate the kernel computed: the candidate's syntax
tree and site as a list of numbers (`CandidateId.encode`, injective by
`CandidateId.encode_injective` in F), checked equal by the kernel, and the code printed again by
the audit from that candidate. A checker that crashes gives "unconfirmed", never a pass or a
failure. This revises decision 11 of `evidence-path.md`: the attribute list stays as a help,
the candidate comparison is the check.

## Proposed modules

All under `Evidentc/Realization/Evidence/`, importing `Evidentc.Realization.Generate`; none
changes F's modules.

| Module | Stage | Responsibility | Proposed public names |
|---|---|---|---|
| `Result` | 3 | the format of one result file and its reader: a fixed grammar, ASCII keys only; a file that does not parse is not dropped but read as `unreadable` | `Result`, `Result.Coverage` (`sampled n` / `exhaustive`), `Result.read`, `Result.Reading` (`ok` / `failed` / `unreadable`) |
| `Correspond` | 4 | the checks that the result is about this code, this site, this range and this reference: digest of the printed text (`Offer.subjectRef`), site, range from the lowering, reviewed reference for this claim, negative control failed, count equal to the range size for `exhaustive` | `Correspond.check`, `Mismatch`, theorem `check_exhaustive_size` (the count equals the range size), `check_digest` |
| `Derive` | 5 | claims from corresponded results only; `tested` / `refuted` (with the counterexample) / `unknown` (unreadable, cut short, unconfirmed); never `proven`; the derived claims as a type with a private constructor; the two-way audit | `Derived` (private `mk`), `Derived.claims`, `derive`, `audit`, theorems `derive_not_proven`, `derive_failure`, `audit_iff`, `derived_complete` |
| `Gate` | 4, 5 | the candidate check (kernel equality of the run candidate's `CandidateId.encode` with the computed one) and the axiom report, as a value only the elaborator makes; the gated entry point takes it | `AxiomReport` (constructor private to the command), `#generate_with_evidence`, `Offer.generateDerived` (takes `Derived` and `AxiomReport`) |

Two choices made here, with the alternative:

- **An unreadable file is a claim, not a rejection.** It derives `unknown` and enters the
  inventory, so a look-alike key or a broken file cannot make a refutation vanish; the
  requirement is unmet either way. Alternative: reject the derivation (the prototype); simpler,
  but the record of the failed run is lost.
- **`Offer.generateDerived` takes `Derived`, not a list of claims.** Hand-written claims cannot
  reach it. `Offer.generate` in F stays as it is. Alternative: change `GenerationInput.claims`
  to `Derived`; that changes F's API and is not proposed before the trial.

## Corrections after an independent review

The review accepted the proposal with fixes. Each fix below replaces what the sections above say
where they differ.

1. **Failure first.** A result is read in this order: a failure (any spelling the prototype
   already turns into a refutation, `EvidenceControls.lean`) yields `refuted` with its
   counterexample whatever else the file holds; then an unreadable file yields `unknown`; then
   the correspondence checks. Read the other way, `Differ` or a full-width digit would fall to
   `unknown` and the counterexample would be lost, and `unknown` is overwritten by a rerun.
   `derive_failure` is stated for every `Mismatch`, not only for a well-formed file.
2. **The gate.** A report attached to a value does not tell `sorry` from a proof when the two are
   equal by `rfl`, and `open private` can reach a private constructor. So: generation runs only
   inside the constant that the command names, and the command checks that constant; `Derived`
   is indexed by the generation input and replaces `input.claims`; CI refuses `open private` of
   these modules and direct calls of `Offer.generate` in code that claims a derived guarantee.
3. **The candidate check is not yet enough.** `CandidateId.encode` (`Offer.lean:321` at F) and
   `encode_injective` (`:324`) cover the model and the site only, not the printers
   (`toChecked`, `toRust?`, `toWgsl?`), and printing again in compiled code would run the same
   replaced printer. The printed text must also be checked equal by the kernel (an equality of
   the printed string closed by the kernel, not by compiled evaluation). Until that exists,
   the attribute checks of decision 11 are not downgraded. The seven ways to defeat them are a
   self-report; the comparison has no implementation in the prototype yet.
4. **Option B is narrower than stated.** One reading holds per offer; with several offers it
   rests on F's refusal of duplicate subjects (`Collect.lean:43-44`). The inventory counts
   records per id and subject (`Assurance.lean:3026`, `:3047`); it does not hold the
   refutations, so a replacement that keeps the count passes, and a refutation from another
   issuer is not blocked by the inventory alone. Blocking it needs the refuted records at hand
   and a fail-closed rule over them, as `AdmitsW2oSafe` does in its Draft; so
   `Offer.generateDerived` also takes the external inventory and the external refuted records.
   For option A, a default value keeps existing construction syntax; the meaning still changes,
   which is the maintainer's decision.
5. **Answers to what was left open.**
   - Several offers, entries, sites and environments: one result file and one derived claim set
     per offer, entry, site and environment; `Derived` holds them all, and the audit is over the
     whole set.
   - The proof and its axioms: the `AxiomReport` is kept in the record beside the claims; a
     failed or unconfirmed report refuses generation.
   - `Request.further`: not derived yet; `generateDerived` refuses a non-empty `further` until
     it is.
   - A minimum number of samples: not set by the library; for the one requirement under
     evaluation the audit compares the count with its rerun. A general minimum is an
     evaluation criterion, not a design choice here.
   - `derived_complete`: every requirement asked of the claims (`Offer.asks` for each offer and
     entry used) has exactly one derived claim, at `tested`, `refuted` or `unknown`.

## Outside the library

- The runners (CPU, software Vulkan, hardware GPU) and the negative controls: downstream or CI.
- Who issues the result files: CI artifacts for CPU and software Vulkan, a committed record kept
  as a named assumption for a hardware GPU; the general trust path is the open question of #789.
  This is also what catches a hand-written file or an under-reported count: the audit reruns.
- Independent kernel re-checking (`leanchecker`, or another checker when it crashes): a CI step,
  whose result enters `AxiomReport` as checked, failed or unconfirmed.

## Unit and review

One new unit, `realization-evidence/derive`, holding the four modules and their examples. New
public names need the maintainer's review; none of them changes what a claim means, since the
derived claims are ordinary `Assurance.Claim`s at `tested`, `refuted` or `unknown`.
