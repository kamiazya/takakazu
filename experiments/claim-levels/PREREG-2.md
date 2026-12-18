# Pre-registration 2: connecting claims across subjects

Written before the proofs of this round. The first round (subjects and links, `Subject.lean`)
is unchanged. This round asks how far a claim can be carried from the exact model through the
finite-precision model, the target AST and the printed source to an execution environment, and
what evidence a derivation across subjects needs. It covers six questions, (a) to (f).

Every model below reuses `Evident.Verification.Assurance`: `Status` and its order, `derive`,
`combineStatus` and `combineAssumptions` for composition, and `SupportRequirement` for a
requirement with allowed assumptions. Nothing is added to Evidentc or std.

A conjecture is **held** when a Lean theorem states it and `check.sh` checks it with the axioms
`propext`, `Classical.choice` and `Quot.sound` at most. It is **refuted** when a concrete
counterexample, decided by the kernel or checked by `#guard`, meets the refutation condition.
A negative control is a concrete case that the model must report as unmet. A mutation of the
rule (below) must turn at least one control or theorem red.

## (a) Composing proofs with different preconditions

- **Model.** A precondition is a named assumption of a claim (`Claim.assumptions`). Composing
  two claims is `derive` of both.
- **Conjecture.** The composed claim's assumptions contain every assumption that either part
  carries (`Claim.carried`): composition never drops an assumption. A requirement that allows a
  set of assumptions is unmet by the composition whenever one part carries an assumption
  outside that set.
- **Refutation condition.** Two claims and an assumption carried by one of them that is absent
  from the composition.
- **Negative control.** A q stage proven under `divisor_in_wgsl_range` composed with a
  reflectance stage proven under `no_flush_to_zero`. A requirement that allows
  `no_flush_to_zero` only is unmet.
- **Mutation.** The composition keeps the second part's assumptions only. Expected: the control
  and the theorem fail.
- **Expected limit (recorded now).** Assumptions are names, not propositions: two contradictory
  preconditions compose without complaint, and the precondition of the second stage is about
  its own input (the first stage's output), which a name does not say.

## (b) Composing guarantees over different input ranges

- **Model.** A claim carries an input domain: a set of binary32 values given by a closed
  interval of order keys and flags for +inf, -inf and NaN, with a decidable inclusion test
  proven equal to set inclusion. A requirement over domain `D` is met only by a claim whose
  domain contains `D`. Composing stage `f` with stage `g` needs a claim that `f`'s outputs lie
  in a range `Y`, and is refused unless `Y` is contained in `g`'s domain.
- **Conjecture.** A requirement is unmet when its domain has a point outside the domain of every
  claim with its id. A composition has `f`'s domain, never a larger one, and is refused when the
  range is not contained in `g`'s domain.
- **Refutation condition.** A met requirement whose domain is not contained in the domain of the
  claim that met it; a composition accepted with a range outside the next domain.
- **Negative controls.** A claim on positive values in [2^-30, 2^30] does not meet a
  requirement on all of binary32. A q stage whose range includes +inf cannot be composed with a
  reflectance stage over finite values (inputs where q overflows to +inf).
- **Positive control.** The same claim meets a requirement on [2^-20, 2^20].
- **Mutation.** The checker ignores the domain. Expected: the negative control fails.

## (c) Composing computations with different error bounds

- **Model.** A claim carries an error bound in a stated unit (a natural number of units of
  `u`). Composing stage `f` (bound `e_f`) into stage `g` (bound `e_g`) gives the first-order
  bound `e_g + ceil(κ e_f)`, with the condition number `κ = num/den` a parameter whose own claim
  is a premise of the `derive`. A requirement names a bound and is met by a claim with a bound no
  larger.
- **Conjecture (as asked).** The composed bound is not below either stage's bound.
- **Refutation condition.** Parameters for which the composed bound is below a stage's bound.
- **Anticipated before the proofs.** For `κ < 1` the first stage's error is contracted (the two-stage
  program `q = k / s` then `1/((1+q)+sqrt(q(q+2)))` has `κ = sqrt(q/(q+2)) < 1`), so the conjecture is expected to hold for the second
  stage always and for the first stage only when `κ ≥ 1`. The unconditional form is registered,
  and a counterexample will be recorded as a refutation.
- **Negative control.** A requirement whose bound drops one stage's error (`e_g` alone, with
  `κ ≥ 1` and `e_f > 0`) is unmet.
- **Not modelled.** That the first-order formula bounds the real error (the second-order term,
  the condition that the computed intermediate lies in `g`'s domain, overflow) and the conversion
  of ULP bounds (takakazu #758).

## (d) Evidence from different execution environments

- **Model.** An environment-level claim carries the environment it is about: every conforming
  implementation, or one platform (driver and version). A requirement lists environments and is
  met only if each listed one is covered by a claim with the id and status. An empty list is
  unmet. Composing two environment-level claims is refused unless they are about the same
  environment.
- **Conjecture.** Evidence for platform `P` does not meet a requirement for `P' ≠ P`; a
  requirement over several platforms needs every one; no finite set of single-platform claims
  meets a requirement for every conforming implementation; composing claims about different
  platforms is refused.
- **Refutation condition.** A requirement for `P'` met by claims all about other platforms.
- **Negative controls.** A lavapipe (Mesa 25.2.8) test does not meet a requirement for lavapipe
  (Mesa 26.2.4), nor for both; composition of a 25.2.8 claim with a 26.2.4 claim is refused.
- **Mutation.** The checker ignores the platform. Expected: the negative control fails.

## (e) Evidence that is missing, deleted or corrupted

- **Model.** A manifest is the list of subject claims of the first round. A *weakening* of a
  manifest is a list each of whose claims has a claim of the original with the same id and
  subject and a status at least as strong: this covers deleting claims and replacing statuses
  by lower ones.
- **Conjecture.** A weakening never turns an unmet requirement into a met one (monotonicity of
  the checker, through the links and their bridges).
- **Refutation condition.** A weakening and a requirement unmet before and met after.
- **Secondary question (integrity).** Which *corruptions*, a status replaced by any value or a
  subject or id rewritten, can turn unmet into met. Expected: raising a status, moving a claim
  to a subject with more links out, and renaming a claim. Also asked of the existing checkers:
  `Assurance.check` reads the first claim with an id and `SupportRequirement.Satisfied` fails
  closed on a refuted support, so deleting a record is expected to be able to upgrade there.
- **Negative control.** Lowering `rust_semantics_faithful` from assumed to unknown makes the
  carried `program_matches_stencil@env:rust=assumed` unmet.

## (f) Keeping guarantees when a CPU fallback runs

- **Model.** An API has the list of paths that can run (cpu, gpu, hybrid). Its claim for a
  property is `derive` over one claim per path, looked up with `deriveFrom`, which refuses a
  missing path claim; its status is the meet over the paths.
- **Conjecture.** Adding a path never raises the API's status. A GPU-only claim does not meet
  an API requirement when a CPU path can run and has no claim, or a claim below the requirement.
- **Refutation condition.** Two path lists, one containing the other, where the larger has the
  stronger API status; an API requirement met while a runnable path lacks a claim meeting it.
- **Negative control.** `gpu` tested on lavapipe, `cpu` without a claim: the API requirement at
  tested is unmet. Also, the same evidence recorded as two supports of one conclusion
  (`Conclusion.addSupports`) meets a support requirement: the hazard the meet removes.
- **Mutation.** The API claim takes the best path instead of the meet. Expected: the negative
  control fails.
- **Expected edge case (recorded now).** With no runnable path the derivation has no premise and
  is `unknown`; adding one path can raise that. The conjecture is registered without excluding
  it, and the edge case will be reported.

## What is out of scope

Execution plans, frontends, and generated code are not touched. Nothing here says whether a
claim's evidence is what its status says, or whether a declared domain, platform, bound or
path list is true of the program: those are declared data, like a status.

## Edits after registration

Wording only; no prediction, condition or control changed. A count taken from a non-public
source was removed, and the names of a downstream project's function and its controls were
replaced by a neutral description (`two_stage_within_bound`, `twoStage_*`).
