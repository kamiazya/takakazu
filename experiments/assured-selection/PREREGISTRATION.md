# Preregistration: requirement-driven selection on the integrated assurance model

Written before any code of this experiment. Later edits are appended under "Amendments" with a
reason; the text above them is not rewritten. Where an amendment fixes the details of a scenario,
it is committed on its own, before the commit that first evaluates that scenario.

## Starting points

Fixed commits, checked when this was written:

- realizations and plans: `1530ab4`;
- quality requirements and selection: `dae1500`;
- the path from a request to code (`run`): `7de6e60`;
- the assurance model with allowed assumptions, subjects and input ranges integrated: `1cf179a`.

This branch is the merge of the third and the fourth. The assurance model is used as it is at
`1cf179a`. This experiment does not edit `std/Evident/Verification/Assurance.lean` or
`Evidentc/Claim.lean`, and defines no rule of its own that decides whether a claim supports a
requirement, whether a range covers another, whether an assumption is allowed, or whether a
refutation applies. Everything that connects the two sides is an adapter in its own module: it
converts data and calls the model. Where the model cannot express something the path needs, the
result is recorded as a gap; the adapter does not fill it.

## Question

When the path of the previous experiment asks the integrated assurance model, instead of the
earlier id-only check, which of the wrong states that the previous experiment left open are
excluded, and by what: a type, a theorem, or only a convention?

## Decisions taken as given

D1. A tie is refused by default, with the tied candidates and the reason; a request may state a
    tie rule.
D2. Candidates are normalized by name order; duplicate names are refused; independence from the
    order of enumeration remains something to prove.
D3. The pair of calling convention and reading is managed by the compiler. A request selects one
    of the supported pairs; it does not write one.
D4. Where the completeness of the evidence can be checked, the complete check is used. On a path
    that needs an inventory, a missing inventory is a refusal; the path never falls back to the
    plain check silently.
D5. A fact that rests on a measurement refers to a measurement record.

## Hypotheses

Each is falsified by the observation named after it. "Proved" below means for every request and
every list of candidates, by the kernel, with the standard axioms only.

G1 (subject). A claim with the id that a candidate needs but about another subject does not make
   that candidate admissible. The subject of a candidate's claim is derived from the candidate
   (its realization and its site), not written by the candidate as free text.
   Falsified by an admitted candidate whose only evidence is about another subject.
   Sub-question recorded either way: what can serve as the subject of a realization, and whether
   the impostor of the previous experiment (another implementation naming the claim id of an
   absent candidate) is now refused.

G2 (range). Evidence over a range that does not cover the inputs of the need does not make a
   candidate admissible. Two ranges that only together cover do not either.
   Falsified by an admitted candidate whose evidence covers less than the need.
   Recorded: how the need's predicate on inputs is related to the range the assurance model
   compares, and whether that relation is proved or stated.

G3 (assumptions not allowed). A candidate whose evidence carries an assumption that the request
   does not allow is not selected.
G4 (allowing does not raise the level). Allowing an assumption never turns evidence of a lower
   level into evidence of the level required.
G5 (refutation). A candidate with an applicable refutation of its claim is not selected, whatever
   else supports it.
G6 (missing inventory). On the path that requires an inventory, a missing or incomplete inventory
   yields a refusal with that reason; no code is printed; the plain check is not used instead.
G7 (chosen is printed). As before: the code is the printer's output for the chosen candidate's
   own lowering, and the plan's realization is that candidate's. The theorem of the previous
   experiment is re-proved for the adapted path.
G8 (no candidate). When no candidate is admissible, the outcome is a refusal with at least one
   reason per candidate, and the reasons from the assurance model are the model's own refusal
   reasons, carried through unchanged.

For G1 to G6 the aim is a theorem about the adapted `run` that reduces to a theorem of the
assurance model. Where only an evaluation on scenarios is obtained, it is reported as that.

P1 (readings). With D3, a request whose reading computes (the counterexample of the previous
   review: the identity function printed as exact) cannot be written.
   Falsified by constructing such a request against the adapted types.

P2 (capabilities derived). The capabilities a candidate needs (integer division, shift, word
   width, branching, and the target features the existing IR distinguishes) are computed from its
   lowering; a candidate cannot state fewer. Limited to what the existing IR covers.
   Falsified by a candidate admitted in an environment that lacks an operation its lowering uses.

P3 (costs separated). Costs that are computed from the lowering (operation count, division
   count, branch count) are a different type from costs that need a run (time, memory). A static
   count cannot be passed where a measured cost is required, and a measured cost cannot be
   constructed without a reference to a measurement record (D5). A cost whose method, unit,
   environment or comparability is unknown is never preferred: an objective over it gives
   "undetermined".
   Falsified by a selection decided by a cost of unknown provenance, or by a static count
   printed as measured.
   Stated limit, fixed now: a reference to a record does not show that the record exists or says
   what the fact says. Whether anything more can be had is recorded, not assumed.

P4 (no change after selection). The calling convention of the printed function is determined by
   the selected pair of D3 and the chosen candidate; no argument of the printing step can change
   it.

## Scenarios

On `scale x = 7 * x / 10` with the realizations `direct`, `split` and `fixed` of the earlier
experiments. No new realization unless a scenario cannot be built without one (then by an
amendment). The Rust printer only.

S1. Baseline: the scenarios A, B and E of the previous experiment give the same outcomes on the
    adapted path, with evidence about the right subjects and ranges.
S2. Same claim id, another subject → excluded (G1).
S3. Evidence over a smaller range than the need → excluded (G2).
S4. Evidence under an assumption; the request allows none → excluded; the request allows that
    name → admitted at the level the evidence has (G3).
S5. Evidence "tested", required "proven", every assumption allowed → excluded (G4).
S6. A proven claim and an applicable refutation → excluded (G5).
S7. Inventory required and missing; inventory present but a claim deleted → refused (G6).
S8. Every candidate excluded, each for a different assurance reason → refusal listing them (G8).

Expected outcomes in detail are fixed by Amendment 1 before evaluation.

## Negative controls

Each scenario has the matching positive case (the same input with the defect removed is
admitted), so that an exclusion is not explained by the path refusing everything. In addition:

C1. The impostor of the previous experiment.
C2. The request with a computing reading (P1).
C3. A candidate that states no capability while its lowering divides (P2).
C4. A cost marked measured with no record; a static count offered as time (P3).
C5. Permuted candidate lists give the same outcome (D2).
C6. A tie without a rule prints no code (D1).
C7. The printed function with one constant changed fails the run against the oracle.

## Comparison to record

The range-aware check exists in the snapshot in one form (here called form A). Another form
(form C) has been proposed in the maintainer's notes. The difference between them that matters
to this path is recorded: for which of S1 to S8 they could give different outcomes. This
experiment evaluates form A only and changes neither.

## Proved, evaluated, measured, assumed

As in the previous experiment. In addition, every hypothesis is reported with what excludes the
wrong state: a type (the state cannot be written), a theorem (it can be written and is refused,
proved for all inputs), an evaluation (refused on the scenarios run), or a convention (nothing
refuses it).

## Reproduction

`experiments/assured-selection/check.sh` builds the modules, prints code and records, compiles
and runs the Rust against an oracle that does not read the Lean development. The README lists
commands and versions.

## Amendments

### Amendment 1: details of the scenarios, fixed before any of them is evaluated

Reason: the scenarios above name outcomes in general terms. This fixes the inputs and the
expected outcome of each, before the adapted path exists. It was written after reading the
assurance model at `1cf179a` and before any scenario was run.

**The adapted path, as far as the scenarios depend on it.**

- The requirement on a candidate is a value of the model
  (`Assurance.AllowingRequirement`): the claim id of the candidate's realization, the level
  `need.evidence`, the subject derived below, the range of the request, and the allowed
  assumption names of the request (default none). The requirements of the need's profile follow
  it, each with nothing allowed.
- Subject. The model's subject is a label compared for equality. The subject of a candidate is
  computed: the name of its site, `": "`, and the text of the function that the printer gives
  for the candidate's own lowering under the request's function name. A candidate has no field
  for it. The claims of the scenarios write their subjects as literal text.
- Range. The request states a range as data of the model (`Assurance.Domain`), an encoding of
  an input as an assignment of the range's variables, and a proof that every input of the need
  is in the range. Here the variable is `x` and the encoding is the number itself.
  `full` is `x` in `[0, 4294967295]`; `small` is `x` in `[0, 65535]`.
- Completeness. With an inventory, the path calls the model's complete check
  (`checkAllowingComplete`). Without one, it refuses when the request requires an inventory,
  and calls `checkAllowing` otherwise.
- Reasons. For each requirement the model reports, the record holds the requirement, the
  model's `Requirement.refusals` for it, and, with an inventory, the number of records at hand
  and the number the inventory states.
- The refusal of two candidates with one claim id is removed: the key of a claim is now its id
  with its subject.
- Capabilities and costs are stated by the candidates as in the previous experiment until the
  second phase (P2, P3).

**Baseline evidence.** Three claims, each `proven`, with no assumption:
`scale.direct.realizes` about the code of `direct` over `x` in `[0, 613566756]`;
`scale.split.realizes` about the code of `split` over `[0, 4294967295]`;
`scale.fixed.realizes` about the code of `fixed` over `[0, 65535]`. Evidence required:
`proven`. No assumption allowed. No inventory required. Environment: Rust; multiply, divide,
shift.

**S1.** With the baseline evidence:
- S1-A (exact on `full`, objectives maxError then divisions): `split`; `direct` excluded by its
  domain, `fixed` by its guarantee. The code of A of the previous experiment.
- S1-B (within 2 on `small`, divisions then maxError): `fixed`. The code of B.
- S1-E (S1-A without divide): refusal, no code; `split` lacks divide.

**The reference R** for S2 to S8: within 2 on `small`, objectives maxError then divisions, the
baseline evidence. Expected: `direct` (all three admissible; maxError keeps `direct` and
`split`; divisions decides). R is the positive control of S2 to S6: each differs from R in the
evidence of `direct` only, unless stated.

**S2.** The claim of `direct` is about the code of `split` (same id). Expected: `direct`
excluded, model reason `noClaim`; `split` chosen.

**S3.** (a) The claim of `direct` is over `[0, 1000]`. (b) Two claims of `direct`, over
`[0, 1000]` and `[1001, 65535]`. Expected for both: `direct` excluded, `noCover`; `split`
chosen.

**S4.** The claim of `direct` is `proven` and names the assumption `no-overflow`.
(a) Nothing allowed: `direct` excluded, `assumptions [no-overflow]`; `split` chosen.
(b) The request allows `no-overflow`: `direct` chosen; the record shows the claim as proven
under `no-overflow`.

**S5.** The claim of `direct` is `tested` and names `no-overflow`; the request allows
`no-overflow`. Expected: `direct` excluded, `level tested` and no other reason; `split` chosen.

**S6.** (a) The baseline, and a second claim with the id and subject of `direct`, `refuted`,
over `[0, 65535]`. Expected: `direct` excluded, `level refuted`; `split` chosen.
(b) The same with the refuted claim over `[70000, 80000]`. Expected: `direct` chosen: the model
sets aside a refutation whose range it proves disjoint from the range asked. Recorded as the
model's behaviour.

**S7.** On R. (a) Inventory required, none supplied: refusal, no code; every candidate has the
reason "inventory required and not supplied", and no result of a check without an inventory
appears. (b) Inventory supplied, stating one record for each of the three keys: `direct`
chosen (positive control). (c) Inventory supplied, stating two records for the key of `direct`
(the issuer issued a proof and a refutation), with only the proven one at hand: `direct`
excluded, the record shows 1 at hand and 2 stated and no reason of the model on the claims
themselves; `split` chosen. The same claims without an inventory are R, which admits `direct`.

**S8.** On R with: the claim of `direct` over `[0, 1000]`; the claim of `split` naming
`no-overflow`, nothing allowed; the claim of `fixed` together with a `refuted` claim of the
same key over `[0, 65535]`. Expected: refusal, no code; `direct` `noCover`, `fixed`
`level refuted`, `split` `assumptions [no-overflow]`.

**Controls.**
- C1. `impostor` is the implementation of `direct` under another name, with the claim id
  `scale.split.realizes`. Need: exact on `small`, divisions then maxError; baseline evidence.
  (i) with `split` in the list: `impostor` excluded, `noClaim` (its subject is the code of
  `direct`); `split` chosen. (ii) alone: refusal, no code (the previous experiment printed the
  code of `direct` here). (iii) alone, with one more claim `scale.split.realizes` about the
  code of `direct`, proven over `small`: accepted. Expected and recorded as the residual: the
  path cannot tell that such a claim should not have been issued.
- C5. The reversed list of R gives the same outcome; the general statement is a theorem.
- C6. Exact on `small`, maxError as the only objective, no tie rule: refusal naming `direct`
  and `split`, no code.
- C7. S1-A's code with the first `7u32` changed to `8u32` fails against the oracle.
- C2, C3, C4 belong to the second phase. Expected: C2 and both halves of C4 are not
  constructible (pinned type errors); C3: a candidate has no field for capabilities, the
  capabilities computed for `direct` include divide, and it is excluded in an environment
  without divide. Their details are fixed by a second amendment before that phase is evaluated.

**Form A and form C.** Scenario F, on R: the claims of `direct` are `proven` over `[0, 65535]`
and `tested` over `[0, 613566756]`, same key. Expected under form A (the snapshot):
`direct` excluded, `level tested`, because every supporting claim must reach the level and the
wider, weaker claim supports too; `split` chosen. This is the kind of input on which a reading
per range could differ. S1 to S8 contain no such pair of claims.

**Runs.** As in the previous experiment: S1-A against the oracle on every `x < 2^20` and the
boundary values; every other scenario with code on every `x < 65536`.

### Amendment 2: the second phase (P1 to P4, C2 to C4), fixed before it is evaluated

Reason: Amendment 1 left the details of the second phase open. This fixes them. It was written
after the first phase was evaluated, after reading `Evidentc/Backend/Capability.lean` and
`Evidentc/Backend/Adapter.lean`, and after checking one fact by evaluation: for the three
lowerings, the Rust adapter of the compiler prints the text that the first phase printed, and
the operations of the programs are those listed below. No scenario of this phase was run.

**What changes in the path.**

- Convention (D3, P1, P4). The compiler owns an enumeration of the supported pairs of a
  calling convention and a reading (`Calling`). A request names one of them and has no field
  for an interface, a reading or a convention; the need's interface and the convention of
  every lowering are computed from the name. Two pairs exist: `word` (one `u32` in, one out,
  each read as its number), which the scenarios use, and `pair` (two `u32` in, one out), which
  only the types exercise.
- Environment and capabilities (P2). A request names a code generator of the compiler
  (`Backend.Adapter`: a backend with its capability table, its lowering and the proof of the
  lowering) and the target assumptions the environment grants. A candidate states no
  capability. The operations it needs are those of its lowered program (`Backend.Program.ops`),
  and whether the environment has them is decided by the compiler's `legalize`, whose
  diagnostics are carried into the record unchanged. An environment without an operation is
  `Backend.without`. The capability enumeration of the previous experiment is not used. The
  site of a candidate must be the target of the generator.
  What the IR distinguishes, and so what is derived: each operation of `Backend.Op` separately
  (division and remainder apart; a shift by a constant apart from a shift by an expression;
  `select` and `loop`, the two forms of branching). What it does not distinguish: the word
  width (every value is 32 bits), so no width is derived, and no target feature beyond the
  capability table of the backend.
- Costs (P3). Static costs are computed from the lowered program and have their own type:
  `operations` (the operations of the program other than its names and bindings), `divisions`
  (division and remainder) and `branches` (`select` and `loop`). A candidate states none of
  them. A run cost (time, memory) is another type; it has a reference to a measurement record
  with an id, an environment, a method and a unit, all required. An objective is the accuracy,
  a static cost, or a run cost in a stated environment, by a stated method, in a stated unit.
  A run cost is a value for an objective only when its record names that environment, that
  method and that unit, and none of the three is empty; otherwise the candidate has no value
  for it and the comparison is "undetermined". Costs measured in different environments are
  therefore never compared.
- The record prints the generator and its toolchain, the assumptions granted, the operations
  of each candidate, the static costs as "computed from the lowered program", and each run
  cost with its record.

**Expected for the scenarios of Amendment 1.** With the Rust generator of the compiler and its
assumptions granted, every outcome (the candidate chosen or the refusal, the code, the reasons
from the evidence) of S1 to S8, C1, C5, C6 and F is as in the first phase; the texts of the
records change in the lines named above. Static costs expected: `direct` operations 2,
divisions 1; `split` operations 6, divisions 3; `fixed` operations 2, divisions 0; branches 0
for all. S1-E becomes: the Rust generator without `div`; `split` excluded with the compiler's
diagnostic "unsupported: rust, div"; refusal, no code.

**C2.** A request that states a convention or an interface is not written: the structure has
no such field. Pinned as an elaboration error. A lowering for another convention than the one
the request names is a type error, as before.

**C3.** (a) A candidate that states capabilities is not written: no such field; pinned as an
elaboration error. (b) S1-E above: `split`, whose program divides, is excluded in the
environment without `div`. (c) S1-B on the generator without `shr`: `fixed` excluded with
"unsupported: rust, shr"; `direct` chosen (divisions 1 against 3).

**C4.** (a) A run cost without a measurement record is not written: pinned as an elaboration
error. (b) A static cost where a run cost is expected is a type error, pinned.
(c) Evaluated, on R with the first objective "latency in nanoseconds, by the method
`fixture-method`, in the environment `fixture-env-1`", then maxError, then divisions. The
numbers below are fixtures written for this control. They are not measurements of anything,
and the record ids say so.
  - c1: all three candidates have a latency with a record in `fixture-env-1`
    (`direct` 9, `fixed` 5, `split` 14): `fixed` chosen, decided by latency.
  - c2: as c1, with the record of `split` in `fixture-env-2`: undetermined, no code.
  - c3: as c1, with an empty unit in the record of `fixed`: undetermined, no code.
  - c4: no candidate has a run cost: undetermined, no code.
  - c5: as c1 with objectives maxError, divisions and no latency objective: `direct`, as R; the
    run costs are printed and decide nothing.

**Theorems aimed at.** For an outcome with code: the generator's `legalize` accepted the chosen
candidate's program, and every operation of that program is one the backend does not declare
unsupported (P2); the static costs in the record of a candidate are the function of its
lowered program (P3); the code is the generator's print of the lowering of that program (P4).
P1 and the first halves of C3 and C4 are excluded by types.

### Amendment 3: the four holes of the independent review

Committed alone, before the counterexamples are pinned and before the repairs are written.

Reason: the independent review found four inputs that the path accepts and should not. Each is first added as a scenario and pinned as accepted. The repairs follow; the same inputs must then be unwritable or refused.

**H1, generator.** A request names a generator from the compiler's enumeration and may name one operation the environment lacks. It cannot supply a generator, a printer or a capability table. Each enumerated generator has its own stated target assumptions, and a generator is added only together with its soundness proof and assumptions. Expected: the request whose printer prints the identity for `scale` is a type error.

**L1–L3, level.** A request asks `proven`, `tested` or `assumed`; `unknown` and `refuted` are results only. The assurance model is unchanged. Expected: requests at `refuted` or `unknown` are type errors; no refutation applies to any outcome with code, without a side condition; asking `assumed` with nothing allowed refuses an `assumed` claim, and allowing its name admits it.

**E1, range.** A request states one interval for each argument word and proves that the arguments the calling convention passes, for every input of the use, lie inside them. The range asked of a candidate's claim is over the parameter names of that candidate's lowered program. A request writes no encoding and no variable name. Expected: the constant encoding cannot be written; a one-point range for the full input space cannot be proved; a one-point claim against the honest range is refused as not covering. Still trusted: that the issuer reads a variable as the parameter of that name in the printed code.

**C4 (c6), measurement identity.** A run cost is a value for an objective only when its environment, method and unit equal the objective's as a structure; the formatted name is for display. A request whose objectives share a display name is refused. Expected: environment `a, in b` with method `m` against environment `b` with method `m, in a` is undetermined, no code. Variance, comparability classes and exhaustive against sampled measurement are not addressed.

**Expected for the earlier scenarios.** Every outcome is unchanged; the lines of the record that state the range and the generator change.

### Amendment 4: two inputs found by the review of the repairs

Committed alone, before the inputs are pinned and before the repairs are written.

Reason: the independent review of the repairs of Amendment 3 found that the request still reaches the printed text and still reaches the levels that are results only, each by a field Amendment 3 did not consider.

**H2, function name.** The name of the function is a free string of the request and is put into the printed text as written. A name that contains the text of another function makes the first function printed the identity, with the real body under a second name. Expected before the repair: code is printed whose first function is the identity, and the record says the chosen realization is exact. Expected after: a name that is not a valid identifier of the target is refused with a reason, or cannot be written; no code. A valid name prints as before. Every earlier outcome is unchanged.

**L4, further requirements.** The further requirements of a request (`profile`) still take the model's status, so one of them can ask `refuted` or `unknown`. Expected before the repair: a request with a further requirement at `refuted` is satisfied by a refuted claim, and code is printed. Expected after: a further requirement asks only `proven`, `tested` or `assumed`; the same request is a type error. The assurance model is unchanged.

**Disclosure.** The theorem about a refused tie has the hypothesis that the objectives of the request are not ambiguous; the README states it.
