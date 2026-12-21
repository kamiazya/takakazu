# Preregistration: one assurance policy from candidate evaluation to generated code

Status: **written before any trial code, any implementation of the design, and any run.**
Date: 2026-12-20.

This file fixes the questions, the predictions, what falsifies each, the kinds of evidence,
the controls, the oracle and the verdict rules of one research trial of design (C) of
[A selection that allows assumptions can choose a plan that `Plan.check` refuses](https://github.com/kamiazya/takakazu/issues/849).
The design is [`docs/assurance-policy.md`](../../docs/assurance-policy.md); names such as
`Policy`, `Plan.checkUnder`, `Offer.selectUnder`, `Offer.generateUnder`, `Generated` and
`adoptedBy` refer to its sections 4 and 7. Later changes are only appended under
[Amendments](#amendments).

## 1. Fixed commits

| Name | Commit | What it is |
| --- | --- | --- |
| M0 | `357c838` (`main`) | the strict `Plan.check`, copied verbatim as the reference `PlanV0.check` into the trial package only; `PlanV0` is never added to the library |
| B0 | `04d801f` (integration branch of #848) | `Candidate.own`, `Candidate.asked`, `Offer`, `Offer.selectFeasible`, `selectWithAllowing`, and the #849 example |
| D829 | `ff60cbd` (head of #829) | `selectWithAllowing` re-stacked on #828 |
| T | «named by an amendment before results» | B0 with the implementation of stage 2 of the design |

The trial lives in `research/assurance-policy/` on a research branch, as a Lake package that
depends on the library at T. It places no result and changes no unit.

## 2. Questions

- **Q1.** Is the empty policy exactly the existing strict check, at plan time and at selection?
- **Q2.** Is an assumption adopted only when the policy allows it for the requirement that reads
  the claim carrying it?
- **Q3.** Under one policy, one claim list, one name, one set of bounds and one list of sites, is a
  realization chosen by selection never refused at plan time for an assurance requirement?
- **Q4.** Do the assumptions that selection adopted appear, per requirement, in the generated
  result?
- **Q5.** Is evidence about another realization's code, or over a range that does not cover the
  asked one, never what lets a plan pass?
- **Q6.** Is a refutation, or the absence of a claim, never read as a requirement met?

## 3. Fixture and grid

**Fixture.** From B0: the model `scale`, the offers `directOffer`, `splitOffer`, `fixedOffer`
for `needBoth` with `boundsBoth` (asked range `x ∈ [0, 65535]`), the name `"scale"`, the sites
`[.rust, .wgsl]`, the quality requirement `accuracyFirst` (objectives `maxError`, then
`divisions`, tie rule `refuse`), and the claims `Examples.claims`. The values of the offers are
those pinned by the guards of B0: `direct` (`maxError` 0, `divisions` 1), `split` (0, 3),
`fixed` (2, 0). The further requirement is `reviewedAbout` (claim `scale.reviewed`, level
`proven`, subject `review`, no range). Assumption names: `h`, `g`, `r`.

**Grid.** One cell is a policy and a claim list.

- Policy axis, 32 values: `evidence ∈ {proven, tested}`; `ownAllowed ∈ {[], [h], [g], [h, g]}`;
  further ∈ {none, `reviewedAbout` allowing `[]`, `[h]`, `[r]`}.
- Claim axis: `Examples.claims` with every record of id `scale.direct.realizes` removed, then
  one to two records `D` of that id, then one record `R` of id `scale.reviewed`.
  - `D` kinds, 80 plus "absent": status ∈ {proven, tested, assumed, unknown, refuted} ×
    assumptions ∈ {[], [h], [g], [h, g]} × subject ∈ {`rust: directRust`, `rust: splitRust`}
    × range ∈ {`[0, 65535]`, `[0, 32767]`}. Lists of zero, one or two `D` records, unordered,
    with repetition: 3,321.
  - `R` kinds, 6: absent; proven with `[]`; proven with `[h]`; proven with `[r]`; refuted
    with `[]`; tested with `[]`. All about `review`, no range.
- Cells: 32 × 3,321 × 6 = 637,632. Each cell evaluates `Offer.generateUnder`, the three
  `Plan.checkUnder` results and `Offer.selectUnder`. A subset of 1,000 cells with two `D`
  records is evaluated also in the reverse order of the claims. The subset is fixed by rule,
  before any result: the cells are listed in the order policy, then `D`-list, then `R` kind, each
  in the order section 3 lists its values (the `D`-lists in lexicographic order of their two
  kind indices); the cells whose `D`-list has two different records are kept; and every
  `k`-th of them is taken from the first, with `k` the integer part of their number divided by
  1,000, up to 1,000 cells. The harness prints the number of such cells, `k` and the hash of the
  list of subset cells.

The printer is `partial`, so the grid runs as compiled code, not in the kernel.

## 4. The oracle (fixed now, before any implementation)

The oracle is written from the rules below only. It does not call or copy the library: it
reimplements the reading of claims from the definitions of the assurance model as stated here.
Its executable transcription, `oracle/policy_oracle.py` (Python 3, standard library only, run
with `-I`), is committed in its own commit, before any Lean file of the trial and before any
implementation of the design, and its SHA-256 is recorded by Amendment 1. If the transcription
disagrees with a rule here, the rule holds, and the rows the defect touches are incomplete.

A requirement `r` has an id, a level, a subject or none, a range or none, and an allowed list
`A`. A claim `k` has an id, a status, assumptions, a subject or none, a range or none.

- **O1 (order).** `refuted ≤` every status; `unknown ≤` every status but `refuted`;
  `tested ≤ tested, proven`; `assumed ≤ assumed, proven`; `proven ≤ proven`. Nothing else.
- **O2 (carried).** `carried(k)` is `[k.id]` when `k.status = assumed`, then `k.assumptions`.
- **O3 (reads).** `k.id = r.id` and `k.subject = r.subject`, compared exactly.
- **O4 (covers).** Both ranges absent; or both present and, as `Domain.sub` reads it with `r`'s
  range first: for every constraint of `k`'s range there is a constraint of `r`'s range on the
  same variable whose interval is inside it. (Every input `r` asks for is then one `k` states.)
- **O5 (good).** `r.level ≤ k.status` and every name of `carried(k)` is in `A`.
- **O6 (serves).** `reads`, `covers`, `good(k)`, and every claim `d` of the list with `reads(d)`
  and the same range as `k` (both absent, or the same intervals) is `good`.
- **O7 (refutes).** `reads`, `k.status = refuted`, and not (both ranges present and some
  constraint of `r`'s range and some constraint of `k`'s range on the same variable have
  disjoint intervals), as `Domain.disjoint` reads it.
- **O8 (met).** Some claim serves `r`, and every refuting claim has `r.level = refuted`. (All
  ranges of the fixture are well-formed.)
- **O9 (adopted).** For `r`, the names `a` of `carried(k)`, in the order of the claims and then
  of `carried`, for each `k` with `reads(r, k)` and `a ∈ A`; each name once.
- **O10 (requirements of a plan).** For offer `o` with code text `t_o` at site `s_o`: first
  `own(o)` = (`o`'s claim id, `evidence`, subject `s_o: t_o`, range `[0, 65535]` on `x`,
  allowed `ownAllowed`); then, if present, the further requirement with its allowed list.
- **O11 (plan).** `ok` with `adopted = [(r, O9(r)) for r in O10(o)]` when every requirement of
  `O10(o)` is met; otherwise the list of unmet requirements, in that order, as refusals.
- **O12 (selection).** The admitted offers are those whose plan is `ok` by O11. None:
  `refused`. One: `chosen` with no deciding metric. Otherwise `maxError` keeps the admitted
  offers with the least value; one left: `chosen` by `maxError`; else `divisions` keeps the
  least; one left: `chosen` by `divisions`.
- **O13 (generation).** When O12 chooses `o`, the result is O11 for `o`, with the policy as
  given. The adopted names of the selection record are the names of O11's `adopted`, flattened
  in order, each once.
- **O14 (strict reference).** Under a policy with every list empty, the plan result of O11 is
  equal, for the code, to the verdict of the plain check: O8 with `A = []`.

**Oracle self-test**, run before anything else: the oracle must give the expected values E1 to
E13 below. Two weakened copies must each fail the cases listed, and only those, as checked by
hand when this was written:

- O5's allowed test removed: must fail E2, E4 and E6 (`direct` is chosen by `divisions`, since
  its own claim's `h` is no longer refused) and E5 and E12 (an offer is chosen, since `R`'s
  assumption is no longer refused). E3 is unchanged: its `h` is allowed either way.
- O7 removed: must fail E13 (`direct` is chosen by `divisions`, since the overlapping refuted
  record no longer applies). E8 is unchanged by it: its refuted record has the same range as the
  proven one, so O6 already keeps the proven one from serving. E13's refuted record has another
  range, so O6 does not apply and only O7 refuses `direct`.

If either weakened copy passes a case it must fail, or fails one not listed, the self-test fails.

### Expected values, written now

`D(st, as, subj, rng)` is one record of `scale.direct.realizes`; `R(st, as)` the review record;
"base" the other claims. `P(e, own, fur)` is a policy.

| # | Policy | Claims | Expected |
| --- | --- | --- | --- |
| E1 | `P(proven, [], none)` | base, `D(proven, [], direct, full)` | `direct` chosen by `divisions`; code; adopted all empty |
| E2 | `P(proven, [], none)` | base, `D(proven, [h], direct, full)` | `split` chosen by `maxError`; `direct`'s plan refused on its own requirement |
| E3 | `P(proven, [h], none)` | base, `D(proven, [h], direct, full)` | `direct` chosen by `divisions`; adopted own `[h]` |
| E4 | `P(proven, [g], none)` | base, `D(proven, [h], direct, full)` | as E2 |
| E5 | `P(proven, [h], fur [])` | base, `D(proven, [h], direct, full)`, `R(proven, [h])` | `refused`; every plan refused on `reviewedAbout` |
| E6 | `P(proven, [], fur [h])` | base, `D(proven, [h], direct, full)`, `R(proven, [h])` | `split` chosen by `maxError`; adopted further `[h]`, own `[]` |
| E7 | `P(proven, [h], none)` | base, `D(proven, [h], split, full)` | `split` chosen by `maxError`; `direct` has no claim about its text |
| E8 | `P(proven, [h, g], none)` | base, `D(proven, [], direct, full)`, `D(refuted, [], direct, full)` | `split` chosen by `maxError` |
| E9 | `P(proven, [h], none)` | base, `D(proven, [h], direct, half)` | `split` chosen by `maxError`; range does not cover |
| E10 | `P(tested, [h], none)` | base, `D(assumed, [], direct, full)` | `split` chosen by `maxError`; an `assumed` claim reaches no `tested` |
| E11 | `P(proven, [], fur [r])` | base, `D(proven, [], direct, full)`, `R(proven, [r])` | the #849 counterexample under one policy: `direct` chosen by `divisions`, code returned, adopted further `[r]` |
| E12 | `P(proven, [], fur [])` | base, `D(proven, [], direct, full)`, `R(proven, [r])` | `refused` at selection; every plan refused on `reviewedAbout` |
| E13 | `P(proven, [], none)` | base, `D(proven, [], direct, full)`, `D(refuted, [], direct, half)` | `split` chosen by `maxError`; `direct`'s plan refused on its own requirement (the refuted record's range overlaps the asked one) |

`full` is `[0, 65535]`, `half` is `[0, 32767]`.

## 5. Predictions

Kinds of evidence: **proof** (a Lean theorem checked by the kernel, reported with
`#print axioms`, only `propext`, `Classical.choice`, `Quot.sound`); **exhaustive check** (every
cell of the grid of section 3, compared with the oracle; nothing outside the grid);
**single case** (a `#guard` on one input, with a guard twin). (C) marks a critical prediction.

### P0 (C) Agreement with the oracle

- **P0, exhaustive.** In every cell of the grid, and in the reversed-order subset, every field
  of the result equals the oracle's: the decision of the selection and the offer it names, the
  result of `Plan.checkUnder` for each of the three offers (code or the refusals, in order), the
  adopted names per requirement, the policy stated by `Generated` and `Offer.PolicySelected`,
  and the selection record's strict view (`some []` exactly when the policy is strict).
- **Falsified by** one differing field in one cell. The report lists every differing cell.

### P1 (C) The empty policy is the strict check

- **P1a, proof.** `Plan.checkUnder_strict`: for every request, `(Plan.checkUnder req.strict …).map (·.code)`
  equals `PlanV0.check req …`, the body of `Plan.check` at M0 copied verbatim into the trial
  package (and only there).
- **P1b, proof.** Scope: the ten modules `Plan`, `Select`, `SelectControls`, `Offer`,
  `Feasible`, `Examples`, `OfferExamples`, `FeasibleExamples`, `Negative` and `SelectChecks`
  of `Evidentc/Realization/`. At B0 they hold 348 theorems (26, 148, 41, 14, 19, 10, 3, 0, 36
  and 51) and 175 `#guard`/`#guard_msgs` lines, counted when this was written by
  `git show 04d801f:Evidentc/Realization/<module>.lean` piped to
  `grep -cE '^\s*(private |protected )?theorem '` (and `'^\s*#guard'` for the guards). The
  harness counts them again at B0 by the same method, and the recount is recorded in
  Amendment 1; a difference is recorded there, not corrected silently. Every theorem of these
  modules at B0 is present at T with the same statement, read by a statement diff of the two
  commits, and every `#guard` and `#guard_msgs` of them at B0 is present at T with the same text
  and holds. **The list of statements predicted to change is empty.** At most the following
  definitions change (in body or in type; a docstring alone is not a change), with the
  statements of their theorems unchanged: `Plan.check`,
  `Plan.admits`, `Plan.toRust?`, `Plan.toWgsl?`, `selectWith`, `Candidate.allowingProfile`,
  `Candidate.factsAllowing`, `Candidate.refusals`, `Candidate.adopted`, `selectRecordAllowing`,
  `selectWithAllowing` and `Offer.selectFeasible`. `recordProfile`, `Selection.Candidate` and
  `Candidate.own` are predicted unchanged. A definition of the list that does not change does
  not falsify. Any changed statement, any changed or removed guard, and any changed definition
  outside the list falsifies.
- **P1c, proof.** `Plan.checkUnder_strict_adopted`, `selectWith_eq` and `Offer.selectUnder_strict`.
- **P1d, exhaustive.** Run on the path under test (the product, the zero copy or a mutant),
  never on the library alone. (i) In every cell, the strict entry of that path (the product's
  `Plan.check`, or the copy's `check`) applied to `pol.request` equals `PlanV0.check` on
  `pol.request` and O14, for each of the three offers. (ii) On the strict slice, 4 of the 32
  policies (1/8: `ownAllowed = []`, and no further requirement or `reviewedAbout` with the list
  `[]`, at either level), that path's `checkUnder` on the cell's policy also equals
  `PlanV0.check` and O14 for the code.
- **Falsified by** any cell that differs, a missing or changed statement not listed, or a proof
  that does not elaborate.

### P2 (C) Nothing outside the policy is adopted

- **P2a, proof.** `Plan.checkUnder_adopted_allowed` and `Plan.checkUnder_own_adopted`.
- **P2b, exhaustive.** In every cell, the adopted names of each requirement, in the selection
  record and in `Generated`, are in the allowed list that the cell's policy gives that
  requirement (O10), not the list as the result restates it, and equal O9.
- **P2c, single cases.** E3, E4, E6.
- **Falsified by** an adopted name outside its requirement's list, in particular a name of
  `ownAllowed` adopted for `reviewedAbout` or the reverse.

### P3 (C) Selected under the policy, not refused at plan time on assurance

- **P3a, proof.** `Offer.selectUnder_check` and `Offer.feasibleCandidate_no_unmetAssurance`.
- **P3b, exhaustive.** In every cell where `Offer.selectUnder` returns an offer,
  `Plan.checkUnder` under the same policy returns code for it.
- **P3c, single cases.** E11 (positive), E12 (negative twin).
- **Falsified by** one cell where a chosen offer's plan is refused with `unmetAssurance`.

### P4 (C) The adopted assumptions reach the generated result

- **P4a, proof.** `Offer.generateUnder_adopted` and `Plan.toRustUnder?_adopted`.
- **P4b, exhaustive.** In every cell with code, `Generated.policy` is the cell's policy and the
  adopted names of the selection record equal `adoptedNames` of `Generated.adopted` (O13).
- **P4c, single cases.** E3, E6, E11.
- **Falsified by** a cell where a name adopted at selection is missing from the result, or the
  result states another policy.

### P5 (C) No evidence of another realization or another range

- **P5a, proof.** `Plan.checkUnder_evidence` and `Plan.checkUnder_foreign`.
- **P5b, exhaustive.** In no cell does `direct` pass when every `D` record is about
  `splitRust` or over `[0, 32767]`.
- **P5c, single cases.** E7, E9.
- **Falsified by** one such cell that passes.

### P6 (C) Refutation and missing evidence are never assurance

- **P6a, proof.** `Plan.checkUnder_not_refuted`, `Plan.checkUnder_no_claim`,
  `Plan.checkUnder_level`.
- **P6b, exhaustive.** In no cell does `direct`'s plan pass when a refuted `D` record about
  `direct`'s text is present, or when no `D` record is about `direct`'s text. In no cell whose
  policy asks `reviewedAbout` does any plan pass when `R` is refuted or absent.
- **P6c, single cases.** E8, E10, E12, E13.
- **Falsified by** one such cell that passes.

### Predicted limits (not critical; each is a counterexample the design states)

Each is a single case, with a guard twin, that the product is predicted to **accept**. A limit
that the product rejects is a finding: the design's statement of its premise is then wrong.

- **L2 (P2).** A `proven` record with `assumptions := []` built by hand on a premise that rests on
  `h`: accepted under the empty policy, nothing adopted. The premise the design states applies
  recursively, to every claim a premise rests on; the guard uses a chain of two.
- **L3 (P3).** The #849 hand composition at T: `selectWithAllowing` with `reviewModel` allowed in
  a caller profile, then the strict `Plan.check`: chosen, then refused.
- **L4 (P4).** `adoptedBy` over-approximates: a second `D(proven, [h], direct, half)` beside
  `D(proven, [], direct, full)` under `ownAllowed = [h]` gives adopted own `[h]`, while the plain
  check on the same claims is met.
- **L5 (P5).** A record of `split`'s id about `direct`'s text admits the impostor (the id is a
  convention). An allowed `h` carried by a full-range claim is accepted although a record of `h`
  covers `[0, 32767]` only.
- **L6 (P6).** Under the policy `P(proven, [h], none)`: `D(proven, [h], direct, full)` beside a
  record `h` with status `refuted` is accepted; and `D(proven, [h], direct, full)` with no record
  of id `h` at all is accepted (case 5 of #816). A caller profile requirement of level `refuted`
  is met by a refuted claim through `selectWith`.

## 6. Controls

- **Guard twins.** For each single case (E1 to E13, L2 to L6), a twin with one expected field
  changed, each in its own module. Every twin must fail to elaborate. The harness prints the
  number of guards and of failing twins per prediction, and fails unless they are equal.
- **Axiom report.** The report runs `#print axioms` on every theorem of the ten modules in the
  scope of P1b (`Plan`, `Select`, `SelectControls`, `Offer`, `Feasible`, `Examples`,
  `OfferExamples`, `FeasibleExamples`, `Negative`, `SelectChecks`) and of the trial package, not only on the registered ones, and fails on any axiom
  outside `propext`, `Classical.choice` and `Quot.sound`.
- **Dependency of the axiom controls.** The two controls below rest on the proof of the
  registered theorem `Plan.checkUnder_strict` using `Plan.policyRequirements_strict`. Before they
  run, the harness checks this mechanically at T: it collects the constants that the value of
  `Plan.checkUnder_strict` uses, transitively, and fails unless
  `Plan.policyRequirements_strict` is among them. If it is not, both controls are not run and
  are reported as not met.
- **Extra axiom.** In a scratch copy of T, the proof of `Plan.policyRequirements_strict` is
  replaced by `sorry`. The registered theorem `Plan.checkUnder_strict`, whose proof uses it, must
  be flagged with `sorryAx` by the axiom report. A `sorry` in a theorem nothing uses does not
  count as this control.
- **Declared axiom.** In a second scratch copy, an `axiom` is declared and the proof of
  `Plan.policyRequirements_strict` is replaced by an application of it; the report must flag that
  axiom on `Plan.checkUnder_strict`. (The control of the trial of #850.)
- **Oracle tamper.** A copy of `oracle/policy_oracle.py` with one byte changed must fail the hash
  check, before its self-test runs. (The control of the trial of #850.)
- **Zero copy.** The copied path, unchanged (see below), must agree with the product on every
  cell. If it does not, every mutant row is incomplete.

### Mutations

**Design rule (the lesson of the earlier trial).** A mutation that stops the library from
building stops the trial's own checks, and the earlier trial had to count such mutations as not
caught. Here no mutation edits the library.

**The copied path.** The trial package holds a copy, `Copy/Path.lean`, of every definition of the
policy path at T that a mutant can reach: `Request.strict`, `Policy.request`, `Policy.lists`,
`Policy.shaped`, `Policy.strict?`, `Policy.allowOwn`, `adoptedBy`, `adoptedNames`,
`Plan.policyRequirements`, `Plan.checkUnder`, the strict entry `Plan.check` (as `check`),
`Offer.feasibleCandidate`, `Offer.selectFrom`, `Offer.selectUnder` and `Offer.generateUnder`.
The copies call each other, not the library's versions. Each copied definition is declared in
its own namespace of the trial (`AssurancePolicyTrial.Copy`), and every reference from one copy
to another is written with its fully qualified name in that namespace. Dot notation on a
library type (`pol.request`, `pol.allowOwn`) is not used in the copy, since it resolves to the
library's `Evidentc.Realization.Policy.*` and a mutant of the copy would then change nothing.

**Reference check**, run after the elaboration table and before any grid cell: for each copied
definition, in the zero copy and in every mutant, the harness walks the constants its value
uses, transitively, stopping at constants outside the trial, and fails if any library
counterpart of a copied definition (the same name under `Evidentc.Realization` or
`Evidentc.Realization.Selection`) is among them. The list of counterparts is the list above. A
failure makes the verdict **incomplete**.

They call the library only for what is not copied:

- the assurance model (`Assurance.check`, `Assurance.checkAllowing` and the reading of claims),
  which is outside the design and protected;
- `Plan.code?`, `Plan.claimRequirement` and `Offer.toCandidate`, which the design reuses
  unchanged;
- the shared selection body `selectRecordWith` and `selectWithAllowingWith`, with
  `Candidate.allowingProfileWith` and `allowsOwn` inside it. It calls the private `select` of
  `Select.lean`, so a copy cannot be built outside that module, and **mutants cannot reach it.**
  It is covered otherwise: P0 compares its output (the decision and the strict view) with O12 in
  every cell, on the product and on the zero copy; M4, M9 and M11 change its input through
  `Policy.allowOwn`; and the theorems of the strict-own case (P1b, P1c) are about it.

The grid harness and the guards take the copied path as one argument, so the same harness runs
the product, the zero copy and each mutant. Each mutant `Mutants/M<k>.lean` is `Copy/Path.lean`
with one registered textual patch, applied by a script that records the patch and the hash of
the result. The library's theorems are about the product, never about a copy, so no mutant can
break them.

**Validity of a mutant.** A mutant whose file hashes the same as the zero copy is **invalid**:
the patch did not change it. It is recorded as "not applied" and counts like a mutant that does
not elaborate (incomplete). A patch may be corrected after the elaboration table has been seen
only by an amendment, marked "after results", that states what the table showed and the patch
before and after; the corrected mutant is then reported beside the first one, not in its place.

**Elaboration first.** `check.sh` has a fixed step, after the integrity checks and before any
grid output, that elaborates `Copy/Path.lean` and every `Mutants/M<k>.lean`, each on its own, and
writes a table of the result. No grid cell is evaluated before this table is written. If the
zero copy or any mutant does not elaborate, or a patch does not apply, the run continues, that
mutant is recorded as "not elaborated", it counts neither as caught nor as missed, and the
overall verdict is **incomplete**.

A mutant is **caught** when at least one prediction in its "Must fail" column fails on it (a grid
cell differs from the oracle, or a guard of that prediction fails). The witness column names a
single case expected to show it; the grid decides.

| # | Mutation (in the copy) | Must fail | Witness |
| --- | --- | --- | --- |
| M1 | in `Plan.checkUnder`, the own requirement's allowed list is the union of every list of the policy | P0, P2 | E6 |
| M2 | in `Plan.checkUnder`, the further requirement's allowed list is `ownAllowed` | P0, P3 | E6 |
| M3 | `Plan.checkUnder` calls `Assurance.check` on `Plan.requirements`: the policy is ignored at plan time | P0, P3 | E3, E11 |
| M4 | in `Policy.allowOwn`, every own requirement allows every name that any claim carries | P0, P2, P3 | E2, E4 |
| M5 | `Generated.adopted` is each requirement's allowed list | P0, P2, P4 | E3 with `ownAllowed = [h, g]` |
| M6 | `Generated.adopted` is `[]` | P0, P4 | E3 |
| M7 | `Generated.policy` is `pol.request.strict` | P0, P4 | E3 |
| M8 | `Offer.selectUnder` and `Plan.checkUnder` drop `refuted` records from the claims before use | P0, P6 | E8 |
| M9 | `Plan.checkUnder`, and `Policy.allowOwn` for selection, drop every requirement that reads no claim | P0, P6 | E7; a cell with `R` absent and `reviewedAbout` asked |
| M10 | `Offer.selectUnder` and `Plan.checkUnder` rewrite the subject of every claim with the realization's id to the subject asked, before use (the subject not read) | P0, P5 | E7 |
| M11 | `Policy.allowOwn` and `Plan.policyRequirements` rewrite the range of the own requirement to `[0, 32767]` after it is built | P0, P5 | E9 |
| M12 | the strict entry `check` is `checkUnder` on `{ req.strict with ownAllowed := [h] }` | P1 (P1d (i)) | E2 through the copy's `check`: it returns code where `PlanV0.check` and O14 refuse |
| M13 | the silent case: `Offer.selectUnder` removes `reviewedAbout` from each candidate's `own` and passes it to the selection in a caller profile allowing `r`; `Plan.checkUnder` is unchanged. The cell's policy asks `reviewedAbout` with the allowed list `[]` (the requirement present, its list empty) | P3, P4 | E12's claims: selection chooses `direct`, its plan is refused |
| M14 | `Policy.request` drops the further requirements. Candidates are built on `pol.request`, so the selection asks the own requirement only, `Policy.shaped` is false and every own list is empty; `Plan.checkUnder` still reads `pol.further` | P0, P3 | a cell with `R` absent and `reviewedAbout` asked: the selection chooses `direct` where the oracle refuses, and its plan is refused on `reviewedAbout`. Also `P(proven, [h], fur [])` with `D(proven, [h], direct, full)` and `R(proven, [])`: `direct`'s own `h` is no longer allowed at selection, so `split` is chosen where the oracle chooses `direct` |

Each mutant is also run on the 1,000-cell reversed-order subset.

## 7. Verdict, fixed in advance

- **The design holds as registered** if P0 to P6 hold (every sub-prediction marked proof,
  exhaustive or single case), the oracle's self-test passes and its hash matches Amendment 1,
  every guard twin fails, the extra-axiom, declared-axiom and oracle-tamper controls are
  flagged, the zero copy elaborates and agrees with the product on every cell, and every one of
  M1 to M14 elaborates and is caught.
- **The design is refuted as registered** if any critical prediction is falsified as worded for
  any case it names, or a mutant that elaborated is not caught. The report names the prediction
  or the mutant and the first differing cell.
- **Incomplete** for the rows whose method is not met: the oracle's hash differs, its self-test
  fails, the zero copy disagrees, a copy or mutant does not elaborate or is invalid (section 6),
  the reference check of the copy fails, the dependency of the axiom controls is not found, a
  control (guard twin, axiom, declared axiom, oracle tamper, zero copy) does not behave as
  section 6 expects, or a tool is unavailable. The overall verdict is then
  incomplete unless a critical prediction is refuted.
- **Proof without the exhaustive check, or the reverse.** A sub-prediction is reported by its
  own kind. A proof does not stand in for a failing grid cell, and a passing grid does not stand
  in for a missing proof.
- **Limits L2 to L6** change no verdict. Each is reported as confirmed or not.
- A narrower reading formed after a result is labelled post hoc and does not replace the
  verdict.

## 8. Reproduction

From a clone at the trial commit:

```sh
cd research/assurance-policy
LEAN_NUM_THREADS=1 ./check.sh
```

`check.sh` prints `git rev-parse HEAD` and tool versions; checks the oracle's hash and runs its
self-test (after the tamper control); builds the library at T and the trial package; elaborates
the zero copy and every mutant and writes the table; prints the axioms of the trial's theorems
and runs the axiom controls; runs the guards and their twins; runs the grid against the product,
the zero copy and M1 to M14, and the oracle on the same cells; compares; and writes the log under `results/`,
named with the commit.

## 9. Out of scope

The stricter check of #816; inventories; the manifest format of #804; what a policy contains
beyond allowed lists (#784); preferences that read evidence; claim lists that differ between
selection and plan (#843); targets other than the fixture's; any placement of a result.

## Amendments

Appended only, each dated and marked "before results" or "after results", with its reason.
No prediction, falsifier, control or verdict rule above is relaxed after a result.

### Amendment 0 (2026-12-21, before results, before any implementation)

From the review of record of `e377ccf`. It is numbered 0 so that Amendment 1 stays the one that
records the oracle's hash and the recount, as the text above says.

- **Reverse-order subset (section 3, "Cells").** The registered stride gives, with 606,720 cells
  whose two `D` records differ, `k` = 606. That is divisible by the six `R` kinds, and `R` is
  the innermost index, so every selected cell would have `R` absent. The stride is now the least
  integer at least the integer part of the number of such cells divided by 1,000 that is coprime
  to 6 (here 607), so that consecutive selected cells step through every `R` kind. Everything
  else in the rule is unchanged, and the harness still prints the number, `k` and the hash of
  the list. This adds cells with every `R` kind; it removes no check.

### Amendment 1 (2026-12-21, before results)

Committed after the oracle (`f4907bc`) and before any trial Lean file or any implementation of
the design. Nothing below changes a prediction, a falsifier, a control or a verdict rule.

- **The oracle.** `oracle/policy_oracle.py`, SHA-256
  `600973868ca83f064d8fa7d5168dd3e6044913a2fb50d01571865642f6d13175`, written from sections 3
  and 4 and Amendment 0 only. Its self-test passes: E1–E13 13 of 13, O14 holds on E1–E13, the
  version without O5's allowed test fails exactly E2, E4, E5, E6 and E12, and the version
  without O7 fails exactly E13, as registered.
- **What was run before this amendment.** Only the oracle: its self-test, the grid (637,632
  rows, not stored) and the subset (606,720 cells with two different `D` records, `k` = 607,
  1,000 cells, SHA-256 of the list
  `936b2e30bc17eeb3b68b3a6b41a517b5ea173c574233d9f751f3ba0f2d13bad4`, every `R` kind 166 or
  167 times, all 32 policies). No implementation exists, so no result of the trial was seen.
- **Recount at B0** (the registered grep, `04d801f`): theorems Plan 26, Select 148,
  SelectControls 41, Offer 14, Feasible 19, Examples 10, OfferExamples 3, FeasibleExamples 0,
  Negative 36, SelectChecks 51, total 348; `#guard`/`#guard_msgs` lines 0, 45, 18, 0, 0, 3,
  25, 24, 39, 21, total 175. No difference from section 5.
- **Readings fixed with the oracle, stated so that they cannot move later.**
  1. The field `strictView` is not an O rule; it is taken from P0's wording and is decided by
     whether the policy is strict, in every cell, including cells whose selection is refused.
  2. "refused with X" in the tables means the list of refusal reasons is exactly `[X]`.
  3. The rule-removed versions are made by two switches of the oracle's rules, not by copies of
     the file.
  4. The `D`-list "absent" is index 80, the 81st, in the grid's order; this affects only the
     order of the whole grid, not the subset.
  5. The subset's hash is of the concatenation of the lines `index,policy,a,b,r\n`.
  6. A tie on every objective raises an error in the oracle. It does not occur on this
     fixture; if the implementation meets one, the cell is reported, not judged.
- **PlanV0.** `PlanV0.lean` (namespace `AssurancePolicyTrial.PlanV0`) is the body of
  `Plan.check` at M0 copied verbatim; it is committed after this amendment. At B0 it
  elaborates on `propext`, `Classical.choice` and `Quot.sound` only and equals B0's
  `Plan.check` by `rfl`.

### Amendment 2 (2026-12-21, before results)

Names T, as section 1 requires, before any grid, comparison or control is run against it.

- **T** is commit `f6dfa9cea42aee6228ea9835e89c692baf9d3eb0` on the branch
  `claude/assurance-policy-T`: B0 (`04d801f`) with stage 2 of the design, tree
  `03fd883e331cf04efce00e08d2559e7ceba5306f`. It changes `Plan.lean`, `Select.lean`,
  `Feasible.lean` and one proof line of `Examples.lean`, and adds `Adopted.lean` (`adoptedBy`)
  and `PolicyExamples.lean`, all under `Evidentc/Realization/`. At T, `lake build` succeeds; the
  new theorems' axioms are within `propext`, `Classical.choice`, `Quot.sound`. Nothing else was
  run against T.
- **The trial package refers to T by that commit**, checked out in a worktree; the research
  branch, which starts from `main`, holds only the preregistration, the oracle, `PlanV0` and,
  later, the harness and results.
- **`Plan.checkUnder_strict` (P1a)** states equality with `PlanV0.check`, so it is a theorem of
  the trial package, not of T. T has `Plan.check_eq`, whose proof uses
  `Plan.policyRequirements_strict`. The dependency check of section 6 is applied to
  `Plan.checkUnder_strict` in the trial package and must find `Plan.policyRequirements_strict`
  among the constants it uses (directly or through `Plan.check_eq`); the `sorry` and
  declared-axiom controls stay in `Plan.policyRequirements_strict` at T, as registered.
- **New declarations.** T adds public lemmas the design does not name (equation lemmas `*_eq`,
  `selectRecordWith_decided` and others) and private lemmas. P1b is about changed definitions
  and statements; an added declaration is not a change, and is listed in the results. Every
  added theorem's axioms are reported with the others.
- **`Offer.generateUnder`** returns `.error (.inr [])` on the branch where the selected offer
  does not match; `selectUnder_check` at T shows that branch is not reached. If a cell reaches
  it, the cell is reported and P3 fails for it.

### Amendment 3 (2026-12-21, before results)

The registered grid cannot be run in this environment as written. Measured on T before any
registered step: about 108 ms per cell (47 ms with the reuse of item 3 below), mostly
`Plan.code?`; 637,632 cells for each of 16 paths would take about 133 CPU hours. This amendment
changes how much is run, not what any verdict means.

1. **Product and zero copy:** every cell of the grid and of the subset, as registered.
2. **Mutants:** each mutant runs the grid in the registered cell order and stops at the first
   cell in which a registered check fails for it; it is then caught, which is what a full run
   would also record. A mutant that is not caught runs every cell. Nothing is judged caught that
   a full run would not judge caught. The per-mutant counts of failing cells, which a full run
   would give, are not reported.
3. **Reuse inside the harness:** the strict result and `PlanV0`'s result are computed once for
   each distinct pair of requirement list and claim list and reused across cells; the selection
   is read from the value `generateUnder` returns. Both are decided before outputs, and the
   reused values are the same computation.
4. **`PlanV0`'s input is built by the trial package**, from the cell's policy, by its own
   construction, not by T's `Policy.request`; the construction is checked against the oracle's
   request in every cell. Otherwise the strict reference would depend on T.
5. **`strictView` in refused cells.** T returns no record when the selection is refused, so the
   field cannot be compared there. In those cells that sub-check of P0 is **not compared**, and
   P0's verdict states the number of such cells; it cannot hold for them. If the design requires
   the field there, that is a finding against T, reported as such.
6. **Copies inline `feasibleCandidates` and `findFeasible`**, so that the reference check of
   section 6 does not reach their library versions.
7. **Disclosed: a development run against T before the registered order.** `Guards` (18 pass),
   the single cases E1–E13 (all pass against T), and about 2,500 grid cells printed but not
   compared with the oracle. No mutant, control or comparison was run.
8. **Processes:** up to four harness processes at a time, on disjoint ranges of cells, merged in
   cell order; builds stay one at a time.
