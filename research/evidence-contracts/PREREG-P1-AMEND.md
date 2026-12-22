# Evidence contracts: amendment to the P1 pre-registration

- Written: **2026-12-22T08:34Z** (UTC). This file amends `PREREG-P1.md` (commit `b05a6cf`); it does not edit
  it. No Lean file of P1 exists yet and nothing has been built, so everything here is a plan or a prediction.
- It answers two things:
  - the independent review of `PREREG-P1.md` (verdict "proceed after amendments": B1, B2, B3, S1–S9, N1–N8);
  - the effects on P1 that the P0 amendment lists (`PREREG-AMEND.md`, commit `b4b95d7`, §12, items 1–11).
- Precedence:
  - where this file differs from `PREREG-P1.md`, this file holds;
  - where it touches P0, `PREREG-AMEND.md` holds over `PREREG.md`;
  - an item not mentioned here is unchanged;
  - every change is made before the run, so none of it is post hoc.
- Names: P0's names, including those that `PREREG-AMEND.md` §12.9 adds, keep P0's meaning and are not reused for
  anything else. The new P1 names are:
  - properties `Q7′` and `Q13`;
  - mutants `MQ1a`, `MQ1b`, `MQ11b`, `MQ13`;
  - counterexamples `CX9`–`CX12`;
  - fixture `E7′`;
  - definitions `ParamAsk`, `Tag.le`, `askEnvS`, `claimsOfM`, `AdmitMComplete`, `UUF`.
- Hard bans of this study, restated here (review N8): no product edit; no `axiom`, `sorry`, `native_decide` or
  `bv_decide`; no theorem whose axioms go beyond `propext`, `Classical.choice` and `Quot.sound`; no new `Status`
  kind; no change to any existing theorem or definition, the copied research files included.

## 0. Responses in short

| finding | response | where |
|---|---|---|
| B1 MQ1 cannot falsify Q1; CX1 is no safety counterexample | **accept**. Q1 is credited to P0's `proven_kind` with P1's `kind_eq`. The mutants are re-aimed (MQ1a, MQ1b). Q13 is added, with mutant MQ13 (drop `status_eq`). CX1 and HA2 are restated as a permissiveness effect | §2 |
| B2 refutations do not cross ranges or accuracies | **accept**. Most of it is now resolved by P0's `cidR` (effect 3), which leaves range and accuracy out of the id. Q6 is narrowed to the direction that is sound, the reverse direction is reported as a cost (CX10), and the counterexample's range is fixed to its witness point (N4) | §3 |
| B3 N cannot be built as written | **accept**. N is rebuilt with tokens at tag level, an exact-token invariant and its own `range_tok`. The limits that remain are reported: N cannot refuse proof evidence for a downward-closed ask, so MQ3 is vacuous for N (CX12) | §4 |
| S1 the same method in another environment or with other parameters shares one id | **accept**, as a property: Q7′ is added and predicted false for S and N (CX9), with fixture E7′. The trade-off is kept and recorded | §5 |
| S2 `MethodAsk.closed` is undefined | **accept**. It is now defined over `Tag`, with a decidable order and finite parameter predicates | §1 |
| S3 who writes the requirement's tokens | **accept**. `askEnvS` computes the tokens; the prefixes `method:`, `param:` and `range:` are reserved and refused in the user's `env`; the predictions for K and R are re-derived per method | §1, §6 |
| S4 example-based and external-implementation tests | **partly accept**. `examples` is added as a method. A test against an external implementation is **not** a method: it is P0's `ErrorDef.reference = otherImplementation`, with its environment as scope. The reason is given | §1 |
| S5 the vacuity rule fits safety properties only | **accept**. A dual rule is added for admission properties, and a rule for "not constructible". Q11 is split into Q11a (definitional) and Q11b (semantic, with mutant MQ11b) | §7 |
| S6 blinding cannot be carried out by subagents | **accept**. The procedure is now concrete: what is committed first, fresh-context builders in separate worktrees, a read audit, a renaming map, and the number of reviewers | §9 |
| S7 the decision rule leaves out clarity and product change | **accept**. The rule now has a clarity step and a product-change exclusion and step, a committed definition and counting method for unchecked user-written facts, and a tie threshold for every step. It also carries a prediction | §10 |
| S8 Q11 conflicts with `id_eq` | **accept**. Proof evidence issues a research claim under `cidR`, and the product's `Realization.claim` is left untouched. The relation between the two is stated | §7 |
| S9 three gaps in the inventory plan | **accept**. `AdmitMComplete` is added; the inventory is an input issued by the issuer; CX7 and MQ10 are reworded | §8 |
| N1–N8 | accepted as in §11 | §11 |
| P0 effects 1–11 | each applied | §12 |

## 1. The method axis, redefined (S2, S3, S4)

```lean
inductive Method
  | proof (thm : String)
  | kernelEnumeration (thm : String)
  | exhaustiveRun (evaluator : String)
  | examples                                   -- NEW (S4): hand-picked points; one record per point (below)
  | sampled (dist : String) (count : Nat)
  | propertyBased (gen : String) (count : Nat)
inductive Tag | proof | exhaustiveRun | examples | sampled | propertyBased  deriving DecidableEq
def Tag.all : List Tag := [.proof, .exhaustiveRun, .examples, .sampled, .propertyBased]
/-- The decidable order "`t` is at least as strong as `s`" (reflexive, transitive):
proof ≥ exhaustiveRun ≥ examples; exhaustiveRun ≥ sampled; exhaustiveRun ≥ propertyBased. -/
def Tag.le (s t : Tag) : Bool
def Method.toKind : Method → Kind   -- proof, kernelEnumeration ↦ .proof; exhaustiveRun ↦ .exhaustiveRun;
                                     -- examples, sampled, propertyBased ↦ .sampledRun
structure ParamAsk where
  minCount : Nat := 0
  dists : List String := []          -- accepted distributions for `sampled`; empty = none accepted
  gens : List String := []           -- accepted generators for `propertyBased`; empty = none accepted
def ParamAsk.ok (p : ParamAsk) : Method → Bool
  | .sampled d n => n ≥ p.minCount && d ∈ p.dists
  | .propertyBased g n => n ≥ p.minCount && g ∈ p.gens
  | _ => true
structure MethodAsk where
  accept : Tag → Bool
  upward : Bool := true
  params : ParamAsk := {}
def MethodAsk.closed (a : MethodAsk) (μ : Method) : Bool :=
  (a.accept μ.tag || (a.upward && Tag.all.any fun t => a.accept t && Tag.le t μ.tag)) && a.params.ok μ
```

- **Decidability.** `closed` is a finite computation over `Tag.all`, so it is decidable. Theorem to prove:
  with `upward`, `closed` is monotone along `Tag.le` on the tag part.
- **Lists of accepted values.** Distribution and generator lists accept nothing when empty, which follows
  #856's "nothing allowed by default". There is no wildcard.
- **The evaluator is scope, not a method parameter.** A run must carry a `tool:<evaluator>` name in
  `contract.env`, and the product's allowed-names check accepts or refuses it.
- **`examples` (S4).** Hand-picked points are recorded as one `MEvid` per point; the point is a box of single
  points, one per argument word.
  - This keeps `domain` honest: a box is never claimed for points that do not fill it.
  - The difference from `exhaustiveRun` is the tag, which a user may reject.
  - `examples` maps to `.sampledRun`, so a maximum over examples is never reported as an observed maximum
    (P0 §3).
- **A test against an external implementation is not a method (S4, rejected with a reason).** It is P0's
  `ErrorDef.reference = otherImplementation s`, run by any run method. Its host is in `env`.
  - Adding it as a `Method` would store one fact in two places. Those places could disagree, and K3 (P0) would
    then miss a case.
  - The product's phrase "tested … for an external implementation" is covered by environment names in `env`,
    for an implementation outside the model.
- **`estimate` has no method.** No `Method.toKind` gives `.estimate`: an estimate is not a verification.

**Tokens, computed and never written (S3).** The reserved prefixes are `method:`, `param:` and `range:`.

```lean
def runTokens : Method → List String      -- `method:<tag>`; plus `param:<dist>/<n>` or `param:<gen>/<n>`
def rangeToken (params) (range) : String  -- canonical: constraints sorted by variable, bounds in decimal
/-- The environment of the requirement compiled for witness `e`: the user's names, then the tokens of `e`'s
method if and only if the ask accepts it, then the token of the USE's range for exact-range methods. -/
def askEnvS (e : MEvid m I) (r : EContract m I) (a : MethodAsk) : List String :=
  r.env ++ (if a.closed e.method then runTokens e.method ++
              (if e.method.exactRange then [rangeToken r.params r.range] else []) else [])
def userEnvOk (r : EContract m I) : Bool := r.env.all fun n => !(reserved n)
```

- The tokens are added only after `closed` is decided, so computing them from the witness admits nothing that
  `closed` refused.
- A user's requirement with a reserved name in `env` is refused before any check (`userEnvOk`). This closes the
  route by which a user who lists `range:<D>` would get a narrowing admitted (review S3).
- `exactRange` holds for `sampled`, `propertyBased` and `examples`.

## 2. Q1 re-aimed, CX1 restated, Q13 added (B1)

**Q1 is unchanged as a statement:** `AdmitM es r .proven a → ∃ e ∈ es, e.method.tag = .proof ∧
e.contract.Holds`. Its proof is credited to the fields that give it:

- P0's `proven_kind` (`claim.status = .proven → kind = .proof`);
- P1's `kind_eq` together with `Method.toKind`, whose preimage of `.proof` is the proof tag;
- P0's `sound`.

`status_eq` is not needed for Q1. The mutants are re-aimed:

- **MQ1a.** `Method.toKind (exhaustiveRun _) ↦ .proof`. Fixture: `fixedImpl`, `within 2`, `[0, 65535]`,
  `exhaustiveRun`, `proven`, with `sound := fixed_realizes` (this is buildable under the mutant).
  - Q1 fails on its tag conjunct.
  - This is a structural falsifier: under the mutant the contract is still true.
- **MQ1b.** Drop both `proven_kind` and `kind_eq`. Fixture: `direct`, `exact`, `[0, 4294967295]`,
  `exhaustiveRun`, `proven`, with no `sound`.
  - The ask at `proven` is admitted, and Q1 fails on **both** conjuncts: `Holds` is false at `maxWord`, where
    the value is 429496728 against 3006477106.
  - This is the semantic falsifier, and it is the one that counts for the vacuity rule.

**Q13 (new): the status is computed.**

- Q13a: `∀ e : MEvid m I, e.method.isRun → e.outcome = .counterexample w → e.claim.status = .refuted`.
- Q13b: `∀ e, e.method.isRun → e.outcome = .pass → e.claim.status = .tested`.
- Admission consequence, Q13c: a run with a counterexample outcome is never the witness of an `AdmitM` at
  `tested`.
- Mutant **MQ13**: drop `status_eq`. Fixture: `fixedImpl`, an `exhaustiveRun` with outcome
  `counterexample [93624]` written `tested`. Under the mutant it is admitted at `tested` over `[93624, 93624]`.
- Predicted: holds for S; **fails for N** (CX11), which has no `status_eq`.

**CX1, restated.** Without the guard, N admits at `proven` a proof-tag record that carries a run token. Under
the rebuilt N (§4), the invariant `tok_iff` makes such a record unbuildable, so the guard becomes redundant.

- CX1 is therefore predicted **unbuildable** under the rebuilt N.
- MQ1-N (drop the guard) is reported "redundant with `tok_iff`, `proven_kind` and `kind_eq`", not as a
  falsifier.

**HA2, restated.** As a prediction, HA2 is refuted if any of the following happens:

- Q1 fails for N;
- CX2 does not exist;
- CX11 does not exist;
- Q7′ holds for N;
- the guard's mutant does falsify Q1 for N.

## 3. Refutations across ranges and accuracies (B2, N4)

Under P0's amended D id, `cidR` is over `(subject, errorDef, params)` (effect 3). Range, accuracy, environment
and convention label are not in it. KE's ids become:

```lean
def idOf (c : EContract m I) : Tag → String
  | .proof => cidR c.key
  | t      => cidR c.key ++ "/" ++ t.text
```

- **Where the fan-out reaches.** A fan-out of a counterexample under every tag is read by every witness whose
  subject, error definition and params are equal, **whatever its range, accuracy, environment or convention**.
  The product then decides overlap with `elsewhere`.
- **What remains of the gap:** none on the refusing side. The cost is on the permissive side (CX10).
- **The structural fan-out is not adopted.** It is not needed under `cidR`.
- **The counterexample's range is its witness point (N4).** New invariant
  `cx_range : outcome = .counterexample w → contract.range = w.map (fun v => ⟨v, v⟩)`, with
  `w.length = params.length` (P0's invariant). The refuted record (`domain_eq`) is then over the point alone.
- **Q6, narrowed to its sound direction.** Let `c` be a counterexample `MEvid` with the same handle subject,
  error definition and params as `r`. Suppose `r.accuracy.implies c.contract.accuracy = true`, which says the
  ask is at least as strong as the refuted contract. Suppose also that `c`'s point is not provably outside
  `r.range`. Then `¬ AdmitM es r lv a`, for every `lv` and every `a`.
  - The mutant is MQ6 (`fanOut` emits under its own tag only).
  - The fixture is KREF's data from P0 with a sampled counterexample at 93624 and an `exhaustiveRun` witness
    over `[65536, 100000]`.
- **CX10 (cost).** A counterexample of `exact` at `p` also blocks a `within 2` ask over a range that contains
  `p`, although `within 2` may hold at `p`. This is P0's KREF3 and KF1 shape, carried into P1. It is reported as
  over-refusal and not as a refutation.
- **Inherited limit, stated.** Refutations are read by id. Whether they cross ranges is therefore P0's design
  decision: with the range in the id, as the registered B-full did, they would not cross.

## 4. N, rebuilt (B3)

```lean
structure NEvid (m : α → Nat) (I : Interface α) extends Evid m I where
  method  : Method
  outcome : Outcome
  kind_eq : kind = method.toKind
  tok_iff : ∀ t, ("method:" ++ t.text) ∈ contract.env ↔ (method.isRun ∧ method.tag = t)
  params_tok : method.isRun → runTokens method ⊆ contract.env
  range_tok  : method.exactRange → rangeToken contract.params contract.range ∈ contract.env
  run_env    : method.isRun → ∃ n ∈ contract.env, n.startsWith "env:"
  id_eqN     : claim.id = cidR contract.key       -- equals P0 D's `id_eq` (effect 3)
-- No `status_eq` in N: the issuer writes the status.
def compileN (r) (lv) (a) (e : NEvid m I) : EContract m I :=
  { r with env := if lv = .proven then r.env else askEnvS' e r a }   -- askEnvS on NEvid
def AdmitN (es) (r) (lv) (a) : Prop := ∃ e ∈ es, a.closed e.method ∧
  Admit-fields of P0 for e and (compileN r lv a e)  -- serves, eServes, product
```

- **The tokens are tag-level.** `method:<tag>` takes 4 run values; the parameters are separate `param:`
  tokens. This makes `askEnvS'` finite.
- **N's remaining limits, reported as predictions:**
  - **CX12 (expressiveness).** A proof record carries no token, so N admits it under every `MethodAsk`,
    including one that accepts only `sampled` with `upward = false`. N cannot refuse proof evidence for such an
    ask.
    - Q3 then holds for N without the closure, so **MQ3 is vacuous for N**, and the reason (CX12) is reported.
    - MQ5 applies to N (through `range_tok`).
  - **CX2** (F1, the proof and sampled records share one id) is unchanged.
  - **CX11** (Q13 fails) is new.
- **Q4 for N:** predicted to hold under `range_tok`. MQ4 drops it.

## 5. The same method in another environment or with other parameters (S1)

- **Q7′ (new).** Let `AdmitM es r lv a` hold with witness `e`. Let `e'` be a record of the same handle subject,
  error definition, params and **tag** as `e`, over the same range, not refuted, carrying an `env:` or `param:`
  token that `r`/`a` does not allow. Then `AdmitM (e' :: es) r lv a`.
- **Prediction: false for S and for N (CX9).** `e'` has `e`'s id, is read over the same range, and is not good
  (the product's `good` includes the allowed-names test), so it defeats `e` by F1.
- **Fixture E7′.** `fixedImpl`, `exhaustiveRun` over `[65536, 93623]`, once under `env:a` and once under
  `env:b`. The ask allows `env:a` only.
- **The trade-off taken.** The environment and the parameters stay out of the id. Putting them in would have
  either of two costs:
  - the fan-out of refutations would have to cover every environment and parameter set, which is not finite;
  - a refutation found in one environment would not reach another, which is unsafe for a fault of the model.

  So Q7′ is a registered limit of S, not a target. The product rule behind it is F1. The issuer is told not to
  attach such a record unless the defeat is intended, as the product's `Select` docstring says of weaker records.
- HA1 does not include Q7′.

## 6. Predictions of K and R under each method (S3)

K1–K7, K5b and K6b, together with KREF, KREF2, KSUP and KSR (P0), are run under each run method, through
`askEnvS`:

- predicted refused in S and in the rebuilt N, as P0's column D;
- KREF2 is predicted refused in S as well, since accuracy is not in `cidR`.

R1–R6 are re-derived per method:

| case | proof tag | run tags |
|---|---|---|
| R1, R6 | admitted | not applicable: their evidence is proof kind |
| R2 | (exhaustive) admitted | for `sampled`/`examples`: not applicable (no observed maximum) |
| R3 | admitted | `exhaustiveRun`: admitted (sound narrowing); `sampled`/`propertyBased`/`examples`: refused by `range_tok` (Q4) — this is intended |
| R4 (evidence `env = []`) | admitted | **not expressible**: a run must carry `env:` (`run_env`) |
| R5 | admitted | admitted |

P0's KF1 condition also applies within one tag: two records of one tag at two accuracies over one range share an
id. No R fixture holds such a pair.

## 7. Vacuity rule for admission and non-constructible properties; Q11 split (S5, S8)

The rule of P1 §6 (which is P0 §6) is kept for **safety properties**: the mutant admits a fixture that the real
definition refuses. Two rules are added.

- **Admission properties** (Q3, Q5, Q11b, and P0's R cases) are non-vacuous only if:
  - the real definition admits the fixture, as a theorem;
  - the property's mutant refuses it, as a theorem.

  A mutant that does not refuse it makes the property vacuous for that condition.
- **Not-constructible properties** (Q9, Q13a/b at the type level, P0's K9a) are non-vacuous only if:
  - under the mutant (the invariant removed), a term of the fixture's type exists, written explicitly;
  - under the real definition, the corresponding `¬ ∃` is proved, or is shown by an elaboration error pinned
    with `#guard_msgs`.

**Q11, split.**

- **Q11a (definitional).** A proof-tag witness's claim id is `cidR` of the **witness's** key. This is
  labelled [definitional]; it has no mutant and is not counted as a property.
- **Q11b (semantic).** Assume only proof-tag evidence, `a.accept = (· = .proof)` and `upward = true`. Then
  `AdmitM es r lv a ↔ Admit (es.map toEvid) r lv` (P0). Also the product's `Plan.*` and `Fit.*` theorems are
  untouched: the diff is empty.
  - Mutant **MQ11b**: `Method.tag (kernelEnumeration _) ↦ .exhaustiveRun`.
  - Fixture: RE's `e2a_kernel_points` data, kernel-enumerated and asked at `proven`. The real definition admits
    it and the mutant refuses it (the dual rule).

**The proof path and the product claim (S8).**

- `evidOfRealization` (P0) issues a **research** claim under `cidR`. The product claim
  (`Realization.claim`, e.g. `scale.split.realizes`) is not reused, and it is not edited.
- Theorem to prove: the research claim has the product fixture claim's status (`proven`), subject and domain;
  only the id differs.
- The product's `Plan.check` keeps reading `Realization.claim`. P1 makes no statement about that path beyond
  "unchanged".

## 8. Inventories (S9)

```lean
def claimsOfM (es : List (MEvid m I)) : List Assurance.Claim :=
  claimsOf (es.map (·.toEvid)) ++ es.flatMap MEvid.fanOut          -- effect 2
/-- The issuer's inventory, issued WITH the records; the consumer receives `inv`, never computes it. -/
def issueInventory (es : List (MEvid m I)) : Assurance.ClaimInventory
structure AdmitMComplete (inv : Assurance.ClaimInventory) (es) (r) (lv) (a) : Prop where
  admit : AdmitM es r lv a
  complete : Assurance.checkAllowingComplete inv (claimsOfM es) [(askFor e.toEvid r' lv).toReq] = []
```

- **Q10, restated.** If `inv = issueInventory es₀` and `es` is a sublist of `es₀` obtained by deletion, then
  `AdmitMComplete inv es r lv a → AdmitMComplete inv es₀ r lv a`. This goes through the product's
  `SatisfiedAllowingComplete.of_sublist`.
- **MQ10, reworded.** The consumer computes the inventory from the list it received (`issueInventory es`).
  - Fixture: delete the fan-out copy of `c3` under the witness's tag.
  - The mutant admits the deleted list, so Q10 fails.
- **CX7, reworded.** An inventory that counts only the witness's tag id misses a deleted fan-out copy under
  another tag. That copy matters to an ask of the other tag.
  - The earlier wording ("misses … `baseId`") is withdrawn, because `idOf .proof = cidR key`.
- **Trust.** The integrity of the issued inventory stays outside the model, as the product says.

## 9. Blinding the B versus C′ builders and the comprehension test (S6)

**Committed before launch**, in one commit, with sha256 values recorded in the results:

- the spec file, as in P1 §9;
- one builder prompt per design, identical except for the design's own record names;
- the renaming map;
- the twelve comprehension questions with their `#guard` answer harness;
- the classification table of user-written facts (§10);
- the counting procedure.

**Builders.**

- One fresh-context subagent per design. Neither inherits this session's context.
- Each runs in its own worktree, made from a builder-base commit that holds only:
  - the product;
  - P0's core modules;
  - the spec;
  - its own design file, `DesignB.lean` or `DesignC2.lean`.
- The other design's file and every RE example file are removed in that commit.
- The two run concurrently.
- The prompt forbids reading outside the worktree and forbids reading git history.

**Read audit.** After the build, each builder's transcript is searched for:

- tool calls whose path lies outside its worktree;
- `git show`, `git log -p`, `git cat-file`, `git diff` or `git checkout` against any other commit;
- the other design's identifiers (`CandidateRealization`, `Adopted`, `CFit`, `Impl'`, `Contract'`, `Link'`,
  `Assured'`);
- the string `8884eb3`.

A hit invalidates that build, which is re-run once from a fresh builder. A second hit is reported, and that
design's results are labelled "not blind".

**Renaming map (for the comprehension test).** The designs are relabelled X and Y by a fair coin recorded in the
commit. Every design-revealing identifier is mapped to a neutral one (`RecX1`, `RecX2`, …, `FitX`; `RecY1`, …)
by one committed table, applied mechanically to copies of the files. The reviewers see only the renamed copies.

**Reviewers.**

- Three fresh-context reviewers per design. Each reviewer sees one design only, so six in all.
- Each answers the twelve questions.
- A score is the number of correct answers, against the `#guard` answers.
- A design's clarity score is the mean over its reviewers.

**C′'s post-hoc advantage (RE D16).** It is offset at the level of the spec: both designs are rebuilt from one
spec that the builders did not write. The spec's author knows both designs, and that residual is stated. No B′ is
registered: the spec rebuild already gives B the revision that C′ had.

## 10. Decision rule, amended (S7), with committed definitions

**Unchecked user-written fact (`UUF`), committed definition.** A UUF is a value written in an example's own
declarations, for a field or argument of a design's record or ask (strings, numbers, intervals, lists and
functions), such that no theorem or field invariant of the design or of P0's core relates it to another value.

- These count as **checked**:
  - a value produced by a definition (a computed subject, range or id);
  - a value whose equality or implication to another value is a field of the record (for example `Bounds`,
    `covers`, `accuracy`, `handle` equality, or P0's `subject_eq`, `domain_eq` and `env_eq`);
  - a value carried by a proof term.
- A field that the core does not read at all is **unchecked**. This includes B's `CandidateRealization.domain`,
  `.accuracy` and `.claim` on P0's core (P0 effect 11).

**Counting.**

- The committed classification table lists every field of each design's records with its class, and it is fixed
  before building.
- Two fresh-context counters, blind to which design is which as in §9, count independently per example over
  E1–E12, using the table.
- Disagreements are settled by a third counter. Agreement (raw percentage) is reported.
- A mechanical cross-check is also reported: the number of `:=` field assignments in the example declarations,
  counted by a committed `grep -c` command.

**Product delta of a minimal product proposal.** For each design, the minimal product proposal is the set of
research declarations that would move into the product. It is measured as:

- files added;
- declarations added;
- public names added;
- existing product declarations changed.

**Ordered rule.** Each step either decides or ties, with the tie threshold written beside it.

1. **Exclusion.** A design is excluded if any of these holds:
   - a registered safety property is refuted (RE P1, P2, P5, P6, P9; P0 EC1–EC8, EC10; T3; T8);
   - its minimal product proposal changes an existing product declaration (it must be 0);
   - its build was invalidated twice (§9).
2. **Fewer UUF**, summed over E1–E12. Tie if the difference is ≤ 2.
3. **More registered properties proven.** Tie if equal.
4. **Clarity.**
   - First the comprehension score: a tie if the means differ by ≤ 1 of 12.
   - Then `denote_iff` coverage: a tie if equal.
5. **Smaller extensibility diff for E7 + E8**, summing new declarations, touched declarations, user obligations
   and restatements. Tie if the difference is ≤ 2.
6. **Smaller product delta**, as declarations added. Tie if the difference is ≤ 2.
7. **Fewer user information items.** Tie if the difference is ≤ 3.
8. **Declarations, then lines**, as the final tie-break only.

**Registered prediction [hyp].** Under P0's core, both designs reach step 2, where C′ is not worse. The decision
falls at step 5, in C′'s favour, because B restates the implementation per tier in E7. A tie through step 8 is
reported as a tie, with the decision left to the author.

## 11. Nits

- **N1.** New invariant `proof_pass : method.tag = .proof → outcome = .pass`.
  - A counterexample cannot be proof-tagged, since P0's `sound` would require `Holds`.
  - A kernel-checked counterexample, such as E3's `c3` at 93624, is recorded as `examples` with
    `tool:kernel` in `env`, status `refuted`.
- **N2.** `run_env` closes RE's `P5e_unnamed` for runs **syntactically only**: `env:unknown` passes it. This is
  stated, not changed.
- **N3.** If the typed join for Q8 needs more than 15 lines, Q8 for S is reported "not built". Q8 is not part of
  HA1.
- **N4.** Taken into §3 (`cx_range`).
- **N5.** `Valued2` reads `Kind` only, through `toKind`. P0 is unchanged.
  - A selection cannot require a method, and that is a stated limit.
  - P0's KSAMP (a sampled tested record serves a tested ask) is Q2's fixture in P1. There, under
    `a.accept = (· = .exhaustiveRun)`, it is refused, and `closed := true` admits it.
- **N6.** Q12's grep command, committed:
  `grep -nE 'Status\.ble|\.ble |\.status *(==|=|≤|<|!=)' EvidenceContracts/P1*.lean | grep -v Mutants`.
  The only expected hits are in theorem statements and in `Method.status`.
- **N7.** Lemma `fanOut_refuted : ∀ c ∈ e.fanOut, c.status = .refuted`.
  - With the product's order, a fan-out record is never good above `refuted`.
  - `AdmitM → Admit` follows from P0's EC10 (reading more claims never admits more).
- **N8.** Taken into the header.

## 12. P0's effects (`PREREG-AMEND.md` §12), applied

| # | P0 effect | applied in P1 as |
|---|---|---|
| 1 | `Admit` fields `serves`, `eServes`, `product` | `AdmitM` has the fields `accepted : a.closed e.method`, `serves : Serves e.toEvid r'`, `eServes` and `product`, with `r' := { r with env := askEnvS e r a }`. `AdmitM → Admit` cites EC10 and `fanOut_refuted` |
| 2 | `claimsOf` clash | P1's list is `claimsOfM es := claimsOf (es.map toEvid) ++ es.flatMap fanOut` (§8) |
| 3 | `cidR` replaces `baseId` | `idOf` builds on `cidR` (§3). N's `id_eqN` equals D's `id_eq`, so the planned N-id deviation of P1 §3 is **withdrawn**. P1 §13's `baseId` row is settled |
| 4 | ids no longer separate accuracies or conventions | F1 acts across accuracies within one tag. No Q fixture puts two accuracies over one range under one tag. CX10 records the refutation-side cost, and Q7′ the same-tag cost |
| 5 | `Evid` invariants | inherited by `MEvid`/`NEvid`. `cx_range` respects `params.length = range.length`, and `estimate_unknown` is unreachable (no method maps to `.estimate`) |
| 6 | `sampledRun` at `tested` (KSAMP) | excluded only by `MethodAsk`: Q2's fixture is KSAMP (N5) |
| 7 | `Use.conv`, `toCandidate … h` | P1-a does not use `Valued2`. P1-b's E7 and E12 call `toCandidate` with `h` |
| 8 | the environment row: non-vacuous at the `Serves` level, redundant at the `Admit` level | MQ4's and MQ9's kills are reported separately: at the `Serves` level by the row, and at the `Admit` level by the product's allowed names. MQ9 is also judged by the not-constructible rule (§7) |
| 9 | P0 names that must not be reused | none of the P1 names in the header clashes. P0's KREF, KREF2, KREF3, KSUP, KSR, KF1 and KSAMP are used here by their P0 names, as fixtures |
| 10 | KENV-S2: environment-restricted values cannot pass `selectWith` | E7's environment-restricted runs are used for adoption (`Admit`/`AdmitM`) only, never for selection through `Valued2`. This is stated in the E7 row of P1-b |
| 11 | threat to validity: on the core, B's `domain`, `accuracy` and `claim` are not read | P1-b reports both views: (i) the adapters on P0's core, where the designs differ only in the adapter; (ii) the designs' own records rebuilt from the spec. The decision rule is applied to (ii). B's unread fields are counted as UUF (§10) |

## 13. Dependencies on P0's outcome, updated

The table of P1 §13 holds, with these changes:

- **The `baseId` row is closed** (effect 3).
- **New row: `cidR` as amended.** If P0 refutes H1 for D under `cidR`, then `idOf` keeps `cidR` only as the
  product's reading key. Q6's fixture is re-checked first. If KREF fails in P0, Q6 is suspended in P1.
- **New row: `Admit`'s `eServes`.** If P0 cannot prove EC-P or EC10, the theorem `AdmitM → Admit` is suspended
  and reported, and Q11b is suspended.
- **New row: KF1/KREF3 costs.** P1's CX10 is predicted to reproduce them. A different outcome in P0 is carried
  over as P0's.

## 14. Refutation conditions, amended

- **HA1.** HA1 is refuted if any of the following happens for S:
  - Q1, Q4, Q6 (narrowed), Q7, Q9, Q11b or Q13 is false;
  - any of their mutants is vacuous under the rule of §7 (for Q1, MQ1b is the one that counts);
  - S admits a control of §6 that is predicted refused;
  - S refuses an R case that §6 predicts admitted.
- **HA1 excludes the following**, which are registered limits: Q7′, Q8, CX8, CX9 and CX10.
- **HA2:** as restated in §2.
- **HA3 and HA4:** unchanged.
- **HA5 (new, blinding).** P1-b's comparison is reported "not blind" if either build is invalidated twice (§9).
