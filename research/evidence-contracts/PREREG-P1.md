# Evidence contracts: pre-registration (P1: status, method and scope as axes; a fair B versus C′ comparison)

- Written: **2026-12-22T08:21Z** (UTC). No Lean file of P1 exists yet, and nothing has been built.
  Every statement below is a plan or a prediction, and Lean has checked none of them.
- Base: the same as P0 (`PREREG.md` in this directory). Product `main` is `fee578ce`
  (`fee578cefa04ec2d875954e787448a3b29d0167f`). The previous study is branch `research/realization-evidence`,
  head `8884eb3`, cited as "RE §n".
- Labels: the same as P0 §0. They are **[proof]**, **[exh]**, **[meas]**, **[eval]**, **[code]** and **[hyp]**.
  "Structure checked", "compiled" and "executed" are kept apart.
- **P1 builds on P0 and does not redefine it.** The names `Handle`, `ErrorDef`, `EContract`, `Key`, `Same`,
  `Serves`, `servesKey`, `Kind`, `Evid`, `askFor`, `Admit`, `EvidD`, `cid`, `hit`, `Valued2`, `Use`, `metricOf`,
  the schemes A / B-prev / B-full / C / D, the controls K1–K9, KID, KCOL, the reuse cases R1–R5 and the properties
  EC1–EC9 and S2-1…S2-4 are P0's, with P0's meaning. Where P1 needs more, it adds a new name beside them.
  - To avoid a clash with P0's controls K1–K9, the "kind in the key" encoding is called **KE** here, not "K".
- P1 has two studies:
  - **P1-a**, the status/method/scope axes (§1–§7);
  - **P1-b**, the B versus C′ fair-comparison protocol (§8–§12).
  - §13 lists every input that depends on P0's outcome.

## 0. What the product holds today (the problem P1-a addresses)

[code] at `fee578ce`:

- **One status for every run kind.** `Assurance.Status.tested` reads "checked on finitely many inputs, or for an
  external implementation". Exhaustive, sampled, property-based and external runs all have this one value
  (`std/Evident/Verification/Assurance.lean`, docstring of `Status`).
- **The evidence is not read.** `Claim.evidence` and `Claim.scope` are text that no check reads. The module says
  that "whether a claim's evidence is what its status says … is outside it".
- **One id convention that encodes a condition.** `BuildProfileClaim` gives the id the suffix `_<profile>`, which
  `idNamesBuildProfile` checks (`Evidentc/Claim.lean`).
- **The research conventions are unchecked.** The names `tool:`, `env:`, `…/exhaustive` and `…/kernel` exist in
  RE only. RE §2 records that the claim-id convention "distinguishes [exhaustive and sampled] only as far as the
  issuer writes the id truthfully".

Two product facts that P1-a's designs must respect, both [proof] in the product:

- **F1. A weaker record over the same range defeats a stronger one.** See `Requirement.Serves`,
  `not_serves_of_not_good` and `not_satisfiedWith_of_not_good`.
- **F2. A refutation applies through the requirement's id and subject only.** It applies unless its range is
  provably elsewhere. See `Requirement.Refutes`, `not_satisfiedWith_of_refutes` and `refutes_of_overlap`.

Not in scope, as in P0 §9:

- a new `Status` kind;
- any change to `Assurance`, `Plan`, `Select`, the assurance policy (#856), the strict check (#816), `Convention`,
  IR or `Lowering`;
- any product file.

---

# P1-a. Status, verification method and applicability scope as separate axes

## 1. The axes

| axis | values | where it lives |
|---|---|---|
| assurance status | the product `Status`, unchanged | `Evid.claim.status` (P0) |
| verification method | `Method`, new; refines P0's `Kind` | `MEvid.method`, new |
| applicability scope | implementation, convention, input range and environment | P0's `EContract` (`handle`, `conv`, `params`/`range`, `env`) and the claim's subject and domain (P0's `subject_eq` and `domain_eq`) |

```lean
/-- How the evidence was obtained. It refines P0's `Kind`, which is not changed. -/
inductive Method
  | proof (thm : String)                      -- a Lean theorem, with the term held in `Evid.sound`
  | kernelEnumeration (thm : String)          -- `decide +kernel` over a finite set: a proof over that set only
  | exhaustiveRun (evaluator : String)        -- a compiled or native enumeration: never `proven`
  | sampled (dist : String) (count : Nat)     -- a stated distribution and number of draws
  | propertyBased (gen : String) (count : Nat)
inductive Tag | proof | exhaustiveRun | sampled | propertyBased   deriving DecidableEq
def Method.tag : Method → Tag                 -- kernelEnumeration ↦ .proof
def Method.toKind : Method → Kind             -- proof, kernelEnumeration ↦ .proof;
                                              -- exhaustiveRun ↦ .exhaustiveRun;
                                              -- sampled, propertyBased ↦ .sampledRun
def Method.isRun (μ : Method) : Bool := μ.tag != .proof
def Method.exactRange (μ : Method) : Bool    -- sampled, propertyBased: true
inductive Outcome | pass | counterexample (witness : List Int)
def Method.status : Method → Outcome → Status -- proof kinds ↦ proven; runs: pass ↦ tested;
                                              -- any counterexample ↦ refuted
```

- **"Environment-restricted run" is not a method.** It is a scope: a run whose `contract.env` names its
  environments. An environment value can go with any run method.
- **The preorder used for "at least this method"** is `proof ≥ exhaustiveRun ≥ sampled` and
  `exhaustiveRun ≥ propertyBased`. The kinds `sampled` and `propertyBased` are incomparable.
- **The method part of a requirement:**

  ```lean
  structure MethodAsk where
    accept : Method → Bool
    upward : Bool := true       -- close `accept` under the preorder
  ```

  A user requirement is P0's `(EContract, Level)` together with a `MethodAsk`.

**Tokens.** A run's parameters and, for `exactRange` methods, a canonical key of its range are carried as
assumption names:

- `param:<dist>/<count>`;
- `range:<key>`, where `key` sorts the constraints by variable name and writes the bounds in decimal.

They sit in `contract.env`, which P0's `env_eq` keeps equal to `claim.assumptions`. A requirement accepts them by
listing them in its `env`. P0's environment row of `Serves` (`e.env ⊆ r.env`) and the product's allowed-names
check both read them.

## 2. The candidate, S: a method on P0's evidence, encoded by KE

```lean
/-- The kind-in-the-key id (KE): the contract without its environment, then the method tag. -/
def baseId (c : EContract m I) : String := cid { c.key with env := [] }
def idOf (c : EContract m I) : Tag → String
  | .proof => baseId c
  | t      => baseId c ++ "/" ++ t.text

structure MEvid (m : α → Nat) (I : Interface α) extends Evid m I where
  method    : Method
  outcome   : Outcome
  kind_eq   : kind = method.toKind
  status_eq : claim.status = method.status outcome      -- the status is computed, never written
  id_eq     : claim.id = idOf contract method.tag
  run_env   : method.isRun = true → ∃ n ∈ contract.env, n.startsWith "env:"
  range_tok : method.exactRange = true → rangeToken contract.params contract.range ∈ contract.env

/-- The refuted records that a counterexample implies, generated. There is one per tag (4), all over the
counterexample's range, so that every kind's asks read it (F2). -/
def MEvid.fanOut (e : MEvid m I) : List Assurance.Claim
/-- The claims of a list of evidence, with the fan-out, and the inventory over every id that the asks read. -/
def claimsOf (es : List (MEvid m I)) : List Assurance.Claim
def inventoryOf (es : List (MEvid m I)) : Assurance.ClaimInventory

/-- Admission with a method: P0's two product calls, with a witness whose method is accepted. -/
structure AdmitM (es : List (MEvid m I)) (r : EContract m I) (lv : Level) (a : MethodAsk) : Prop where
  -- as an existential: ∃ e ∈ es,
  accepted     : a.closed e.method = true
  serves       : Serves e.toEvid r
  support      : adopts [e.claim] [askFor e.toEvid r lv] = true
  noRefutation : adopts (claimsOf es) [askFor e.toEvid r lv] = true
```

- **The judgement.** The level decision is the product's `adopts` (`Assurance.checkAllowing`). It is called
  unchanged, and the calls are P0's. `AdmitM` adds only a Boolean on the method, which reads no `Status`.
  - Theorem to prove: `AdmitM es r lv a → Admit (es.map (·.toEvid)) r lv`, by forgetting `accepted` and using
    `claimsOf ⊇ map claim`.
  - The converse, for `a.accept = fun _ => true`, also holds if the fan-out records stay inert. A refuted fan-out
    record under the witness's own id makes `noRefutation` fail, which is the intended F2 behaviour.
- **"Exhaustive is never proven" is a theorem, not a convention.**
  - `status_eq` with `Method.status` gives `claim.status = .proven → method.tag = .proof`.
  - P0's `proven_kind` and `sound` give `contract.Holds`.
  - A `kernelEnumeration` is proven over its `contract.range` only, because the term's type fixes the range.
    This is RE's `e2a_kernel_points` case.
- **Ranges.**
  - Exhaustive narrowing is sound, by P0's range row and the product's `SatisfiedWith.narrow`.
  - Sampled and property-based narrowing are refused by `range_tok`. The required `env` carries the token of the
    *use's* range, and the two differ unless the ranges are written the same.
- **Environments.** A run without `env:` cannot be built (`run_env`). This closes RE's `P5e_unnamed` for runs.
- **Refutations (#774).** These are generated by `fanOut`.
  - A counterexample found in one environment is predicted to block asks in every environment, because
    `Refutes` does not read carried names. This refuses more than necessary, and it will be reported as a limit.
- **Inventories (#789).** `inventoryOf` counts every `(idOf c t, subject)` for the four tags.
- **Product change:** none. As a product proposal, S would be one additive module beside P0's.

## 3. The comparison, N: the method as a carried name, one id

```lean
structure NEvid (m : α → Nat) (I : Interface α) extends Evid m I where
  method  : Method
  outcome : Outcome
  kind_eq : kind = method.toKind
  tok     : method.isRun = true → methodToken method ∈ contract.env   -- `method:<tag>(<params>)`
  id_eqN  : claim.id = baseId contract                               -- one id for every method
-- The status is written by the issuer: N has no `status_eq`.
def compileN (r : EContract m I) (lv : Level) (a : MethodAsk) : EContract m I :=
  { r with env := r.env ++ (if lv = .proven then [] else acceptedTokens a) }  -- the GUARD
def AdmitN (es : List (NEvid m I)) (r) (lv) (a) : Prop :=
  Admit (es.map (·.toEvid)) (compileN r lv a) lv
```

- N is P0's `Admit` itself, applied to a compiled requirement. No combinator is added.
  - The method is part of the contract's environment coordinate, and recording that conflation is part of
    the measurement.
- The id is `baseId`, not P0 D's `cid contract.key`. Under D's `id_eq`, a method token in `env` would change the
  id and turn N into KE. This is a planned deviation from scheme D, and P1 records it here so that it does not
  read as a drift later.

## 4. Properties

Each property has its own mutant. A property counts as non-vacuous only under the rule of §6.

The notation is as follows:

- `es` is the evidence list;
- `r` is P0's `EContract` asked;
- `lv` is the level and `a` the `MethodAsk`;
- `adm` is `AdmitM` for S and `AdmitN` for N.

| # | Statement (a theorem over all inputs, unless marked as a fixture) | Predicted S | Predicted N | Mutant that must falsify it |
|---|---|---|---|---|
| Q1 never proven | `adm es r .proven a → ∃ e ∈ es, e.method.tag = .proof ∧ e.contract.Holds` | holds | holds with the guard | **MQ1-S**: drop `status_eq`, so a record has `exhaustiveRun` and `proven`. **MQ1-N**: remove the guard in `compileN` |
| Q2 method required | for the fixture, `a.accept = (· .tag = .exhaustiveRun)`, `upward = false` and only `sampled` evidence for `r`: `¬ adm es r .tested a`. The refusal is recorded (S: no accepted witness; N: product `assumptions [method:sampled…]`) | holds | holds | **MQ2**: `accept := fun _ => true` |
| Q3 upward closure | for a `proof` record that serves `r` (P0's R1 data): `adm [e] r .tested {accept := (·.tag = .exhaustiveRun)}` | holds | holds | **MQ3**: the closure replaced by exact tag equality |
| Q4 sampled not narrowed | for a sampled record over `D` and a use over `A`, with `A ⊊ D` (both well formed): `¬ adm` for a sampled ask over `A` | holds | holds | **MQ4**: drop `range:` tokens (`range_tok`, and from `acceptedTokens`) |
| Q5 exhaustive narrowed | for an `exhaustiveRun` record over `D` and `A` inside `D`: `adm` for an exhaustive ask over `A` | holds | holds | **MQ5**: give `exhaustiveRun` an `exactRange` |
| Q6 refutation crosses methods | for a counterexample of the contract (any method, over a range not provably disjoint from `r.range`): `¬ adm es r lv a`, for every `lv` and every `a` | holds (fan-out) | holds (one id, F2) | **MQ6**: `fanOut` emits under its own tag only |
| Q7 other-method evidence is harmless | `adm es r lv a`, with `e'` not refuted and `¬ a.closed e'.method`, implies `adm (e' :: es) r lv a` | holds | **fails (CX2)** | **MQ7** (for S): `idOf` ignores the tag, as in N |
| Q8 a derived claim keeps its method | for a conclusion derived from a sampled premise: no `adm` with `a` that excludes `sampled`. This is stated on product `derive` output for N, and on a typed join for S | holds at the typed level only [hyp: the join is built in P1 only if it needs ≤ 15 lines] | holds (`combineAssumptions_superset`) | **MQ8**: the conclusion id is chosen by the deriver (KE without the typed layer) |
| Q9 runs name an environment | no well-typed run evidence has `contract.env` without `env:` | holds (by type) | only with a filter that the issuer runs | **MQ9**: drop `run_env` |
| Q10 deletion detected | with `inventoryOf es`, removing any record never turns unmet into met. This goes through the product `checkAllowingComplete` and `SatisfiedAllowingComplete.of_sublist` | holds | holds (one count per id) | **MQ10**: an inventory that omits `baseId` |
| Q11 proven path preserved | with `proof` evidence only and `a.accept = (·.tag = .proof)`: `adm ↔ Admit`, and the claim read has id `baseId r`. For evidence from a product `Realization` (P0's `evidOfRealization`), its `Realization.claim` is unchanged, and product theorems are untouched (diff empty) | holds | holds | **MQ11**: give `proof` a suffix in `idOf` |
| Q12 one judgement | grep outside the mutants: no definition computes a decision from `Status` (`ble`, `meet`, `.status` comparisons). `Method.status` only *builds* a claim | holds | holds | **MQ12**: an `adm` that compares `claim.status` directly |

P0's misuse controls K1–K7 (with K5b and K6b) and its reuse cases R1–R5 are run again under each run method in S
and N.

- **S:** predicted refused (K) and admitted (R) as in P0's column C.
- **N:** predicted the same, except that R1–R4 need the use's `env` to list the evidence's method tokens.

## 5. Predicted counterexamples

Each counterexample is to be shown by the kernel, with `decide` or `decide +kernel`.

- **CX1 (N without the guard).** Evidence: `proven`, carrying `method:exhaustiveRun(…)`. Ask: `proven`, with the
  token allowed. The ask is admitted. This is the product's allowed-names table, row "`proven`, names `h`" in
  column `[h]`.
- **CX2 (N).** Evidence: a `proof` record and a `sampled` record of one contract, over the same range. Ask:
  `proven`. The ask is **not** admitted, in either order. This is F1, through P0's `noRefutation` call.
- **CX3 (KE without the fan-out).** Evidence: a sampled counterexample at 70000, beside an `exhaustiveRun` pass
  over `[65536, 93623]`. The exhaustive ask over `[65536, 93623]` is admitted.
- **CX4 (no range token).** Evidence: sampled over `[0, 2^32 - 1]`. The sampled ask over `[0, 9]` is admitted.
- **CX5 (KE without the typed layer).** A deriver names the conclusion `…/exhaustiveRun` from a sampled premise,
  and the "tested, exhaustive" ask admits it.
- **CX6 (no `run_env`).** A run without an environment is admitted under every environment policy.
  This is RE's `P5e_unnamed`.
- **CX7.** An inventory that counts the tag ids only misses a deleted refutation under `baseId`.
- **CX8 (S, outside the model).** A sampled run whose `method` field says `exhaustiveRun` is admitted by an
  exhaustive ask.
  - No Lean check can catch it: it is the integrity of the record (RE §12), and it is reported as a limit.

## 6. Vacuity rule

This is P0 §6, applied to Q1–Q12.

- **The test.** A property is non-vacuous only if a fixture is refused by the real definition and admitted by the
  property's mutant, both as theorems. Any other property is reported as vacuous, or as "redundant with the product
  check", together with the mutant that was tried.
- **Q7 for N** is a predicted failure, not a vacuity case: CX2 is its witness.
- **Predicted redundancy.** P0 §5 predicts that its environment row is redundant with the product check. If that
  holds, MQ4 and MQ9 are predicted to be killed by the product's allowed-names check, not by `Serves`. This is
  reported as such.
- **A denser fixture** may be added only before the run. One added after a vacuous result is labelled post hoc.

## 7. Refutation conditions (P1-a)

- **HA1 (S separates the axes safely).** Refuted if any of the following happens:
  - Q1, Q4, Q6, Q7, Q9 or Q11 is false for S;
  - any of their mutants fails to falsify them;
  - S admits any of P0's K1–K7, K5b or K6b under some method;
  - S refuses any of R1–R5 under the method that matches each one's evidence.
- **HA2 (N's costs are as predicted).** As a prediction, this is refuted if:
  - CX1 does not exist without the guard;
  - Q1 fails with the guard;
  - CX2 does not exist.
- **HA3 (one judgement).** Refuted if S or N needs a level decision outside `adopts`, or if Q12's grep finds one.
- **HA4 (no product change).** Refuted if either design needs an edit of a product file or of a P0 module.
  - A P0 module that P1 must change is reported as a dependency failure (§13). It is not edited silently.
- **Invalidating conditions:** those of P0 §7.

---

# P1-b. A fair comparison of B and C′

## 8. Where the earlier comparison was unfair

Each point is [code] against the README of RE.

1. **C′ was designed after the results** (RE D16), with knowledge of `C_unbound`. B was registered before.
2. **The declaration margin is mostly B's convenience theorems** (RE §11 caution). The count was 19 against 14,
   and it includes `toSub`, `ofSub`, `toSub_ofSub` and `fit_iff`. C′ has no counterpart to some of them, so the
   two APIs were not equal.
3. **User lines were charged unequally.**
   - B's E3 was counted "10 (+8 need/bounds)". C′'s E3, 23 lines, uses the same `needT2`/`boundsT2` from the shared
     fixtures, and was not charged for them.
   - B's E5 was counted "3 + asks", with the asks left out.
4. **Some properties were not built per design.** P3 and P8 were checked for neither design ("shared form only"),
   and `sharedProps*` were added post hoc (RE D17).
5. **Several axes were not measured:** the strength of a guarantee beyond pass/fail, a second piece of evidence
   on one implementation, the cost of adding a realization, and clarity.
6. **Both designs leave the subject a written string.** These are `CandidateRealization.subject` and
   `Impl'.subject`, while `Plan` computes the subject from printed code. The limit that two implementations under
   one subject share evidence (RE P4) was reported as "the same" for both. It was not reported as a weakening
   against `Plan`. P0's K5b and K9b are its controls.
7. **Both worked examples reuse one claim id for two contracts.** `fixedWideB` keeps `fixedB`'s claim, and
   `wideContract` uses `fixed.claim` with the domain ≤ 93623 instead of < 65536. This is the P10 shape inside the
   examples, and neither design was scored on it.

## 9. The one written spec both are built from

- **The spec is P0's core.** It consists of `EContract`, `Serves`, `Evid`, `Admit` and `Valued2`, reached through
  P0's two adapters, `reqOfLink` (C′) and `reqOfCandidate` (B).
- **The text.** Before any P1-b example is built, one file of English and Lean signatures states:
  - what a record of each design means, as one sentence per record type;
  - which fields the user writes;
  - which fields are computed.
- **How the designs are built.** Two builders, who do not see each other's examples, each build one design from
  that file. The two designs are the RE files copied in P0 (`DesignB.lean`, `DesignC2.lean`), unchanged, plus one
  P1-b module per design.
- **Required theorems, the same list for both.** Each item is a named theorem, and a missing one is reported as
  "not expressible" with a reason.

  | # | theorem | B form | C′ form |
  |---|---|---|---|
  | T1 | round trip to the product `Realization` is `rfl` | `ofSub_toSub` | `realizationOf_implOf'` |
  | T2 | equivalence with `Fit` | `fit_iff` | `LinkE` carries the three `Fit` fields; to be stated |
  | T3 | at `proven`, the need's accuracy (the conclusion of `Fit.meets`) | `Adopted.meets_of_proven` / P0 EC8 | `Link'.meets_of_proven` / P0 EC8 |
  | T4 | the evidence behind an adoption | `Adopted.evidence` | `Link'.evidence` |
  | T5 | the bounds contain every input of the use | `Adopted.inside` | to be stated for `LinkE` |
  | T6 | adopted iff the product gives no refusal | via `adopts_one_iff_refusals` | the same |
  | T7 | the contract is held structurally (P0's EC1–EC6 through the adapter) | `AdoptedE` | `LinkE` |
  | T8 | a subject string alone cannot reuse evidence (P0's EC4 on K5b) | through P0 C | through P0 C |

- **Counting.** Convenience theorems beyond T1–T8 are allowed, and they are counted in their own column.

## 10. Examples, properties and the shared mutants

**Examples.** E1–E6 are as in RE §3, restated over P0's core. The new examples are E7–E12:

| | example |
|---|---|
| E7 | one implementation with three pieces of evidence: a proof on T1, an `exhaustiveRun` on T2 under `env:a`, and a `sampled` run on T2 under `env:b`. Method data are taken from P1-a when P1-a has passed (§13); otherwise they are P0 `Kind` only |
| E8 | a fourth realization of `scale` added to E5 |
| E9 | two implementations with one subject string (P0's K5b data) |
| E10 | one implementation under two calling conventions with different `Bounds` (P0's K6 data) |
| E11 | stronger-to-weaker reuse: exact evidence used for a `within 2` need, with the implication checked (P0's R1) |
| E12 | S2's `directImpl` regression: proven bound 0, kept as a negative control (P0's K8) |

**Properties, per design, with no "shared form only" cells:**

- RE P1–P10, each instantiated for the design's own record;
- P0 EC1–EC9 through the design's adapter;
- the task's checklist:
  - the correspondence of implementation, contract and evidence (T7);
  - that a subject alone does not reuse evidence (T8);
  - that `Bounds` and the convention correspond (E10, T5);
  - several pieces of evidence on one implementation (E7);
  - that the proven path is preserved (T1, T3, and product theorems untouched);
- Q1, Q6 and Q11 of P1-a, if P1-a has passed (§13).

**Shared mutants.** The catalogue is written once, as meanings. Each is then instantiated in both designs, and it
is reported as not applicable only with a reason. It contains:

- drop the proof field at `proven` (RE M7);
- a free convention (RE D1);
- a free subject, unbound to `run` (P0 K5b);
- an ask range written by hand instead of computed from `Bounds`;
- `assumed` counted as `tested` (RE M17);
- reuse of an id between contracts (RE P10, P0 K1);
- a `proven` value without a range (P0 K8);
- an allowed list read as a wildcard (RE M5).

## 11. Measures

These are reported per design and per example. None of them is a count of lines.

1. **Strength of the guarantee.**
   - Per property: proven, a limit with its counterexample, or not expressible.
   - The mutation score: killed out of total, on the shared catalogue.
   - The number of **unchecked user-written facts**: fields the user writes that no theorem constrains
     (for example a subject or claim string, or parameter names). Each one is a point of trust.
2. **Extensibility.** For E7 and for E8, measured as the diff against the frozen base:
   - new declarations;
   - existing declarations touched;
   - proof obligations left to the user;
   - duplication: how often the implementation term, its subject or its contract is restated.
3. **Clarity of meaning.**
   - **(a)** The number of record types that have their pre-registered sentence and a `denote_iff` theorem.
   - **(b)** A blinded comprehension test. The designs are relabelled X and Y, and independent reviewers answer
     twelve questions written in advance ("is this adopted?", "which refusal?"). The answers are scored against
     `#guard` answers computed by Lean.
   - **(c)** The number of types a user must name to write E1–E12.
4. **User-written information**, counted in items rather than lines: ids, strings, intervals, proof terms and
   assumption names, each marked checked or unchecked.
   - One script, committed before measuring, counts both designs.
   - Shared fixtures are charged to every design that uses them.
5. **Declarations and lines**, reported, and used only as in §12 step 6.

## 12. Decision rule (ordered; pre-registered)

1. A design with a refuted registered safety property is excluded. Those properties are RE P1, P2, P5, P6 and P9,
   P0's EC1–EC8, and T3 and T8.
2. The design with fewer unchecked user-written facts wins.
3. Otherwise, the design with more properties proven wins.
4. Otherwise, the design with the smaller extensibility diff for E7 and E8 together wins.
5. Otherwise, the design with fewer user information items wins.
6. **Only then** are declarations, and then lines, the tie-break.

Deviations are numbered and recorded as in RE D1–D21. Results for any variant built after the first results are
reported separately and are labelled post hoc. Whichever outcome holds, merging anything into the product stays
the author's decision.

---

## 13. Inputs that depend on P0's outcome

| P1 input | P0 result it depends on | if P0 goes otherwise |
|---|---|---|
| `baseId` via `cid` | H3 / KCOL decide between `cidNaive` and `cidPrefixed` | use the variant without a collision. If neither is usable, `baseId` falls back to a P1-local serialisation with length prefixes, and this is recorded as a deviation |
| S is built on `Evid` (scheme C) and not on `EvidD` | H1 for C | if C is refuted, P1-a is suspended. The axes design has no safe evidence layer to stand on |
| N's `id_eqN` departs from D's `id_eq` | D as built | if P0 drops D, the departure disappears and nothing else changes |
| `Method.toKind` targets P0's `Kind` | P0's `Kind` constructors as built | a rename in P0 is followed. A change of meaning, for example `sampledRun` read as observed, suspends Q2–Q5 |
| Tokens are matched by P0's environment row | P0's prediction that this row is redundant with the product check | if the row is needed, Q4 and Q9 are killed at the `Serves` level instead (§6) |
| The P1-b spec is P0's two adapters | H5 (one layer, two bases) | if H5 is refuted, P1-b's "one spec" does not exist. The protocol then compares B and C′ on their RE forms, and that departure is reported as a deviation |
| E9, E10, E11 and E12 data | P0's K5b, K6, R1 and K8 fixtures as built | each example is re-derived from the product fixtures with the same numbers |
| E7's method data, and Q1, Q6 and Q11 in P1-b | P1-a's HA1 not refuted | E7 uses P0's `Kind` only, and the three properties are left out of P1-b |
| T7 and T8, and EC1–EC9 as P1-b properties | P0's EC proofs | a property P0 could not prove is reported "not expressible", the same for both designs |
