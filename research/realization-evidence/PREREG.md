# Realization and assurance: pre-registration

- Written: **2026-12-22T00:14Z** (UTC), before any prototype file exists and before any build or
  run. Nothing below has been checked by Lean yet; every statement is a plan or a prediction.
- Base: product `main` at `e810e5f`, branch `research/realization-evidence`. Inventory: `INVENTORY.md` in this directory (cited as
  "INV §n").
- Labels used in the results (phase 2): **[proof]** Lean theorem (axioms printed);
  **[exh]** exhaustive over a stated finite set (by the kernel, or by a compiled run, said which);
  **[meas]** measured run; **[code]** reading; **[hyp]** hypothesis. "Structure checked" /
  "compiled" / "executed" are kept apart. Product = merged `main`; research = this directory.
- Hard constraints (each is a check of phase 2, not a hope):
  - `git diff e810e5f -- std Evidentc Evidentc.lean scripts governance .github docs tests
    lakefile.toml lake-manifest.json lean-toolchain experiments` is empty.
  - No new `axiom`, no `sorry`, no `native_decide`/`bv_decide` in the research package outside
    the one negative-control file of the axiom checker (H below). Every theorem's axioms are
    within `propext`, `Classical.choice`, `Quot.sound`, checked with `scripts/check-axioms.py
    check --count N`.
  - No research definition decides an assurance level by itself: adoption is a call of
    `Evident.Verification.Assurance.checkAllowing` (strict = empty `allowed`, equal to `check` by
    `check_met_iff_checkAllowing_nil`, Assurance.lean:4480), and explanations are
    `Requirement.refusals` (4541, tied by `refusals_eq_nil_iff` 4586).
  - Tested evidence never yields a `Realizes` proof (property P9 and mutant M6).
  - Main's lane (Plan, Select, Offer, policy) and helper's (representation, convention,
    Lowering) are imported and read, never changed. Where a design would need a change there, it
    is reported as a needed product change (author decision), not made.

## 0. Research package

`research/realization-evidence/` becomes a Lake package `realization-evidence` that requires
`evidentc` by `path = "../.."` (as `experiments/realization-relations` does), with the same
`lean-toolchain` (`leanprover/lean4:v4.36.0`), Lean core only (no mathlib). It is outside
`experiments/`, so CI discovery and governance do not see it; it is a research record. Planned
modules (namespace `RealizationEvidence`):

| Module | Content |
|---|---|
| `Common.lean` | `adopts`, the one adoption predicate (a call of `checkAllowing`), subjects, ranges |
| `DesignB.lean` | `Candidate`, `Candidate.Statement`, `Candidate.withProof`, `CFit`, `Adopted` |
| `DesignC.lean` | `Impl`, `Property`, `Link`, `Assured` |
| `DesignD.lean` | `Warrant`, `RealizationD` |
| `Small.lean` | S0 (as is), S1 (`CPlan`, proof-free plan copy), S2 (metrics with provenance) |
| `Accuracy.lean` | contract fields, toy format, f32 points (section 4) |
| `Examples/E1..E6.lean` | the six worked examples (section 2) |
| `Properties.lean` | P1–P9, I1–I9 per design (section 3) |
| `Mutants.lean` | negative controls M1–M8 |
| `Measure.lean`, `Main.lean` | compiled runs that produce the tested evidence of E2, E3, E6 |
| `Axioms.lean` | one `#print axioms` per theorem |
| `NegAxiom.lean` | control H: a file with a `sorry`-based promotion, which `check-axioms.py` must reject; not imported by the library |

Heavy commands run under the shared lock with `MALLOC_ARENA_MAX=2 LEAN_NUM_THREADS=3`.

## 1. Designs

Notation: `open Evident.Computation Evident.Verification Evidentc Evidentc.Realization`.
`Level` is `Evidentc.Level` (`proven | tested`, Claim.lean:716): no design lets a requirement ask
`assumed`, `unknown` or `refuted` (keeps `Further.asks_guarantee`, Plan.lean:204).

### Shared: the one adoption judgement (`Common.lean`)

```lean
/-- What a use asks of the evidence for one property of one implementation. -/
structure Ask where
  claim    : String               -- the property's claim id
  subject  : String               -- the implementation's identity (see P4)
  range    : Assurance.Domain     -- inputs, encoded as the claims encode them
  level    : Level
  allowed  : List String := []    -- assumption names the user accepts (environment, external)

def Ask.toReq (a : Ask) : Assurance.AllowingRequirement :=
  { claim := a.claim, required := a.level.toStatus, subject := some a.subject,
    domain := some a.range, allowed := a.allowed }

/-- Adoption is exactly the product's allowing check, nothing else. -/
def adopts (cs : List Assurance.Claim) (asks : List Ask) : Bool :=
  Assurance.checkAllowing cs (asks.map Ask.toReq) == []
```

`adopts_iff : adopts cs asks = true ↔ ∀ a ∈ asks, a.toReq.toRequirement.SatisfiedAllowing
a.allowed cs` is a corollary of `checkAllowing_eq_nil_iff` (4391 ff.). Every design below calls
`adopts` and nothing else to decide a level.

### A. Status quo (product, unchanged)

`Realization κ m I` with the mandatory field `realizes` (Realization.lean:139); `Plan`,
`Plan.check` (Plan.lean:386), `Plan.toRust?_meets` (661). No new declaration. In the examples A
is the product path as it is; a tested-only implementation has no value of the type (INV §3.1
E1). Touches: nothing.

### B. A candidate above `Realization` (`DesignB.lean`)

```lean
structure Candidate (κ : Type) {α : Type} (m : α → Nat) (I : Interface α) where
  name : String
  site : κ
  claim : String
  domain : α → Prop
  accuracy : Accuracy
  impl : I.ρ → I.σ

/-- What the candidate states, as a proposition. Not a field: nothing asserts it. -/
def Candidate.Statement (c : Candidate κ m I) : Prop :=
  Realizes m I.readIn I.readOut c.domain c.accuracy c.impl

def Realization.toCandidate (r : Realization κ m I) : Candidate κ m I := { r with }
def Candidate.withProof (c : Candidate κ m I) (h : c.Statement) : Realization κ m I :=
  { c with realizes := h }

/-- The proven special case: a Realization is a candidate with a proof of its statement.
Stated as two functions and two round-trip theorems (no Mathlib `Equiv`):
`toSub r := ⟨r.toCandidate, r.realizes⟩`, `ofSub s := s.1.withProof s.2`,
`ofSub (toSub r) = r` and `toSub (ofSub s) = s`, each by `rfl`. -/

structure CFit (need : Need κ α) (c : Candidate κ m need.interface) : Prop where
  covers : ∀ a, need.space a → c.domain a
  accuracy : c.accuracy.implies need.accuracy = true
  site : need.sites c.site = true

/-- An adopted candidate for a need, under claims and asks. -/
structure Adopted (cs : List Assurance.Claim) (need : Need κ α) where
  chosen : Candidate κ m need.interface
  fit : CFit need chosen
  ask : Ask                                   -- ask.claim = chosen.claim (field `keyed`)
  keyed : ask.claim = chosen.claim
  adopted : adopts cs [ask] = true
  /-- Proven is asked only with the Lean proof in hand: the existing proven path. -/
  proof : ask.level = .proven → chosen.Statement
```

The `proof` field is the registered decision that keeps the proven path at least as strong as
A: asking `proven` requires both the `Realizes` proof (as A) and a proven claim (as
`Plan.check`). Variant **B′** drops `proof` (a proven claim alone suffices); it is built only as
mutant M7, predicted to fail P9. Touches: no product declaration; reads `Realizes`, `Accuracy`,
`Interface`, `Need`, `Fit` (`Fit need r ↔ CFit need r.toCandidate`), `Fit.meets` (through
`withProof`), `checkAllowing`.

Theorems B gets: `Adopted.meets_of_proven (a : Adopted cs need) (h : a.ask.level = .proven)` —
the conclusion of `Fit.meets`, derived from `Fit.meets` on `a.chosen.withProof (a.proof h)`;
`Adopted.evidence` — some claim in `cs` is read by the ask, covers its range, reaches the level
and carries only allowed names (from `SatisfiedAllowing`). There is deliberately no theorem
giving the accuracy conclusion at level `tested`.

### C. Implementation, property and evidence as separate objects (`DesignC.lean`)

```lean
structure Impl (κ : Type) {α : Type} (I : Interface α) where
  subject : String          -- identity used by the evidence (see P4)
  site : κ
  run : I.ρ → I.σ

/-- A property is a typed proposition about an implementation, recorded under a claim id. -/
structure Property (κ : Type) {α : Type} (I : Interface α) where
  claim : String
  holds : Impl κ I → Prop

/-- The accuracy property of the realization relation, as one instance. -/
def accuracyProperty (m : α → Nat) (claim : String) (domain : α → Prop) (g : Accuracy) :
    Property κ I := ⟨claim, fun i => Realizes m I.readIn I.readOut domain g i.run⟩

/-- One requirement: this property of this implementation, over this range, at this level,
under these allowed assumptions (environment included). -/
structure Link (κ) {α} (I : Interface α) where
  impl : Impl κ I
  property : Property κ I
  range : Assurance.Domain
  level : Level
  allowed : List String := []

def Link.ask (l : Link κ I) : Ask :=
  { claim := l.property.claim, subject := l.impl.subject, range := l.range,
    level := l.level, allowed := l.allowed }

/-- Assurance of one implementation under several links (ranges, environments, properties). -/
structure Assured (cs : List Assurance.Claim) (impl : Impl κ I) where
  links : List (Link κ I)
  sameImpl : ∀ l ∈ links, l.impl = impl
  adopted : adopts cs (links.map Link.ask) = true
  proof : ∀ l ∈ links, l.level = .proven → l.property.holds l.impl
```

Environment is not a new coordinate: it is an assumption name carried by a claim
(`Claim.assumptions`) and accepted only through `allowed` (INV §7: the existing place). Range
tiers are separate links with separate `range`s. Touches: same as B, plus nothing else.
`Realization` embeds as `Impl` + `accuracyProperty` + a proven link
(`Realization.toLink`, with `holds` proven by `r.realizes`).

### D. `Realization` generalised by an assurance kind (`DesignD.lean`)

```lean
inductive Kind | proof | evidence deriving DecidableEq

def Warrant (k : Kind) (P : Prop) : Type :=
  match k with | .proof => PLift P | .evidence => Unit

structure RealizationD (k : Kind) (κ : Type) {α : Type} (m : α → Nat) (I : Interface α) where
  name : String
  site : κ
  claim : String
  domain : α → Prop
  accuracy : Accuracy
  impl : I.ρ → I.σ
  warrant : Warrant k (Realizes m I.readIn I.readOut domain accuracy impl)
```

with `toD : Realization → RealizationD .proof` and `ofD : RealizationD .proof → Realization`,
round trips by `rfl`, and the same `Adopted`-style record whose proven level requires
`k = .proof`. D is built as a research copy only. Its product cost is measured, not made: every
product declaration whose type names `Realization` would change type if `Realization` became
`RealizationD k` (INV §2 table: `Fit`, `Fit.meets/serves`, `Plan`, `Plan.*`, `Lowering`,
`Lowering.*`, `Examples` 3 literals, `Negative` ≥3 literals and the pinned `#guard_msgs`, Draft
`Offer`/`Feasible`). Counted by grep in phase 2 [code].

### Smaller options (`Small.lean`)

- **S0 (zero change).** `Selection.Candidate` is already proof-free and decided by
  `Assurance.check` (`Candidate.facts`, Select.lean:497). Used as is; measured for what it cannot
  say (no implementation term, no model, no path to a `Lowering`).
- **S1 (proof-free plan, research copy).** `CPlan m need` with `chosen : Candidate Site m
  need.interface`, `fit : CFit need chosen`, `CLowering conv c` (same three fields as
  `Lowering`, indexed by the candidate), `CPlan.code?` and `CPlan.claimRequirement` copied from
  `Plan.code?`/`Plan.claimRequirement` (Plan.lean:344,367), and `CPlan.check` calling
  `Assurance.check`. Its guarantee is the analogue of `Plan.check_evidence` (499), restated and
  re-proved over `CPlan`; the accuracy theorem `CPlan.toRust?_meets_of_proof` takes the proof as
  a hypothesis. **Prediction:** S1 needs a copy of about 40 lines of Plan's generation code,
  because `Plan`, `Lowering` and `Plan.check` are indexed by `Realization`; a product S1 is
  therefore a change in main's lane, which this study reports and does not make. The number of
  copied lines is a reported measure.
- **S2 (provenance of metric values).** Three metrics of `Quality.Metric`
  (`maxErrorProven`, `maxErrorObserved`, `maxErrorEstimated`, all `lowerIsBetter`), and
  constructors that fix where each value comes from: `provenValue (r : Realization …) :
  Metric × Nat := (maxErrorProven, errorBound r.accuracy)` (only from a proof);
  `observedValue (v : Nat) : Metric × Nat` paired with an `Ask` at level `tested` on the claim
  that records the observation; `estimatedValue` paired with nothing (no level can be asked of
  it). A selection that bounds `maxErrorProven` cannot be met by an observed value, by
  construction. Touches: nothing in product (`Select.Example.maxError` is read, not changed; its
  docstring "A proved bound" is a finding to report).

## 2. Worked examples

Subjects. The product binds a claim's subject to the printed text of generated code only inside
`Plan.check`. In B, C, D and S2 the subject is the string `subject site text` (Plan.lean:165)
with `text` a fixed string naming the implementation, as `Select.Example.code` does; this binding
is weaker than Plan's and is the condition stated in P4. S1 uses the printed text, as Plan does.

| # | Product code reused | Research fixture built | Research data |
|---|---|---|---|
| E1 exact u32, proof | `Examples.scale`, `split`, `split_realizes`, `needFull`, `planFull`, `claims`, `Plan.toRust?_meets`, `scale_plan_nonvacuous` | `split.toCandidate`, an `Adopted` at `proven` with `proof := fun _ => split_realizes`; C: `Realization.toLink split`; D: `toD split` | none; claim copied from `Examples.claims` entry `scale.split.realizes` (range `[0, 4294967295]`) re-keyed to the research subject |
| E2 f32 approx, exhaustive finite check, no general proof | `Evidentc.Backend.F32.key`, `ulpDist`, `Relation.accepts (.boundedUlps 1)` (Capability.lean:93–131) | model `third x := key (bits (x / 3))` and impl `mulThird x := bits (x * c)` with `c` the binary32 nearest `1/3`, on Lean core `Float32` (`Float32.ofBits`/`toBits`, `/`, `*`); interface `BitVec 32` in, key out; domain the binade `[1, 2)` (2^23 patterns); `Accuracy.within 1` on keys | a `tested` claim whose numbers are written from the record of a compiled run (`lake exe measure e2`) over all 2^23 inputs, carrying the assumption name `env:float32-extern-matches-model`. No Lean proof of the statement is attempted. Why tested and not proven: the run executes the `extern` C implementation of `Float32`, not Lean's logical model, so it is evidence about the host, not a theorem |
| E3 range tiers | `Examples.fixed`, `fixed_realizes` (`[0, 65536)`, within 2), `fixedImpl` | C: one `Impl` for `fixedImpl`, three links: `[0, 65535]` proven (proof `fixed_realizes`), `[65536, 93623]` tested, `[93624, 2^32−1]` no claim (unknown); B: two candidates sharing `fixedImpl` | the tested claim over `[65536, 93623]` from a compiled run of `measure e3` (count, mismatches against `within 2`, max error recorded). The product `x·45875` does not wrap up to `x = 93623` (`93623·45875 = 4 294 955 125 < 2^32 = 4 294 967 296 < 93624·45875`, computed by Python while writing this file; the inventory's "`x < 93623`" is off by one); whether `within 2` holds on the whole tier is the run's result, predicted yes [hyp]. The tier could also be proven; the fixture records it as tested on purpose, and the report says so. A `refuted` claim over the single input `93624` (first wrapping input), its counterexample checked by `decide` on that input |
| E4 environment assumption | — | the E2 candidate; asks with `allowed = []` and with `allowed = ["env:float32-extern-matches-model"]` | the E2 claim |
| E5 several realizations, requirement changes choice | `Examples.direct/split/fixed`, `needFull`, `needSmall`, `needApprox`; `Select.Example.{direct,split,fixed}`, `accuracyFirst`, `fewestDivisionsFirst`, `selectWith` | B/C/D embeddings of the three; adoption per need; a tested-only variant `fixedTested` (same impl, only a tested claim) adopted under `tested`, refused under `proven` | claims copied from `Examples.claims`, re-keyed |
| E6 proven vs observed vs estimated error | `fixed`, `fixed_realizes` (bound 2 on `[0, 65536)`) | S2 values for `fixedImpl`: `provenValue fixed = (maxErrorProven, 2)`; `observedValue v` with `v` the maximum from `measure e6` over all 65536 inputs; `estimatedValue 1` (a written estimate, no evidence); `selectWith` with hard bounds `maxErrorProven ≤ 1` (predicted: excluded) vs `maxErrorObserved ≤ 1` with the tested ask (predicted: admitted iff the measured maximum is ≤ 1) | the observed maximum (from the run), the estimate (written, labelled estimate) |

Fixtures are neutral (`scale`, `third`); no downstream project is named. Compiled runs write a
JSON record under `research/realization-evidence/records/`; the claims' numbers are copied from
it and a `#guard` compares the claim's evidence text with the record's numbers where Lean can read
them (otherwise stated as unchecked).

## 3. Properties, statements and predictions

Common context: `cs : List Assurance.Claim`, an ask `a` (or links), the requirement `q :=
a.toReq`. "All designs" means B, C, D (and S1 where applicable); A is noted separately. Each
property gets one theorem per design, instantiated through the design's own record (for B:
`Adopted`; C: `Assured`; D: its record), plus the shared form on `adopts` below.

| P | Lean statement (shared form) | Prediction |
|---|---|---|
| **P1** proven asked ⇒ tested alone not adopted | `theorem P1 (hl : a.level = .proven) (h : ∀ d ∈ cs, q.toRequirement.Reads d → d.status ≠ .proven) : adopts cs [a] = false` | **holds** for B, C, D, S1 (from `SatisfiedAllowing`: `proven ≤ s → s = proven`). A: holds by type. Condition: none beyond `Level` |
| **P2** allowing tested does not ignore refutations | `theorem P2 (hc : d ∈ cs) (hr : q.toRequirement.Refutes d) : adopts cs [a] = false` (any level, since `Level` excludes `refuted`) | **holds**, from `not_satisfiedWith_of_refutes`. Minimal condition: the refutation has the ask's claim id and subject and is not `elsewhere` (Domain.disjoint) — a refutation recorded under another subject or a provably disjoint range does not block (predicted `#guard`), which is the intended reading |
| **P3** missing evidence cannot make adoption weaker — conditions explicit | with an inventory: `theorem P3 (hsub : cs'.Sublist cs) (hinv : ∀ r ∈ asks.map Ask.toReq, cs.countP r.toRequirement.reads = inv r.claim r.subject) (h : checkAllowingComplete inv cs' (asks.map Ask.toReq) = []) : checkAllowingComplete inv cs (asks.map Ask.toReq) = []`, i.e. product `checkAllowingComplete_of_sublist` (4462) reused; without one: `theorem P3_limit : ∃ cs cs' a, cs'.Sublist cs ∧ adopts cs [a] = false ∧ adopts cs' [a] = true` with `a.level = .tested` | **holds** only under a matching inventory; **fails** without (counterexample: `[x refuted, x tested]` → `[x tested]`, the tested analogue of `satisfied_of_refutation_deleted`, 3094). The condition (inventory matching per id and subject, and the inventory's own integrity, open in the product) is stated in the theorem |
| **P4** evidence of another implementation not reused | `theorem P4 (h : ∀ d ∈ cs, d.id = a.claim → d.subject ≠ some a.subject) : adopts cs [a] = false` | **holds relative to the subject**. **Fails relative to the implementation term**: predicted counterexample `impostorB` — two candidates with different `impl` (`directImpl`, `splitImpl`) and the same subject string; evidence for one adopts the other. Minimal condition: the subject is injective on the implementations in play (S1: printed text of generated code, as Plan; still trusts the printer, INV §1.2). C does not remove this: `Impl.subject` is written |
| **P5** other range / environment not usable unconditionally | range: `theorem P5r (h : ∀ d ∈ cs, q.toRequirement.Reads d → ∀ E, d.domain = some E → a.range.sub E = false) : adopts cs [a] = false` (from `not_satisfiedWith_of_no_claim_over`, 2161); environment: `theorem P5e (hc : d ∈ cs) (hid : Reads d) (he : e ∈ d.carried) (hna : e ∉ a.allowed) (hone : ∀ d' ∈ cs, Supports d' → d.sameRange d' = true) : adopts cs [a] = false` | range: **holds**. Environment: **holds with `hone`** (product `not_satisfiedAllowing_of_not_allowed`, 4256). Predicted counterexample to the unconditional form: a second claim with the same id over another range that carries no environment name supports the ask. Further limit: a claim that does not name its environment is usable in every environment (environment is only what the issuer writes; INV I6) |
| **P6** disallowed assumptions unusable | as P5e for any assumption name, and `not_satisfiedAllowing_of_assumed` (4353) for an `assumed` claim | **holds with `hone`**; same counterexample without it |
| **P7** existing strict Realization's properties preserved | B: `ofCandidate_toCandidate : (r.toCandidate.withProof r.realizes) = r := rfl`; `fit_iff : Fit need r ↔ CFit need r.toCandidate`; `adopted_meets` equal to `Fit.meets`. C: `toLink_holds : (accuracyProperty …).holds (r.toImpl) ↔ Realizes …` by `Iff.rfl`. D: `ofD (toD r) = r := rfl`, `toD (ofD d) = d := rfl`. Product: diff empty, all product theorems unchanged | **holds** for B, C, D (as research types beside the product); D's product migration cost is the count of section 1 D |
| **P8** decision changes on adding/removing evidence explainable | `theorem P8 : adopts cs [a] = true ↔ a.toReq.toRequirement.refusals a.allowed cs = []` (from `refusals_eq_nil_iff`), and for E3/E6 a `#guard` table: for each single addition or removal of a claim, the verdict and the refusal list (`noClaim`, `noCover`, `level s`, `assumptions ns`, `illFormedRange`) | **holds**; every change of verdict is accompanied by a change of the refusal list. Predicted gap: a refutation shows as `level .refuted` (no dedicated constructor) — reported as is |
| **P9** unproven property cannot be used as proven | `theorem P9_no_promotion : ¬ (∀ cs (c : Candidate …) (a : Ask), adopts cs [a] = true → a.level = .tested → c.Statement)` by the counterexample `falseCandidate` (`fixedImpl` stated `.exact` on all words, with a tested claim: adopted, and `¬ Statement` by `decide` on one input); and `Adopted.proof` makes `proven` uninhabitable without a proof (structure checked) | **holds**: no function from tested adoption to `Statement` is sound. Same for C (`Assured`, `holds`) and D (`Warrant .evidence = Unit`) |

Invariants of INV §5:

| I | Statement / check | Prediction |
|---|---|---|
| I1 refutation never outweighed | = P2, also with a proven claim over the same range present | holds |
| I2 removal monotone only under inventory | = P3 | holds with inventory, counterexample without |
| I3 weaker record over the same range decides | `[proven R, tested R]` asked `proven` → not adopted (`not_serves_of_not_good`, 1969); `#guard` and theorem | holds |
| I4 completeness is a named premise | P3's statement has `hinv` as a hypothesis; adoption without inventory is named `adopts` (no completeness) and the complete one `adoptsComplete` | holds (by naming; integrity of the inventory not addressed) |
| I5 no wildcard allowance | `allowed` is a list of exact names; mutant M5 | holds |
| I6 allowed ≠ holds | `theorem I6 : ∃ cs a, adopts cs [a] = true ∧ ∀ d ∈ cs, d.id ≠ envName` (adopted while no record of the environment exists) | **counterexample holds**, reported as a stated limit inherited from the product |
| I7 conditional guarantee not emitted as unconditional | `Adopted`/`Assured` keep `ask.allowed` and `level`; `Adopted.evidence` states `∀ n ∈ d.carried, n ∈ ask.allowed`; no function forgets `allowed` into a `Realization` | holds (structure checked) |
| I8 one judgement | grep: in non-mutant research files no `Status.ble`, `≤` on `Status`, or match on `Status` constructors outside proofs; every decision is `adopts`; `adopts_nil_iff_check : (∀ a ∈ asks, a.allowed = []) → (adopts cs asks = true ↔ Assurance.check cs (asks.map (·.toReq.toRequirement)) = .met)` | holds; count reported |
| I9 unknown record does not ground an assumption | not addressed by `checkAllowing` (Draft strict check, INV §1.8, not merged) | not covered; reported as such, no claim made |

Negative controls (`Mutants.lean`): each mutant replaces `adopts` (or a record) and the named
property, instantiated with the mutant, is refuted by a concrete witness checked by `decide` or
`#guard`, while it holds for the prototype.

| M | Mutation | Caught by | Predicted |
|---|---|---|---|
| M1 | level ignored: every ask is checked at `tested` | P1 (tested claim adopted for a proven ask) | caught |
| M2 | refuted claims filtered out before the check | P2, I1 (`[tested R, refuted R]`) | caught |
| M3 | evidence keyed without implementation identity: subjects erased from claims and asks | P4 (split's claim adopts fixed) | caught |
| M4 | range dropped: `domain := none` on asks and claims | P5r (E3 tested tier adopts `[65536, 2^32)`) | caught |
| M5 | allowlist bypass: `allowed := ` every name carried by `cs` | P5e, P6, I5 (E4 adopted with `allowed = []`) | caught |
| M6 | tested promoted to `Realizes`: a hypothesis `promote : adopts cs [a] = true → c.Statement` | P9: `promote` with `falseCandidate` gives `False` (theorem `M6_inconsistent`) | caught |
| M7 | B′: `Adopted` without `proof`, a proven claim alone suffices | P9/P7: a forged `proven` claim adopts `falseCandidate` at `proven` while `¬ Statement` | caught |
| M8 | complete check with the count ignored | P3 (deleting the refutation turns refused into adopted under the "complete" check) | caught |
| H | `NegAxiom.lean` proves a promotion with `sorry` | `check-axioms.py` reports `sorryAx` and fails | caught |

## 4. Accuracy semantics

Fields a contract must make explicit (registered; built as a research `Contract` record in
`Accuracy.lean`, with `Holds` implemented only where stated):

1. **Reference**: the true value of the model (`trueValue`), a rounded reference with its
   rounding (`rounded rne`), or another implementation's output.
2. **Distance**: absolute (`|v − t| ≤ ε`), relative (`|v − t| ≤ ε·|t|`), steps between
   representable values by an order key (`F32.ulpDist`), ULP with its unit — of the result, of
   the true value, or of a specification — and its definition at a binade boundary, or bitwise
   equality (`Relation.exact`) / up to NaN (`upToNaN`).
3. **Special values**: NaN, `±0`, `±∞` (in particular whether `+∞` is one step from the largest
   finite value, `boundedUlps_maxFinite_inf`), and the domain restriction (finite only?).
4. **Input encoding of a range**: order key vs unsigned bits (`Plan.Within` reads unsigned
   `toNat`, INV §6).

Today's `Accuracy` fixes only: reference = the Nat-valued model, distance = absolute on Nat
(INV §0.2). For an f32 interface the model is therefore a rounded reference by construction.

Predicted counterexamples, "within k steps of the rounded reference" ≠ "within k ULP of the true
value", at two levels:

- **[exh] toy format, kernel `decide`.** Positive values with 3 significant bits and exponents
  0..3: `{1..7} ∪ {8,10,12,14} ∪ {16,20,24,28}`; true values on the grid `t ∈ {j/4 : 0 ≤ j <
  128}`; rounding to nearest, ties to even; `ulp(t)` = the spacing of the binade containing `t`
  (spacing at `t = 8` is 2). Statements checked exhaustively over all (t, v) pairs, `k ∈ {1, 4}`:
  - steps ⊄ ULP-of-true: `t = 31/4`, `round t = 8`, `v = 10` is 1 step from 8 and `9/4` ULP of
    `t` (`ulp(t) = 1`) — predicted to exist for `k = 1`;
  - ULP-of-true ⊄ steps: `t = 8`, `v = 6`: `|v − t| = 2 = 1·ulp(8)` but 2 steps from 8;
  - within one binade the worst case is `k + 1/2` ULP of `t` (the "4.5 steps" case for `k = 4`),
    predicted as the exact maximum over pairs not crossing a binade; across a boundary it reaches
    about `2k + 1/2`.
- **[exh over a stated list] f32 points, product `F32.ulpDist`.** `t = 1 − 2^-25`
  (`round t = 1.0 = 0x3F800000`), observed `0x3F800004` (`1 + 4·2^-23`): `ulpDist = 4`, so
  `boundedUlps 4` accepts, while `|v − t| / ulp(t) = (2^-21 + 2^-25)/2^-24 = 8.5` with
  `ulp(t) = 2^-24`. Checked in scaled integers (units of `2^-25`). Raw bit difference vs key: for
  `0x80000001` (`−min subnormal`) and `0x00000001` the raw difference is `2^31`, `ulpDist` is 2;
  `+0`/`−0` raw `2^31`, key 0; `boundedUlps` rejects NaN where `exact` accepts equal NaN bits
  (`exact_nan_not_boundedUlps`, 721).

Prediction: none of B, C, D distinguishes these by itself, because the accuracy is the product
`Accuracy` (absolute on a Nat model). What they add is that the property is a separate typed
object (C's `Property.holds`) into which a contract with fields 1–4 can be placed; the study will
show one such property (key steps against a rounded reference, E2) and state the true-value form
as not built (needs a real or rational semantics of binary32, which the product lacks).

## 5. Refutation conditions and measures

Main hypothesis H0: *B or C separates realization from evidence without weakening any existing
proven path and without a second implementation of the assurance judgement.*

H0 is **refuted** for a design if any of these is observed for it:

- R1: a product file differs from `e810e5f` (the run is then invalid, not a result).
- R2: the design's adoption cannot be written as a call of `checkAllowing`/`check`, or one of
  the examples needs a research definition that decides a level itself (I8 grep non-zero
  outside mutants).
- R3: P7 fails: some property of a strict `Realization` (its `Fit.meets` conclusion, its
  round trip) is not recovered through the embedding, or asking `proven` in the design is
  satisfiable without a `Realizes` proof (B′ behaviour without `proof`).
- R4: P1, P2, P5, P6 or P9 fails for the design in a way the product's own check does not
  already have (a counterexample that `Assurance.check` with the same claims and requirement
  would reject). A failure that the product check has as well (P3 without inventory, P4 by
  subject, I6, I9) is a stated limit, not a refutation, and is reported with its condition.
- R5: one of E1–E6 cannot be expressed in the design without changing product code.

H0 is supported only if neither B nor C meets R1–R5. If only one does, the report says which.
Predicted: B and C both supported; C is the one that expresses E3 and E6 without duplicating the
implementation into several candidates (in B, E3 needs two candidates sharing `fixedImpl`,
which P4's subject condition must then treat as the same implementation); D supported in
research but with the product migration cost of section 1; S1 needs ~40 copied lines of main's
lane; S2 is the smallest product-relevant change for E6.

Measures reported per design and example:

- lines a user writes (non-blank, non-comment lines of the example declarations, excluding the
  shared prototype), per design × E1–E6;
- prototype size per design;
- product declarations touched (expected 0 for every design in research; for D and S1 the
  count a product version would touch, by grep [code]);
- theorems: number proved per design, the property each instantiates, and `#print axioms` for
  each, checked by `check-axioms.py check --count N` (allowed: `propext`, `Classical.choice`,
  `Quot.sound`; none needing `Lean.ofReduceBool`); `grep -n sorry` count (0 outside `NegAxiom`);
- for E2/E3/E6 runs: input count, mismatches, maximum error, host and toolchain, the command
  and the record file;
- every prediction above marked held / failed in the result, with the deviation explained;
  predictions are not edited after this commit.

What this study will not establish: the integrity of a claim inventory or of a claim's evidence
(product limits, INV §1.5); the semantic agreement of IR and printed code (Plan's printer
trust); a real-valued semantics of binary32; the strict assumption check of the Draft.
