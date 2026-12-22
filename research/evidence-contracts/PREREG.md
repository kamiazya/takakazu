# Evidence contracts: pre-registration (P0: claim identification and tied error values)

- Written: **2026-12-22T08:16Z** (UTC), before any Lean file of this study exists and before any
  build. Every statement below is a plan or a prediction; nothing here has been checked by Lean.
- Base: product `main` at `fee578ce` (`fee578cefa04ec2d875954e787448a3b29d0167f`), worktree on
  branch `research/evidence-contracts`. Previous study: branch `research/realization-evidence`,
  head `8884eb3`, package `research/realization-evidence/` (cited as "RE §n" for its README).
- Labels used in the results: **[proof]** Lean theorem, axioms printed; **[exh]** exhaustive over
  a stated finite set (by the kernel, or by a compiled run, said which); **[meas]** measured or
  sampled run; **[eval]** `#guard`/`#eval`; **[code]** reading; **[hyp]** design hypothesis.
  "Structure checked" (elaborates), "compiled" and "executed" are kept apart. Product = merged
  `main`; research = this directory.
- Scope: §3 of the task (P10: claim identification schemes A–D, the seven misuse controls,
  stronger-to-weaker reuse) and §2 (S2: every error value tied to its contract; the direct /
  bound-0 regression control; the subject of a valued candidate tied to its implementation).
  The B versus C′ comparison (P1), the status/method axes (P1) and the S1 connection (P2) are
  out of scope here; the layer below is built so that P1 can reuse it unchanged.

## 0. Pinning and reuse

**Product drift between the previous base and this one** [code: git]:

- `git diff --stat e810e5f fee578ce -- std Evidentc` is empty.
- The same diff over `Evidentc.lean lakefile.toml lake-manifest.json lean-toolchain scripts
  experiments` is empty.
- The whole-repository diff `e810e5f..fee578ce` is one commit (`fee578ce`, #861) touching only
  `docs/architecture.md` (+90 lines). `merge-base(8884eb3, fee578ce) = e810e5f`.
- So every product declaration the previous package reads is unchanged at `fee578ce`. This is a
  statement about files, not a re-check: the copied files are rebuilt against `fee578ce` in
  phase 2 (check C1 below).

**Package.** `research/evidence-contracts/` becomes a Lake package `evidence-contracts` requiring
`evidentc` by `path = "../.."` (same depth as the previous package), toolchain
`leanprover/lean4:v4.36.0`, no mathlib. Two libraries:

- `RealizationEvidence`: the files below copied **byte for byte** from `8884eb3`, so their
  imports stay valid. They are not edited. Check C2: the sha256 of each copy equals that of
  `git show 8884eb3:research/realization-evidence/RealizationEvidence/<f>.lean`.
- `EvidenceContracts`: the new modules of this study.

| copied file (`RealizationEvidence/`) | git blob at 8884eb3 | why it is needed |
|---|---|---|
| `Common.lean` | `c5a3051f077a` | `Ask`, `adopts` (= `Assurance.checkAllowing`), `rangeOf`, `adopts_one` |
| `DesignB.lean` | `5b6680525567` | B: `CandidateRealization`, `CFit`, `Adopted` (the second base) |
| `DesignC2.lean` | `7270d52411e0` | C′: `Impl'`, `Contract'`, `Link'`, `Assured'` (the first base) |
| `DesignC.lean`, `DesignD.lean` | `3c5939c12794`, `034de99f7091` | imported by `Fixtures.lean` only; not used otherwise |
| `F32.lean` | `fed2e2effb43` | imported by `Accuracy.lean`; E2 fixtures for the reference control |
| `Accuracy.lean` | `b8e11b16dc35` | `Reference`, `UlpUnit`, `Specials`, `Encoding`; `steps_not_ulp`, `ulp_not_steps` (distinct error definitions do not imply each other) |
| `Fixtures.lean` | `278c1c09d1bb` | `cl`, `ask`, `maxWord`, `fixedSubject` etc., `needFullApprox`, `needT2`, bounds, `fixedB`, `c1`–`c3` |
| `Small.lean` | `db85b4f97186` | the old S2 `Valued` (baseline for the two regression controls) |
| `Properties.lean` | `f9a53d4f3eff` | `P10_limit`, `contractId` (scheme B as previously built, "B-prev") |

Not copied: `Examples*.lean`, `Mutants.lean`, `PerDesign.lean`, `Main.lean`, the records and the
`measure` executable. The two values this study takes from them are restated as data with their
source: the observed maximum error of `fixedImpl` on `[0, 65535]` is 1 (RE `Records.e6MaxError`,
[meas] in the previous study, compiled run on its host; not re-run here), and `bound` (one hard
bound and one objective) is redefined locally in four lines.

## 1. Contracts, as data and as meaning

All new declarations are in namespace `EvidenceContracts`. Shapes below are the plan; field
names may change, meaning may not (a change of meaning is a deviation, §9).

```lean
/-- The implementation a piece of evidence is about. Built from `Impl'` (C′) or from
`CandidateRealization` (B) by an adapter; the core never sees either. -/
structure Handle (I : Interface α) where
  subject : String
  run : I.ρ → I.σ

/-- What "error" means: against which reference, by which distance. Reuses the inductives of
`Accuracy.lean`. -/
inductive DistanceKind | absolute | steps | ulp (u : UlpUnit) | bitwise | bitwiseUpToNaN
  deriving DecidableEq
structure ErrorDef where
  reference : Reference          -- trueValue | roundedReference | otherImplementation s
  distance : DistanceKind
  specials : Specials
  inputEncoding : Encoding
  deriving DecidableEq
/-- The product's own error definition: the model's value (`trueValue` = the value of `m`),
absolute distance on the numbers `readOut` gives. -/
def ErrorDef.model : ErrorDef := ⟨.trueValue, .absolute, .finiteOnly, .unsignedBits⟩

/-- A mathematical contract about one implementation under one calling convention. -/
structure EContract (m : α → Nat) (I : Interface α) where
  handle : Handle I                        -- implementation
  conv : Convention I                      -- calling convention (product `Convention`)
  convName : String                        -- a label for records only; never compared by C/D
  errorDef : ErrorDef                      -- error definition (reference + distance)
  accuracy : Accuracy                      -- accuracy kind and tolerance (product `Accuracy`)
  params : List String                     -- argument names of the range
  range : List Assurance.Interval          -- input range, one interval per argument word
  env : List String                        -- required environment / assumption names

/-- What the contract states (only for the product's error definition; other definitions are
data, and no proof-kind evidence can be built for them). -/
def EContract.Holds (c : EContract m I) : Prop :=
  c.errorDef = .model ∧
  ∀ x, Within c.range (c.conv.args x) → c.accuracy.Holds (m (I.readIn x)) (I.readOut (c.handle.run x))

/-- The decidable part: everything except the two function-valued fields. -/
structure Key where
  subject : String; convName : String; errorDef : ErrorDef; accuracy : Accuracy
  params : List String; range : List Assurance.Interval; env : List String
  deriving DecidableEq
def EContract.key (c : EContract m I) : Key := ...
```

**Contract equality** (`EContract.Same c d`, a `Prop`): `c.handle = d.handle` (subject **and**
`run`), `c.conv = d.conv` (the functions, not the label), `c.errorDef = d.errorDef`,
`c.accuracy = d.accuracy`, `c.params = d.params`, the ranges have the same points
(`intervalsSub` both ways), and `c.env`, `d.env` are equal as sets.

**Implication between contracts**, provided `e` towards required `r` (`Serves e r`, a `Prop`):

| coordinate | condition | direction |
|---|---|---|
| implementation | `e.handle = r.handle` (a proof; functions are not decidable) | equal |
| convention | `e.conv = r.conv` (a proof) | equal |
| error definition | `e.errorDef = r.errorDef` (decidable) | equal: different definitions do not imply each other (`steps_not_ulp`, `ulp_not_steps` [proof, toy format]) |
| accuracy | `e.accuracy.implies r.accuracy = true` (product `Accuracy.implies`) | stronger provided ⇒ weaker required |
| range | `intervalsSub r.range e.range = true` and `e.params = r.params` | the **required** range lies **inside** the provided one: evidence over a larger range serves a use over a smaller range, never the converse |
| environment | `e.env ⊆ r.env` (decidable; `r.env` is what the use allows) | evidence needing fewer assumptions serves a use that allows more |

`servesKey : Key → Key → Bool` is the decidable part (rows 3–6), and
`Serves e r := e.handle = r.handle ∧ e.conv = r.conv ∧ servesKey e.key r.key = true`.

**Identifiers are caches, never equality.** No definition or theorem of C or D concludes
`Same`, `Serves` or `Holds` from an equality of strings. In particular `Key` omits `run` and
`conv`, so no function of `Key` (and so no identifier) can determine them: two contracts with
equal keys can differ in implementation or convention (control KID, §4).

## 2. The four claim identification schemes, as Lean shapes

Evidence in every scheme ends in a product `Assurance.Claim`, and every scheme's level judgement
is the product's `adopts` (`Assurance.checkAllowing`), unchanged. What differs is how a
requirement finds the claim and what is checked besides.

**A. Free string (current product, and B/C′ as built).** The ask's claim id is the text the
realization's author wrote (`Realization.claim`, `CandidateRealization.claim`, `Contract'.claim`).

```lean
def askA (claimId : String) (r : EContract m I) (lv : Level) : Ask :=
  { claim := claimId, subject := r.handle.subject, range := rangeOf r.params r.range,
    level := lv, allowed := r.env }
def admitA (cs : List Assurance.Claim) (claimId) (r) (lv) : Bool := adopts cs [askA claimId r lv]
```

**B. Claim id derived from a normalised contract.** The id is computed from the key, both for the
requirement and (by the issuer) for the claim; adoption is still `adopts`.

```lean
def cid : Key → String                    -- a normalised serialisation of every Key field
def askB (r : EContract m I) (lv) : Ask := { askA (cid r.key) r lv with }
def admitB (cs) (r) (lv) : Bool := adopts cs [askB r lv]
```

Two variants are built: **B-prev**, the previous `contractId model accuracy domainTag`
(`Properties.lean`), and **B-full**, `cid` over every `Key` field. `cid` is written two ways:
`cidNaive` (fields joined by `/`) and `cidPrefixed` (each field length-prefixed). Injectivity of
`cidPrefixed` is not claimed [hyp]; only its use is compared.

**C. Contract held structurally; correspondence checked.**

```lean
inductive Kind | proof | exhaustiveRun | sampledRun | estimate  deriving DecidableEq
structure Evid (m : α → Nat) (I : Interface α) where
  contract : EContract m I
  kind : Kind
  claim : Assurance.Claim
  subject_eq : claim.subject = some contract.handle.subject
  domain_eq  : claim.domain = some (rangeOf contract.params contract.range)
  env_eq     : claim.assumptions = contract.env
  proven_kind : claim.status = .proven → kind = .proof
  sound      : kind = .proof → contract.Holds
def askFor (e : Evid m I) (r : EContract m I) (lv : Level) : Ask :=
  { askA e.claim.id r lv with }        -- the id only pairs the ask with e's own claim
structure Admit (evs : List (Evid m I)) (r : EContract m I) (lv : Level) : Prop where
  e : Evid m I                      -- (as an existential: ∃ e ∈ evs, ...)
  mem : e ∈ evs
  serves : Serves e r
  support : adopts [e.claim] [askFor e r lv] = true                  -- e itself supports
  noRefutation : adopts (evs.map (·.claim)) [askFor e r lv] = true    -- product precedence over all claims
```

The second product call keeps the product's refutation precedence over every claim at hand; the
first makes the supporting claim `e`'s own, so a different claim under the same id cannot be the
one that supports. The field invariants fix the previous study's D6 (ids and ranges not field
invariants of the records).

**D. C plus a stable identifier for external records and caches.**

```lean
structure EvidD (m I) extends Evid m I where
  id_eq : claim.id = cid contract.key
def hit (evs : List (EvidD m I)) (r : EContract m I) := evs.filter (·.claim.id == cid r.key)
def AdmitD (evs) (r) (lv) : Prop := Admit (evs.map (·.toEvid)) r lv
```

`hit` is the fast path for an exact repeat of a requirement; `AdmitD` is defined without it, so
admission is the same judgement as C, and stronger-to-weaker reuse (whose ids differ) goes
through the structural scan. Theorem to prove: `hit evs r ⊆ evs` and nothing else about `hit`.

**On both bases.** Adapters only compute the required `EContract`; the core above does not import
`DesignB` or `DesignC2`.

- C′: `reqOfLink (impl : Impl' need.interface) conv convName params (b : Bounds need conv) allowed
  : EContract m need.interface := ⟨⟨impl.subject, impl.run⟩, conv, convName, .model,
  need.accuracy, params, b.intervals, allowed⟩`, and `AssuredE evs need conv impl` with one or
  more `LinkE` (params, bounds, level, allowed, `Admit evs (reqOfLink ...) level`).
- B: `reqOfCandidate (c : CandidateRealization Site m need.interface) ...` with the same body from
  `c.subject`, `c.impl`, and `AdoptedE` with `CFit` kept.
- The required accuracy is the **need's**, not the realization's stated one, which is what lets
  stronger evidence serve.
- No field of `Impl'`, `Contract'`, `Link'`, `CandidateRealization` or `Adopted` changes; the
  free `Contract'.claim` / `CandidateRealization.claim` is read only by scheme A.

## 3. S2 redesign: every error value tied

The previous `Valued` (`Small.lean`) has a free `subject`, proven values without a range, and
observed values whose tie to `impl` is only the subject string (RE §11, §12; re-review R2-S1 and
residual (a)). The redesign makes an error value **a piece of C evidence whose tolerance is the
value**, so the six ties are the fields of `EContract` plus `Kind`:

```lean
structure Valued2 (m : α → Nat) (I : Interface α) where
  name : String
  handle : Handle I                 -- target implementation
  conv : Convention I
  evidence : List (Evid m I)        -- each value: contract (error def, range, env) + kind
  tied : ∀ e ∈ evidence, e.contract.handle = handle ∧ e.contract.conv = conv
def Valued2.subject (v) : String := v.handle.subject      -- derived, not a field
structure Use where                 -- what a selection's use asks
  errorDef : ErrorDef; params : List String; range : List Assurance.Interval; env : List String
def metricOf : Kind → Quality.Metric   -- proof ↦ maxErrorProven', exhaustiveRun ↦ maxErrorObserved,
                                       -- sampledRun, estimate ↦ maxErrorEstimated
def Valued2.served (v) (u : Use) : List (Evid m I)        -- servesKey against u (accuracy row omitted)
def Valued2.toCandidate (v) (u : Use) : Selection.Candidate   -- per metric, the minimum tolerance
                                       -- over served evidence of that metric (one entry: no ambiguity)
def Valued2.profile (v) (u : Use) : Assurance.Profile    -- per served exhaustiveRun value:
                                       -- {claim := e.claim.id, required := .tested,
                                       --  subject := v.subject, domain := rangeOf u.params u.range}
```

| tie the task requires | where it is held |
|---|---|
| target implementation | `Valued2.handle`, and `tied` (a proof, functions included) |
| mathematical contract | `e.contract` (`EContract`) |
| input range | `e.contract.range`; a value is used only for a use whose range lies inside it |
| error definition | `e.contract.errorDef`; a value is used only for a use with the same definition |
| required environment and assumptions | `e.contract.env` = `e.claim.assumptions`; used only if inside `u.env` |
| evidence kind | `e.kind`, which picks the metric; `proven` status only with `kind = .proof` and `sound` |

Sampled values are never reported as observed maxima (a sampled maximum is a lower bound on the
true maximum, not an upper one). The full separation of status, method and scope is P1 and is
not attempted here; `Kind` is a tag on the evidence, not a new `Status`.

## 4. Controls

Each control is a witness pair (evidence, requirement) plus, for C/D, a **mutant** of `Serves`
(or of `Valued2.served`) that drops exactly one condition. The control must make the property
false under the mutant (stated as a theorem: real check refuses ∧ mutant admits). The fixtures
are the product's `scale`, `fixedImpl`, `splitImpl`, `directImpl`, `wordConvention`, with level
`tested` unless said.

| id | misuse | witness | property it must falsify (under its mutant) |
|---|---|---|---|
| K1 | within 2 evidence reused for exact | `fixedImpl`, `within 2`, `[0, 65535]` → required `exact`, same range | EC1: admitted ⇒ `e.accuracy.implies r.accuracy` |
| K2 | within 4 evidence reused for within 1 | `fixedImpl`, `within 4`, `[0, 65535]` → required `within 1` | EC1 (a second tolerance pair; note: `within 1` is in fact true there by the measured max 1, so K2 tests the logic, not the truth) |
| K3 | error against a different reference | `fixedImpl`, `within 2`, reference `otherImplementation directSubject` (a differential test against `direct`) → required `ErrorDef.model` | EC2: admitted ⇒ `e.errorDef = r.errorDef` |
| K4 | different input range | `fixedImpl` evidence on `[0, 65535]` → required `[0, 93623]` | EC3: admitted ⇒ required range inside provided |
| K5a | different implementation, different subject | `split` evidence → `fixedImpl` requirement | EC4: admitted ⇒ `e.handle = r.handle` |
| K5b | different implementation, **same subject string** | evidence of handle `⟨fixedSubject, fixedImpl⟩` → requirement of `⟨fixedSubject, splitImpl⟩` (they differ at input 10: 6 vs 7, as `M18_caught` at 93624) | EC4 |
| K6 | different calling convention | evidence under `flipConvention` (`args x = [~~~x]`, research) on `[0, 65535]` → requirement under `wordConvention`, same numbers; variant K6b labels the flip convention `"word"` | EC5: admitted ⇒ `e.conv = r.conv` |
| K7 | non-permitted environment | evidence with `env = [envFloat32]` → requirement allowing only `[toolCompiled]` | EC6: admitted ⇒ `e.env ⊆ r.env` |
| K8 | direct / bound 0 (regression) | old `Valued` `directV` (`impl := directImpl`, `proven := [⟨direct, rfl⟩]`) for a full-word use; new `Valued2` with `direct`'s proof-kind evidence on its honest range `[0, 613566756]` (`7a < 2^32 ⇔ a ≤ 613566756`) | S2-2: every `maxErrorProven n` value bounds the error by `n` on the **use's** range |
| K9 | subject ↔ implementation | (a) an existing `Evid` of `fixedImpl` listed in a `Valued2` whose handle is `⟨fixedSubject, splitImpl⟩`; (b) a fresh `Evid` for that handle wrapping `fixed`'s tested product claim | S2-4: every value of `v` is about `v.handle.run` |
| KID | identifier cache | two `EvidD` records with equal `cid` (keys equal, `run` differs, as K5b) | D-id: `AdmitD` never follows from `cid` equality |
| KCOL | naive serialisation collision | two keys whose `cidNaive` agree (a `/` inside a subject string shifts a field) | B: "equal id ⇒ equal contract" |

**Allowed reuse (stronger to weaker), each must be admitted when the implication is checked:**

| id | provided | required | why it is allowed |
|---|---|---|---|
| R1 | `split`, `exact`, every word, proof kind (from the product `split` realization) | `within 2`, every word | `Accuracy.implies .exact (.within 2) = true` |
| R2 | `fixedImpl`, `within 1`, `[0, 65535]`, exhaustive run (value 1, RE record) | `within 4`, `[0, 65535]` | `implies (.within 1) (.within 4) = true` |
| R3 | `fixedImpl`, `within 2`, `[0, 93623]` (proof kind, `fixedWide_realizes`) | `within 2`, `[65536, 93623]` | the required range lies inside the provided one. The converse direction is K4 and must be refused |
| R4 | `fixedImpl`, `env = []` | allowed `[envFloat32]` | `[] ⊆ [envFloat32]` |
| R5 | one handle `fixedImpl` with two pieces of evidence: proof on `[0, 65535]`, tested on `[65536, 93623]` | the two tiers T1, T2 of E3, each served by a different one; refuted claim `c3` at 93624 still blocks a use that includes it | one implementation, several pieces of evidence; product precedence kept |

## 5. Properties and predictions

Core properties (C and D; each is a theorem over every `Admit`, not over the fixtures):

- **EC1–EC6**: `Admit evs r lv → ∃ e ∈ evs,` (the corresponding row of §1). [proof] predicted,
  trivially from `Serves`; non-vacuity comes from K1–K7 under their mutants.
- **EC7 `serves_sound`**: `Serves e r → e.contract.Holds → r.Holds`. [proof] predicted, using
  `Accuracy.implies_sound` and an `intervalsSub` soundness lemma. Its range mutant has a
  semantic counterexample: `direct`'s exact evidence on `[0, 613566756]` "serves" a full-word
  requirement, with `e.Holds` and `¬ r.Holds` (at `maxWord`: 429496728 against 3006477106).
- **EC8 proven path**: `Admit evs r .proven → r.Holds` (status `proven` ⇒ `kind = .proof` ⇒ `sound`
  ⇒ EC7), and on C′/B: `LinkE`/`AdoptedE` at `proven` gives the need's accuracy on every input of
  `need.space` (via `Bounds.inside`), the conclusion of `Fit.meets`. Plus `evidOfRealization`:
  every product `Realization` whose domain covers the bounds becomes proof-kind evidence by a term,
  and `Link'.meets_of_proven`, `Adopted.meets_of_proven`, every product theorem stay unchanged.
- **EC9 stronger-to-weaker**: R1–R5 admitted [proof by `decide` on the Bool parts, `rfl` on handles].
- **D-id**: `hit evs r ⊆ evs`; KID: `cid e.key = cid r.key ∧ ¬ Serves e r` [proof].
- **S2-1 tie**: every `(μ, n) ∈ (v.toCandidate u).values` has `e ∈ v.evidence` served for `u` with
  `metricOf e.kind = μ` and `n = errorBound e.contract.accuracy` [proof].
- **S2-2 proven sound over the use**: if `(maxErrorProven', n) ∈ (v.toCandidate u).values` and
  `u.errorDef = .model`, then `∀ x, Within u.range (v.conv.args x) → (.within n).Holds (m (readIn x))
  (readOut (v.handle.run x))` [proof].
- **S2-3 observed needs a covering claim**: an observed value for `u` is backed in
  `v.profile u` by a requirement over `u`'s range; with the claim over a smaller range the product
  check is `unmet` [proof by `decide +kernel`], as `observed_full_refused`.
- **S2-4 subject ↔ impl**: `v.subject = v.handle.subject` by definition, and every
  `e ∈ v.evidence` has `e.contract.handle.run = v.handle.run` [proof].

**Predictions per scheme** (✓ = misuse refused or reuse admitted, as wanted; ✗ = counterexample):

| | A | B-prev | B-full (naive or prefixed id) | C | D |
|---|---|---|---|---|---|
| K1 within 2 → exact | ✗ (as `P10_limit`) | ✓ | ✓ | ✓ | ✓ |
| K2 within 4 → within 1 | ✗ | ✓ | ✓ | ✓ | ✓ |
| K3 other reference | ✗ | ✗ (no reference in its id) | ✓ | ✓ | ✓ |
| K4 other range | ✓ (product domain) | ✓ | ✓ | ✓ | ✓ |
| K5a other impl, other subject | ✓ (product subject) | ✓ | ✓ | ✓ | ✓ |
| K5b other impl, same subject | ✗ | ✗ | ✗ (no function in an id) | ✓ | ✓ |
| K6 other convention | ✗ | ✗ | ✓ by label; K6b ✗ | ✓ | ✓ |
| K7 other environment | ✓ (product assumptions) | ✓ | ✓ | ✓ | ✓ |
| KCOL | n/a | n/a | naive ✗ (collision exists) | n/a (no id) | ✓ (collision harmless) |
| KID | n/a | n/a | n/a | n/a | ✓ |
| R1–R4 stronger → weaker | ✓ only with one shared free id, i.e. for the same reason K1 is ✗ | ✗ R1, R2 (ids differ); R3, R4 ✓ | ✗ R1–R4 (ids differ) | ✓ | ✓ (through the scan, not `hit`) |
| R5 several pieces of evidence | ✓ | ✓ | ✓ | ✓ | ✓ |

S2 predictions:

- K8: old `Valued` `directV` is still admitted under `bound maxErrorProven' 0` for a full-word use
  (the regression counterexample reproduces) [eval]. Under `Valued2`, proof-kind evidence of
  `directImpl` over `[0, maxWord]` cannot be built (its `Holds` is false at `maxWord`) [proof];
  with the honest range, the full-word use gets `.missing maxErrorProven'` and the use on
  `[0, 613566756]` is admitted with value 0 [proof or eval].
- K9a: not expressible (`tied` fails: `fixedImpl ≠ splitImpl`) [proof]. K9b: **predicted not
  caught** by C, D or `Valued2`: a product claim is text, and a fresh `Evid` may pair any claim
  whose subject string matches with any handle carrying that subject. This is the residual
  record-integrity limit (RE §12: the integrity of a claim's evidence text). It is reported as a
  limit, not hidden. A variant handle whose subject is computed from code
  (`subject site text` with a frontend model that agrees with `run`) would reduce K9b to the
  injectivity of the printer, which is trusted, not proved [hyp]; it is built only if it needs no
  change to `Plan`/`Lowering` (optional, P0-opt).

**Predicted redundancy (reported, not hidden).** Because of the field invariants `subject_eq`,
`domain_eq`, `env_eq`, the product calls in `Admit` already refuse K4, K5a and K7. So at the
level of `Admit`, the mutants dropping the subject part of `handle`, the range row or the
environment row are predicted **not** falsified by those controls. The range row is still needed
by EC7 (its semantic counterexample above); the environment row is predicted vacuous at both
levels, and will be reported as redundant with the product check.

## 6. Vacuity rule

A property is **non-vacuous** only if at least one control in §4 is admitted by the mutant that
drops the property's condition and refused by the real check, both as theorems. A property for
which no control does this is reported as **vacuous** (or "redundant with the product check"), in
its row of the results table, with the mutant that was tried. A denser witness may be added before
the run only; one added after a vacuous result is reported as post hoc.

## 7. Refutation conditions

- **H1 (C and D are safe and permissive).** Refuted if C or D admits any of K1–K7, K5b, KID, or
  refuses any of R1–R5, or if any of EC1–EC5 is vacuous at the `Serves` level.
- **H2 (A fails as predicted).** Refuted, as a prediction, if A refuses any of K1, K2, K3, K5b, K6
  or admits K4, K5a, K7. Each mismatch is reported.
- **H3 (B is sound but incomplete, and its id cannot see functions).** Refuted if B-full admits
  K1–K3, or refuses K5b, or admits any of R1–R4; or if no `cidNaive` collision exists.
- **H4 (S2 ties).** Refuted if `Valued2` admits a proven value outside the evidence's range (K8),
  if S2-1, S2-2 or S2-4 cannot be proved, or if K9a is expressible.
- **H5 (one layer, two bases).** Refuted if the core needs an import of `DesignB` or `DesignC2`,
  or if either adapter needs an edit of a copied file. Predicted size: at most 6 declarations per
  adapter.
- **Invalidating conditions (the run is then invalid, not a result):** a product file differs from
  `fee578ce`; a copied file differs from its `8884eb3` blob; any `sorry` (outside a negative control
  of the axiom check, if one is copied), `native_decide`, `bv_decide`, or a declared `axiom`; any
  theorem whose axioms go beyond `propext`, `Classical.choice`, `Quot.sound`.

## 8. Measures

Reported per scheme and per base, never as counts alone:

1. **Guarantee strength**: which controls are refused, which properties are [proof], which hold
   only under a hypothesis (printer injectivity, `cid` injectivity, record integrity), and
   which conclusions the proven path gives (EC7, EC8).
2. **Permissiveness**: R1–R5, and which ones need a proof the user writes (handle and convention
   equalities, by `rfl` when the terms are the same).
3. **Extensibility**: the change scope when (a) a new realization is added (files and
   declarations a user touches: a handle, its evidence, one `LinkE`/`AdoptedE`), (b) a new error
   definition is added (constructors and the places that must change: predicted `ErrorDef` only,
   with `Holds` staying `False`-like for it until a semantics is written), (c) a new scheme field
   (e.g. a new environment axis).
4. **Clarity of meaning**: per field, whether it has one meaning, and whether any identifier is
   read as a contract (C/D: predicted none).
5. **User lines**: the lines a user writes for E1 (split, proven), E3 (three tiers of `fixedImpl`)
   and E6 (S2 values of `fixedImpl`), per scheme on C′ and on B.
6. **Declarations**: added per module, with none changed in the copied files or the product.

## 9. Outside the study

- No product code: nothing under `std/`, `Evidentc/`, `Evidentc.lean`, `scripts/`, `docs/`,
  `experiments/`, the root Lake files. No change to Draft PRs or to main's or helper's lanes
  (`Plan`, `Select`, `Offer`, assurance policy; representation, `Convention`, IR, `Lowering`).
- No change to any existing theorem or definition, including the copied research files.
- No new `axiom`, no `sorry`, no `native_decide` or `bv_decide`.
- No new `Status` kind; `Kind` is research data. No relative error, no sampled-evidence semantics.
- Deviations from this plan are recorded in the results with a D-number and labelled post hoc.
