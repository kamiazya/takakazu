# Realization and assurance: amendment 1 to the pre-registration

- Written: **2026-12-22T00:27Z** (UTC). Amends `PREREG.md` as committed in `b18f6df`
  (2026-12-22T00:17:58Z), which stays unchanged. Where this file and `PREREG.md` differ, this
  file governs.
- Still phase 1: no prototype file exists yet, and no build or run has been made. Every number
  below is a **prediction**. Numbers taken from the independent review were computed by the
  reviewer outside the repository, with Python and numpy on the host's C float. They are
  recorded here as predictions, not as evidence.
- Answers the independent review of `b18f6df` (verdict "proceed after amendments"). Its
  findings are B1–B2 (blocking), S1–S12 (should-fix) and nits, and its amendments are A1–A12.
  Every finding is answered in section 1. Sections 2–8 hold the amended statements.

## 1. Responses to the findings

| Finding | Response | Where |
|---|---|---|
| B1 range and subject not bound (B, C, D); R4 against bare `check` | **accept** | §2 (A1) |
| B2 never-conflate categories unmapped; E2 merges exhaustive and environment | **accept** | §3 (A2), §4 |
| S1 "product lacks rational binary32 semantics" is false; E2 oracle depends on the host | **accept**; the PREREG §4 sentence is withdrawn. `Binary32.units` (Binary32.lean:149), `roundMag`/`ofRat` (274/283), `mulWith`/`divWith` (333/340) give exact RNE semantics in rationals scaled by `2^-149` | §4 (A3), §6 |
| S2 P9/M6 vacuous (candidate unrelated to the ask) | **accept** | §5 P9, M6 (A4) |
| S3 M3 witness uses different claim ids | **accept** | §5 M3 (A5) |
| S4 M4 witness masked by E3's refutation | **accept** | §5 M4 (A5) |
| S5 no control for P7, P8, I3, I6, I7; no vacuity rule | **accept** | §5 (A6) |
| S6 P8 tautological | **accept**; P8 is re-registered as expected refusal lists | §5 P8 (A7) |
| S7 reach unfair (B/C adoption only, D counted with Plan) | **accept** | §7 (A8) |
| S8 tested claim not tied to the contract it supports | **accept**; new property P10 | §5 P10 (A9) |
| S9 no E2 outcome predictions; `within` on keys vs `boundedUlps` at NaN | **accept** | §4 (A10) |
| S10 missing E3/E6/S2 predictions; S2 "by construction" not enforced | **accept** | §4, §5 (A11) |
| S11 toy grid, ties and "about 2k + 1/2" under-specified | **accept** | §6 (A12) |
| S12 no decision rules for recommendation, migration, principles | **accept** | §7, §8 (A8) |
| Nit: f32 point is a tie; ULP definition; tie-free point | **accept** | §6 |
| Nit: relative error has no example | **accept as "not built"**: the field is registered (§6), with no example and no counterexample, and the report says so | §6 |
| Nit: I8 grep must allow `Level` in proof obligations | **accept**: the grep counts only decisions on `Status` (`Status.ble`, `≤`/`<` on `Status`, `match` on `Status` constructors) in `def`/`instance` bodies outside `Mutants.lean`. Matches on `Level` and anything inside a theorem's proof are not counted | §5 I8 |
| Nit: `#guard` cannot read JSON | **accept**: `lake exe measure` writes `records/<run>.json` and a generated `RealizationEvidence/Records.lean` (Lean `def`s of the counts). The library does not import that module; `Examples/Check.lean` imports it, and its `#guard`s compare the claims' evidence numbers with it. Numbers in prose alone are marked unchecked | §4 |
| Nit: E3 tested tier provable by `omega` | **accept**: kept as a deliberate fixture choice and stated in the report; a proven variant of the tier is also built (E3′) so that the proven/tested difference is visible on the same range | §4 |
| Nit: `Float32.ofBits` collapses NaN payloads in the logical model, C keeps them | **accept**: recorded in the wording of the environment assumption (§3). Irrelevant on `[1, 2)` | §3 |
| Nit: `Candidate` clashes with `Selection.Candidate` | **accept**: B's type is renamed `CandidateRealization` (namespace `RealizationEvidence`) | §2 |
| Nit: Plan and Select are in `Evidentc/Realization/` | **accept** (path correction only) | — |

No finding is rejected.

## 2. A1: binding range and subject (B1), amended R4

The range and the subject of every ask are no longer written freely. They are computed the way
`Plan.claimRequirement` computes them (Plan.lean:367–372).

- **Range.** Every design's record carries a product `Convention need.interface`, a parameter
  list `params : List String` with `params.length` equal to the arity, and a product
  `Bounds need conv` (Plan.lean:293, indexed by the need and the convention only, so it is reused
  unchanged). The ask's range is computed as `⟨params.zip b.intervals⟩`, as `Lowering.range`
  (Plan.lean:314) computes it. `Ask` loses its free `range` field: `Ask.ofBounds params b`. The
  `inside` proof of `Bounds` is the binding to `need.space`.
- **Encoding caveat.** `Plan.Within` reads argument words as unsigned `toNat`. For the f32
  fixtures the inputs are the positive binade `[1, 2)`, where unsigned order and `F32.key` order
  agree. This holds only for that fixture and is stated in the report.
- **Subject.**
  - B: `CandidateRealization` gains a field `subject : String`.
  - C: `Impl.subject` stays, and every link's subject is `l.impl.subject` by construction
    (`Link.ask`).
  - D: `RealizationD` gains `subject`.
  - The ask's subject is that field. It is not an argument.
- **Proven links cover the need.**
  - B: `CFit.covers : ∀ a, need.space a → c.domain a` is kept.
  - C: `Property` gains an explicit `domain : α → Prop` (with `holds` stated over it), and
    `Link` gains a `need` index and `covers : ∀ a, need.space a → l.property.domain a`.
  - D: as B.
- **New mutant M9 (range unbound):** the record with a free range in place of `Bounds`.
  - Witness: E3's claims and `needFull`; the ask's range is `[65536, 93623]`.
  - Prediction: the mutant builds an `Adopted` at `tested` for `needFull`; the prototype cannot,
    since `bound_range` shows that any `Adopted cs needFull` asks a range that covers
    `[0, 2^32 − 1]`, and no claim covers it (refusals `[noCover, level .refuted]`, §5 P8).
  - Caught.
- **New property P5n (evidence bound to the need):** `theorem P5n (x : Adopted cs need) :
  ∀ i : need.interface.ρ, need.space (need.interface.readIn i) → Within x.bounds.intervals
  (x.conv.args i)`, which is `x.bounds.inside`. Also: `¬ ∃ x : Adopted cs_E3 needFull,
  x.ask.level = .tested`. Predicted: holds.
- **R4 amended.** A failure counts as a refutation of H0 for a design unless the **product path
  `Plan.check`**, given the same claims and the requirement `Plan.claimRequirement` would compute,
  fails the same way. Comparison with bare `Assurance.check` no longer excuses a failure.
  - For a design at the reach of adoption only, the comparison is with `Plan.claimRequirement`'s
    binding: range from `Bounds`, subject per implementation.
  - The limits that still count as inherited are P3 without an inventory, P4 when two
    implementations share one subject string, I6 and I9. These are failures `Plan.check` has too.

## 3. A2: the six never-conflate categories, per design

Categories of the task:

- (1) mathematical proof of accuracy;
- (2) results on a finite input set;
- (3) sampling tests;
- (4) assumptions about external implementations and environments;
- (5) correspondence of implementation and mathematical model;
- (6) semantic agreement of IR and implementation.

| Category | A (product) | B | C | D | S1 | S2 |
|---|---|---|---|---|---|---|
| (1) proof | `Realization.realizes` (type), plus a `proven` claim on the printed text | `Adopted.proof` (a `Realizes` proof, required at `proven`) | `Assured.proof` per link (`Property.holds`) | `Warrant .proof` | the proof as a hypothesis of `CPlan.toRust?_meets_of_proof` | `provenValue` only from a `Realization` |
| (2) finite set, exhaustive | not represented (only a `tested` status with free-text `scope`) | as A, plus a distinct claim id (below) | as B | as B | as B | `observedValue` with its ask |
| (3) sampling | same status as (2): `tested` | distinct claim id | distinct claim id | distinct claim id | distinct claim id | same metric as (2) unless a fourth metric is added (not planned) |
| (4) external / environment | assumption names (`Claim.assumptions`) and `allowed` (`checkAllowing`); plain `Plan.check` allows none | the same, via `Ask.allowed` | the same, per link | the same | as A | — |
| (5) impl ↔ model | `Realizes` (proof) | `Statement` (proposition), proved or not | `Property.holds` | `Warrant` | as B | — |
| (6) IR ↔ impl | `Lowering.agrees` (proof); the printer is trusted, not proven | **not represented** (no lowering) | **not represented** | not represented in the research copy | `CLowering.agrees` (proof); printer trusted | — |

**How (2) and (3) are kept apart.** The product has none of this. No design changes `Status`
(`proven | tested | assumed | unknown | refuted`, Assurance.lean:552), so exhaustive and
sampled results have the same status. The prototype separates them by **claim id**, with no new
judgement:

- the property `k` has one claim id per evidence kind: `k ++ "/exhaustive"` for a run over every
  input of the range, and `k ++ "/sampled"` for a sample;
- an ask names the kind it accepts;
- an ask that accepts either is two asks, of which `adopts` needs one. That needs a
  disjunction, which `checkAllowing` does not have, so it is two calls joined by `||` at the
  caller and reported as such.

**Predicted limit (registered):** at the `Status` level no design distinguishes exhaustive from
sampled. The claim-id convention distinguishes them only as far as the issuer writes the id
truthfully; nothing checks that a run labelled `/exhaustive` covered the range. The same holds
for `scope` text.

**Compiled evaluation is not a proof.** A run of a compiled Lean program trusts the Lean
compiler and runtime, the trust that `Lean.ofReduceBool` names and that evident refuses. So a
claim from a compiled run, even exhaustive and even of a pure Lean definition, is `tested`, and
carries the assumption name `tool:lean-compiled-evaluation`. A kernel evaluation (`decide`) over
a stated finite set is a theorem, `proven`, over that set only.

**E2 split** (replaces PREREG E2; E4 is restated on E2b):

- **E2a: Lean model, no host float.**
  - Implementation: `mulThird x := Binary32.mul x c` with `c = 0x3EAAAAAB`, the binary32
    nearest `1/3`.
  - Reference, independent of the implementation's operation: `third x := Binary32.ofRat false
    (Binary32.units x) 3`, the RNE value of `units(x)/3` (exact rational).
  - Cross-check: `third x = Binary32.div x three` on every input (the review's suggested
    `divWith rne`).
  - Model and readings: `third` read through `F32.key` on `UInt32` (`BitVec.toNat`-converted);
    accuracy `.within 1` on keys.
  - Three pieces of evidence:
    - **E2a-k**, `proven`: a `decide` theorem over the first 256 patterns from `0x3F800000`.
      Its range is exactly that subset. If the kernel does not finish within the default
      heartbeats, the subset is halved until it does, and the size is reported.
    - **E2a-x**, `tested`, id `/exhaustive`: a compiled run over all `2^23` patterns of
      `[1, 2)`, carrying `tool:lean-compiled-evaluation`.
    - no proof over the whole binade.
- **E2b / E4: host extern.**
  - The same two functions on core `Float32` (`*`, `/`, `ofBits`, `toBits`), which compiles to
    the C `extern`s.
  - Compiled run over the same `2^23` inputs. The claim is `tested`, id `/exhaustive`, carrying
    `env:float32-extern-matches-model`.
  - Wording of that assumption: "the host C binary32 multiply and divide on finite non-NaN
    operands return the bits that Lean's `Float32` logical model returns". NaN payloads are
    excluded, since the logical model collapses them (core `Init/Data/Float/Model/Float32.lean`)
    and C keeps them.
  - E4 is E2b asked with `allowed = []` (predicted refused, `[assumptions
    ["env:float32-extern-matches-model"]]`) and with the name allowed (predicted adopted).

## 4. A10, A11: outcome predictions for the examples

**E2 (A10).**

- E2a-x: max `F32.ulpDist(bits(mulThird x), bits(third x))` = **1**. Inputs differing by one
  step: **2 796 202 of 8 388 608** (the review's numpy number on the host, recorded as a
  prediction for the Lean model). Mismatches against `.within 1`: **0**.
- E2a cross-check: `third x = Binary32.div x three` on all inputs (**0** differences).
- E2b: the same three numbers. Bitwise agreement of host and Lean model on all `2^23` inputs,
  for each of the two operations: **0** differences.
- E2a-k: the `decide` theorem holds on the subset.
- E2, true-value measure (built, in integers, §6): with `t = units(x)/3` and `ulp(t)` the binade
  spacing of `t`, `max |units(v) − t| / ulp(t)` over `[1, 2)` is predicted **≤ 5/2**. The
  bound is `1/2` from RNE plus one step of the result, which reaches `2·ulp(t)` where `t` is
  just below `1/2` and `v` above it. It is predicted **> 1** [hyp]. No point value is
  predicted.
- Caveat (registered): `.within 1` on `F32.key` equals `Relation.boundedUlps 1` only away from
  NaN. `0x7F800001` is one key step from `+∞` (`0x7F800000`): `boundedUlps` rejects it, `within`
  on keys accepts it. Neither occurs on `[1, 2)`.

**E3 (A11).**

Claims: one subject `s` and one id `k`, with

- `c1` `proven` over `[0, 65535]`;
- `c2` `tested` over `[65536, 93623]`;
- `c3` `refuted` over `[93624, 93624]`.

Variable `x`. The refusal lists are predicted by reading `Requirement.refusals` and
`claimRefusals` (Assurance.lean:4541, 4523) [code], to be checked by `#guard`:

| Ask range | `proven` | `tested` |
|---|---|---|
| T1 `[0, 65535]` | adopted, `[]` | adopted, `[]` |
| T2 `[65536, 93623]` | `[level .tested]` | adopted, `[]` |
| T3 `[93624, 2^32−1]` | `[noCover, level .refuted]` | `[noCover, level .refuted]` |
| spanning `[0, 93623]` | `[noCover]` | `[noCover]` (no union of ranges, Assurance.lean ~1883) |
| full `[0, 2^32−1]` | `[noCover, level .refuted]` | `[noCover, level .refuted]` |

The refutation `c3` lies inside the "unknown" tier T3. That tier is therefore unknown except at
one refuted point.

E3′ is the same as E3 with `c2` proven by `omega` (bound 93624). Predicted: T2 at `proven` is
adopted.

**E6 (A11).**

- Observed maximum `|scale x − fixedImpl x|` over `[0, 65535]` = **1** (review's number, a
  prediction).
- Selections, each with the hard bound alone and `accuracyFirst`'s objectives:

| Hard bound | Prediction |
|---|---|
| `maxErrorProven ≤ 1` | `fixed` excluded: value 2 |
| `maxErrorObserved ≤ 1` with the tested ask | admitted |
| `maxErrorEstimated ≤ 1` | admitted with no evidence at all, since nothing can be asked of an estimate. A registered finding: an estimate bound is a preference, not an assurance |

**S2 enforcement.**

- Mutant **M12**: a hand-written `(maxErrorProven, 1)` in `Selection.Candidate.values`.
  Predicted **not caught** at product level: `values` is a public `List (Metric × Nat)`
  (Select.lean:475).
- At the research wrapper `Valued`, M12 is predicted **caught**. `Valued` holds `proven :
  List (Σ' r : Realization …, …)`, `observed : List (Nat × Ask)` and `estimated : List Nat`;
  `Valued.toCandidate` computes the values, and no constructor takes a raw `Nat` for
  `maxErrorProven`.
- The wrapper does not stop anyone from writing a `Selection.Candidate` directly; the report
  says so.

## 5. Amended properties and controls (A4–A7, A9)

**P8 (A7)** is re-registered as the E3 table above, plus single-event changes from the base
`[c1, c2, c3]` with the `tested` ask over T2 (prediction [code]):

| Event | Predicted refusals |
|---|---|
| none | `[]` (adopted) |
| remove `c2` | `[noCover]` |
| add `refuted` over `[70000, 70000]`, same id and subject | `[level .refuted]` |
| add `tested` over T2 carrying `env:x`, `allowed = []` | `[assumptions ["env:x"]]` (the weaker record over the same range defeats `c2`) |
| change `c2` to `unknown` | `[level .unknown]` |
| add a claim with the id over the empty interval `[5, 4]` | `[illFormedRange]` |
| replace `c2`'s subject by another | `[noCover]` |

The theorem `P8 : adopts cs [a] = true ↔ refusals … = []` is kept as a lemma. It is no longer
counted as a property check.

**P9 (A4)**, over the records, with a keyed witness:

- `theorem P9B : ¬ ∀ cs (x : Adopted cs needFull), x.ask.level = .tested →
  x.chosen.Statement`.
- The witness `falseCandidate`:
  - `impl := fixedImpl`, `accuracy := .exact`, domain all words;
  - subject `"rust: fixedImpl"`, claim `"scale.fixedExact.realizes/exhaustive"`;
  - one `tested` claim with exactly that id and subject over `[0, 2^32 − 1]`;
  - convention `wordConvention`, bounds those of `needFull`.
- `¬ Statement` by `decide` at `x = 10`: `scale 10 = 7` and `fixedImpl 10 = 458750 >>> 16 = 6`,
  arithmetic done by hand while writing this file.
- The same for C (`Assured`) and D.
- Predicted: holds.

**P10 (A9), new: evidence for one contract is not reused for a stronger contract.**

- Statement (as a counterexample for B as designed): `∃ cs (x : Adopted cs needSmall) (y :
  Adopted cs needSmall), x.chosen.impl = y.chosen.impl ∧ x.chosen.accuracy = .within 2 ∧
  y.chosen.accuracy = .exact ∧ x.ask.level = .tested ∧ y.ask.level = .tested`, with one tested
  claim. Both candidates use `fixed`'s id and subject; only `accuracy` differs.
- Predicted: **the counterexample exists for B, C and D** as written, since a claim id
  "by itself binds nothing" (Realization.lean:125–131).
- Fixing condition: the claim id is computed from the contract, as `contractId model accuracy
  domainTag` (C: `Property.claim := contractId …`; B: `CandidateRealization.claim` replaced by
  that function).
- With it, P10 holds relative to the encoding: different contracts get different ids, as long as
  `contractId` is injective on the contracts in play. Mutant **M16**, a hand-written id, brings
  the counterexample back. Predicted caught.

**Exact witnesses for the controls (A5).** Throughout, subject `s` = `"rust: fixedImpl"`, id `k`
= `"scale.fixed.realizes/exhaustive"` unless stated, and the ranges are computed from `Bounds`.

| M | Witness `cs` and ask | Prototype | Mutant |
|---|---|---|---|
| M1 level ignored | `[tested k s T1]`; ask `proven` T1 | refused `[level .tested]` | adopted |
| M2 refutations filtered | `[tested k s T2, refuted k s T2]`; ask `tested` T2 | refused `[level .refuted]` | adopted |
| M3 identity erased | `[tested "scale.realizes" "rust: directImpl" full]`; ask `"scale.realizes"`, subject `"rust: splitImpl"`, `tested` full (the P4 `impostorB` pair: same id, different subjects) | refused `[noClaim]` | adopted |
| M4 range dropped | E3 without `c3`: `[c1, c2]`; ask `tested` `[65536, 2^32−1]` | refused `[noCover]` | adopted |
| M5 allowlist bypass | `[E2b claim]`; ask `allowed = []` | refused `[assumptions [env]]` | adopted |
| M6 promotion | `promote : ∀ cs (x : Adopted cs needFull), x.ask.level = .tested → x.chosen.Statement`, applied to `falseCandidate`'s record | — | `False` derived (`M6_inconsistent`) |
| M7 B′ (no `proof`) | `[proven "scale.fixedExact.realizes" s full]` (forged) | no `Adopted` at `proven` with `falseCandidate` (`¬ Nonempty {x // x.chosen = falseCandidate ∧ x.ask.level = .proven}`) | built, with `¬ Statement` |
| M8 count ignored | `cs = [refuted k s T2, tested k s T2]`, `cs' = [tested k s T2]`, inventory 2 for `(k, s)` | `cs'` refused (count 1 ≠ 2) | `cs'` adopted while `cs` is refused: P3 fails |
| M9 range unbound | §2 | no `Adopted` for `needFull` | built |
| M10 weaker same-range record dropped (keep the strongest per id, subject and range before the check) | `[proven k s T1, tested k s T1]`; ask `proven` T1 | refused `[level .tested]` (I3) | adopted |
| M11 constant refusal reason (`[.noClaim]` whenever non-empty) | the P8 event table and the E3 table | as the tables | `[noClaim]` on every non-empty row, where no row expects `noClaim`; caught |
| M12 hand-written proven metric | §4 | wrapper: caught; product: not caught | — |
| M13 (P7) embedding forgets a field: `toCandidate` writes `accuracy := .within 0` | `split` | round trip `rfl` | round trip fails: `.exact ≠ .within 0` by `decide` |
| M14 (I6) perturbation | the I6 witness with the environment name removed from `allowed` | I6 witness adopted | refused: the witness depends on the allowance, not on a record |
| M15 (I7) `allowed` forgotten after adoption (replaced by `[]` in the emitted record) | E4 adopted record | `Adopted.evidence` gives `carried ⊆ allowed` | the statement fails for the E4 claim |
| M16 (P10) hand-written claim id | P10 witness | different ids, second record not built | counterexample returns |
| H | `NegAxiom.lean` | `check-axioms.py` reports `sorryAx` and fails | — |

**Vacuity rule (A6).**

- A safety property (P1, P2, P3 with inventory, P4–P7, P5n, P9, P10 with `contractId`, I1, I3,
  I5, I7) that **no mutant falsifies** is reported as **vacuous** ("not power-checked"). Its
  theorem still counts as proved, but not as evidence of the property.
- A limit (P3 without inventory, P4 by subject, I6, I9) is a counterexample. Its control is a
  perturbation that removes it (M14 for I6). A counterexample that no perturbation affects is
  reported as such.
- P8's lemma form is not a property check (§5 P8).

**I8 (amended grep)** as in §1, nit row.

## 6. A12: accuracy semantics, toy format and f32 points

**Toy format (kernel `decide`, exhaustive).**

- Values: `{1, …, 7} ∪ {8, 10, 12, 14} ∪ {16, 20, 24, 28}`.
- Spacing: `1` for `v < 8`, `2` on `[8, 16)`, `4` on `[16, 28]`.
- Significand: `v` below 8, `v/2` on `[8, 16)`, `v/4` on `[16, 28]`. Ties go to the even
  significand: 8 (significand 4) beats 7 at `t = 15/2`; 10 (significand 5) loses to 12
  (significand 6) at `t = 11`.
- True values: `t ∈ {j/4 : 4 ≤ j ≤ 112}`, i.e. `[1, 28]`. There is no value below 1 or above
  28, so the grid stays where rounding is defined.
- `ulp(t)`: the spacing at `t`, with the binade containing `t` (spacing at 8 is 2).
- `k ∈ {1, 4}`.
- Predictions (review's exhaustive check, recorded as predictions):
  - **steps ⊄ ULP-of-true**: `t = 31/4`, `v = 10` (1 step from 8, `9/4` ULP of `t`).
  - **ULP-of-true ⊄ steps**: `t = 8`, `v = 6` (`2 = 1·ulp(8)`, 2 steps).
  - **Maximum over pairs within one binade**: `k + 1/2` (`3/2`, `9/2`).
  - **Maximum over pairs across a boundary**: exactly `2k + 1/2` (`5/2`, `17/2`), attained at
    `t = 15/2`, a tie that rounds to 8.

**f32 points.**

- Definition: for a finite `t` in the normal range, `ulp(t) = 2^(e − 23)` where `2^e ≤ |t| <
  2^(e+1)`, the binade spacing of `t`. For both points below this agrees with Goldberg's,
  Harrison's and Kahan's definitions, since `t` is not a power of two.
- Point 1 (a tie): `t = 1 − 2^-25`, RN by ties-to-even `= 1.0 = 0x3F800000`; `v = 0x3F800004`.
  - `ulpDist = 4`.
  - `|v − t| / ulp(t) = 17/2`, and `= 17/4` in ULP of `v` (or of `1.0`).
- Point 2 (tie-free): `t = 1 − 2^-26`, RN `= 1.0`; same `v`.
  - `ulpDist = 4`.
  - Ratio `33/4` in ULP of `t`.
- Both checked in scaled integers (units of `2^-26`) by `decide`.
- The raw-bit vs key, `±0` and NaN points of PREREG §4 are unchanged.

**Contract fields** (PREREG §4) are unchanged, with two corrections:

- The true-value form **is** buildable from product `Binary32` (S1 of the review): it is built
  for E2 (`t = units(x)/3`) and for the f32 points. A general real semantics is not built.
- **Relative error**: registered as a contract field, **not built**, with no example and no
  counterexample.

## 7. A8: reach, fairness, recommendation rule, migration

**Reach column.** Every design is reported at two reaches:

- (a) **adoption**: an adopted record with P1–P10;
- (b) **code**: a generated function with an accuracy theorem conditional on the evidence
  adopted.

Expected reach:

- A: (b) for proven only.
- B, C, D alone: (a).
- B+S1, C+S1, D+S1: (b).
- S0: (a) without a model.
- S2: a selection only.

Product cost is counted on the same basis for every design at each reach. At (b) the count
includes the declarations of `Plan.lean` that a candidate-indexed variant needs: `Plan`,
`Lowering`, `Lowering.range`, `Plan.code?`, `Plan.claimRequirement`, `Plan.requirements`,
`Plan.check` and their theorems, by grep [code]. The count for B+S1 and C+S1 is made exactly as
it is for D.

**Recommendation rule (registered before the run).**

1. Keep only the designs that R1–R5 do not refute and whose safety properties are not vacuous.
2. Among them choose the one whose product change (declarations added plus changed, counted
   [code]) is smallest and that expresses E1–E6 at reach (b). If none reaches (b) without a
   change to main's lane, recommend the smallest at (a), and report the reach-(b) change as a
   separate proposal for main's lane.
3. Ties are broken by the lines a user writes for E1–E6 (sum), then by the number of product
   theorems whose statement changes.
4. The recommendation is a proposal. Merging it, any change to what an assurance level means,
   and any change to a protected evaluator are the author's decision.

**Migration and API impact (deliverable, registered).** A section of the result lists:

- for each existing `Realization` value (`Examples.direct/split/fixed`, `Negative.*`) and each
  consumer (`Fit`, `Plan`, `Lowering`, Draft `Offer`), what it becomes under the recommended
  design;
- the product theorems that are unchanged, restated or retired. Predicted for B and C: all
  unchanged, additive only.

## 8. Mapping to the design principles (deliverable, registered)

The mapping is made in the result, one row per principle and design: how the design meets it,
which theorem or check shows it, or why it does not. Principles used, as given in the task's
background:

1. Separation of mathematical value, realization, machine representation and public type
   (checked against the never-conflate table of §3, rows (1), (5) and (6), and against
   `Interface`/`Convention`).
2. Several kinds of evidence kept distinct, with allowed and used assumptions both recorded
   (§3 rows (2)–(4); I7, M15; the report states the allowed list and the carried names of the
   adopting claim).
3. Search swappable, results passing one common check (I8: adoption is `checkAllowing` for
   every design; selection through `selectWith`).
4. No implicit relaxation (P1, P2, P5n, P9, P10; R4 against `Plan.check`).

The task names sixteen principles, and only these four are stated in the material available to
this study. The other twelve are not mapped, and the report says so.

## 9. Changes to the planned files

- `DesignB.lean` defines `CandidateRealization`, which has `subject`.
- `Ask` gets its range from `Bounds`.
- C's `Property` gets `domain`, and `Link` gets `covers`.
- New files: `Valued.lean` (S2 wrapper), `Records.lean` (generated) and `Examples/Check.lean`.
- The E2 module is split into `E2a.lean` and `E2b.lean`.
- Mutants M9–M16 are added to `Mutants.lean`.
- The hard constraints of PREREG are unchanged.
