# Evidence contracts: pre-registration (P2: from a tested candidate to generated code)

- Written: **2026-12-22T09:31Z** (UTC), before any Lean file of P2 exists and before any P2 build.
  Every statement below is a plan or a prediction; nothing here has been checked by Lean.
- Base: product `main` at `fee578ce` (`fee578cefa04ec2d875954e787448a3b29d0167f`). Research base: this
  branch at `369d6829` (P0 results, P0 review, P1 pre-registration). [code: git] `git diff --stat
  fee578ce HEAD -- Evidentc std lakefile.toml` is empty at `369d6829`.
- Labels: **[proof]** Lean theorem, axioms printed; **[exh]** exhaustive over a stated finite set;
  **[meas]** measured or sampled run; **[eval]** `#guard`/`#eval` (executed by the Lean interpreter at
  elaboration, not by the kernel); **[code]** reading; **[hyp]** design hypothesis. "Structure checked"
  (elaborates), "compiled" and "executed" are kept apart. Product = merged `main`; research = this
  directory.
- Scope: P2 of the study. It connects P0's design C′ (`LinkE`, the C′ adapter over `Link'`) and P0's S2
  (`ForAsk`, `SelAsk`, `selectFor`) to S1 of the previous study (generation from a candidate without a
  proof), so that a tested candidate reaches generated code. P1 (`p1/`, `PREREG-P1*.md`) is not read
  or changed by P2.

## 0. The four guarantees, kept apart

| id | guarantee | in the product's proven path (`Plan.check`, `Plan.toRust?_meets`) |
|---|---|---|
| **G1** | mathematical accuracy: the implementation meets the need's accuracy on the need's inputs | `Realization.realizes` (a proof field), `Fit`, `Plan.meets` |
| **G2** | implementation ↔ IR: the frontend model, called by the convention, computes the implementation | `Lowering.agrees` (a proof field), with `Lowering.arity` |
| **G3** | IR ↔ generated code: the generated function's syntax tree evaluates to the model's denotation | `Frontend.Model.toRust_eval`, `Model.toWgsl_eval` (over `Model.toProgram_eval`, `Ir.Program.toRust?_eval`, `toWgsl?_eval`) |
| **G4** | measured accuracy evidence: a record that a run (or an estimate) found the stated accuracy | not a guarantee of the product; the product reads a claim's status, subject and range (`Plan.check_evidence`) |

What none of G1–G4 covers, in the product or here: that the printed text means its syntax tree in the
target language (the printer is not proved; the product says so in `Plan.lean`).

**The rule of P2.** A tested route may lack G1 and must say so in its types. It must carry G2 and G3
with the same statements, the same proofs (the same product theorems, by import) and the same checks
as the proven route. G4 is never turned into G1.

## 1. What is imported and what is copied

### 1.1 Imported, used by name (predicted inventory; the results report the actual list)

Product (`Evidentc`, `std`), 43 declarations:

- Plan and lowering (11): `Plan`, `Plan.code?`, `Plan.toWgsl?_meets` and `Plan.toRust?_meets` (statements
  compared, §4 P2-5), `Lowering`, `Convention`, `Bounds`, `Within`, `Code`, `Code.print`, `subject`.
- Refusals and names (3): `Refusal`, `Site`, `Target.validName`.
- Frontend and IR, G3 (9): `Frontend.Model`, `Model.toChecked`, `Model.denote`, `Model.toRust_eval`,
  `Model.toWgsl_eval`, `Ir.Program.toRust?`, `Ir.Program.toWgsl?`, `Rust.U32FnDef.eval`,
  `Wgsl.U32FnDef.eval`.
- Mathematics, G1 (6): `Need`, `Fit`, `Realization`, `Realizes`, `Accuracy.Holds`, `Accuracy.implies_sound`.
- Fixtures of `Examples` (13): `scale`, `fixedImpl`, `splitImpl`, `directImpl`, `fixedModel`, `splitModel`,
  `directModel` (with their `denote_eq`), `fixed`, `fixedLowering`, `fixedWgsl`, `splitRust`,
  `directRust`, `wordConvention` (with `wordInterface`).
- Selection (1): `exclusions` (through `selectFor`).

Research, P0 and the previous study (by import, unchanged), 49 declarations:

- P0 core (11): `Handle`, `EContract`, `Evid`, `Serves`, `ServesM`, `AdmitG`, `Admit`,
  `Admit.holds_of_proven`, `Admit.product`, `not_admit_of_handle`, and `evidOfRealization` for the
  embedding of §4 P2-5.
- P0 C′ adapter (5): `reqOfLink`, `LinkE`, `LinkE.meets_of_proven`, `implFixedC`, `implMixedC`.
- P0 S2 (8): `Valued2`, `SelAsk`, `ForAsk`, `selectFor`, `selectForM`, `ForAsk.tie`,
  `ForAsk.proven_sound`, `bound`.
- P0 fixtures (11): `ct`, `runE`, `proofE`, `wfW`, `hFixed`, `hMixed`, `r5Evs`, `t2Link`, `fixedV2`,
  `directV2`, `askFull`; and P0 control theorems (5), cited, not restated: `K5b_C'`, `K8_ask`,
  `K8_under_mutant`, `R5_C`, `KREF_mut`.
- Previous study (9): `Impl'` (C′), `needT2`, `boundsT2`, `fixedSubject`, `directSubject`,
  `refuted_93624`, and S1's `CPlan`, `CLowering`, `CPlan.code?` for the bridge theorems of §2.4.

### 1.2 Copied (at most 5 declarations, each pinned to its source)

The product's code path is indexed by `Realization` (`Plan`, `Lowering conv r`), so a candidate without a
proof cannot call it. The copies are the least that removes that index, and each has a fidelity check:

| copy | source | change | fidelity check |
|---|---|---|---|
| `genCode site model name` | the body of `Plan.code?` | takes the site and the model, not a `Plan` and a `Lowering` | `genCode_eq_product : Plan.code? p l name = genCode p.chosen.site l.model name` for every `p`, `l`, `name` [proof, by unfolding] |
| `genCode_checked` | the proof of `Plan.code?_checked` | over `genCode` | the product statement is re-derived from it through `genCode_eq_product` [proof] |
| `ImplLowering conv run` | `Lowering conv r` | indexed by the function `run`, not by a `Realization` | `ofProduct : Lowering conv r → ImplLowering conv r.impl` and `toProduct` back, both round trips `rfl` [proof]; the same for S1's `CLowering conv c` and `c.impl` |
| `Code.rust?`, `Code.wgsl?` | the match of `Plan.toRust?`, `Plan.toWgsl?` | over the result of `emit` | none needed beyond their one-line definitions [code] |

No product theorem is re-proved by copying: G3 is `Model.toRust_eval` / `Model.toWgsl_eval`, called.
**Rejected alternative** [hyp]: reuse the product `Lowering` unchanged by building a `Realization` with
an empty domain (its `realizes` is vacuous). It would copy nothing, but it manufactures a `Realization`
term from a tested candidate, which is what P2-2 forbids, and a reader of that term cannot tell it from
a proven one.

### 1.3 New (not copies)

`Computes conv run code` (G2∘G3 as one proposition: for every input `x`, the code's syntax tree returns a
word `w` on `conv.args x` and `conv.read w = run x`); `TRefusal` (the product's `Refusal`, plus
`subjectMismatch` and `paramsMismatch`, plus `excluded` for S2); `emit`; `TPlan`; `SPlan`; their
`check`, `toRust?`, `toWgsl?`; the theorems and fixtures of §4.

## 2. The shape of the connection

### 2.1 One emission step for every route

`emit available site model wantSubject wantParams name : Except (List TRefusal) Code` does, in order:
site available (as the product); `genCode site model name` (the product's generation, `invalidName` and
`notLowerable` as the product); **subject binding** `wantSubject == subject site code.print`; **parameter
binding** `wantParams == model.params`. It takes no level, no evidence and no accuracy, so it cannot
treat a tested route differently from a proven one.

The two bindings stand for what the product's `Plan.claimRequirement` computes: the product puts the
subject `subject site code.print` and the range `Lowering.range` (the model's parameter names) on the
requirement it checks. Here admission happened earlier, against the implementation's subject and the
link's `params`, so `emit` requires those to be the ones of the code it returns.

### 2.2 The C′ route: `TPlan need conv impl evs`

Fields: `link : LinkE need conv impl evs` (P0: the admission `Admit evs (reqOfLink …) link.level` at any
level, `bounds`, `params`, `allowed`); `site : need.sites impl.site = true` (P0's `LinkE` has no site
row; C′'s `Link'` has one, so it is restored here); `lowering : ImplLowering conv impl.run`.
`TPlan.check available p name := emit available impl.site p.lowering.model impl.subject p.link.params name`.

The admission is a proof field, because `Serves` compares functions (P0); `emit` is computed.

### 2.3 The S2 route: `SPlan a q`

Fields: `c : ForAsk m a`; `site : Site`, `site_ok : a.need.sites site = true` (`Valued2` has no site);
`lowering : ImplLowering a.conv c.v.handle.run`. `SPlan.check` first computes `selectFor a q c` and
refuses with `excluded` when it is not `[]`, then calls `emit` with `c.v.handle.subject` and `a.params`.

### 2.4 The proven route and the baselines

- Product: `Plan.check`/`Plan.toWgsl?` unchanged, read only. A research theorem `Plan.code?_computes`
  states G2∘G3 for it through `ImplLowering.ofProduct` and `genCode_eq_product`.
- Embedding: a product `Plan p` with `Lowering l` gives, through P0's `evidOfRealization`, a `TPlan` at
  `proven` whose `emit` returns `Plan.code? p l name` (§4 P2-5).
- S1 of the previous study (`CPlan` over B's `CandidateRealization`) is the baseline: it checks a claim
  id and the code subject with `Assurance.check`, has no admission of a contract, and its accuracy
  theorem takes the statement as a hypothesis. Bridges: `CLowering ↔ ImplLowering`, `CPlan.code? =
  genCode` [proof]. CPlan is not extended.

### 2.5 Which guarantee each route carries, and how it is checked

| route | G1 | G2 | G3 | G4 |
|---|---|---|---|---|
| product `Plan` | by type: `Realization.realizes`, `Fit` [proof] | `Lowering.agrees` [proof field] | `Model.to*_eval` [proof] | the claim at the request's level, `Assurance.check` on code subject and range [proof of the check's meaning; claim truth assumed] |
| `TPlan`, `link.level = proven` | `LinkE.meets_of_proven` (P0 EC8 via `Evid.sound`) [proof] | `ImplLowering.agrees` [proof field] | the same product theorems [proof] | `Admit` at proven reads proof-kind evidence only |
| `TPlan`, `link.level = tested` | **none**; no theorem concludes accuracy (P2-2) | as above, same statement | as above, same statement | `Admit` at tested: `Serves` + the product's `Requirement.serves` + `adopts` (P0 scheme C), tied to the code by the bindings [proof of the tie; the record's truth is the issuer's] |
| `SPlan` | only from a `maxErrorProven'` value: `ForAsk.proven_sound` [proof] | as above | as above | `maxErrorObserved`/`maxErrorEstimated` values tied by `ForAsk.tie`; exhaustive claims checked at tested by the profile [proof of the tie] |
| S1 `CPlan` (baseline) | only given `Statement` as a hypothesis | `CLowering.agrees` | same product theorems | claim id + code subject via `Assurance.check` |

**Difference from the product's proven path, explicitly.** (1) The product cannot express a plan without
G1; `TPlan`/`SPlan` can, and only a `proven` level or a proven value yields G1. (2) The product puts the
evidence check after generation, on the generated text; here admission is before generation, on the
implementation's contract, and `emit` binds its subject and parameters to the generated code afterwards.
(3) The product's `Request.further` is not carried (out of scope, §8). (4) G2 and G3 are the same fields
and theorems in both. (5) The product's `Plan.check` is not called by the tested route, and nothing in
the product changes.

## 3. Fixtures (predicted; all research, all word-sized `scale`)

- **T2 tested** (`pT2`): P0's `t2Link` (`fixedImpl`, need T2 `[65536, 93623]` within 2 at WGSL, `r5Evs`,
  level tested), `fixedLowering` through `ofProduct`. Predicted: `toWgsl? [.wgsl] pT2 "scale"` returns
  `fixedWgsl` [eval].
- **T1 proven** (`pT1`): the same implementation and lowering, need T1 `[0, 65535]`, level proven, `r5Evs`
  (P0 R5_C). Predicted: the same text as `pT2` [eval], and the same `emit` arguments but the parameters
  [proof, rfl].
- **T3 false tested** (`pT3`): need T3 `[65536, 93624]` within 2, one tested exhaustive record `kT3` of
  `ct hFixed (.within 2) 65536 93624` and no refutation. The record is false (`refuted_93624`): an issuer
  error, which a tested record allows.
- **S2 positive** (`sT1`): P0's `fixedV2` (proof within 2, exhaustive maximum 1, estimate) for an ask over
  T1 at WGSL. **S2 false** (`sT3`): a `Valued2` of `fixedImpl` with `kT3` only, selected under `bound
  maxErrorObserved 2`.
- **Regression** (`sK8`): P0's `directV2` (direct, proven bound 0 on `[0, 613566756]`) for `askFull`
  (every word, exact); required by the task as a standing negative control.
- **Mismatches**: `implMixedC` (fixed's subject, split's function); `directModel` against `fixedImpl`; the
  name `"scale2"` (valid, different text); a link over the parameter `y` (`ct` with `["y"]`, new
  evidence).

## 4. Properties, predictions, and one mutant each

Each property is stated as theorems over all plans where it can be, with fixtures for non-vacuity.

**P2-1. G2 and G3 are the same on every route.** `emit_computes`: `emit … = .ok code` and an
`ImplLowering conv run` with that model give `Computes conv run code`. Every route's `*_computes`
theorem (`TPlan`, `SPlan`, product `Plan` via `ofProduct`, S1 `CPlan` via its bridge) is proved by
applying it, with hypotheses only the lowering and the emission result: no level, evidence or accuracy.
*Prediction:* [proof]; [code] `#print` of each proof term shows `emit_computes`. *Mutant M1:*
`ImplLoweringM` without `agrees`, so `directModel` can be attached to a plan for `fixedImpl` whose
evidence subject is `directSubject` (a mixed handle, rust site). *Predicted:* the mutant plan emits
[eval] and `¬ Computes wordConvention fixedImpl code` at `x = 93624` (`directImpl` gives 65536,
`fixedImpl` 0) [proof]; under the real type, `¬ ∃ l : ImplLowering wordConvention fixedImpl, l.model =
directModel` [proof].

**P2-1b. The check does not read the level.** `TPlan.check_def` (rfl): the check is `emit` of the
implementation, the lowering and the link's parameters. *Prediction:* `pT1` and `pT2` with the same name
give the same result up to the parameter and bound fields [proof]. *Mutant M1b:* `emitM` that skips both
bindings when the level is `tested`. *Predicted:* `pT2` under `"scale2"` emits under `emitM` and is
refused under `emit` [eval].

**P2-2. A tested plan never yields G1, a `Realization` or a product `Plan`.** *Predictions:* `pT3` exists
(admission by `decide +kernel`, structure checked) and emits under `"scale"` [eval];
`¬ Realizes scale BitVec.toNat BitVec.toNat needT3.space (.within 2) fixedImpl` [proof];
`¬ ∃ q : Plan scale needT3, q.chosen.impl = fixedImpl` [proof, by `Plan.meets` and `refuted_93624`];
the same for `sT3` [eval + proof]. Every theorem of P2 that concludes accuracy has `link.level =
.proven` or a `maxErrorProven'` value among its hypotheses [code: the statement list in the results].
*Mutant M2:* admission with the product's status conjuncts switched off, `AdmitG Serves false false`.
*Predicted:* `AdmitG Serves false false [kT3] rT3 .proven ∧ ¬ rT3.Holds`, while `¬ Admit [kT3] rT3 .proven`
[proof]: without them a tested record would pass as proof.

**P2-3. Replacing the implementation after the evidence breaks admission.** *Predictions:* no
`TPlan needT2 wordConvention implMixedC r5Evs` exists, at any level (P0 `K5b_C'`) [proof]; the old
lowering is not one of the new function: `¬ ∃ l : ImplLowering wordConvention splitImpl, l.model =
fixedModel` [proof]; a `Valued2` with handle `hMixed` lists no evidence of `hFixed` (`Valued2.tied`)
[proof]. *Mutant M3:* subject-only admission, `AdmitG (ServesM .handle) true true`. *Predicted:* it
admits `implMixedC` on `r5Evs` [proof]. *Predicted redundancy:* end to end, the mutant TPlan for
`implMixedC` with `splitModel`'s lowering is still refused by `emit`'s subject binding
(`subjectMismatch`: split's WGSL text is not `fixedWgsl`) [eval]. If so, it is reported as two
independent guards, and P2-3 is discriminating at admission only.

**P2-4. A mismatched IR or text is refused even when the accuracy is tested.** *Predictions:* (a) as
P2-1's real-type result, for `directModel` and `splitModel` against `fixedImpl` [proof]; (b) `pT2` and
`pT1` under `"scale2"` are both refused with `subjectMismatch` [eval]; (c) a link over `y` (admitted,
structure checked) is refused with `paramsMismatch` because `fixedModel.params = ["x"]` [proof if the
kernel reduces `fixedModel.params`, else eval]. *Mutant M4:* `emit` without the subject binding.
*Predicted:* (b) emits under M4 [eval].

**P2-5. The proven path is preserved and embeds.** *Predictions:* `genCode_eq_product`, the `Lowering`
round trips [proof, rfl]; `TPlan.toWgsl?_meets_of_proven` has the conclusion of `Plan.toWgsl?_meets`,
with `impl.run` for `p.chosen.impl`, from `LinkE.meets_of_proven` and P2-1 [proof]; the embedding of the
product's `planApprox`/`fixedLowering` (or the T1 plan) gives a proven `TPlan` whose `emit` returns
`Plan.code?`'s code [proof] and the same text as the product's `Plan.toWgsl?` [eval]; check C1 holds.
*Mutant M5:* `genCodeM` that ignores the site (always Rust). *Predicted:* `genCode_eq_product` fails for
it on the WGSL plan: the two results differ [eval], and the theorem's statement is refuted for it
[proof by computing the constructor of the result, else eval].

**P2-6. G4 is about the emitted code, its convention, bounds and parameters.** `TPlan.check_evidence`:
a returned code gives `e ∈ evs` with `Serves e.contract (reqOfLink …)`, `e.claim.subject = some
(subject site code.print)`, `e.contract.conv = conv`, `e.contract.params = lowering.model.params`,
`intervalsSub link.bounds.intervals e.contract.range`, the level reached by `e.claim.status`, and
`e.contract.handle.run = impl.run`; with P2-1, on every input of the need, the code's result read by the
convention equals the function the record is about [proof]. `SPlan.check_evidence`: the same for every
value, from `ForAsk.tie` [proof]. *Mutant M6:* `emit` without the parameter binding. *Predicted:* the
`y` link of P2-4(c) emits under M6, so the record's range would name a variable the function does not
have [eval].

**P2-7. The S2 route reaches code, and the regression stays refused.** *Predictions:* `sT1` emits
`fixedWgsl` [eval]; `SPlan.check` returning code implies `selectFor a q c = []` [proof]; the G1 of
`SPlan` follows only from a `maxErrorProven'` value (`ForAsk.proven_sound`) [proof]; `sK8` under `bound
maxErrorProven' 0` is refused with `excluded` [proof, from `K8_ask`]. *Mutant M7:* `SPlanM` with
`selectForM`. *Predicted:* `sK8` reaches code under M7 [eval; `K8_under_mutant` proof].

**P2-8. One implementation, several pieces of evidence, one code.** *Predictions:* `pT1` (proven) and
`pT2` (tested) emit the same text [eval]; T3 over `r5Evs` is not admitted (P0 `R5_C`, the refutation at
93624) [proof]. *Mutant M8:* P0's `KREF_mut` shape (product check off), which admits T3 [proof].

## 5. Vacuity rule

- A property counts only if a fixture is refused by the real definition and passed by its mutant, both
  shown; the kinds are kept as stated ([proof] or [eval]). Otherwise it is reported as vacuous, or as
  "redundant with" the guard that refuses it (P2-3's prediction).
- Every universally quantified theorem whose hypothesis is that a check returns code has a fixture where
  the check does return code. Because `Code.print` goes through `Template.fill`, which is `partial`,
  those positives are [eval] only, as in the product's `Examples`. The kernel cannot evaluate them, and
  this is reported, not hidden.
- Every structure (`TPlan`, `SPlan`, `ImplLowering`) used in a hypothesis has a closed fixture term.
- A fixture added after a vacuous result is labelled post hoc.

## 6. Checks (phase 2, `p2/check.sh`)

- **C1** product unchanged: `git diff --quiet fee578ce -- std Evidentc Evidentc.lean lakefile.toml
  lake-manifest.json lean-toolchain scripts experiments docs`.
- **C2** the parent package unchanged: `git diff --quiet 369d6829 -- research/evidence-contracts/
  EvidenceContracts research/evidence-contracts/RealizationEvidence research/evidence-contracts/*.lean
  research/evidence-contracts/lakefile.toml`.
- **C3** no `native_decide`, `bv_decide`, `sorry` (outside the axiom negative control), or `axiom`.
- **C4** axioms: every P2 theorem printed, each within `propext`, `Classical.choice`, `Quot.sound`, by
  `scripts/check-axioms.py check --count N`, with the listed names equal to the declared theorems; a
  `sorry` control is rejected.
- **C5** every `#guard` of §4 elaborates (a failing `#guard` fails the build).
- Layout: `research/evidence-contracts/p2/` as its own Lake package requiring this package by
  `path = ".."`, so the parent `lakefile.toml` is not edited. If Lake cannot build it without
  rebuilding the product, P2 stops and returns to the main session; it does not edit the parent
  lakefile on its own.

## 7. Refutation conditions

- **RF1** C1 or C2 fails: P2 is invalid.
- **RF2** a route's G2/G3 theorem needs a hypothesis that the proven route's does not (level, evidence,
  accuracy, or a weaker lowering): P2-1 refuted, and the tested route weakens a transformation guarantee.
- **RF3** `TPlan.check_def` is not `rfl`, or the check result depends on the level: P2-1b refuted.
- **RF4** a `Realization`, a product `Plan`, or an accuracy conclusion is derived from `pT3` or `sT3`
  (that would also make the build inconsistent, so it is checked first as a bug); or `pT3`/`sT3` cannot
  be built, in which case P2-2 is reported as vacuous, not as passed.
- **RF5** a `TPlan` for `implMixedC` on `r5Evs` is built: P2-3 refuted.
- **RF6** an `ImplLowering` of `fixedImpl` with `directModel` is built, or `"scale2"` or the `y` link
  emits under the real `emit`: P2-4 refuted.
- **RF7** `genCode_eq_product` does not hold by unfolding, or the embedded text differs from the
  product's: the copy is unfaithful, P2-5 refuted.
- **RF8** `check_evidence` cannot state the subject, convention, bounds or parameter row: P2-6 refuted
  for that row.
- **RF9** `sK8` reaches code under the real `SPlan`: P2-7 refuted, and the task's regression control
  fails.
- **RF10** more than 5 copied declarations, or a product theorem re-proved by copy instead of called:
  the reuse goal is refuted (reported with the list).
- **RF11** a mutant does not flip on its fixture: that property is "not discriminating".
- **RF12** C3 or C4 fails.

## 8. What stays out

- Any change to a product file (`Plan`, `Lowering`, `Select`, the assurance policy, IR, printers) or to a
  P0 or P1 file; productisation; public API.
- `Request.further` (the product's further requirements); multi-link `Assured'`; tiers chosen by
  selection among several candidates (one candidate per plan).
- The printed text's meaning in Rust or WGSL (not proved by the product either); running generated code
  on a GPU or as compiled Rust; new measurements. G4 numbers are those of the P0 and previous-study
  fixtures, whose origin is the previous study's recorded runs [meas there, cited, not re-run].
- That an issuer of a tested record ran what it names; that a claim id means one guarantee to all
  issuers (P0 §9).
- P1's method axes: P2 reads P0's `Kind` only.
- Non-word interfaces and binary32.
- A measure of how much a user writes (fields of `TPlan`/`SPlan` versus `Plan`) is reported as a count
  [code], not used as a criterion.
