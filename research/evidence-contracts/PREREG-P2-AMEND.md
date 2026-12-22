# Evidence contracts: amendment to the P2 pre-registration

- Written: **2026-12-22T09:43Z** (UTC). It amends `PREREG-P2.md` (commit `0c99e56`, pushed
  2026-12-22T09:35:20Z) and answers the independent review of that commit (verdict: "proceed after
  amendments"). It is written before any Lean file of P2 exists and before any P2 build. `PREREG-P2.md`
  is not edited. Where the two differ, this file governs.
- Labels as in `PREREG-P2.md`: [proof], [exh], [meas], [eval], [code], [hyp].
- Finding ids are the review's: B1–B2 (blocking), S1–S8 (should-fix), N1–N10 (nits). Every finding is
  **accepted** unless a reason for rejecting it is given.

## 0. Responses in short

| id | response | where |
|---|---|---|
| B1 | accepted: T3 on `r5Evs` is refused for want of covering evidence, so M8 could not flip. P2-8 is rebuilt on `[kT3, krefR]` | §1 |
| B2 | accepted: C2 uses `:(glob)` and lists the four top-level files | §6 |
| S1 | accepted, both halves: a requested-level gate outside `emit`, with mutant M9; `allowed := []` in every fixture; `allowed` listed as difference (7) | §2 |
| S2 | accepted: a new theorem from `not_admit_of_handle`, for every level, replaces the `K5b_C'` citation | §3 |
| S3 | accepted: an M1-only fixture on `needSmall` (rust) | §4 |
| S4 | accepted: a general lemma `emit_ok_params`; non-emission of the `y` link is [proof], the kind of refusal is [eval] | §5 |
| S5 | accepted: each positive splits into a kernel-checked `genCode … = .ok c₀` and one printer equation discharged by `#guard` | §5 |
| S6 | accepted: one named fixture (`planApprox`, `fixedLowering`); the "or" is dropped. The general part is `genCode_eq_product` only | §7 |
| S7 | accepted: the outputs allowed under `.lake` and a detector are registered | §6 |
| S8 | accepted: C3 also bans `implemented_by`, `extern`, `unsafe`, `partial` in `p2/` | §6 |
| N1–N10 | accepted; N9 as a script | §8 |

## 1. B1: P2-8 and M8, rebuilt

**What was wrong.** `r5Evs = [r4E, r5T2, krefR]` has ranges `[0,65535]`, `[65536,93623]` and
`[93624,93624]`. None of them covers `r5T3r = [65536,93624]`, so the range row of `Serves` already fails
for every piece of evidence. README-P0 records this for R5's tier T3. M8 (the `KREF_mut` shape,
`AdmitG Serves true false`) keeps `Serves`, so it would refuse T3 as well. The prediction "M8 admits T3"
was false before the run. The parenthetical in P2-8 is corrected to: T3 over `r5Evs` is refused **for
want of covering evidence**.

**P2-8, amended. One implementation, several pieces of evidence, one code.**

- `pT1` (proven, `r5Evs`) and `pT2` (tested, `r5Evs`) give `emit` the same arguments [proof, `rfl`; N5].
  So they return the same code, whose print is `fixedWgsl` [eval, printer step only; §5].
- **Refusal by refutation.** The new list is `evsT3R := [kT3, krefR]`:
  - `kT3` covers T3, and it is the tested record of `PREREG-P2.md` §3;
  - `krefR` is P0's refutation at 93624.
- Prediction:
  - `¬ Admit evsT3R rT3 .tested` [proof]. This uses `not_admit_of`, with `decide +kernel` on the
    Boolean part. The product's check over every claim sees `krefR`.
  - So no `TPlan needT3 wordConvention implFixedC evsT3R` exists, at any level [proof]. It is
    quantified over `Level`; at `proven`, `kT3` is not proof-kind either.
  - `pT3`, on `[kT3]` alone, is buildable (P2-2). This links P2-2 and P2-8: adding the refutation
    removes the plan.
- **M8**, on the same list: `AdmitG Serves true false evsT3R rT3 .tested` [proof]. Here the product
  check over every claim is switched off and `kT3`'s own claim still serves. M8 flips.

## 2. S1: the requested level and the carried assumptions

**Gate.** `TPlan.check want available p name` and `SPlan.check want available a q p name` take a
requested level `want : Level`.

- They refuse with `TRefusal.levelUnmet want` unless `want.satisfiedBy p.link.level`. This is the
  product's `Level.satisfiedBy`, as in `Plan.admits`.
- For `SPlan`, the level is the one the selection asks: a requested `proven` requires a
  `maxErrorProven'` value that meets `q`'s hard bound. The `SPlan` gate is `want = .tested ∨` that
  value is present. It is computed from `c.candidate.values`.
- The gate is checked **before** `emit` and short-circuits (N7).
- `emit` still takes no level, so P2-1b is unchanged. `TPlan.check_def` becomes: the check is
  "gate, then `emit` of the same arguments" (`rfl`).

**New property P2-9. A requester who needs `proven` is never handed code from a tested plan.**

- Statement: `TPlan.check .proven available p name = .ok code → p.link.level = .proven` [proof]. Hence
  G1 holds for the returned code, by `TPlan.toWgsl?_meets_of_proven`.
- Fixture: `TPlan.check .proven [.wgsl] pT2 "scale"` returns `.error [levelUnmet .proven]` [proof].
  The gate short-circuits, so no printer runs.
- **Mutant M9:** a check without the gate. Predicted: it returns code for `pT2` under `want = .proven`
  [eval, printer step].

**Carried assumptions.**

- Every P2 fixture fixes `allowed := []`. With that, P0's `goodFor` requires every name a claim carries
  to be in `[]`, which is the product's `carried = []` row of `Plan.check_evidence`. So the row measured
  is the product-equivalent one.
- `allowed` is kept as a field, because P0's `LinkE` has it. It is listed as a difference.

**Differences from the product's proven path, amended** (`PREREG-P2.md` §2.5 gains (6) and (7)):

- (6) The level is the plan's `link.level`. A requester's level is enforced by the gate, outside `emit`.
  In the product, the level is the request's `req.evidence` and is checked on the generated code's claim.
- (7) `LinkE.allowed` lets the plan author admit evidence that carries named assumptions. The product's
  `Plan.check` requires `carried = []`. P2 measures only `allowed := []`.

**SPlan's site** (review question 3). `SPlan.site` is a free field. It is tied to the evidence only
through the site prefix of the subject that `emit` binds, and this is said in the results.

## 3. S2: P2-3 with its own theorem

The citation of `K5b_C'` is withdrawn. `K5b_C'` is about `[k1e]`, `needApprox` and `.tested`.

**New theorem `no_admit_mixed`.** For every `lv : Level` and every `params`, `bounds` and `allowed`:
`¬ Admit r5Evs (reqOfLink needT2 wordConvention implMixedC "word" params bounds allowed) lv` [proof].

- It follows from `not_admit_of_handle`:
  - every piece of `r5Evs` has the handle `hFixed = ⟨fixedSubject, fixedImpl⟩`;
  - the required handle is `⟨fixedSubject, splitImpl⟩`;
  - they differ at 93624 (`splitImpl` gives 65536 and `fixedImpl` gives 0, by `decide`).
- Hence no `TPlan needT2 wordConvention implMixedC r5Evs` exists [proof]. RF5 now refers to this theorem.

## 4. S3: M1's fixture

An M1-only fixture, labelled as such:

- `implDF : Impl' W := ⟨"df", directSubject, .rust, fixedImpl⟩`, which is direct's text with fixed's
  function;
- one tested `runE` record `kDF` of `ct ⟨directSubject, fixedImpl⟩ .exact 0 65535`. It is false; the
  record is an issuer's error, as a tested record allows;
- the product's `needSmall` and `boundsSmall` (rust, exact, `a < 65536`);
- a `LinkE needSmall wordConvention implDF [kDF]` at tested with `allowed := []`.

The `TPlanM` of M1 attaches `directModel` through `ImplLoweringM`. The predictions of `PREREG-P2.md`
P2-1 are unchanged:

- the mutant emits, and the print is `directRust` [eval, printer step];
- `¬ Computes wordConvention fixedImpl code` at 93624 [proof];
- `¬ ∃ l : ImplLowering wordConvention fixedImpl, l.model = directModel` [proof].

## 5. S4 and S5: what is [proof] and what is [eval]

**S4.** A general lemma `emit_ok_params : emit … wantParams … = .ok code → wantParams = model.params`
[proof]. With `["y"] ≠ fixedModel.params`, the `y` link of P2-4(c) does not emit [proof]. The reduction
of `fixedModel.params` is by `decide` or `rfl`; if neither works, this step is [eval] and is reported as
such. Which refusal comes back (`paramsMismatch`) is [eval], because the subject binding runs first and
evaluates `code.print`. The same applies to P2-6's M6: the mutant's emission of the `y` link is [eval].

**S5.** Every positive ("the check returns code") is split in two:

- a kernel-checked `genCode site model name = .ok c₀` [proof], as the product's Examples does for
  `Plan.code?`;
- a theorem conditional on the one equation `c₀.print = <text>`, whose conclusion is `check … = .ok c₀`.

The equation is discharged by `#guard` [eval]. The non-vacuity of P2-1, P2-5, P2-6, P2-7 and P2-8 then
rests on [eval] exactly at the printer step, where the product's does too. `PREREG-P2.md` §5, second
bullet, is amended to say so.

## 6. B2, S7 and S8: the checks

**C2, amended (B2).**

```
git diff --quiet 369d6829 -- research/evidence-contracts/EvidenceContracts \
  research/evidence-contracts/RealizationEvidence \
  ':(glob)research/evidence-contracts/*.lean' research/evidence-contracts/lakefile.toml \
  research/evidence-contracts/lake-manifest.json research/evidence-contracts/lean-toolchain
```

- As a sanity check, `git ls-files ':(glob)research/evidence-contracts/*.lean'` must list exactly
  `Axioms.lean`, `EvidenceContracts.lean`, `NegAxiom.lean` and `RealizationEvidence.lean`.
- Otherwise C2 is reported as malformed, not as RF1.

**Build outputs and the stop rule (S7).**

- Allowed: outputs under `research/evidence-contracts/p2/.lake`. Under the parent's
  `research/evidence-contracts/.lake`, outputs are allowed only for `EvidenceContracts.*` and
  `RealizationEvidence.*`, and any such rebuild is reported.
- Not allowed: any compile of a product module.
- Detectors, both registered:
  - (a) the `lake build` log contains no line `Built Evidentc.` or `Built Evident.` (a regex on
    `Built (Evidentc|Evident)\.`);
  - (b) the sha256 of the sorted list of `sha256sum` of every `.olean` under the root's
    `.lake/build/lib` is equal before and after the build.
- Either detector firing means stop and return to the main session. The parent lakefile is not edited.
- Every `lake` command runs under the shared heavy-job lock.

**C3, amended (S8).** Besides `native_decide`, `bv_decide`, `sorry` and `axiom`, no `implemented_by`,
`extern`, `unsafe` or `partial` may appear in `p2/`. Then no `#guard` can pass on code other than the
definition the theorems are about. The product's own `partial` printer is the one [eval] dependency, and
it is named.

## 7. S6: the embedding, as one named fixture

- The general part is only `genCode_eq_product`, for every `p`, `l` and `name` [proof], together with
  the `Lowering` round trips.
- A general `Plan → TPlan` embedding is **not** registered, for two reasons:
  - it needs a subject that depends on the name;
  - it needs a general proof of `Admit … .proven`, including the product's `adopts`, which P0 has
    only for concrete claims.
- **Embedding fixture.** The product's `planApprox` (`fixed`, `needApprox`) with `fixedLowering` and
  `boundsApprox`.
  - The evidence `eApprox := evidOfRealization fixed fixedSubject wordConvention "word" ["x"]
    [⟨0, 65535⟩] c` uses a proven claim `c` on `fixedSubject`.
  - The plan is `TPlan needApprox wordConvention implFixedC [eApprox]` at proven, with
    `allowed := []`.
- Predictions:
  - its admission holds, by `admit_of` with `rfl` rows and `decide +kernel` on the Boolean part [proof];
  - its `emit` under `"scale"` returns `Plan.code? planApprox fixedLowering "scale"`'s code [proof, by
    `genCode_eq_product`];
  - its text equals the product's `Plan.toWgsl?` text [eval, printer step].
- If the admission cannot be proved, P2-5's embedding is reported as not shown. It is not replaced by
  another fixture.

## 8. Nits

- **N1.** `TPlan.toWgsl?_meets_of_proven` has **the same** conclusion as `Plan.toWgsl?_meets`. The
  phrase "with `impl.run` for `p.chosen.impl`" is dropped.
- **N2.** Added to the product inventory: `Plan.check`, `Plan.toWgsl?`, `Plan.code?_checked`,
  `Plan.meets`, `planApprox`, `needApprox`, `boundsApprox`, `directLowering`, `needFull`, `needSmall`,
  `boundsSmall`, `Level.satisfiedBy`. That is 43 + 12 = 55. Added to the research inventory:
  `not_admit_of`, `admit_of`, `krefR`. That is 49 + 3 = 52. New, not imported: `needT3`, `boundsT3`,
  `kT3`, `rT3`, `evsT3R`, `implDF`, `kDF`. The results report the actual lists.
- **N3.** `TRefusal` wraps the product type: `| product (r : Refusal) | subjectMismatch |
  paramsMismatch | excluded | levelUnmet (want : Level)`. It does not restate `Refusal`'s constructors,
  so the copy count stays at 5. `Code.rust?` and `Code.wgsl?` each get an `ok_iff` lemma
  (`c.wgsl? = .ok f ↔ c = .wgsl f`) [proof].
- **N4.** "Returns `fixedWgsl`" means "returns a function whose `print` is `fixedWgsl`" throughout.
- **N5.** T1 and T2 both use `["x"]`. So `emit`'s arguments for `pT1` and `pT2` are identical and the
  claim is plain `rfl`. "But the parameters" and "up to the parameter and bound fields" are withdrawn.
- **N6.** No admission is "by `decide +kernel`" as a whole. Each is by `admit_of`, with `rfl` for the
  handle and convention rows and `decide +kernel` on the Boolean part, as P0's `R5_C` does. This applies
  to `pT3` and to every positive fixture. Refusals are by `not_admit_of` or `not_admit_of_handle`.
- **N7.** `SPlan.check` returns `.error [excluded]` before calling `emit`, so the `sK8` refusal is
  [proof]. The level gate also short-circuits (§2). Refusals do not accumulate across the gate,
  selection and `emit`. Within `emit`, they follow the product's order.
- **N8.** The product's G4 row reads the claim's id, status, subject, range and `carried = []`
  (`Plan.check_evidence`). §0's G4 row is read with these.
- **N9.** The audit of P2-2 is a script, `p2/scripts/accuracy-hypotheses.sh`. It runs after the build,
  under the lock. It prints, through `#check`, every P2 theorem whose type mentions `Accuracy.Holds` or
  `Realizes`. It fails unless each one has among its hypotheses `link.level = .proven`, a
  `maxErrorProven'` membership, `check .proven …`, or a negation (a refusal theorem). The list of names
  is taken by `grep` on `^theorem` in `p2/`.
- **N10.** P2-3's end-to-end redundancy of M3 is claimed **for the fixture lowering** (`splitModel`)
  only. Printer injectivity is not proved, so it is not claimed for every model.

## 9. Changed predictions and controls, collected

| property | change |
|---|---|
| P2-1 | M1 fixture registered (`implDF`, `kDF`, `needSmall`) |
| P2-1b | `check_def` includes the gate; `pT1`/`pT2` argument identity is plain `rfl` |
| P2-2 | admission of `pT3` by `admit_of`; the accuracy audit is a script |
| P2-3 | `no_admit_mixed` (new, for every level) replaces `K5b_C'`; redundancy for the fixture only |
| P2-4 | (c): non-emission is [proof] via `emit_ok_params`; the refusal kind is [eval] |
| P2-5 | named embedding fixture `planApprox`/`fixedLowering`/`eApprox`; same conclusion as the product (N1) |
| P2-6 | M6's emission is [eval]; `allowed := []` |
| P2-7 | `excluded` short-circuits, so the `sK8` refusal is [proof] |
| P2-8 | rebuilt on `evsT3R = [kT3, krefR]`; M8 = `AdmitG Serves true false` flips there |
| P2-9 (new) | requested-level gate; mutant M9 |

New refutation conditions:

- **RF13.** `TPlan.check .proven … = .ok code` with `p.link.level = .tested` is derivable, or the `pT2`
  fixture under `.proven` is not refused. P2-9 is refuted.
- **RF14.** `¬ Admit evsT3R rT3 .tested` fails, or M8 does not admit there. P2-8 is refuted, or
  reported as not discriminating.
- **RF1** is unchanged in meaning, but uses the amended C2.
- **RF5** refers to `no_admit_mixed`.
- **RF10.** The copy count is 5; `TRefusal` wraps and does not copy.
