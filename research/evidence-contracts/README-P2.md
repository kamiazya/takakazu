# Evidence contracts, P2: from a tested candidate to generated code (results)

Research record of the run of `PREREG-P2.md` as amended by `PREREG-P2-AMEND.md`. The package is
`p2/` (Lake package `evidence-contracts-p2`, library `EvidenceGen`). It requires the parent
research package by path and changes no product file and no file of the parent package.

- Product base: `main` at `fee578ce` (`fee578cefa04ec2d875954e787448a3b29d0167f`). Research base:
  `369d6829`.
- Labels: **[proof]** a Lean theorem, axioms printed and checked. **[eval]** a `#guard`, evaluated by
  Lean's evaluator during elaboration; this is the only place the printer (`Code.print`) is
  evaluated. **[code]** reading the source. **[hyp]** a design hypothesis. Nothing in P2 is [meas] or
  [exh]: the accuracy numbers of the tested records come from earlier work and were not re-run.
- Everything is research. "Structure checked" means a term elaborates. "Executed" means a `#guard`
  ran. No generated code was compiled or run by a Rust or WGSL toolchain.
- Run: `bash p2/check.sh`. It needs the Lean toolchain of `lean-toolchain`; mathlib is not used.

## 1. The connection

Three files hold the connection; one more holds its fixtures and controls:

- `EvidenceGen/Core.lean` holds the generation step without the `Realization` index, the one G2∘G3
  lemma, and `emit`.
- `EvidenceGen/Routes.lean` holds the two tested routes.
- `EvidenceGen/Fixtures.lean` and `EvidenceGen/Controls.lean` hold the fixtures, the properties and
  the mutants.

### 1.1 `emit`, the one emission step

`emit available site model wantSubject wantParams name` checks four things, in this order:

1. the site is available;
2. `genCode site model name` succeeds (this is the product's generation);
3. `wantSubject == subject site code.print`;
4. `wantParams == model.params`.

It returns the code, or every refusal, like the product's `Plan.check`. It takes no level, no
evidence and no accuracy. `emit_ok_iff` states its meaning [proof].

### 1.2 C′ route: `TPlan need conv impl evs`

A `TPlan` has three fields:

- `link`: P0's `LinkE`. Its admission `Admit evs (reqOfLink …) link.level` is a proof field.
- `site : need.sites impl.site = true`: this restores the site row, which `LinkE` lacks.
- `lowering : ImplLowering conv impl.run`.

`TPlan.check want available p name` first applies the requested-level gate
`want.satisfiedBy p.link.level.toStatus`. That gate is the product's `Level.satisfiedBy`, and it
short-circuits. Then it calls `emit` on `impl.site`, the lowering's model, `impl.subject` and
`link.params`. `TPlan.check_def` holds by `rfl`.

### 1.3 S2 route: `SPlan m a`

An `SPlan` has three fields: P0's `ForAsk`, a site with its row, and `ImplLowering a.conv
c.v.handle.run`. `SPlan.check` runs three steps in order:

1. It computes `selectFor a q c`. If the result is not empty, it refuses with `excluded` and stops.
2. If the request is `proven`, it requires `provenOk`. `provenOk` holds when some
   `(maxErrorProven', n)` value has `within n` implying the need's accuracy. Otherwise it refuses
   with `levelUnmet`.
3. It calls `emit` on the candidate's subject and the ask's parameters.

What the requested level means on this route:

- **A `tested` request asks for no evidence level of its own.** It gets exactly what `q` requires
  [code: `SPlan.check`, `Valued2.profile`].
  - If `q`'s hard bounds are on `maxErrorEstimated`, an estimate alone (claim status `unknown`)
    passes.
  - If `q` has no hard bound, a candidate with no evidence passes, and `SPlan.check_evidence` is then
    vacuous (there are no values to tie).
  - The C′ route differs: at a tested request it requires a claim of status `tested` or better
    (`TPlan.check_evidence`, level row).
- **A `proven` request gives two things, and no more.**
  - The need's accuracy is proved (`SPlan.check_meets_of_proven`).
  - `q`'s hard bounds hold at the level of the metric each one names. A bound on `maxErrorObserved`
    therefore rests on the exhaustive run, not on a proof.
  - Instance: `sT1` is served at a proven request under `q = bound maxErrorObserved 1`. Its proven
    value is 2, so the bound of 1 rests on the exhaustive run only (`sT1_emits`).

### 1.4 Copies, and how each is pinned to its source

There are 5 copied declarations. Each one is pinned to its source:

| copy | source | fidelity check | outcome |
|---|---|---|---|
| `genCode` | body of `Plan.code?` | `genCode_eq_product`: `p.code? l name = genCode p.chosen.site l.model name` for every `p`, `l`, `name`; `genCode_eq_S1` for S1's `CPlan.code?` | [proof], both by `rfl` |
| `genCode_checked` | proof of `Plan.code?_checked` | `product_code?_checked` re-derives the product statement, and `product_code?_checked_pin` (`@product_code?_checked = @Plan.code?_checked`) pins it to the product theorem's type | [proof] |
| `ImplLowering conv run` | `Lowering conv r` | round trips `of_to`, `to_of` (product) and `ofS1_toS1`, `toS1_ofS1` (S1's `CLowering`) | [proof], all `rfl` |
| `codeRust?`, `codeWgsl?` | the match in `Plan.toRust?`/`toWgsl?` | `codeRust?_ok_iff`, `codeWgsl?_ok_iff` describe the copy only; agreement with the product's match is by reading | [code] |

Three things are pinned only by check C1, that is, by the product being the one at `fee578ce`
[code]:

- the order of `emit`'s checks and of its refusals, compared with `Plan.check`;
- `codeRust?`/`codeWgsl?`;
- the printed form of the product's G1 conclusion (its proposition is pinned by type, below).

The G1 conclusion is pinned by type. `MeetsConcl` states it once, as one proposition. Two
`example`s in `Controls.lean` derive it, one from the product's `Plan.toWgsl?_meets` and one from
`TPlan.toWgsl?_meets_of_proven`, and the build fails if either stops elaborating [proof]. They are
`example`s, not theorems, so no theorem hides `.Holds` from the accuracy audit. Being examples,
they are not in `Axioms.lean`.

`TRefusal` wraps the product's `Refusal` (`| product (r : Refusal) | …`) and does not restate its
constructors.

G3 is not copied: it is the product's `Frontend.Model.toRust_eval` / `Model.toWgsl_eval`, called
inside `genCode_computes`.

What P2 imports by name: from the product, the plan types (`Plan`, `Lowering`, `Convention`,
`Bounds`, `Code`, `subject`, `Refusal`), the frontend and IR (`Model.toChecked`, `Model.to*_eval`,
`Ir.Program.to*?`, the `U32FnDef.eval`s), `Level.satisfiedBy`, `Need`, `Plan.meets`, `Realizes`,
`Accuracy.implies_sound`, and the `Examples` fixtures (`fixedModel`, `directModel`, `splitModel`,
their lowerings, `planApprox`, `needApprox`/`needSmall`/`needFull` with their bounds, the printed
texts, `claims`, `askProven`). From P0 and the previous study it imports `Evid`, `Admit`, `AdmitG`,
`Serves`, `ServesM`, `admit_of`, `not_admit_of`, `not_admit_of_handle`, `evidOfRealization`,
`LinkE`, `reqOfLink`, `LinkE.meets_of_proven`, `Valued2`, `SelAsk`, `ForAsk`, `selectFor`,
`selectForM`, `ForAsk.tie`, `ForAsk.proven_sound`, `r5Evs`, `t2Link`, `fixedV2`, `directV2`,
`askFull`, `krefR`, `K8_ask`, `R5_C`, `fixed_ne_mixed`, `refuted_93624`, `Impl'`, `CPlan`,
`CLowering` and the fixture helpers. These lists are from the sources [code]. The pre-registered
counts (55 and 52) were predicted inventories; no tool counted the names actually used.

## 2. The four guarantees on each path

| path | G1 accuracy proof | G2 implementation ↔ IR | G3 IR ↔ generated code | G4 measured evidence |
|---|---|---|---|---|
| **product proven path** (`Plan.check`, `Plan.toWgsl?_meets`) | by type: `Realization.realizes`, `Fit` | `Lowering.agrees` | `Model.to*_eval` | the request's level on a claim about the code's text (`Plan.check_evidence`) |
| **C′ route, proven link** (`TPlan`, `link.level = .proven`) | `TPlan.toWgsl?_meets_of_proven`/`toRust?_meets_of_proven` [proof], via `LinkE.meets_of_proven`; for a `proven` request, `toWgsl?_meets_of_want_proven` [proof] | `ImplLowering.agrees`: the same statement as `Lowering.agrees` (round trips `rfl`) | the same theorems, through `genCode_computes` [proof] | `Admit` at proven reads proof-kind evidence only |
| **C′ route, tested link** | **none**. No theorem concludes accuracy, and P2-2 shows one would be false | same | same | `TPlan.check_evidence` [proof]: the record serves the contract, its subject is the returned text, convention, parameters, bounds, level and function all match |
| **S2 route** (`SPlan`) | only for a `proven` request, from a `maxErrorProven'` value: `SPlan.check_meets_of_proven` [proof]. `q`'s bounds hold at the level of their metric (§1.3) | `ImplLowering.agrees` | same | `SPlan.check_evidence` [proof]: every value is tied to evidence of the function, convention, parameters and bounds (`ForAsk.tie`), and the subject is the returned text. A tested request requires only what `q` requires, possibly an estimate or nothing (§1.3) |
| **S1 baseline** (`CPlan`, the previous study) | none: S1 generates from a candidate without a proof | `CLowering.agrees` (round trips with `ImplLowering`, `rfl`) | the same theorems: `S1_code?_computes` [proof], not shown non-vacuous (§4) | not examined in P2 |

**What differs from the product's proven path** [code]:

1. The product cannot express a plan without G1. `TPlan` and `SPlan` can.
2. The product checks evidence after generation, against the text it generated. Here admission
   comes first, on the implementation's contract, and `emit` then binds the subject and the
   parameter names to the generated code.
3. `Request.further` is not carried.
4. G2 and G3 use the same fields and the same theorems on every path.
5. The tested route never calls the product's `Plan.check`.
6. The level comes from the plan's `link.level`, and the requester's level is enforced by the gate.
   The product checks `req.evidence` on the generated code's claim.
7. `LinkE.allowed` could admit records that carry assumptions, where the product requires
   `carried = []`. Every P2 fixture uses `allowed := []`.

## 3. Properties: prediction against outcome

| property | prediction | outcome | label |
|---|---|---|---|
| **P2-1** G2/G3 are the same on every route | every route's `*_computes` follows from `genCode_computes`/`emit_computes`, with no level or evidence among the hypotheses | as predicted. `TPlan.check_computes`, `SPlan.check_computes`, `product_code?_computes` and `S1_code?_computes` are each one application of the lemma; `P2_1_routes` instantiates three of them on fixtures. `Computes` is stated for every input | [proof]; the proof terms were read, not `#print`ed [code] |
| P2-1, real type | no `ImplLowering wordConvention fixedImpl` has `directModel` or `splitModel` as its model | `P2_1_no_lowering`, from `no_lowering_of` at 93624 | [proof] |
| **P2-1b** the check does not read the level | `check_def` holds by `rfl`; `pT1` and `pT2` give the same result at `tested` | `TPlan.check_def`, `P2_1b_same` (`rfl`) | [proof] |
| **P2-2** tested gives no G1, no `Realization`, no `Plan` | `pT3` is buildable and emits; `¬ Realizes`; no `Plan` with its function; the same for `sT3` | `pT3` is built (admission by `admit_of`); `pT3_emits` [proof, given the printer equation] and its `#guard` [eval]; `P2_2_not_realizes`, `P2_2_no_plan` [proof]; `sT3_emits` [proof+eval]; `sT3_refused_proven` [proof]; the audit script lists 7 accuracy theorems, each with a proven hypothesis or a negation | as predicted |
| **P2-3** replacing the implementation breaks admission | no `TPlan … implMixedC r5Evs` at any level; the old lowering does not fit; S2 lists no such evidence | `no_admit_mixed` (every level, name, parameter list, bounds and allowed names), `no_tplan_mixed`, `P2_3_no_lowering`, `P2_3_valued` | [proof] |
| **P2-4** a mismatched IR or text is refused at tested | (a) no such lowering; (b) `"scale2"` refused at both levels; (c) the `y` link never emits | (a) `P2_1_no_lowering`; (b) `#guard`: `pT2` and `pT1` under `"scale2"` give `[subjectMismatch]`; (c) `P2_4_y` (no emission at any level, site list or name) [proof], and the kind of refusal `[paramsMismatch]` [eval] | as predicted |
| **P2-5** the proven path is preserved and embeds | the same generation; the embedded plan returns the product's code and text; the same G1 conclusion | `P2_5_same_generation`, `P2_5_embedding` [proof, given the printer equation]; `#guard`: `pEmb` and the product's `Plan.toWgsl? askProven claims … planApprox` print the same text, equal to `fixedWgsl` [eval]; `P2_5_meets` has the conclusion of `Plan.toWgsl?_meets` [proof]. The embedding's admission at proven was proved concretely (`embLink`) | as predicted |
| **P2-6** G4 is about the emitted code | `check_evidence` with subject, convention, parameter, bounds, level and function rows; a transfer to the code | `TPlan.check_evidence`, `TPlan.check_transfer`, `SPlan.check_evidence`, instance `P2_6_pT2` | [proof] |
| **P2-7** S2 reaches code; K8 is refused | `sT1` emits; selection is implied; G1 only from a proven value; `sK8` is refused | `sT1_emits` (at a `proven` request) [proof+eval]; `SPlan.check_selected`, `SPlan.check_meets_of_proven` [proof]; `P2_7_K8` refuses with `[excluded]` at every level, site list and name [proof] | as predicted |
| **P2-8** one implementation, several pieces of evidence | same text for T1 and T2; T3 beside its refutation is refused; no `TPlan needT3 … evsT3R` at any level | `P2_1b_same` [proof]; `P2_8_refused` at both levels, for the registered fields [proof]; `P2_8_no_proven` at proven for every convention name, parameter list, bounds and allowed list [proof]; `no_tplan_T3R` [proof]: no such plan at proven, nor at any level with the registered fields | partly: at a tested level with other parameters, bounds or allowed names it is not proved (deviation 6) |
| **P2-9** level gate | `check .proven` returns code only from a proven link; `pT2` is refused at proven | `TPlan.check_proven` [proof]; `P2_9_pT2 = .error [levelUnmet .proven]` (`rfl`) [proof] | as predicted |

### 3.1 Mutants (one per property): each flips on its fixture

| mutant | what it drops | real definition | mutant | label |
|---|---|---|---|---|
| M1 | `agrees` (`ImplLoweringM`) | no lowering of `fixedImpl` has `directModel` as its model | `mDF` emits `directRust` (`M1_emits`, `#guard`), and its code does not compute `fixedImpl` (`M1_not_computes`) | [proof]+[eval] |
| M1b | the bindings, at a tested link | `pT2` under `"scale2"` is refused | it emits; the proven `pT1` is still refused, so the result depends on the level | [eval] |
| M2 | the product's status conjuncts (`AdmitG Serves false false`) | `¬ Admit [kT3] rT3 .proven` (`rT3_eq`: `rT3` is `t3Link`'s required contract) | it admits at proven while `¬ rT3.Holds` (`P2_2_M2`) | [proof] |
| M3 | the handle row (`ServesM .handle`) | `no_admit_mixed` | it admits `implMixedC` (`P2_3_M3`) | [proof] |
| M4 | the subject binding | `"scale2"` is refused | `emitM4 … "scale2"` emits | [eval] |
| M5 | the site (`genCodeM`) | `genCode_eq_product` | `P2_5_M5`: its result differs from `Plan.code?` on `planApprox` | [proof] |
| M6 | the parameter binding | the `y` link never emits | `emitM6` emits for the `y` link | [eval] |
| M7 | the range row of S2 selection (`selectForM`) | `P2_7_K8` | `sK8.checkM7` at a tested request emits | [eval] |
| M8 | the product's check over every claim (`AdmitG Serves true false`) | `P2_8_refused` | it admits T3 on `[kT3, krefR]` (`P2_8_M8`) | [proof] |
| M9 | the level gate | `pT2` is refused at proven | `pT2.checkM9` emits (`P2_9_M9`, `#guard`) | [proof]+[eval] |

### 3.2 Observations not pre-registered

- **M3 end to end.** The redundancy predicted for the fixture holds: `emit` with `splitModel` and
  fixed's subject refuses with `[subjectMismatch]` [eval]. P2-3 is therefore discriminating at
  admission only, as pre-registered, and this holds for the fixture lowering only.
- **M7 and the level gate.** Under M7, a `proven` request for `sK8` is still refused, because the gate
  reads the real `provenOk` (no proven value covers every word) [eval]. The gate is a second guard
  against the K8 regression at a proven request. At a tested request only the selection guards it.

## 4. Vacuity

- Every positive has a kernel-checked generation (`gen_fixed_wgsl`, `gen_direct_rust`, …, `⟨_, rfl⟩`)
  and a theorem conditional on one printer equation. The `#guard`s discharge those equations, so the
  positives rest on [eval] only at the printer, as in the product's `Examples`.
- Each mutant flips on a fixture, and the real definition refuses that same fixture (§3.1).
- Not shown non-vacuous:
  - `TPlan.toRust?_meets_of_proven` and `TPlan.toRust?_computes` have no positive fixture through a
    real `TPlan` at the Rust site. The only Rust emission is M1's mutant plan.
  - `S1_code?_computes` has no S1 `CPlan` fixture in P2.

  These theorems are proved, but no fixture shows that their hypotheses can hold.
- The audit is a substring heuristic over each theorem's statement (`Level.proven`,
  `maxErrorProven'`, `¬`), not a parse of its hypotheses. `check.sh` therefore also pins its summary:
  exactly 7 accuracy theorems.
  - Its teeth: a temporary theorem that states an accuracy with no proven hypothesis must be reported
    as `EvidenceGen.teeth_meets: NONE`, and the audit must fail. Its `sorry` lives only in a
    temporary file.

## 5. Checks (`p2/check.sh`): exit 0

Run record: `bash p2/check.sh`, Lean v4.36.0, on 2026-12-22. It exited 0 and printed
`P2 check: all passed`. The P2 files it checked are those of commit `e19d9348`. The log has no
commit line: the commit was made after the run, from the checked tree.

- **C3:** no `native_decide`, `bv_decide`, `implemented_by`, `extern`, `unsafe`, `partial`,
  `set_option` or `axiom` (as a word) in any `.lean` file of `p2/`, and no `sorry` outside
  `NegAxiom.lean`.
- **C1:** everything outside `research/` is unchanged against `fee578ce`.
- **C2:** the parent package is unchanged against `369d6829`. The `:(glob)` pathspec lists exactly
  the four top-level `.lean` files.
- **S7:** no line matching `Built (Evidentc|Evident)([. ]|$)` in the build log, and the sha256 over the
  product's `.olean` files is the same before and after the build. The parent research modules were
  not rebuilt.
- **C5:** 21 `#guard` lines elaborated.
- **C4:** `check-axioms.py check --count 107` accepted 107 reports: 87 theorems and 20 proof-carrying
  definitions. Each depends on a subset of `propext`, `Classical.choice` and `Quot.sound`. The listed
  theorems equal the declared ones, and every listed definition is declared.
- **Control H:** a `sorry` proof that `directModel`'s code computes `fixedImpl` is rejected.
  - In the check log: `control H: the sorry proof is reported with sorryAx and rejected`. That line
    is printed only after the report has matched the `sorryAx` pattern.
  - check.sh does not echo the report itself. Running `lake env lean NegAxiom.lean` by hand on the
    same day printed `'forged_computes' depends on axioms: [propext, sorryAx, Classical.choice,
    Quot.sound]`.
- **Audit (N9):** 7 theorems mention an accuracy or `Realizes`, and none lacks a proven hypothesis or
  a negation:
  - `P2_2_not_realizes`, `P2_2_M2`, `P2_5_meets`;
  - `TPlan.toWgsl?_meets_of_proven`, `TPlan.toRust?_meets_of_proven`,
    `TPlan.toWgsl?_meets_of_want_proven`;
  - `SPlan.check_meets_of_proven`.

  In the teeth run the audit exits nonzero and prints `EvidenceGen.teeth_meets: NONE`.

## 6. Deviations

1. The amendment said the S2 gate requires a proven value that meets `q`'s hard bound. The built
   gate (`provenOk`) instead requires a `maxErrorProven'` value whose `within n` implies **the need's
   accuracy**. That is what G1 (`SPlan.check_meets_of_proven`) needs. `q` is checked by the selection
   anyway.
2. `no_admit_mixed` uses P0's `fixed_ne_mixed`, where the handles differ at input 10. The amendment
   named 93624. The statement is unchanged.
3. P2-4(c) is [proof] for non-emission, as amended: `fixedModel.params` reduces by `rfl`, so no
   [eval] fallback was needed.
4. Procedure: one edit to `p2/EvidenceGen/Controls.lean` was made by a script, not by hand. The
   file is P2's own, and it was rebuilt and checked like every other edit.
5. The pre-registered "`#print` of each proof term shows `emit_computes`" was done by reading the
   source [code], not by `#print`.
6. The amended P2-8 statement "no `TPlan needT3 wordConvention implFixedC evsT3R` exists, at any
   level [proof]" is proved only in part:
   - at proven, for every field (`P2_8_no_proven`);
   - at every level, with the registered fields `"word"`, `["x"]`, `boundsT3`, `[]` (`P2_8_refused`,
     `no_tplan_T3R`).

   At a tested level with other parameters, bounds or allowed names it is not proved. That case would
   need the product's refutation semantics (`Requirement.Refutes` over an arbitrary range), and it was
   not attempted. It was missing from the first results and is reported here after review.

Later maintenance: when the axes study (P1-a, `README-P1.md`) added its files beside the parent package, C2 of
`p2/check.sh` was narrowed to leave out `EvidenceContracts/P1a/` and `P1Axioms.lean`. Those files are not part of
the package P2 was registered against (`369d6829`), and P1-a's own check covers them. Every other part of C2, and
every other check, is unchanged, and `p2/check.sh` passes after the change.

Note: the build prints a deprecation hint for `if_pos` at `p2/EvidenceGen/Controls.lean:53`
(`rw [if_pos hg]`; the suggested name is `ite_eq_left`). It is a warning only, and it was left
unchanged so that the checked source stays the one recorded in §5.

## 7. What stays an author decision

- Whether a tested candidate may reach generated code at all in the product. P2 shows that it can do
  so without weakening G2 or G3; whether to allow it is not decided here.
- Whether the requester's level is a gate outside generation (as here) or the product's claim
  requirement on the generated text.
- Whether `allowed` (assumptions a record may carry) belongs on a code path. The product requires
  `carried = []`.
- Where `ImplLowering` (an index by function instead of by `Realization`), `genCode` and `emit` would
  live if adopted. They belong to the IR/lowering area, so no placement is proposed here.
- The site row that P0's `LinkE` and S2's `Valued2` lack.
- What happens to `Request.further` on a tested route.
- What a level means on the S2 route.
  - At a tested request, nothing beyond `q`: an estimate, or nothing, passes.
  - At a proven request, the need's accuracy is proved, but `q`'s bounds hold only at their own
    metric's level. `sT1` is the instance.
  - Should a tested request require an observed or proven value?
- Whether evidence bound to the printed text, and so to the function name (`"scale2"` is refused), is
  the intended subject rule.

## 8. Review response

An independent review of the results found ten things to fix (F1–F5, F10) or tidy (nits F6–F9,
F11–F13). Each is answered below. The Lean and script changes were re-checked by the run recorded in §5.

| finding | response |
|---|---|
| F1: S2 at a tested request enforces no evidence level | Accepted and stated: §1.3, the S2 row of §2, §7. The gate is unchanged |
| F2: what a proven S2 request does not get | Accepted and stated: §1.3 (with `sT1` as the instance), the S2 row of §2, §7. Deviation 1 stays as written; §1.3 now carries its consequence |
| F3: the amended P2-8 plan statement is missing | Fixed in part. New: `P2_8_no_proven` (proven, every field) and `no_tplan_T3R`. The tested case with other fields is recorded as deviation 6 |
| F4: control H and the audit teeth could pass vacuously | Fixed in `check.sh`. Control H requires `sorryAx` in the axiom list of the `forged_computes` report before the rejection. The teeth require a nonzero exit and the exact line `EvidenceGen.teeth_meets: NONE` |
| F5: fidelity claims that would not detect a product change | Fixed. The `codeRust?`/`codeWgsl?` row is relabelled [code]. New pins by type: `product_code?_checked_pin`, plus `MeetsConcl` and two `example`s. §1.4 lists what C1 alone pins |
| F6: M2/M8 are stated on `rT3` | Fixed: `rT3_eq` (`rfl`) |
| F7: `P2_3_valued` is weaker than its wording | Fixed: it now states `∀ e ∈ v.evidence, e.contract.handle ≠ hFixed` |
| F8: the audit is a substring heuristic | Stated (§4); `check.sh` pins the audit's summary (7 theorems, 0 without) |
| F9: check.sh gaps | (a) the detector regex now also matches `Built Evidentc`/`Built Evident` without a dot; (b) C1 covers everything outside `research/`; (c) `axiom` is banned as a word; (d) `set_option` is banned in `p2/` Lean files; (e) every name in the definitions section of `Axioms.lean` must be declared as a `def` or `structure` in the sources. Not done: a check that every proof-carrying definition is listed |
| F10: process or private wording | Fixed: deviation 4 reworded; "the IR/lowering area" in §7 |
| F11: the S1 baseline row and its fixture | Added the row to §2; `S1_code?_computes` is listed under "not shown non-vacuous" |
| F12: "the same field" | Reworded: "the same statement as `Lowering.agrees` (round trips `rfl`)" |
| F13: which run | §5 names the re-run, with the commit whose P2 files it checked |

## 9. Out of scope (unchanged from the pre-registration)

- Any product or P0/P1 file; productisation.
- The meaning of printed text in Rust or WGSL.
- Running or compiling generated code.
- New measurements.
- Truthfulness of issuers.
- P1's method axes.
- Non-word interfaces.
