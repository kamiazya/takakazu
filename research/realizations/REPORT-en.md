# P1: several realizations of one model, and declared, guarded substitution

Research only; nothing is adopted. Base: `kamiazya/takakazu` main
`6b164d73e5a49c77f670fe5cf2b77b9c71417a17` (the results below were built with evidentc required by git URL at that commit; in this repository the
package requires `path = "../.."` instead, because the collector refuses a git require of the repository's own
package. The pull request's base is the same commit, so the sources are the same; this was changed after the review,
for repository governance only), Lean `v4.36.0`, Lean core +
evidentc + evident, no Mathlib. Inventory of existing concepts: `INVENTORY.md`.

Pre-registration: `PREREG.md`, sha256
`78a811b6c8c20db9a3c0469644c1feb9a0704c34f9808b30e91cc132408cc59c`, made read-only before any
prototype code. Its time anchor rests only on the local file time (2026-12-18T01:47:52Z mtime,
01:47:54Z recorded in `PREREG.sha256`) and the sha256. Public anchor: the sha256 was posted in
https://github.com/kamiazya/takakazu/issues/81#issuecomment-7827767752 after the prototype and its review, so it anchors the file only from that time on.

This version applies the findings of an independent review ("pass after fixes"); the changes are
listed in §8.

Evidence levels: **[proof]** a Lean theorem (axioms listed); **[kernel-decided]** a theorem closed by
`decide` on a stated finite sample; **[evaluated]** `#eval` output or a script run; **[code reading]**;
**[inference]**; **[not checked]**.

## 1. Result

The three cases can be written as separate Lean definitions plus a theorem relating each to the
model [proof]. The model functions are defined once (`satAdd`, `modelStream`, `scale`; case (b)'s
model is core's `List.sum`) [evaluated, `check.sh`]. Only case (a)'s alternative names the model in
its body (`perWord` calls `satAdd`); the alternatives of (b) and (c) are different algorithms that
restate the computation and are tied to the model by a theorem only (§7, H1).

Input range and failure conditions are expressible with `Evidentc.Outcomes.Decl`, status with
`Evident.Verification.Assurance.Status`, and refusal kinds with `Evidentc.Transform.Refusal.Kind`,
used unchanged. main's library has no structure that checks a candidate realization of a
declaration against a consumer's need over range, accuracy, failures and status together; a
retained experiment (`exp-realization-choice`, §6) has a selector over one model's table. Within
what this prototype shows, a small provisional layer (`Realization`, `Need`, `Compatible`, `Subst`,
`select`, `diagnose`; one file, no new IR or DSL) expresses this: the positive controls are
accepted, the negative controls are refused with the pre-registered kind, and each of 7 mutants of
the checker is caught. The relation *between two realizations* (decision 4) is not modelled: it is
only indirect, through the need (§5).

## 2. What was built

| File | Content |
|---|---|
| `Realizations/Substitution.lean` | the provisional layer, and its theorems |
| `Realizations/Bytes.lean` | case (a): per-byte and per-word layouts (after fixture C) |
| `Realizations/Sum.lean` | case (b): left-to-right and pairwise sums |
| `Realizations/Scale.lean` | case (c): `7x/10` exact, wrapping 32-bit, checked 32-bit, fixed point |
| `Realizations/Controls.lean` | positive and negative controls as theorems |
| `Axioms.lean`, `check.sh` | axioms of all 57 theorems; hash, build, axioms, model counts |
| `mutate.sh` | the mutants (a separate step: it rewrites and restores a source file) |

### The provisional layer (all marked PROVISIONAL in the source)

- `Realization α β ε`: name, std `Claim`, `Outcomes.Decl α β ε`, implementation `α → Outcome β ε`.
- `Need α β`: name, `Outcomes.Requirement α` (space, allowed failures), `accept : α → β → Bool`
  (accuracy), required `Status`.
- `Compatible need b` (Prop): `b.decl.Covers need.req` (the existing `Outcomes` predicate); every
  failure `b` declares at an input of the need's space is allowed; every success value `b` declares
  where no failure applies is acceptable; `need.status ≤ b.claim.status`. It relates a need and a
  realization, not two realizations.
- `Subst`: `src`, `need`, `dst`, `relation`, and the proofs `dst.Sound` and `Compatible need dst`.
  `src` and `relation` are **unchecked strings**: nothing relates `dst` to the realization named
  `src`, and the theorem named by `relation` is not checked to exist or to state anything.
- `select table src dst need`: the first entry whose `src`, `dst.name` and `need.name` equal the
  three strings, or `.error [undeclared …]`.
- `diagnose need b xs vs`: diagnostics on a finite sample, each with a `Refusal.Kind`. It checks
  declarations against the need only; it does **not** check `Sound` (that the implementation meets
  its declaration). "0 diagnostics" therefore means compatibility between declarations on the
  sample, nothing about the implementation.
- Why a new `Diag` type, given decision 11: `Backend.Diagnostic`'s constructors take an IR `Op` or
  an `Issue` [code reading], which a declaration-level substitution does not have; `Diag` reuses
  `Refusal.Kind` through `Diag.kind`, as `Backend.Diagnostic.kind` does.

**The guard is the need's name.** A substitution is declared for one named need, and `select`
matches by name (`Substitution.lean`, `select`). "Not selected for a broader need" holds only when
the broader need has a different name: two needs with the same name and different contents are not
told apart. Matching on the need's content (equality or inclusion) was not done. There is no run-time
dispatch; run-time switching stays downstream (decision 3).

## 3. Theorems [proof]

All 57 theorems are listed in `Axioms.lean`. `#print axioms`: 34 use `propext, Classical.choice,
Quot.sound`, 7 `propext, Quot.sound`, 13 `propext`, 3 none [evaluated, `check.sh`]. No `sorry`, no
`Lean.ofReduceBool`, no `bv_decide`.

| Theorem | Statement |
|---|---|
| `meetsNeed_of_compatible` | a realization that is sound for its declaration and compatible with a need meets the need on every input of its space. For a failure it gives only that the failure *name* is allowed with **some** kind (`∃ k`): the kind is dropped |
| `Realization.sound_of_satisfies` | `Outcomes.Satisfies` (existing) gives `Sound` |
| `select_ok_mem` | no implicit fallback: what `select` returns is a table entry with the requested names |
| `select_undeclared` | a triple of names not in the table is refused as `undeclared` |
| `select_meets` | a selected substitution meets its need |
| `diagnose_sound` | every diagnostic, on any sample, implies `¬ Compatible` |
| (a) `perWord_lane`, `perWordStream_eq` | on bytes below 256, the per-word form equals the model, for every `A` (`omega` only) |
| (b) `sumLeft_eq`, `sumPairwise_eq`, `sumRight_eq` | the three sums equal `List.sum` for every type satisfying `Laws` (associative `+`, `0` an identity); instances `Int`, `UInt32` (`intLaws`, `u32Laws`) |
| (c) `u32Impl_eq` | for `7x < 2^32`, the wrapping form equals the model |
| (c) `fixedImpl_within` | for `x < 65536`, `|10 v − 7x| ≤ 12` (tenths) |
| (c) `fixedImpl_not_within9` | the fixed-point form is not within 9 tenths at `x = 10` |

Sample-free incompatibility theorems for the negative controls: `perWordR_not_compatible_any`
(for every limit; `…_fixtureC` at fixture C's limit 4194240 words), `perWordUnchecked_not_compatible_any`,
`u32_not_compatible_all9`, `fixed_not_compatible_small9`, `u32Checked_not_compatible_all9`,
`u32Tested_not_compatible_noOverflow9`.

## 4. Controls

Each line is a theorem in `Realizations/Controls.lean`, closed by `decide`
[kernel-decided on the stated sample]. Samples: (a) 5 streams, `A = 10`, dispatch limit **2 words**
(a reduced parameter; the fixture C limit is covered by the sample-free theorems); (b) 5 `Int` lists
and 4 `UInt32` lists (including wrap-around); (c) `x ∈ {0, 1, 9, 10, 32773, 65535, 65536,
613566756, 613566757, 4294967295}`.

| Control | Case | Expected | Result |
|---|---|---|---|
| P1 per-word for per-byte, need within the limit | a | accepted | selected, 0 diagnostics |
| P2 pairwise for left-to-right, `Int` and `UInt32` | b | accepted | selected, 0 diagnostics |
| P3 `u32` (no-overflow need), `fixed` (1.2 need), `u32Checked` (overflow allowed) | c | accepted | selected, 0 diagnostics |
| P3 `exact` (need over every 32-bit input) | c | accepted | **diagnosed only** (0 diagnostics); not in the table, not selected |
| N1 same claim id `scale_7_10`/`sat_add_stream`, narrower space | c, a | `precondition` | `precondition` (c: 2 diagnostics, at 613566757 and 4294967295) |
| N2 weaker accuracy (1.2 for a 0.9 need) | c | `capability` | `capability` (at x = 10 and 32773) |
| N3 added failure (`overflow`; `dispatch_limit`) | c, a | `capability` | `capability` |
| N4 undeclared: `sumRight`, correct and compatible on the sample | b | `capability` | `capability` (`undeclared`) |
| N5 status `tested` for a need of `proven` | b, c | `evidence` | `evidence` |
| guard (`guardA`, `guardC`): a declared substitution asked under another need name | a, c | refused | `capability` (`undeclared`) |
| inconsistent table (one entry twice) | c | `internal` | `internal` |

**N6, mutants** (`./mutate.sh`, run separately from `check.sh`) [evaluated; each mutant rebuilt,
then the source restored; sha256 after restoring
`aace0aab88e67710f30fc91464f4b4bac1012592bafbc848dcd67bde820f2be8`, equal to before; the run after the second review's comment edit to `Substitution.lean`]:

| Mutant | Caught by |
|---|---|
| M1 no input-range diagnostic | `N1a`, `N1c` |
| M2 every failure allowed | `N3a`, `N3c` (second run; see below) |
| M3 no accuracy diagnostic | `N2` |
| M4 no status diagnostic | `N5b`, `N5c` |
| M5 fallback to the first table entry when undeclared | proofs of `select_ok_mem` and `select_undeclared` in `Substitution.lean` |
| M6 kind swap: `outsideSpace` → `capability` | `N1a`, `N1c` |
| M7 no duplicate-entry check in `tableDiagnostics` | `internalC` |

- M2: in the first run, the mutant broke the proof of `diagnose_sound` (a brittle proof step), so the
  build stopped before the controls. That was proof brittleness, not detection. After making the
  step robust, the second run caught M2 through `N3a` and `N3c`.
- M5 stops the build in `Substitution.lean`, so the N4 and guard controls are **not reached** under
  M5; they are not shown to catch a fallback. Kind swaps other than M6 (for `undeclared`,
  `weakerAccuracy`, `failureNotAllowed`, `statusTooLow`, `duplicateEntry`) are not mutated
  individually [not checked].

## 5. Which existing concepts suffice

| Need | Existing concept | Verdict |
|---|---|---|
| several realizations as Lean definitions + a relating theorem | plain Lean definitions and theorems (ARCHITECTURE §2.1) | **suffices** [proof, 3 cases] |
| input range of a realization | `Outcomes.Decl.space`, `Decl.Covers` | **suffices**, reused unchanged |
| failure conditions | `Outcomes.FailureCase`, `FailureKind`, `firstCase` | **suffices** as data. The static check `Decl.Allowed` is a signature match (`↔`) by design and does not look at `req.space` (see below) |
| implementation meets its declaration | `Outcomes.Satisfies` (`failureSound`, `successSound`) | **suffices** (`sound_of_satisfies`) |
| accuracy | `Outcomes.Decl.success` as a relation | **suffices to state**; no order between two accuracies exists. `Backend.Relation.satisfies` is such an order, for binary32 (ULPs, NaN); the tenths bound of case (c) has no constructor [code reading] |
| status / guarantee | std `Status`, `≤`, `ble` | **suffices**, reused unchanged |
| requirement on a claim | std `Requirement`, `check` | matches id and status only, by design (see below) |
| refusal kind | `Refusal.Kind` | **suffices** in this prototype: every refusal had a kind; no new kind |
| refusal diagnostic | `Backend.Diagnostic` | **not reused**; `Op`/`Issue`-indexed by code reading. Not type-checked here (that would build the `Ir` lowerings); the H5 falsification condition was not tried |
| capability level | `Backend.Level`, `Capability` | not needed for these cases; per IR operation and per target [code reading] |
| relation between two realizations of one declaration | none in main's library (`Realization.Converts` relates two representations of one domain; `Transform.Pass` relates programs) | **not modelled here either** (G2): the prototype relates each realization to a need, so two realizations are related only indirectly, through a shared need. A direct `src`↔`dst` relation, chaining (A → B → C) and checking the `relation` theorem stay open. Decision 4's question (how alternatives relate to each other) is **not yet answered** |
| several realizations per declaration, with selection | not in main's library; the retained `exp-realization-choice` has a selector limited to one model's table (§6) | provisional table + `select` here (G1) |

**Two theorems, read as examples under this modelling.** Both depend on modelling choices. They
are examples of the difference between the documented design and the prototype's semantics, not
newly found defects.

- `claimId_not_equivalence` [proof]: evident's `check` returns `.met` for `scale_7_10 = proven` on
  each of `u32`, `u32Checked` and `fixed` (each claim in its own one-element list), while none is
  compatible with the corresponding need. std documents a claim's scope as outside the model and ids
  as unique within a set of claims; three realizations sharing an id in separate lists match that
  design. The theorem illustrates the premise of decision 5 (a shared claim id alone is not
  equivalence).
- `outcomesAllowed_ignores_req_space` [kernel-decided]: `Outcomes`' static obligations report
  `dispatch_limit` as "not allowed" for the need within the limit, where that failure never applies
  and P1 is accepted by the prototype. `Decl.Allowed` is intentionally a signature match, and
  `Requirement.space` already is a restricted requirement; the accurate statement is that `Allowed`
  does not look at `req.space`. Data workarounds exist, each with a cost [inference from the
  definitions]:
  - narrow the per-word declaration's space to `length ≤ limit` and drop the failure: then the same
    realization can no longer serve a need over any length with the failure reported, so one
    declaration per need is written (a copy of the declaration, not of the model);
  - add `dispatch_limit` to the need's allowed failures: the need then admits a failure the consumer
    does not want, and since `Allowed` is `↔`, a realization without that failure (the per-byte
    form) no longer meets the same need ("every allowed failure is declared").

## 6. Comparison with the retained selector `exp-realization-choice`

Read-only, from its package record on main (`governance/units/exp-realization-choice/package.json`)
and its README in `kamiazya/takakazu-retained` @ `56df7de` [code reading; not built].

| | `exp-realization-choice` | this prototype |
|---|---|---|
| scope | one model (exp in the Beer–Lambert channel), a per-target table | any `α β ε`; three toy cases |
| request | a relative bound `n·u` and a trust level (granted assumptions), or a name | a named `Need`: space, allowed failures, accuracy relation, status |
| admissible | bound `m ≤ n`, derived claim neither refuted nor unknown, assumptions granted | `Compatible`: covers, failures allowed, accuracy, status |
| status | derived with `deriveFrom`, computed from premises | the claim's recorded status; acceptance rests on carried proofs |
| input range / failures | the model domain is fixed; no failure list | `Outcomes.Decl` space and failures |
| choice | automatic: least cost, then least bound; or by name (unchecked) | explicit only: the table entry named by the caller (design 1) |
| refusal | every row with its diagnostics | `Diag` with `Refusal.Kind` |
| theorems | soundness, refusal iff, proven-only, monotonicity, manifest | soundness, no fallback, refusal soundness |
| cost, manifest | yes | no |
| status of `proven` | `status_requirement_refuses_both`: the baseline assumptions every generated `f32` function carries (`rust_f32_is_ieee_binary32`, `target_semantics_faithful`) make both rows' bound claims `assumed`, so the existing check refuses `…=proven` for both; its trust level therefore became a set of allowed assumption ids | N5 and H4 use `Status` alone, with no assumption set. This is a limit of the prototype: a need of `proven` here cannot express "proven except for named baseline assumptions" (std `SupportRequirement.allowed` could; not used) |
| target-capability vocabulary | each row has a `Level` (library-backed, emulated, native), in the vocabulary of `experiments/target-capabilities` | not used |
| generated code | tested: rustc (`-Dwarnings`) and naga-cli 30.0.2 accept every emitted choice; a CPU oracle on 1,048,714 inputs finds none outside the bound | none emitted |

The two overlap on "admissible or refused, no fallback". The retained selector covers cost,
automatic choice and manifests, which this prototype does not; this prototype adds input range and
failure conditions through `Outcomes`, which the selector does not have. A merge of the two was not
attempted.

## 7. Verdicts per hypothesis

| H | Verdict | Basis |
|---|---|---|
| H1 separate definitions + theorem, no copy of the model | (a) **supported**; (b), (c) **limited** | PREREG's measure was "the realizations refer to the model function by name". Only (a) does. (b)'s `sumLeft`/`sumPairwise` and (c)'s `u32Impl`/`fixedImpl` are different algorithms that do not name `List.sum` / `scale`; they are tied to it by theorems only (`check.sh` lists this) |
| H2 compatibility expressible, soundness theorem | **supported**, with a limit | `meetsNeed_of_compatible`; it drops the failure kind (`∃ k`) |
| H3 controls refused with the pre-registered kinds, refusals sound | **supported** on the samples | §4; `diagnose_sound`; mutants M1–M4, M6, M7 |
| H4 claim id alone accepts incompatible realizations | **supported, as an illustration** of the documented design | `claimId_not_equivalence` (§5) |
| H5 `Refusal.Kind` suffices; `Backend.Diagnostic`/`Relation` cannot express the refusals | `Refusal.Kind`: **supported**. Backend part: **undecided** | code reading only; the falsification condition (express them without changing the types) was not tried |
| H6 no implicit fallback | **supported**, limited | `select_ok_mem`, `select_undeclared`; the guard matches need names only |

## 8. Deviations from the pre-registration, and post-review changes

Deviations made during the work:
- **H1's measure was swapped without disclosure** in the first version of this report: it reported
  "the model is defined once" instead of the pre-registered "realizations refer to the model by
  name", and `check.sh` counted realizations as models. Both are corrected (§7, `check.sh`).
- `sumPairwise` was rewritten with a fuel argument (`go`) instead of well-founded recursion, so that
  `decide` can evaluate it; the first version did not reduce in `decide`. The branch for exhausted
  fuel is unreachable from `sumPairwise` (`go_eq`).
- After the first mutant run, M2 broke a proof instead of reaching the controls; one proof step was
  made robust (`simp at hx <;> exact …`) and the mutants were run again (§4).
- Added beyond the pre-registration: mutants M5 (fallback), M6 (kind swap), M7 (table check); the
  `internal` table control; `outcomesAllowed_ignores_req_space`; the guard controls `guardA` and `guardC`;
  `u32Checked` and `exact` in P3; the field `dst.Sound` in `Subst`; the table key as a triple
  (src, dst, need) instead of a pair.
- Not implemented: the pre-registered `internal` case "unknown realization name" (only duplicate
  entries are diagnosed).

Post-review changes (this version): §1 and §5 reworded (no "closes the gap", no "shown, not
assumed"); G1, G2 and the prior work of §6 corrected; the P3 row for `exact`; §7 added; `check.sh`
split from `mutate.sh`, with `pipefail` and a failing exit on build or axiom errors; M6, M7 added and
run; INVENTORY rows for the prior work and the `Diagnostic` constructors.

## 9. Observations

- `Refusal.Kind` is coarse by design: `undeclared`, weaker accuracy and an added failure are all
  `capability`; the diagnostic constructor carries the difference. Mapping `undeclared` to
  `capability` rather than `precondition` was pre-registered. An analogy supports it: in Backend,
  `unsupported` (no realization of an operation) is `capability`, and `extraDeclaration` (an
  inconsistent declaration) is `internal`, as the duplicate table entry is here. Both readings fit the
  docstrings; **the maintainer decides** if this is adopted.
- The `Status` of a claim is a record, not checked against its evidence (as in main). `Subst` carries
  the proofs instead; a realization whose claim says `proven` without a proof can be diagnosed but not
  declared.
- The guard is static (the need). A run-time guard (#552: probe, stale evidence) is not modelled.
- Case (b)'s theorems hold for every type satisfying `Laws` (associative `+`, identity `0`). binary32
  addition is not associative, so they say nothing about it (decision 14).
- Fixed-point error on `x < 65536`: the largest `|10v − 7x|` is 11 tenths, reached at 3277 inputs, the
  first at `x = 32773` [evaluated, Python, exhaustive over 0..65535]; the declared bound is 12, as
  pre-registered.

## 10. Not checked

- Target code: no Rust or WGSL is emitted; lowering, printers, rustc, GPUs and the host packing code
  are not touched. Case (a) is a model of the layout only (words are natural numbers below `2^32`).
- `Backend.Diagnostic` / `Relation` unsuitability (code reading only).
- Cost and automatic choice by requirement profile (#81, design 3).
- Run-time guards, probe failure, stale evidence (#552).
- A direct relation between two realizations; composition along chains of substitutions.
- Matching the guard on need content.
- Building or running `exp-realization-choice`.
- The relation to #756 / #762 (claim subject): read, not used.
- `diagnose` is complete only on its sample and does not check `Sound`; acceptance rests on the
  carried proofs.

## 11. Reproduce

```
lake update   # clones evidentc at the pinned commit
./check.sh    # pre-registration hash, build, axioms, model counts
./mutate.sh   # optional: mutants; restores the source and checks its sha256
```
Only the modules imported are built (`Evidentc.Transform.Refusal`, `Evidentc.Outcomes`,
`Evident.Verification.Assurance` and their imports), not the `Ir` lowerings. On this machine a build
took seconds and `.lake` is 24 MB [evaluated, one run].
