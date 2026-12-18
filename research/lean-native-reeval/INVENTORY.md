# Inventory of prior research for re-evaluating the Lean-native frontend (#689)

Surveyed 2026-12-18 from the public repository kamiazya/takakazu, read only, with `gh api` REST and `git show` on fetched refs. Nothing was written to GitHub, and nothing was built.

Pins used in this inventory:

| Ref | Commit | Holds |
|---|---|---|
| main | 6b164d7 (6b164d73e5a49c77f670fe5cf2b77b9c71417a17) | product frontend, IR, backends |
| research/lean-native-frontend (draft PR #692) | a5f3a24 (SYNTHESIS.md); records pinned at 0d7a8e7 | phases 1–4b of #689 |
| ccr-b2f2e2dd-e5wfx1 (draft PR #761) | b8e04b2 | research/execution-plan (X1), research/architecture, research/tree-shaking-ir (M9) |
| research/case-e (draft PR #765) | abbdbed | case E |
| research/realizations (draft PR #766) | c4dc7ca | several realizations, guarded substitution |
| research/artifact-contract (draft PR #767) | a4f77bf | generated-artifact record and change classes |
| research/execution-path (draft PR #768) | 6fa608e | per-call execution-path records |

Evidence labels used below follow the records: **Proved** (kernel-checked theorem, axioms pinned), **Pinned** (`#guard_msgs`, `decide`, `rfl`, `run_meta` on finitely many cases), **Measured** (recorded, re-runnable run), **Observed** (run not recorded), **Code reading**, **Inference / Judgement**. Toolchain in every record: Lean v4.36.0, core only (no Mathlib) unless stated; rustc 1.97.x; wgpu 30.0.2; naga 30.0.2.

---

## 1. #375 Lean-native frontend (umbrella)

URL: https://github.com/kamiazya/takakazu/issues/375 (open).

- **Question.** Model authors should express mathematical intent instead of hand-assembling IR. Find a Lean-native frontend that keeps the semantic information later realization needs; prefer Lean types and mathlib over a new general language.
- **Done-when (abridged).** Compare existing model-to-IR translators; prototype a bounded fragment (typed inputs, laws, contracts, declared failures) with source diagnostics and proved denotation; preserve abstract types, laws, domains, error bounds and failure requirements until realization; exercise two independent models through the existing Rust/WGSL paths; negative controls (wrong binding, scope/type mismatch, silently narrowed domain, reordered failures, lost laws, unsupported terms). No arbitrary Lean compilation or wholesale migration.
- **Refinements in comments.**
  - 7718453394 (2026-12-15): derive logical signatures from elaborated Lean declarations instead of a DSL; explicit export selection, constructor/update/observe roles, target-native packaging deltas feed a typed library specification and realization plan; syntax optional; demand analysis is independent of DSL syntax.
  - 7777273896 (2026-12-16): #689 owns the comparative study (closed vocabulary vs direct `Lean.Expr` vs hybrid). #375 stays the umbrella; #663 guarantees stay in force.
- **Conclusions / refuted.** None of its own; it delegates to #663 (bounded BitVec 32 fragment, admitted) and #689.
- **Open.** Laws, contracts, declared failures, abstract types and two-model reuse in the product frontend are all still open.
- **Evidence.** Problem statement only.

## 2. #663 the current BitVec 32 frontend (closed, merged)

URL: https://github.com/kamiazya/takakazu/pull/663; review comment https://github.com/kamiazya/takakazu/pull/663#issuecomment-7762681970 (accepted head beaf395).

- **Question.** Move the experiment `experiments/model-frontend` into the library as `Evidentc.Frontend` (slice 5 of #373), unchanged in meaning.
- **Conclusions.** Four modules moved with namespace/import/docstring edits only; `model_frontend M from f` syntax and diagnostics unchanged; output is a checked `Ir.Program`; unit `governance/units/model-frontend/package.json` lists twelve translation theorems. Library suite 1273 theorems after merge.
- **Known limits recorded at move time.** The generated `denote_eq` theorems had no declaration range, so the library axiom inventory missed them (later fixed by #709). `model-frontend-models` is archived externally and does not import this code.
- **Follow-ups since.** #701/#702 (closed): a failed `model_frontend` left its model in the environment; fixed by adding both declarations with `Elab.async` off and restoring the environment on error. #709 (closed): source ranges for generated declarations. #703 (open): refuse a non-standard instance before the kernel. #704 (open): rollback untested in the editor and on a real heartbeat failure; upstream report on `Elab.async` pending.
- **Evidence.** Proved (translation theorems, `denote_eq` by `rfl`), Pinned (negative controls in `Evidentc/Frontend/Negative.lean`).

## 3. #689 Lean-native semantic frontend, phases 1–4b (draft PR #692)

URLs: issue https://github.com/kamiazya/takakazu/issues/689; PR https://github.com/kamiazya/takakazu/pull/692; SYNTHESIS https://github.com/kamiazya/takakazu/blob/a5f3a24/research/lean-native-frontend/SYNTHESIS.md.

Naming note. In #689, M1–M3 are **models** (M1 BitVec 32 baseline, M2 polymorphic `sum4` reassociated by a law witness, M3 `sum4` at `Int` with one-word and two-word realizations). M4–M9 are **not** #689 items; they are the experiments of #754 (section 5). Approaches: **A** extend a copy of `Exp`; **B** walk elaborated `Lean.Expr` directly to `Ir.Program`; **C** hybrid (semantic reference plus registry of kernel-checked realization theorems); **C′** C plus phase-3 instance-argument checks. Layers fixed in PHASE3.md §2: L1 declaration/syntax, L2 defeq, L3 proven equivalence, L4 provenance (meta only), L5 realization semantics.

### 3.1 Question
Can retaining `Lean.Expr` and its semantic context until realization, with a proof-backed realization interface, reduce duplication of Lean's vocabulary while keeping #663's guarantees? (issue body).

### 3.2 Phase-by-phase results

| Phase | Record / commit / comment | Result | Evidence |
|---|---|---|---|
| 1 survey | PHASE1.md (9420fbb); https://github.com/kamiazya/takakazu/issues/689#issuecomment-7777685978 | Current reifier matches head constants (`binOps`, `Reify.lean:72`) and drops type args, universe levels, instance args, laws, contracts. Trusted part is the statement template + resolution of `f` (4 lines), not the walker. | Code reading; Judgement |
| 2 hybrid C | PHASE2.md, `Hybrid.lean`; comment 7778792641 | **H-C refuted** under PHASE1 §4.1 (trusted lines 6–68 vs 4). M1 same `Model` as today (`m1_*_same` by `rfl`); M2 reassociated only through `BitVec.instAssociativeHAdd`, lowers to Rust and WGSL. Kernel identifies instances only up to defeq (`addSame_by_std`). Typeclass discovery picks overlapping realizations silently (`overlap_silent`, `Typeclass.lean:34`) and a local instance changes the program (`local_changes`, `Typeclass.lean:39`); the explicit registry refuses both. One registered theorem turns a refused op into an accepted one (H-C2). N5 (law from an axiom) passes the kernel; only the axiom check catches it. | Proved / Pinned |
| 3 decisions | PHASE3.md §1 (201805a) D1–D7; comment 7785550888 | D1: H-C stays refuted; line counts become auxiliary only. D2: instance declaration identity need **not** be kernel-checked, but correspondence and every applied law must be; provenance is meta-level, never reported as kernel-checked; defeq instances are not for that reason the same realization requirement. D3: named and positional args alike where meaning is the same; decide on the elaborated term. D4: implement A and B; M3 continues as a study of separating `Int` from its representation. D7: #692 never merged. | Maintainer decision |
| 3 A and B | `phase3/RESULTS-A.md` (32a91bc), `RESULTS-B.md` (96fa10b); comment 7787582157 | H3-1 holds for A and B (faults F1–F4 never give an accepted wrong result; F5 weakened template and F6 wrong source pass the kernel, caught only by pinned tests). **H3-2 refuted**: C needs more edits than A to add `select` and `UInt32` (A +30/−11 in 3 files; C +56/−31 in 4; one implementation, not a lower bound; `phase3/A-K6.diff`, `C-K6.diff`). **H3-3 refuted**: B reaches M2 with one template, law witness is a constant of the proof (`B/Models.lean:80,86,125`). H3-4 not refuted (each approach has a component in every trusted role). One template per carrier (`UInt32` needs a second), a deviation from AC3. A is 591 lines (not 574). | Pinned; fault runs Observed (`run-A.sh`, `run-B.sh`) |
| 3 C′ | `phase3/RESULTS-CPRIME.md`, `CPrime.lean` (125 lines), `CPrimeModels.lean`; comment 7788088376 | Three successive rules for "instance was written" were bypassed in review: info tree (A); metavariable at the argument position (`B/Walk.lean:216-226`, bypassed by `haveI`/`letI` and class-typed `optParam`/`autoParam`); syntax gate before macro expansion (bypassed by `macro_rules`). C′ v3 (expand macros, refuse macro-rewritten heads and class-typed defaults) refuses all 8 known bypasses (8→2→0 across v1–v3, `phase3/CPrime-bypass.lean`). Completeness not established; `elab_rules` untested; over-refusals remain (e.g. `(inst := by exact …)`). P1, P2, P3 elaborate to the same term (`CPrimeModels.lean:38`). | Pinned / Measured |
| 3 M3 | `phase3/RESULTS-M3.md`, `M3/R2.lean`, `M3/R3.lean` | H3-6 holds: R2 (one word) agrees with `sum4` assuming `Dom 32`, R3 (two words, carry by `ult`) assuming `Dom 64`; `r2_refuses` gives `none` outside. Choice is a requirement (`r3_meets`, `r2_not_meets_dom64`, `dom64_of_dom32`). | Proved |
| 4 M3 to Rust | PHASE4-M3.md (0993dbc), `phase4/RESULTS-M3.md` (6078cf6); comment 7791115687 | 14+14 boundary vectors; `Dom 32` strictly stronger than "inputs and result fit" (`dom32_stricter`); R3 as an existing `Ir.ArrayProgram` with `select .lt` passes `checked` and agrees (`r3Program_agrees`); rustc opt 0 and 3, 114/114 vectors vs IR `eval`; 30-bit inputs give `Dom 32`, 62-bit give `Dom 64`, 31-bit do not. 21 theorems, standard axioms. | Proved / Pinned / Measured |
| 4b one claim to Rust AST | PHASE4b-M3.md (4cf1bb1), `phase4/RESULTS-M3b.md` (0d7a8e7); comment 7791237425 | `choose` (`M3/Choose.lean:39`) reads four input widths, returns `r2Program`, `r3Program` or `refuse`, axiom-free; per-outcome agreement down to the Rust AST via existing `toRust?_eval`/`toRust?_ok_iff`; `choose_refuse_iff` (`Choose.lean:62`). Generated Rust neither checks bounds nor refuses: refusal exists only at choice time in Lean. Choice is conservative (widest input). | Proved / Pinned / Measured |
| synthesis | SYNTHESIS.md (a5f3a24); comment 7797905690 | Six evaluation points with falsifiable next experiments; nine blockers; staged path (stages 0–7); seven maintainer questions. Adds no evidence. | Judgement |

### 3.3 Refuted hypotheses and their conditions

| Hypothesis | Refuted under | Condition that produced the verdict |
|---|---|---|
| H-C: hybrid trusted code ≤ current template | PHASE1 §4.1, phase 2 | Trusted-line count as the governing criterion (now demoted to auxiliary by D1). Under the public summary's rule (C fails if A or B meets the criteria with less trusted code) the verdict was Unknown. |
| H3-2: C needs fewer edits than A to add an op and a type | phase 3, K6 | Added op `select` and type `UInt32` were chosen because the IR already supports them; C counted from one implementation; registry still required an edit of `Evidentc/Frontend/Term.lean` because C emitted `Frontend.Model`. |
| H3-3: B cannot reach M2 with one template | phase 3 | One carrier (BitVec 32); law witness inserted as a proof constant. |
| Phase-2 C as first run accepted N10 (local instance) | phase 2 | Fixed by a 9-line positional-instance rule; later rules bypassed in phase 3. |
| Each "instance was written" rule (info tree; mvar at argument position; pre-expansion gate) | phase 3 review | Adversarial inputs: tuples, annotations, `haveI`/`letI`, defaults, `macro_rules`. |
| N5 as pre-registered (`Float` law) | not run; substituted by an axiom-derived law | Deviation recorded (D6). |

### 3.4 Open items (SYNTHESIS §3, §6)
1. Separate correctness (L1 matcher + kernel L3) from provenance (L4): experiment 2b proposed, not run. Option "correctness only" widens accepted inputs and conflicts with N10, P3 (PHASE3.md:127) and the maintainer's "do not silently widen" (comment 7790630224).
2. Close open controls: `elab_rules`, rollback after kernel *type* error with async on (C′ mutation M-c), N5 on `Float`, over-refusals, #704; fault injection F1–F6 never run on C′.
3. Frontend output boundary: emit `Frontend.Model` (generic theorems, growing term language) vs `Ir.Program`/`ArrayProgram` directly (per-model proofs) vs both by fragment.
4. Accepted/refused form list as data; `mdata`, `outParam`, coercions untested; walker is `partial`; only BitVec 32 / UInt32 carriers; nothing on structures, recursion, arrays, `Int` input forms.
5. Generic chooser over a table of (decidable requirement, `Meets` theorem) on two models; general width lemma for any `n`; native `u64` (#699) via existing `Evidentc/Ir/U64.lean` and `U64Native.lean` (`toNative?_eval`) — whether `r3Program` has the `Pair.add` shape is **not verified**; M3's `W2` duplicates `Ir/U64.lean`'s `Pair`.
6. Generated Rust input contract (checked entry point via offset+unsigned compare, predicted to need no IR change).
7. Toolchain stability of names/instances/`Elab.async`; certificate cost on large models (50/200-let numbers Observed only).
8–9. Amend records (RESULTS-M3 deviation 4; RESULTS-B on `haveI`/`letI`), one cross-approach review.
- Not attempted from #689's criteria: rationals, a Mathlib real-valued approximate model, non-exact registry relations (approximation/refinement entries), unjustified float reassociation beyond N4/N5.

### 3.5 Key files (research/lean-native-frontend @ a5f3a24)
`PHASE1.md`–`PHASE4b-M3.md`, `SYNTHESIS.md` (391 lines); `LeanNativeFrontend/Hybrid.lean` (273), `Typeclass.lean`, `Ambiguous.lean`, `AxiomLaw.lean`, `Extension.lean`, `Entries.lean`; `A/*` (copy of Term/Translate/Reify); `B/Walk.lean` (269), `B/Models.lean`; `CPrime.lean`, `CPrimeModels.lean`; `M3/{R2,R3,R3Lower,Select,Choose,Chain,Boundary}.lean`; `phase3/*.diff`, `phase3/faults/*`, `phase4/{Emit,EmitChoose}.lean`, `phase4/harness.rs`.

### 3.6 Maintainer direction after phase 3 (comment 7790630224, 2026-12-17)
Treat B's direct walker + C′'s narrow argument checks + C's law registry as a **candidate, not a decision**; reconsider whether syntactic explicitness is needed and separate provenance policy from semantic correctness; prefer reuse of Lean elaboration over reconstructing syntax or instance resolution; do not silently widen accepted inputs; prioritize M3 with #302/#180/#567; consider native u64 vs paired u32 (#699) without equating instruction ratio with speed.

---

## 4. Current product frontend on origin/main (6b164d7)

There is no module `Evidentc.Frontend.Exp`. The term language `Exp`/`Body`/`Model` lives in `Evidentc.Frontend.Term`. (`Evidentc/Ir/Exp.lean` is unrelated: an f32 `exp` program.) `model_frontend` has no users on main other than `Evidentc/Frontend/Negative.lean` (git grep); the former consumer `model-frontend-models` is archived externally.

| Module | Lines | Role | Supports |
|---|---|---|---|
| `Evidentc/Frontend/Term.lean` | 98 | Deep embedding: `Exp n` (de Bruijn index with proof `i < n`), `Body` (named `let` chain), `Model` (param names + body), denotation into exact `BitVec 32` (`Term.lean:29-96`) | 16 constructors: `var`, `lit`, `xor`, `and`, `or`, `not`, `add`, `sub`, `mul`, `div`, `rem`, `shl k`, `shr k`, `rotl k` (constant Nat), `shlBy`, `shrBy`. Single type `BitVec 32`. No conditional, no calls, no structures, no laws, no contracts, no failures. |
| `Evidentc/Frontend/Reify.lean` | 177 | Command `model_frontend M from f`: reads the elaborated definition, matches head constants (`binOps`, `Reify.lean:73-76`; shifts `:97-105`; `Complement.complement` `:106`; `BitVec.rotateLeft` `:108`; closed literals `:110-112`), builds `Model` and theorem `M.denote_eq` proved by `rfl` (`:168-172`); both declarations added with `Elab.async` off and environment restored on any error (`:156-175`) | Parameters of type `BitVec 32` (checked by `isDefEq`, `:53`), top-level `let`s, literals (closed `OfNat.ofNat`/`BitVec.ofNat`/`Nat.cast`, possibly containing calls read as constants), the ops above. Consumes `mdata` (`consumeMData`, `:80`, `:117`). Refuses: other types, conditionals, calls on variables, inner `let`, point-free definitions, opaque/partial, universe-polymorphic. Never reads instance arguments (positions 0–3 of `HAdd.hAdd` etc. ignored; only `getArg! 4/5`). |
| `Evidentc/Frontend/Translate.lean` | 236 | `Exp.toIr`, `Body.toIr`, `Model.toProgram`, `Model.toChecked` (requires `Ir.Program.checked`); refuses names bound twice (`boundTwiceMessage`, `duplicateParamMessage`) | Theorems: `Exp.toIr_eval` (:111), `Body.toIr_eval` (:131), `Model.toProgram_eval` (:171), `toChecked_checked`/`_toProgram`/`_of_not_checked`, `Model.toRust_eval` (:215), `Model.toWgsl_eval` (:223), `Model.toChecked_lowerings` (:230). |
| `Evidentc/Frontend/Negative.lean` | 216 | Negative controls (wrong binding, scope/type mismatch, narrowed domain via `shiftBy`/`masked`, unsupported terms, no model without its theorem via `addOdd`) | Pinned `#guard_msgs` and refutation theorems |
| `Evidentc/Ir.lean` | 2293 | Shared IR: `CmpOp` (`eq`, unsigned `lt`, :162), `Expr` (:173–211: the 16 ops plus `select op a b t f`), `Stmt` (`decl`, `assign`, constant-bound `loop`, :214), `Program` (:257), `Expr.eval` (:277), `Program.eval` (:347), check `Program.checked` (:636; `nonZero` divisors, `below32` shift amounts), `ArrayProgram` (:996, several results), f32 family `Ty`/`FWord`/`FExpr`/`F32Program` (:1284–2044) | One u32 word type and f32; no signed compare, no arithmetic shift, no structures, no calls between programs. Related submodules: `Ir/U64.lean` (709, pair form), `Ir/U64Native.lean` (493, `toNative?` proved by `toNative?_eval`), `Ir/Indexed*`, `Ir/Storage/*`, `Ir/Params/*`, `Ir/F32*`, rewrites (`Ir/Rewrite.lean`, `IndexedRewrite.lean`, `F32Rewrite.lean`). |
| Backend hand-off | — | `Ir.Program.toRust?` (`Ir/RustLower.lean:367`, theorem `toRust?_eval` :373, `toRust?_ok_iff` :383); `Ir.ArrayProgram.toRust?` (:475/481/491); `Ir.F32Program.toRust?` (:777); `Ir.Program.toWgsl?` (`Ir/WgslLower.lean:538`), `ArrayProgram.toWgsl?` (:644), `F32Program.toWgsl?` (:1038). Frontend composes them in `Model.toRust_eval`/`toWgsl_eval`. Printing text from AST is outside the theorems (measured only, cf. #706 execution oracle). | Lowerings refuse unchecked programs; `Backend/Capability.lean` (700) gives per-`Op` capabilities (`Level`, `Relation`, `Assurance`) and `legalize` with no fallback (`Op` in `Backend/Split.lean:160`). |
| Realization choice | — | **No product selector.** Pieces that exist: `Evidentc/Claim.lean` (259; `parseProfile` :170, `unmetRequirements` :190, matches claim id and status only); `Evidentc/Report.lean` (341; `Target` shared/rust/wesl, `Layer` model/lowering/printing/linking/execution); `Evidentc/Outcomes.lean` (429; `Decl`, `Requirement`, `Satisfies`, `FailureCase`); `Evidentc/Transform/Refusal.lean` (146; `Refusal.Kind`, `CheckedE`); `Evidentc/Transform/Pass.lean` (243; `Pass`, `Checked`); `Evident.Verification.Assurance` (`Status`, `derive`, `check`). Realization relations exist only in `experiments/realization-relations` (`Realization`, `Converts`, `RealizationRelations/Basic.lean:50,110`). A selector with cost exists only in the retained experiment `exp-realization-choice` (kamiazya/takakazu-retained @56df7de). Per-experiment generators choose their realization by hand. | — |

### How an operation or a type is added today

| Change | Files to edit (product) | Notes |
|---|---|---|
| Operation already in `Ir.Expr` (e.g. `select`) | `Frontend/Term.lean` (constructor + denote), `Frontend/Reify.lean` (match head constant), `Frontend/Translate.lean` (`toIr` case and `Exp.toIr_eval` case); `Frontend/Negative.lean` if controls change | Measured on a copy in phase 3: A +30/−11 in 3 existing files; C +56/−31 in 4 (`phase3/A-K6.diff`, `C-K6.diff`). |
| Operation not in the IR | the three above, plus `Ir.lean` (`Expr` constructor, `eval`, `checked`, `nonZero`/`below32` if relevant, `hasVar`, `reads`, `within`), `Ir/RustLower.lean`, `Ir/WgslLower.lean` and their `_eval` proofs, `Backend/Split.lean` `Op`, `Backend/Capability.lean` table and declarations, `Backend/RustLegal.lean`, `Backend/WgslLegal.lean`; rewrite passes that pattern-match `Expr` | Code reading; not exercised by any recorded experiment. |
| Type (carrier) | Today impossible without generalizing `Exp`/`Model`/`denote` (all fixed to `BitVec 32`), `Reify.isBv32` checks, and the statement template; a second carrier means a second template (A and B both needed one per carrier, phase 3). Different carriers in the IR are separate program families (`Program`, `ArrayProgram`, `F32Program`, `Ir/Params/U32`, `Ir/U64`) with their own lowerings. | Phase 3 added `UInt32` in a copy. |

---

## 5. #754 Exports, Layout and dependencies (M1–M9)

URL: https://github.com/kamiazya/takakazu/issues/754 (open). The M1–M8 files are local research files, **not committed**; M9 tooling is in #761 (`research/tree-shaking-ir/`).

- **Question.** Generate a single crate and a workspace with shared definitions from the same Lean declarations and requested API; runtime vs proof-only dependencies; exports as requirements; layout as a target plan; diagnose unsatisfiable privacy.

| Item | Comment | Result | Evidence |
|---|---|---|---|
| M1 graph from `Environment` | 7813179981 | Extractor (`ConstantInfo` type/value, `isProof`/`isType`) reproduces 78 expected edges, 0 missing, 0 misclassified, 1 extra (`_proof_1_1`): H1 "not met as worded". Kernel values carry **no recursion edges** (`evenS` closure drops `oddS`); LCNF has them but is already optimized and loses declarations in 10 of 18 closures, so **LCNF is not a usable dependency source**. Post-hoc `_unsafe_rec` substitution makes all 18 closures match. Macros leave no trace. Needs `importModules (loadExts := true)` + `enableInitializersExecution` for instance tables. Today's `model_frontend` refuses calls on variables, so library generation with calls cannot use it; it accepts 6 of Lib's 19 runtime functions. | Measured |
| M2 export-rooted DCE | 7813179981 | 4 root sets + full: closures match, `rustc -D warnings` passes, 256/256 vectors vs Lean interpreter. Negative control N2 (drop a struct) not detected by both checks. Closure check only catches deliberate drops, not extractor-dropped edges. | Measured (sample) |
| M3 layouts A–D | 7813748535 | Single crate, shared+2 user crates, closure-only crate, generated modules in hand crate: 0 mismatches, deterministic, hand files untouched; type identity across crates compiles; cycles, collisions (`fooBar`/`foo_bar`), ownership clobber, duplicated `Common` (E0308) all rejected. Public API independent of layout; visibility derived; **non-API helpers used across crates become `pub`** (Rust has no crate-list visibility). | Measured (exhaustive within fixture) |
| M4 incremental | 7813748535 | rlib embeds source path (needs `--remap-path-prefix`); layout change keeps logical evidence and redoes Rust evidence; incremental 2x slower than full (double import). | Measured / Inference |
| WESL note | 7813937773 | wesl 0.6.0: visibility exists only as a link-time check, output WGSL is flat; with `validate=false` collisions silently bind the wrong function; WGSL forbids recursion, narrowing a common Export; same Export must be laid out differently per target. | Observed / Measured |
| M5 proof on abstract model | 7814033116 | `dce_preserves`, `layout_preserves`, `dce_then_layout` (first-order Nat model with fuel); visibility is a target well-formedness condition only. | Proved (model only) |
| M6 checkers | 7814329928 | `closure_closed`, `mem_closure_iff`, `noCollision_iff`, `gen_correct`, `gen_none_iff`: closure algorithm and collision check discharge M5's hypotheses. | Proved (model only) |
| M7 single import | 7814719821 | Single-import incremental path removes the gap (ratios 0.93–1.13); outputs byte-identical 24/24. | Measured |
| **M8** large environment | 7819600812 | `Lean`+`Std` (2419 modules): 212,552 constants, 3.75M edges, 42.7 s, 1.98 GiB RSS; runtime edges 24%; UNKNOWN role 24.5%; 3,111 `_unsafe_rec` pairs, 99.7% differ from the kernel value; largest root closure 0.25% of the environment. **R4 triggered**: kernel-value closure is not a sound dependency set for compiled code without the `@[csimp]` table; projections/class methods, `ite`/`dite`/`cond` have no IR decl. | Measured (exhaustive over env; closures sample) |
| **M9** vs final IR | 7825769806; code in #761 `research/tree-shaking-ir/` | 392,837 IR decls. G_cs (kernel + `_unsafe_rec` + csimp edges) still misses 9 distinct items: X1 primitives introduced by Lean's lowering (`Nat.sub`, `Nat.shiftRight`, `Array.mkEmpty`, borrowed accessors; all `extern`) and X2 closed terms shared across declarations (`_closed_N`). Without `_unsafe_rec`, S4 misses 81 of 87. Excess 79–90% (AUX, PROJ, INST, ERASED, INLINED, NOIR). **"G_cs is a safe tree-shaking graph for Lean's runtime" refuted.** Candidate safety conditions §5: use G_ir for Lean-compiled code; `_unsafe_rec` mandatory; csimp at call sites; for another target, kernel+ur closure ∪ generator-introduced primitives under a closed classification (closed only post hoc); every `extern`/`implemented_by` needs a realization or refusal; target compiler is final check; never split shared closed terms. | Measured (sample) / Code reading / Inference |

- **Open.** Layout of generics, instances, recursion, `module` files; correspondence between the research printer and Evidentc IR beyond 3 leaf functions; Evidentc lowering theorems do not cover calls between declarations.

## 6. #759 library structure and execution plan (draft PR #761 holds X1 and architecture)

URL: https://github.com/kamiazya/takakazu/issues/759 (open). Architecture draft: https://github.com/kamiazya/takakazu/blob/ccr-b2f2e2dd-e5wfx1/research/architecture/README.md.

| Item | Comment | Result | Evidence |
|---|---|---|---|
| X1 A, B, D, B-fb, F | 7825838393 | Same Export and Layout files across plans; crate set, deps and roots equal; **root public signature changes under a GPU plan** (`&Gpu`, outer `GpuError`). A and D 0 mismatches on 307 cases + 70000-element input. Plan names only Lean declarations; generator rejects impossible plans (r1–r4). Automatic runtime fallback (B-fb) is a drop candidate; crate names in the plan are a drop candidate. Not expressible: a GPU realization that is a different Lean function related by a theorem (needs a new "substitution" concept); layout per compute site (case E); device-resident buffers across calls. | Measured (mock device first) |
| C and F fixtures | 7826164310 | One model, per-pixel CPU and per-word GPU forms, both in evidentc u32 IR (`01db6cc`); `pixelProgram_eval`, `wordProgram_eval`, `*Rust_eval`, `*Wgsl_eval`; `cpu_gpu_agree` relates layouts (depends on `bv_decide` native axioms). 13,369,344 exhaustive checks; 42 lavapipe images byte-identical. The byte-view correspondence had to stay **outside the IR**. `simp` unfolding of IR semantics used >8 GiB; `rfl` instant. | Proved / Measured (lavapipe) |
| lavapipe run | 7826244675 | B, F, B-fb real GPU path 0 mismatches; wrong-WGSL control 235 mismatches; 71 of 308 "Gpu" calls returned on host. | Measured (software Vulkan) |
| Maintainer decisions on 14 questions | 7827177253 | Design 1 now (consumer names compute site), goal design 3 (auto choice within explicit constraints); compute-site mapping is an Evidentc input, no new IR/DSL; CPU/GPU realizations declared in Lean allowed but no copy of the model just to move location; explicit guarded substitution is a research topic, **shared claim ID is not equivalence**; layout per site (case E) priority; physical API record and generated-file list prototypes; optional `wgpu`, CPU artefacts must not depend on it; reuse `Backend` capabilities and `Refusal.Kind`; byte views stay outside the IR; lavapipe evidence counts only for that environment; integer not generalized to float. Priorities P0 case E, P1 several realizations, P2 artifact contract, P3 execution-path evidence. | Decision |
| Case E (independent fixture) | 7827635809 | Four crates (shared, CPU, GPU, app): same 6-line public API, one model file, one shared type (E0308 control), removing GPU crate leaves model and generated files byte-identical. Function→target map and include paths hand-written. | Measured |
| GPU-dependency leaks | 7827798060 | Only the feature-resolved dependency graph caught every leak; dep-info and binary checks are insufficient. | Measured |
| Shared struct layout | 7827798273 | Only GPU read-back caught all 5 layout/byte-order mutants; naga/wgpu validation did not. | Measured |
| Buffer reuse | 7828058027 | Reuse cut buffer creation 92%, not bytes; value checks missed 3 of 4 mutants. | Measured |
| Pointer to #765 | 7828097512 | Summary of case E prototype. | — |

Architecture draft key points: Evident = Lean definitions and theorems only; alternatives = separate Lean definitions plus a theorem, both exported; Export = Lean declaration names + required claims; Evidentc derives closure (kernel + `_unsafe_rec`; extern via realization table or refusal), visibility, refusals; plan input = compute site per declaration only; runtime/downstream hand-written. Downstream requirements R1–R18 (§7) include R8 (per-pixel CPU vs per-word GPU linked by a theorem), R15 runtime coefficients, R16 multi-value results, R17 cross-module calls, R18 bit-exact for integers and tolerance for floats per target.

## 7. #761 execution plan and compiler IR (draft PR)

URL: https://github.com/kamiazya/takakazu/pull/761 (branch ccr-b2f2e2dd-e5wfx1 @ b8e04b2; to be kept for this research). Holds `research/execution-plan/` (X1 fixtures A, B, D, B-fb, F, wrong-WGSL control; plan file names only Lean declarations), `research/architecture/` (English and Japanese, 14 open decisions, §9 adoption candidates, §10 deferred), `research/tree-shaking-ir/` (M9 tools; 20 MB dump excluded). Results as in sections 5 and 6. Not verified: hardware GPU; any Evidentc guarantee on generated files.

## 8. #763/#764 and draft PRs #765–#768

| PR / issue | Question | Conclusions | Refuted / limits | Evidence |
|---|---|---|---|---|
| #765 case E (`research/case-e` @ abbdbed; `REPORT-en.md`) | Each compute site in its own crate: (L) layout with site qualifier vs (M) unchanged layout + declaration→site file + site→crate rule | Both express case E and give identical crates/APIs (by construction). Logical Export identical; 0 per-site Lean declarations, but emitted text duplicated per target; type identity across sites; CPU-only consumers have no wgpu/naga/pollster; under (M) a site change touches no Lean file, Export, dump or layout. | Falsified prediction: ambiguous duplicate rejected (check added post-registration). Generator ignored non-"none" fallback until review. GPU crate type-checked only. No claim that (M) needs fewer concepts. | Measured; code reading |
| #766 several realizations (`research/realizations` @ c4dc7ca; `REPORT-en.md`, `Realizations/Substitution.lean`) | Several realizations of one model, declared relations, guarded substitution checked over range, status, accuracy, failures | Three cases as separate Lean definitions + theorems: (a) per-byte vs per-word, (b) left-to-right vs pairwise sum (for any type with `Laws`: `Int`, `UInt32`), (c) exact vs wrapping vs checked vs fixed point. Reused unchanged: `Outcomes.Decl`, `Assurance.Status`, `Refusal.Kind`. Provisional layer (`Realization`, `Need`, `Compatible`, `Subst`, `select`, `diagnose`) in one file; 57 theorems, standard axioms; 7 mutants caught; `select_ok_mem` / `select_undeclared` = no implicit fallback. | **Mapping is name-based**: `select` matches (src, dst, need) strings; `src` and `relation` are unchecked strings; two needs with the same name and different contents are not distinguished; relation *between* two realizations is only indirect, through the need. H1 measure swapped in first draft (disclosed). `claimId_not_equivalence`: existing `check` accepts incompatible realizations sharing a claim id. `outcomesAllowed_ignores_req_space`. `meetsNeed_of_compatible` drops the failure kind. No code emitted; no cost; no automatic choice. Compared with `exp-realization-choice` (cost, automatic choice, manifests) but not merged. | Proved / kernel-decided / code reading |
| #763 → #767 artifact contract (`research/artifact-contract` @ a4f77bf) | Smallest machine-readable record to classify a regeneration (logical API, physical API, internal-only, compute-site-only, guarantee) | Record: logical Export, physical API, file list, shared layout, external deps, assurance-manifest hash (no copied claims). Naive diff 7/27; record 27/27 after fixes. | **Pre-registered run refuted (26/27)**; post-hoc 27/27 is not independent. Wrong kernel with same interface → internal-only. Compute-site class trusts the generator's self-report. Layout values are predictions (mixed-alignment control: 12 vs rustc 8). Some inputs (M3/M4 outputs) unpublished. | Measured |
| #764 → #768 execution path (`research/execution-path` @ 6fa608e) | Which per-call events let evidence state the path actually taken | Events in a caller-owned sink, `*_traced` variants, checker counts GPU evidence only for dispatch + readback + use; re-count 62 validation + 9 empty + 237 dispatched. lavapipe re-run (comment 7828444663): 237 GPU evidence, witness per-call counts consistent. | **H5 refuted** (traced CPU path 2.08× vs bound 2.0×). Self-reports: forged run caught only by wgpu-core log witness; replacement of the GPU value by a CPU value after `ResultUsed` caught by **nothing**. No hardware GPU. | Measured (test double; lavapipe) |

Per the user's instruction, #765–#768 are not to be merged; they stay open while referenced, then are closed after the research record is preserved on each issue.

## 9. #756 and #762 kinds of assured objects (other lane; status only)

- #756 (open), https://github.com/kamiazya/takakazu/issues/756: a claim cannot say whether it is about the exact model (ℝ), the finite-precision IR program, the generated text, or the environment; `--require stability=proven` is met by an exact-model proof in `experiments/wave-grid`. Study comment 7825727577: `Report.lean` has `Target × Layer`, but `--require` (`Claim.lean` `parseProfile`/`unmetRequirements`) matches id and status only; f32 emulation shows behaviour true at the exact level and false at the finite level, and environment-dependent (FTZ); `Assurance.derive` suffices to compose links if each link is a fixed entry; design (d): mandatory `Subject` beside `Target × Layer`, requirements `id@subject=status`.
- #762 (draft PR, open), https://github.com/kamiazya/takakazu/pull/762: prototype of (d) as an independent experiment; subjects `exact`, `finite:rne|keeps-representable|any`, `ast:<t>`, `text:<t>`, `env:<t>`; theorems `carry_status_le`, `carry_none_of_missing_bridge`, `not_satisfied_of_other_subject`; negative control `stability@text:rust=proven` unmet; 18 requirements, 11 met. Limits: `ast` has no arithmetic; `env` has no platform; a `refuted` claim can be outweighed by another claim with the same id. Adoption would change `Claim.lean`, `Report.lean` and every manifest.
- This inventory does not assume #756/#762 will change or complete.

## 10. #81 choosing between realizations

URL: https://github.com/kamiazya/takakazu/issues/81 (open).

- **Question.** Several realizations per model, each with its own manifest (claims, error bound, cost); build-time choice of the cheapest realization meeting a requirement profile; explicit naming possible; run-time switching out of scope (two named functions instead).
- **History.** Blocked by #73 (f32 error bound) and #80 (cost record) — comments 7297496780 and 7297498611. **Both #73 and #80 are now closed.** Comment 7813188232 asks whether a single realization selecting by input range (`q < τ ? C(q) : F(q)`) is in scope; needs harmless unselected branch (#360) because WGSL `select` evaluates both operands. Comment 7827767752 anchors #766's pre-registration; 7828162421 summarizes #766.
- **Prior art.** `exp-realization-choice` (retained repo): per-target table, automatic least-cost choice, manifests; its proven/assumed interaction (`status_requirement_refuses_both`) means f32 rows are `assumed` and fail `=proven`.
- **Open.** Product selector, cost-based choice, manifests of the chosen realization, merge of `exp-realization-choice` with #766's `Outcomes`-based compatibility.

---

## 11. Conditions that changed since earlier conclusions (Inference)

Everything in this section is **inference** from the records above; no experiment was run for it.

New requirements considered: (R-a) several realizations per model; (R-b) CPU/GPU execution plans with Export, Layout and Visibility separated; (R-c) the generated-artifact contract; (R-d) execution-path evidence; (R-e) shared libraries across Exports; (R-f) decimal or float models with mathematically equal procedures.

| Earlier refuted or deferred approach / verdict | Where | Could a new condition change the verdict? | Why |
|---|---|---|---|
| H-C hybrid refuted by trusted-line count | #689 phase 2, D1 | **Possibly, but only by a new criterion, not by re-reading the old one.** | D1 already demoted line counts to auxiliary. R-a and R-f need a semantic reference to a declaration (which realization of which model, under which need), which is exactly what C carried and A/B drop. #766's main defect is name-based matching; a C-style reference to the elaborated declaration/instance could replace strings. The old verdict stands under PHASE1 §4.1; a re-evaluation must pre-register a different criterion (e.g. "mapping by checked reference vs by string") and state that it is new. |
| H3-2: C needs more edits than A to add op + type | #689 phase 3 | **Possibly.** | The measured op/type (`select`, `UInt32`) were chosen because the IR already had them, and C was forced to edit `Frontend/Term.lean` because it emitted `Frontend.Model`. If R-a makes realizations the extension point (registering a realization theorem rather than adding an `Exp` constructor), the unit of extension changes and the count should be re-measured on a realization addition, not an IR-op addition. |
| Typeclass discovery for realizations (silent overlap by priority, local instance changes program) | #689 phase 2 (`overlap_silent`, `local_changes`) | **No for selection; yes as a reading aid.** | R-a makes overlap the normal case (one model, several realizations), which worsens the determinism problem. Execution plans (R-b) are chosen explicitly by maintainer decision 1 of #759. Typeclasses may still serve to read Lean's existing structure (laws, `Std.Associative`), not to pick a realization. |
| Kernel-checkable instance identity | #689 D2 | **No.** | R-a..R-f do not change the kernel's defeq identification. D2 already separates L3 correctness from L4 provenance. |
| Syntactic "instance written" rules (C′ gates) | #689 phase 3 | **Likely reduces their weight.** | R-a moves the decisive selection from the instance (L1/L4) to the requirement (L5): M3 showed `Int.instAdd` is the same for R2 and R3. If realization choice is keyed by need, provenance of the instance matters less; this supports SYNTHESIS option b(2) (provenance as an opt-in policy), but the N10/P3 conflict and "do not silently widen" still require an explicit decision. |
| Phase-1 view "`Expr` is not an IR" (B keeps Expr only to a fixed form list, then converts) | #689 phase 1, SYNTHESIS 2a/2f | **No.** | R-b, R-c and R-e need stable, serializable artefacts (Export names, plan, record, layout). M8/M9 show `Expr` and kernel graphs are toolchain-tied and miss compiler-introduced dependencies. Keeping `Expr` across the boundary remains unattractive; keeping a *declaration name* (as Export already does) is consistent. |
| LCNF as dependency source | #754 M1 | **No.** | Already optimized/inlined; R-e (shared definitions) needs the declarations LCNF drops. |
| Kernel-value closure as tree-shaking graph (without `_unsafe_rec`/IR) | #754 M1, M8, M9 | **No for Lean-compiled code; partly open for non-Lean targets.** | R-b/R-e add CPU vs GPU realizations whose dependencies are introduced by the chosen realization and backend lowering, not visible in kernel terms (M9 X1 class). This strengthens the M9 conclusion that dependencies must be taken after realization selection, plus generator-introduced primitives. |
| Visibility derivable from layout; non-API helpers leak as `pub` | #754 M3 | **No change in verdict; R-c gives a place to record it.** | The artefact record separates supported from accessible API (#767), so the leak becomes recorded rather than hidden. |
| Layout per compute site / crate names in the plan | #759 X1 (deferred), maintainer decision 6 | **Already re-opened** by decision and #765. | #765 shows both (L) and (M) work for one fixture; the user's new direction says crate mapping goes to Layout as optional configuration and the plan holds no Rust crate names, which matches design (M). |
| Automatic runtime fallback (B-fb) | #759 X1 drop candidate | **No.** | R-d (#768) shows labels without path evidence mislead; policy forbids implicit fallback. Declared, guarded substitution stays a separate research topic. |
| Substitution of a different Lean function via a theorem in the plan | #759 X1 "not expressible", deferred | **Yes, this is now the target.** | R-a and R-f require exactly "a different definition related to the model by a theorem". #766 expressed it at the Lean level but with string-named relations; the open question is the binding mechanism (name vs `Expr`/type vs attribute vs structure), not expressibility. |
| Byte-view correspondence outside the IR | #759 fixture C, decision 13 | **No change yet.** | Still Lean definitions + theorem; an IR construct only on a concrete safety/reuse problem. |
| `Frontend.Exp` as the frontend output (generic theorems) vs direct IR (per-model proofs) | SYNTHESIS 2e, open question 2 | **Open, with new weight.** | R-a/R-f need per-realization statements tied to one model; a closed `Exp` cannot hold several realizations or laws, while direct IR has no generic model. The decision could shift toward "model stays a Lean definition; each realization emits IR with its own per-realization theorem", but this is untested. |
| f32 models and float reassociation (N4/N5, `Float` has no `Std.Associative`) | #689 phases 1–2 | **No for reassociation; the evidence target changes.** | R-f asks for mathematically equal procedures with finite-precision error and bit-equality distinguished. #766 case (b) proves pairwise = left-to-right only for types with `Laws` (not binary32). #756/#762 show the claim must name its subject (exact vs finite vs text vs env); this belongs to the other lane and may not complete. |
| #81 blocked by #73 and #80 | #81 comments | **Yes, the blocking condition no longer holds** (both closed). | Cost and error records now exist in some form; whether they are usable for selection was not checked here. |
| #375 "two independent models through a shared frontend" | #375 done-when | **Not yet met; R-e raises it.** | Today's frontend has no other model users on main and refuses calls between declarations, so shared libraries (R-e) cannot go through it (M1). |

---

## 12. Facts most relevant to the decision (short list)

1. On main, `Exp` is closed at 16 BitVec 32 constructors in `Frontend/Term.lean`; `Reify` never reads instance arguments; laws, contracts, failures and calls between declarations have no place; `model_frontend` has no product users besides its own controls.
2. H-C (hybrid) was refuted only under a trusted-line rule that the maintainer later demoted to auxiliary (D1); A vs C edit counts (H3-2) were measured on an IR-op addition, not on a realization addition.
3. Instance identity is only defeq for the kernel (D2), and every syntactic "written" rule was bypassed; selection by requirement (M3) does not depend on instance identity.
4. B (direct `Expr` walk) works with one template per carrier and keeps law witnesses in proofs; the candidate direction is B + narrow argument checks + C's law registry, not adopted.
5. M3/4b: one `Int` model, two realizations, an axiom-free `choose`, per-outcome proofs to the Rust AST; refusal exists only in Lean; generated Rust has no input contract.
6. #766: realizations as plain Lean definitions + theorems work with existing `Outcomes`, `Status`, `Refusal.Kind`; the binding is by strings, and the relation between two realizations is not modelled.
7. Typeclass discovery silently resolves overlaps and is changed by local instances; an explicit registry refuses both.
8. Kernel-term dependency graphs are unsound for runtime tree shaking without `_unsafe_rec`, csimp at call sites, and generator-introduced primitives; LCNF is unusable; dependencies depend on the chosen realization.
9. Export as Lean declaration names is independent of layout and plan, but the physical API changes under a GPU plan; only the resolved dependency graph and GPU read-back caught leaks and layout errors; path labels without witnesses mislead.
10. #81's blockers (#73, #80) are closed; claim subjects (#756/#762) are a separate lane, and existing `--require` matches id and status only.
