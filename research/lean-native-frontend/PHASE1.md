# A Lean-native semantic frontend: phase 1 (inventory, comparison, pre-registration)

Research for issue [#689](https://github.com/kamiazya/takakazu/issues/689) ("Investigate a
Lean-native semantic frontend and extensible proof-backed realization without duplicating Lean
operations"), a follow-up of the frontend research [#375](https://github.com/kamiazya/takakazu/issues/375).
This document is read-only research: it changes no module, check, dependency or guarantee. The
hybrid design (C) below is a **hypothesis to be tested in phase 2**, not an adopted design.

## Pins and conventions

| Item | Pin |
| --- | --- |
| Repository | `main` at `07df11b` ("Placement policy version 6 …", #685) |
| Lean | `leanprover/lean4:v4.36.0` (`lean-toolchain`); sources read from the installed toolchain, `src/lean/…`, which correspond to `https://github.com/leanprover/lean4/blob/v4.36.0/src/…` |
| Qq | `leanprover-community/quote4` at `ff055a2fcc835935e0ae607339b455a5f5896b4b` (the revision that mathlib `fc4f59e5`, tag `v4.36.0`, pins in `experiments/binary32-real/lake-manifest.json` and three others). Read from its sources only; **not** added as a dependency of anything |
| Issues read | #689, #375, #373, #302, #360, #374, #376, #567, with all comments, as of 2026-12-16 |

Every statement is marked:

- **Fact** — taken from the cited file and line at the pin, or from the cited issue.
- **Observed** — seen in a scratch run made for this study (Lean v4.36.0, x86_64 Linux) of a copy
  of `Evidentc/Frontend/Term.lean` and `Reify.lean` with the import of `Evidentc.Ir` removed
  (appendix A). The run is **not recorded by a check**, so under the repository's claim rules its
  status is `unknown` until phase 2 repeats it as a recorded control.
- **Judgement** — the author's reading or proposal.

## 1. Inventory of the frontend at `07df11b`

### 1.1 What exists (Fact)

| Module | Content |
| --- | --- |
| `Evidentc/Frontend/Term.lean` | `Exp n` (`:29`): a closed vocabulary of 16 constructors over `BitVec 32` (`var` with a proof `i < n`, `lit`, `xor and or not add sub mul div rem`, `shl shr rotl` by a constant `Nat`, `shlBy shrBy` by a `BitVec 32`). `Body` (`:56`, `ret` / named `let_`), `Model` (`:62`, parameter names and a body). Denotation `Exp.denote` (`:75`), `Body.denote` (`:94`), `Model.denote` (`:99`): exact `BitVec 32` arithmetic. |
| `Evidentc/Frontend/Reify.lean` | The command `model_frontend M from f` (`elabModelFrontend`). `reifyExp` (`:78`, `partial`) and `reifyBody` (`:115`, `partial`) map an elaborated `Lean.Expr` to a term of `Exp`/`Body` by head-constant matching: `binOps` (`:72`) maps `HXor.hXor`, `HAnd.hAnd`, `HOr.hOr`, `HAdd.hAdd`, `HSub.hSub`, `HMul.hMul`, `HDiv.hDiv`, `HMod.hMod` (each at arity 6) to a constructor; shifts, `Complement.complement`, `BitVec.rotateLeft`; literals are any closed `OfNat.ofNat`/`BitVec.ofNat`/`NatCast.natCast`/`Nat.cast` application (`:111`). Types are tested with `isDefEq` against `BitVec 32` under `withNewMCtxDepth` (`isBv32`, `:52`). It adds `M` with `addAndCompile` (`:155`) and then `M.denote_eq : ∀ x₁…xₖ, M.denote [x₁,…,xₖ] = f x₁ … xₖ` with proof `Eq.refl` (`:161`–`:162`), checked by the kernel. |
| `Evidentc/Frontend/Translate.lean` | `Model.toProgram` (`:65`) to `Ir.Program`, refusing duplicate names (`boundTwiceMessage` `:48`, `duplicateParamMessage` `:52`); `Model.toChecked` (`:73`) adds `Ir.Program.checked` (`Evidentc/Ir.lean:636`). Theorems: `Exp.toIr_eval` (`:111`), `Body.toIr_eval` (`:131`), `Model.toProgram_eval` (`:171`), `Model.toChecked_checked` (`:187`), `Model.toChecked_toProgram` (`:197`), `Model.toChecked_of_not_checked` (`:209`), `Model.toRust_eval` (`:215`), `Model.toWgsl_eval` (`:223`), `Model.toChecked_lowerings` (`:230`). |
| `Evidentc/Frontend/Negative.lean` | Controls: rebinding (`shadow_rejected`, `scopeOuter_rejected`, `scopeOuterNaive_refuted`), parameter order (`sub2_program`, `sub2Swapped_refuted`, hand-written), scope (`#guard_msgs` on `Exp 1 := .var 1`), type (`typed`, `natLet`), narrowed domain (`shiftBy_refused`, `masked_accepted`, `masked_refuted`), unsupported terms (`cond`, `callsRotl`, `innerLet`, `pointFree`). |

Axioms (Fact, `tests/library/axioms/Evidentc.Frontend.Translate.txt` and `…Negative.txt`): every
listed theorem depends on a subset of `propext`, `Classical.choice`, `Quot.sound`. The generated
`M.denote_eq` theorems are **not** in the inventory, because they have no declaration range
(stated in the header of `Reify.lean`).

### 1.2 What the frontend accepts and what it discards

| Information in the elaborated definition | Kept? | Where (Fact) / Comment |
| --- | --- | --- |
| Operation identity (head constant) | Collapsed to one of 16 constructors | `binOps` and the shift/complement/rotate cases. `HAdd.hAdd` becomes `Exp.add` whatever else the application carries. |
| Type arguments of the head (`α β γ` of `HAdd.hAdd`) | Discarded | Only the *result* type of every subterm is tested to be defeq to `BitVec 32` (`reifyExp`, `isBv32`); the arguments `0–2` are not read. |
| Universe levels of constants | Discarded; universe-polymorphic definitions refused | `ci.levelParams.isEmpty` (`:138`). Levels of constants inside the body are never read. |
| Instance arguments (argument `3` of `HAdd.hAdd`) | **Discarded, not checked** | `e.getArg! 4`, `e.getArg! 5` are read; argument `3` is not. See 1.3. |
| Binders | Parameter names (as strings, `eraseMacroScopes`) and order; top-level `let` names | Binder info (implicit, instance-implicit) is not kept; any parameter not of type `BitVec 32` is refused (`:150`). Inner `let`, conditionals, `fun` refused. |
| Calls of other definitions | Refused on variables; **inside a closed literal, kept as an opaque constant** | Header of `Reify.lean`: `BitVec.ofNat 32 (helper 4)` becomes `Exp.lit (…)`. |
| Laws (associativity, identity …) | None | No law or contract reference exists in `Exp`, `Model` or `Ir.Program`. |
| Contracts / declared failures | None | `Evidentc/Outcomes.lean` (`Decl`, `Requirement`) is not connected to the frontend. |
| Source location | Errors at the command; no per-term position in `Model` | |

### 1.3 What is proven, and what the guarantee rests on

- **Fact.** The kernel checks `M.denote_eq` by definitional unfolding (`Eq.refl`), so a reifier that
  builds the wrong `Exp` term makes the command fail. The header of `Reify.lean` calls the reader
  "not trusted" on this ground.
- **Fact.** `Model.toProgram_eval` is one generic theorem for every model; `Model.toRust_eval` and
  `Model.toWgsl_eval` compose it with the existing lowering theorems. The frontend's domain
  hypothesis (`args.length = m.params.length`) stays a consumer hypothesis, as #373's maintainer
  answer (question 4) requires.
- **Observed (appendix A).** A non-standard instance on the same carrier,
  `SubAsAdd : Add (BitVec 32) := ⟨fun a b => a - b⟩`, used as `@HAdd.hAdd _ _ _ (@instHAdd _ SubAsAdd) a b`,
  is reified to `Exp.add` without a diagnostic. The command then fails with a **kernel** error
  (`(kernel) declaration type mismatch, '…denote_eq'`), not a fragment diagnostic naming the
  instance. The model constant added by `addAndCompile` before the theorem **remains in the
  file's environment**: in the same file, `addOddModel.denote [5, 3]` evaluates to `8#32` while
  `addOdd 5 3` is `2#32`. The build of that file fails, so the library cannot ship it; but the
  soundness of the instance case rests only on the kernel check of the generated theorem.
- **Observed.** An instance that is definitionally equal to the standard one
  (`⟨BitVec.add⟩`) is accepted and its `denote_eq` depends on `propext` and `Quot.sound` only. This
  is sound (the values agree) but shows that the frontend identifies instances **up to kernel
  defeq**, not by identity.
- **Judgement: the trusted part of the current reifier is the statement, not the term.** Meta code
  writes the *type* of `denote_eq` (`:158`–`:160`: `Model.denote M [xs] = f xs` with `f` the
  constant resolved from the command). The kernel checks the proof of whatever statement is
  written. A reader that wrote a different right-hand side would be checked against that
  statement. Today the statement is short and fixed, so the trust is small; any alternative must
  keep the statement built from a fixed, reviewable template.

### 1.4 Where realization decisions are made today (Fact)

- **Carrier = machine type.** The fragment fixes `BitVec 32` (`Term.lean` header). No mathematical
  type is realized; the choice was made by the model author when writing `BitVec 32`.
- **Target-independent and target-specific checks are mixed** in `Ir.Program.checked`, which
  `Model.toChecked` requires; #373 (third-target comment, 2026-12-16) records that it mixes the
  portable domain with Rust/WGSL rules, and `Evidentc/Backend/Split.lean` splits it.
- **Per-target capability** is decided by `Backend.legalize` (`Evidentc/Backend/Capability.lean`,
  `Level`, `Relation` with `exact`/`upToNaN`/`boundedUlps`, `Assurance`, `Diagnostic`), and refusals
  are classified by `Refusal.Kind` (`Evidentc/Transform/Refusal.lean`).
- **Composition** of lowerings and rewrites is by `Lang`/`Pass`/`Checked`
  (`Evidentc/Transform/Pass.lean`), including `Checked.sound_after` (#666).
- **Law-dependent transformations** exist only as generic theorems under Lean core law classes
  (`Std.Associative`, `Std.LawfulIdentity`, … in `Evidentc/Outcomes/Batch/Laws.lean`, e.g.
  `foldl_groups`, `schedule_independent`) and in experiments; none is wired to the frontend.
  Floating-point reassociation by a WGSL implementation is the subject of
  `experiments/wgsl-reassociation`.

## 2. Lean primary sources relevant to the comparison (Fact, v4.36.0)

| API | Location | What matters here |
| --- | --- | --- |
| `Lean.Expr` | `src/Lean/Expr.lean:298`; `const (declName : Name) (us : List Level)` `:360`; `mdata` `:446` | An untyped tree: constants carry name and levels; applications do not record which arguments are instances; `mdata` must be consumed. No type is attached to a node. |
| `instantiateMVars` | `src/Lean/MetavarContext.lean:659` | Needed before reading an elaborated value with assigned metavariables. |
| `inferType`, `whnf` | `src/Lean/Meta/Basic.lean:1042`, `:987` (`@[extern]` opaque, implemented in Lean) | Meta-level; their answers are not kernel facts. |
| `isDefEq` | `src/Lean/Meta/Basic.lean:2723` (doc `:2711`) | Assigns metavariables of the current depth unless wrapped in `withNewMCtxDepth`; answer depends on transparency. A meta `true` is not a proof. |
| `getFunInfo` | `src/Lean/Meta/FunInfo.lean:137`, `ParamInfo` in `Basic.lean` | Recovers which argument positions are instance-implicit. Observed: for `HAdd.hAdd` the instance flags are `[false,false,false,true,false,false]`, and the instance argument of `a + b : BitVec 32` is `instHAdd (BitVec 32) (BitVec.instAdd 32)`. |
| `synthInstance?` | `src/Lean/Meta/SynthInstance.lean:1348` | Typeclass discovery, with local instances from the context (`localInstances`, `Basic.lean:578`). |
| Instances registry | `src/Lean/Meta/Instances.lean:95` | `instanceExtension` is itself a `SimpleScopedEnvExtension` with a discrimination tree and priorities (`:53`). |
| `registerBuiltinAttribute` | `src/Lean/Attributes.lean:69` | Only during initialization (`:74`); `AttributeKind` `global | local | scoped` (`:44`). Tag and parametric attributes `:175`, `:244`. |
| `registerSimpleScopedEnvExtension` | `src/Lean/ScopedEnvExtension.lean:348` | Scoped entries; persisted in `.olean`. |
| `registerEnvExtension` | `src/Lean/Environment.lean:1813`–`:1830` | Only during initialization; "by default, extension state is *not* stored in .olean files". So a registry must live in a module imported before use. |
| `addDecl` | `src/Lean/AddDecl.lean:241` | The kernel checks a declaration when it is added; this is the only kernel-checked step of a frontend. |
| `Lean.ToExpr` | `src/Lean/ToExpr.lean:27` | Turns a meta value into an `Expr` denoting it; how a reified IR value is put into a declaration. |
| `Std.Associative`, `Std.LawfulIdentity` | Lean core `Init` | Observed: `#synth` finds `BitVec.instAssociativeHAdd` and `Int.instAssociativeHAdd`; for `Float` it **fails to synthesize**. |

**Qq at `ff055a2f` (Fact).** `README.md`: `QQ α` is `Expr`; "The intended meaning of `e : QQ t`
is that `e` is an expression of type `t` … This invariant is not enforced though, but it can be
checked with `QQ.check`." `Qq/Typ.lean`: `Quoted.unsafeMk`, and `QuotedDefEq`/`QuotedLevelDefEq`
with `unsafeIntro`. `Qq/Match.lean` (header and `:292`): `~q()` matching is "up to reducible
defeq", and an instance in a pattern matches "specifically … against the provided `inst`";
matching an arbitrary instance needs an explicit `$inst` antiquotation. **Judgement:** Qq is a
meta-level typing discipline that reduces mistakes in building and matching `Expr`; it adds no
kernel guarantee and does not change the trust base. Its instance-matching rule is the behaviour
a hybrid needs, but the same check is a few lines of core `Meta` (`getFunInfo` plus an identity
or `isDefEq` test). Evidentc depends on Lean core only (`AGENTS.md`), so Qq would be a new
dependency, which #689 does not authorize; phase 2 does not use it.

## 3. Comparison of the three approaches

All three keep the Lean definition as the source of truth and end in an **existing IR family**
(`Ir.Program`, …) through the existing `Checked` lowerings. They differ in what sits between.

**(A) Extend the deep embedding.** Add constructors to `Exp` (or new term languages per carrier)
and cases to the reifier.

**(B) Operate on elaborated `Lean.Expr` directly.** Meta code walks `Expr` and emits an IR value,
with no intermediate typed term; correctness by a per-model theorem relating the IR's evaluation
to `f`.

**(C) Hybrid (hypothesis).** Keep `Expr`, the local context and the environment until the
realization boundary; represent each operation by a **semantic reference** (declaration name,
universe levels, explicit type arguments, the instance argument term, and any law witness term);
look realizations up in an explicit registry of *kernel-checked theorems*; cross into an existing
IR family through a checked boundary whose output is closed Lean data, with a kernel-checked
per-model correspondence theorem built from the registered theorems.

| Criterion | (A) deep embedding | (B) direct `Expr` | (C) hybrid |
| --- | --- | --- | --- |
| Operation identity | Collapsed to constructors (fact for the current `Exp`). Keeping it means one constructor per operation × instance, duplicating Lean's vocabulary | Available while walking; lost at the IR unless recorded | Kept as a reference to the Lean declaration until the boundary; the boundary records which reference each IR node realizes |
| Type args, levels, instances | Discarded or re-encoded as tags | Available; meta code must read them, nothing forces it to | Part of the reference; an unregistered instance is a diagnostic, not a kernel error |
| Binders | Well-scoped by construction (`Exp n`, fact) | Free variables of the local context; scope must be checked by hand | Local-context variables at the front, de Bruijn/named IR variables after the boundary; scope is re-established by the boundary's correspondence theorem |
| Law references | Would need a law-tagged constructor and a proof field | Meta code may *read* `Std.Associative` instances; nothing ties them to the result | The rewrite's proof term contains the law witness, so the law appears in the certificate's dependency closure (Judgement; to test) |
| Trust base | Kernel; generic theorems (`toProgram_eval`) proven once; reifier untrusted except the statement template | Kernel plus a per-model theorem; if that theorem is proven by `rfl`/`decide` the meta code is untrusted except the statement; otherwise meta code that "knows" the IR's semantics becomes trusted | Kernel; registry entries are theorems, so a false entry cannot be registered without an axiom (caught by the axiom check); meta code trusted only for the statement template and for which reference a diagnostic names |
| How correctness is stated | Generic denotation theorem for the embedding + per-model `denote_eq` by `rfl` (today) | Per-model `eval (reify f) xs = f xs`, by `rfl`/`decide` (defeq-only) or by a meta-built proof | Per-model certificate: a proof term assembled from registered theorems (congruence + per-operation correspondence + optional law rewrite), checked by `addDecl`. Generic `Checked` theorems from the boundary on |
| Relations beyond equality | `denote` is a function: exact only | Possible, but no shared shape | Registry entries carry a relation kind (exact / representation map / refinement / approximation) that must match the theorem's statement, aligned with `Backend.Relation` and the `Checked` shapes A–F of #373 |
| Extensibility | Edit the inductive, the reifier, every proof by cases | Edit the walker | Add a declaration (a theorem with an attribute) in any module that imports the registry; no edit of the frontend (Judgement; to test) |
| Ambiguity / coherence | None (closed) | Ad hoc | Registry: more than one applicable entry is an error unless one is declared to take precedence; typeclass discovery would instead pick by priority silently (see 3.1) |
| Local instances | Refused | Appear as free variables | A free-variable instance has no global identity: refused, or kept abstract as a parameter (specialization by the caller) |
| Stability | `Exp` is ordinary data; stable | `Expr` is not a portable, intrinsically well-typed IR (fact: untyped tree, `mdata`, metavariables); bound to the toolchain and environment | `Expr` never crosses the boundary; what crosses is IR data plus a record of declaration names, toolchain and the dependency's revision |
| Cost | Grows with vocabulary × carriers; proofs by cases grow | Small code; cost moves to per-model proofs (`rfl` cost grows with the term) | One registry, one boundary per IR family; per-operation theorems; proof-term size per model (unknown, to measure) |
| Diagnostics | Good for the closed fragment (fact: `Negative.lean`) | Ad hoc | Must name the reference (declaration, instance) that has no realization; to test |

### 3.1 Registry by attribute versus discovery by typeclass (Judgement, from the Fact rows of section 2)

- **Typeclass discovery** (`class Realizes (op) …` with instances, found by `synthInstance?`)
  reuses Lean's machinery, local instances included, but resolves overlap by priority and order
  without a diagnostic, and can find an instance through unfolding at instance transparency,
  which reintroduces identification "up to defeq". It also allows a `local instance` to change a
  realization inside one section, invisibly to the evidence record.
- **An explicit registry** (a `SimpleScopedEnvExtension` keyed by head constant, filled by an
  attribute on theorems) is what Lean itself uses for instances, but under our control: every
  match can be enumerated, more than one match can be refused, the theorem name is the evidence
  name recorded in `Backend.Capability.evidence`, and `scoped`/`local` kinds can be refused for
  strict compilation. It must be registered with `initialize` in a module imported before use
  (fact, `Environment.lean:1813`), so tests of the registry need two modules.
- **Termination.** Both lookups are finite; the walk over `Expr` is structural but written
  `partial` today (fact, `Reify.lean:78`). A fuel bound or structural recursion on the `Expr`
  size would make termination explicit (Judgement).
- **Proposal for phase 2:** registry by attribute; typeclass discovery is the comparison arm.

### 3.2 Interaction with neighbouring issues (Judgement unless cited)

- **#302 (realization).** Distinguish *mathematical specialization* (instantiating a polymorphic
  definition at a carrier and an instance, e.g. `sum4 (α := BitVec 32)`, which changes nothing
  semantically) from *representation selection* (realizing `Int` by `u32` words, a refinement
  with a domain or a declared failure). (C) records the first as part of the reference (type
  arguments and instance) and leaves the second to a registered relation of kind
  representation-map or refinement, i.e. to the existing `Realization`/`Preserves₂` notions of
  `experiments/realization-relations` (fact: `Basic.lean:50`, `:63`), not to a new planner.
  The three cases of #302's third-target comment (type carries the invariant / boundary check
  with declared failure / check removed by proof) become values of the relation kind.
- **#360 (failure).** An operation whose realization is partial (overflow of a fixed width for
  `Int`) has a registered relation whose domain is explicit; outside it the result is a declared
  failure (`Outcomes.Outcome.err`) or a refusal, never a narrowed domain. Compile-time refusals
  use `Refusal.Kind`; run-time outcomes stay observations (fact, `Refusal.lean` header).
- **#374 (capability).** The registry says *which IR operation realizes which Lean operation*;
  the backend's `Capability` says *how a target realizes the IR operation*. They must not
  duplicate each other: no target fact enters the registry, and the registry's evidence names
  feed `Capability.evidence` only at the IR level.
- **#376 (transform contracts).** The boundary is one more `Checked` (or `CheckedE`) pass whose
  source language is "the Lean definition" (inputs = the parameters, observation = `f xs`) and
  whose target is an existing IR family. Its program-dependent domain stays a consumer theorem
  (maintainer's answer, #373 question 4).
- **#567 (using laws in optimization).** A law-dependent rewrite (reassociation) is admissible only
  when a law witness for **the exact operation and instance** is found (e.g. a term of
  `Std.Associative (· + · : BitVec 32 → …)`) and the rewrite's correctness is exact equality
  under that witness. Floating point has no such instance in core (observed), so it is refused by
  default; an instance created by an `axiom` would be visible in the axiom inventory and rejected
  there. The rewrite composes with lowerings through `Checked.sound_after` (fact, #666), whose
  `spec ≠ id` case must stay distinct from exact preservation (maintainer's answer on #373).
- **Self-compilation boundary.** Lean-native processing (reading `Expr`, the registry, building
  proof terms) depends on Lean's elaborator and kernel and stays in Lean. What a future
  generated Rust core would consume is what crosses the boundary: closed IR values (already plain
  inductive data; `Evidentc/Json.lean` exists) and evidence records. (C) puts the boundary
  exactly there; it needs no Rust port of Lean and no universal IR (#373 scope, 2026-12-17).

## 4. Pre-registration for phase 2 (a bounded prototype)

Phase 2 runs on the research branch `research/lean-native-frontend` with a draft pull request
not meant to merge (#604, #589). It edits no file under `Evidentc/`, `std/`, `tests/`, `scripts/`,
`governance/` or `.github/`; the prototype lives under `research/lean-native-frontend/` as a Lake
package that requires the repository root by `path` and Lean core only. No new dependency.

### 4.1 Hypotheses

- **H-C (main).** For the bounded models of 4.2, the hybrid (C) carries (i) the operation's
  declaration identity, (ii) its instance argument and (iii) a law reference from the Lean
  definition into an existing IR family (`Ir.Program`), with a per-model correspondence theorem
  checked by the kernel, depending only on `propext`, `Classical.choice`, `Quot.sound`; and the
  amount of **trusted meta code** (code whose output enters a theorem statement unchecked, or
  decides which reference a refusal names) is **no larger** than in the current reifier, counted
  as in 4.4.
- **H-C2.** Adding the realization of a new declaration/instance requires only a new theorem with
  the registry attribute, with no edit of the walker, the boundary or existing proofs.
- **H-A (alternative).** Extending `Exp` with an instance tag and a law-tagged constructor gives
  the same preservation at equal or lower trusted code and proof effort. H-C is refuted on
  extensibility if H-A needs no more edits per added operation than H-C2.
- **H-B (alternative).** A direct `Expr`-to-IR walker with a per-model `rfl` theorem preserves the
  same information. H-C is refuted on necessity if H-B reaches every acceptance criterion with
  less code and the law reference still appears in the theorem's dependency closure.

H-C is **refuted** if any of: the correspondence theorem cannot be kernel-checked for the monoid
model; the law witness does not appear in the certificate's dependency closure; a negative
control of 4.5 is accepted; the trusted-code count exceeds the baseline; the existing Frontend
statements would have to change.

### 4.2 Bounded models

1. **M1 — BitVec 32 baseline.** The definitions of `Evidentc/Frontend/Negative.lean` and one
   accepted model (`sub2`, `masked`) read by the hybrid, reaching `Ir.Program` and the existing
   `Model.toRust_eval`/`Model.toWgsl_eval` (or the `Checked` instances) with **identical** IR
   programs to the current frontend (compared by `rfl` on the produced `Ir.Program`).
2. **M2 — Abstract monoid with a law witness.** A polymorphic definition, e.g.
   `def sum4 {α} [Add α] (a b c d : α) : α := ((a + b) + c) + d`, specialized at
   `α := BitVec 32` with the standard instance. The reassociation to `(a + b) + (c + d)` is
   performed only with the witness `BitVec.instAssociativeHAdd`; the produced program's theorem
   relates it to `sum4` and has the witness in its dependency closure.
3. **M3 (optional) — exact `Int`.** The same `sum4` at `α := Int`, realized as a refinement into
   `u32` words with an explicit domain and a refusal (or declared failure) outside it, reusing
   `Realization`/`Preserves₂` notions. Stops at the IR; dropped first if the budget is reached.

### 4.3 Acceptance criteria

- AC1: no edit to existing modules; the existing Frontend theorems and their axiom shards are
  unchanged.
- AC2: every produced correspondence theorem is checked by the kernel via `addDecl`, with only the
  three standard axioms; no `native_decide`/`bv_decide`; generated theorems are listed in the
  prototype's own `Axioms.lean` (they have no declaration range, so the library inventory would
  miss them).
- AC3: the statement of each produced theorem is built from one fixed template and pinned by a
  `#guard_msgs` test of its `#check` output.
- AC4: each refusal is a diagnostic that names the declaration or instance (not only a kernel
  error), classified by `Refusal.Kind`; and no declaration of a refused model is left in the
  environment.
- AC5: M1 and M2 both reach an existing IR family through existing checked paths.
- AC6: report proof effort (lines), duplicated definitions, supported fragment, build time and
  peak memory under the repository's memory bound, and dependency footprint, for (A), (B) and (C)
  where implemented.

### 4.4 Trusted-code measure (fixed now)

Count the lines of meta code whose output enters a declaration's **type** without being
determined by a fixed template, plus the lines that decide which reference a diagnostic names.
Baseline: in `Reify.lean` at `07df11b`, the construction of the statement (`:158`–`:160`) and
the resolution of `f` (`:136`); the walker (`reifyExp`, `reifyBody`) counts zero because its
output is checked. Proof-building code counts zero. Counted by hand from the diff, recorded with
the file and lines.

### 4.5 Negative controls (each must be refused, with the expected diagnostic)

| # | Control | Expected |
| --- | --- | --- |
| N1 | Wrong variable binding: a rebinding as in `shadow`; parameters exchanged | Refused as today (`boundTwiceMessage`), or the produced program differs and its theorem fails to check; hand-written swapped program refuted |
| N2 | Type/scope mismatch: a `Bool` parameter, a `Nat` let, a term of another carrier | Refused, naming the parameter or term |
| N3 | Lost or wrong instance: `SubAsAdd` on `BitVec 32` through `+` | Refused **before** the kernel, naming the instance; no model constant left (today: kernel error and a leftover constant, observed) |
| N4 | Law without witness: reassociation of `-` on `BitVec 32`, and of `+` on `Float` | Refused: no `Std.Associative` witness for that exact operation |
| N5 | Law from an axiom: `axiom fakeAssoc : Std.Associative (α := Float) (· + ·)` | The reassociation may elaborate, but the axiom check of the prototype fails, naming `fakeAssoc` |
| N6 | Ambiguous realization: two registered theorems for the same reference | Refused, naming both |
| N7 | Unsupported or noncomputable term: a conditional, an `opaque` definition, a call of an unregistered function | Refused, naming the term |
| N8 | Silently narrowed domain: `shiftBy` (amount not bounded) and the masked rewrite | Refused with the IR check's message; the mask is never inserted (`masked_refuted` stays) |
| N9 | Stale environment: a registry entry whose theorem statement no longer matches the current definition (redefined in a later module) | Refused at registration or at use |
| N10 | Local instance: an instance introduced by `local instance` or as a section variable | Refused for strict compilation, or kept abstract; never mapped to the global standard instance |

### 4.6 Budget and stopping rule

At most about 600 lines of Lean for the prototype (registry, walker, boundary, M1, M2, controls),
200 more for M3. If H-C fails AC2 or AC3 on M2 within the budget, stop and report it as refuted or
unknown with the attempt kept on the branch.

## 5. What this phase does not establish

- No prototype exists; every statement about (C) is a judgement to be tested.
- The observations of appendix A are from an unrecorded scratch run; phase 2 repeats N3 as a
  recorded control.
- The cost of kernel checking per-model certificates versus `rfl` is unknown.
- Whether declaration names are stable enough across toolchain upgrades to serve as evidence
  identities is unknown; renames in Lean core are a known source of breakage when the toolchain
  moves, so the record must bind the toolchain and dependency revisions.
- No claim is made about the intent of a model's author: every theorem relates the elaborated
  definition.

## Appendix A. Scratch probe (Observed, unrecorded)

A file containing `import Lean`, then `Term.lean` without its first line and `Reify.lean` without
its first two lines (at `07df11b`), then:

```lean
namespace Probe
open Evidentc.Frontend
def addStd (a b : BitVec 32) : BitVec 32 := a + b
model_frontend addStdModel from addStd                       -- accepted
def SubAsAdd : Add (BitVec 32) := ⟨fun a b => a - b⟩
def addOdd (a b : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ SubAsAdd) a b
model_frontend addOddModel from addOdd
-- error: (kernel) declaration type mismatch, 'Probe.addOddModel.denote_eq' …
#eval addOddModel.denote [5, 3]   -- 8#32  (the model constant remains)
#eval addOdd 5 3                  -- 2#32
def AddViaMethod : Add (BitVec 32) := ⟨BitVec.add⟩
def addSame (a b : BitVec 32) : BitVec 32 := @HAdd.hAdd _ _ _ (@instHAdd _ AddViaMethod) a b
model_frontend addSameModel from addSame                     -- accepted
#print axioms addSameModel.denote_eq                          -- [propext, Quot.sound]
end Probe
#synth Std.Associative (α := BitVec 32) (· + ·)   -- BitVec.instAssociativeHAdd
#synth Std.Associative (α := Int) (· + ·)         -- Int.instAssociativeHAdd
#synth Std.Associative (α := Float) (· + ·)       -- failed to synthesize
```

Run with `lean` from toolchain `leanprover/lean4:v4.36.0` on x86_64 Linux. The same file also
printed `getFunInfo` for `HAdd.hAdd` (instance-implicit flags `[false,false,false,true,false,false]`)
and checked that `Std.Associative.assoc`, `Std.LawfulIdentity`, `registerSimpleScopedEnvExtension`,
`registerBuiltinAttribute`, `synthInstance?` and `Lean.toExpr` exist with the signatures cited
in section 2.
