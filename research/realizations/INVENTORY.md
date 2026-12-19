# Inventory: existing concepts for realization, claim, requirement, capability and refusal

Source: `kamiazya/takakazu` at `6b164d73e5a49c77f670fe5cf2b77b9c71417a17` (main, 2026-12-17T16:25:16Z).
Read-only, by code reading of the files below (fetched with `gh api .../contents/<path>?ref=<sha>`).
Every statement here is **[code reading]** unless marked otherwise. Nothing was built for this inventory.

## 1. Realization

| Concept | File | Short quote | Covers |
|---|---|---|---|
| `Realization D R` (`rel : R → D → Prop`) | `experiments/realization-relations/RealizationRelations/Basic.lean` | "`rel r d` says that the representation value `r` stands for the domain value `d`" | one domain, one representation; many-to-many |
| `Realization.Preserves₂ ρ valid op impl` | same | "`impl` preserves `op` on `valid`: related arguments in `valid` give related results" | an operation preserved on a **domain of validity** |
| `Preserves₂.mono` | same | "Preservation on a domain of validity holds on every smaller one." | narrowing the input domain is safe; widening is not |
| `Realization.Converts`, `Converts.preserves` | same | "`c` converts the representation `R₁` of `D` to the representation `R₂` of `D` and keeps the value" | two representations of one domain |
| `approx val e`, `IsRounded.comp`, `IsChecked.comp` | `.../RealizationRelations/Approx.lean` | "`approx val e` is the realization in which `r` stands for every integer within `e` of its reading" | error bounds; partial (checked) conversions with a stated domain |
| `Evidentc.Transform.Pass`, `Checked`, `Pass.Exact` | `Evidentc/Transform/Pass.lean` | "its **precondition** `pre` ... a relation `inRel` from target inputs to source inputs, and a relation `outRel` from source observations to target observations" | a program-to-program pass with precondition and observation relation |
| ARCHITECTURE vocabulary "realization" | research draft `ARCHITECTURE.md` §1 (#761) | "a target implementation of one Lean declaration, as in #81" | name only |
| #81 (open) | issue | "A model can have several realizations, each with its own manifest: claims, error bound and cost measure." | **not in main's library**: no file in `Evidentc/` or `std/` defines a set of realizations of one declaration. *Correction after review:* the first version of this row missed prior work; see the two rows below |
| `exp-realization-choice` (retained) | `governance/units/exp-realization-choice/package.json` on main; code in `kamiazya/takakazu-retained` @ `56df7de` | "a selector between the proven exp program (inlined) and the assumed native exp ... per target, from a requested relative bound on the model domain and a set of granted assumptions, or a realization named explicitly, with its soundness, refusal, proven-only, monotonicity and manifest theorems ...; retained because the selector is over one model's table" | a realization **selector** over one model's table (exp, Beer–Lambert channel): admissible = bound `m ≤ n`, derived claim neither refuted nor unknown, assumptions granted; least cost; refusal with per-row diagnostics; `byName` unchecked; no fallback (`select_sound`, `select_error_iff`, `provenOnlySafe_select`, `select_monotone`, `fallback_not_noDowngrade`) [code reading of its README] |
| `tests/reference-realization` | `tests/reference-realization/README.md` | "A reference realization of `e^x`, independent of the fixed-precision lowering, against which the binary32 program of `experiments/exp-f32` is compared" | an independent reference (enclosure) for one realization; not a substitution mechanism |

The experiment `realization-relations` is an experiment package: it requires `overflow-policy` and
`conversions` by path and is not part of the `evidentc` library. Its types relate a **representation
type** to a **domain type**. They do not relate two *implementations of the same declaration* to each
other, and carry no claim id, failure list or status.

## 2. Claim

| Concept | File | Short quote |
|---|---|---|
| `Evident.Verification.Assurance.Status` (proven, tested, assumed, unknown, refuted; partial order) | `std/Evident/Verification/Assurance.lean` | "`tested` and `assumed` are incomparable" |
| `Assurance.Claim` (id, status, evidence, scope, premises, assumptions) | same | "A claim: an id (unique within a set of claims), a status, its evidence ..., its scope (what exactly is claimed, and where it stops)" |
| `derive`, `combineStatus`, `no_silent_weakening` | same | "The status of a conclusion derived from the premises `ps`: the greatest lower bound of their statuses." |
| `Support`, `Conclusion`, `SupportRequirement` (`allowed` assumptions) | same | "A tested claim's range is text in its scope and is not combined." |
| `Evidentc.Claim` (manifest claim: id, status, evidence, scope), `BuildProfileClaim` | `Evidentc/Claim.lean` | "A claim is one property of a generator's output" |
| `Evidentc.Report.Target` (shared, rust, wesl) × `Layer` (model, lowering, printing, linking, execution) | `Evidentc/Report.lean` | "its layer (`Layer`), the step of the pipeline that it is about" |

**Gap (relevant to decision 5).** The input range, accuracy and failure conditions of a claim are
**free text** in `scope`. `Requirement.Satisfied` compares only `id` and `status`:
"the claim of `cs` with id `r.claim` ... exists and is at least as strong as `r.required`". So two
realizations whose claims share an id and a status meet the same requirement whatever their scopes
say. This is exactly the "shared claim ID alone" situation that decision 5 rules out as equivalence.
(The open #756 / draft #762 add a claim *subject*; they do not add a machine-readable input range or
accuracy. Not depended on here.)

## 3. Requirement

| Concept | File | Short quote | Machine-checked fields |
|---|---|---|---|
| `Assurance.Requirement`, `Profile`, `check` | `std/Evident/Verification/Assurance.lean` | "A requirement: the claim `claim` must reach the status `required`." | id, status |
| `Evidentc.Outcomes.Decl α β ε` | `Evidentc/Outcomes.lean` | "on which inputs it is declared (`space`), which failures it may report, in which order of precedence (`failures`...), ... which values are a success (`success`, a relation between input and value)" | input space, failure cases with `FailureKind` (mathematical, realization, resource), success relation |
| `Evidentc.Outcomes.Requirement α` | same | "the input space it demands, the failures (name and kind) it allows, and whether success must be reachable" | input space, allowed failures |
| `Decl.Covers`, `Decl.Allowed`, `Satisfies`, `checkAt` | same | "A declaration whose input space is smaller than the requirement's, or which declares a failure the requirement does not allow, does not meet it" | — |
| `Evident.Verification.Contract` (`requires`, `ensures` from the closed `StatePred`) | `std/Evident/Verification/Contract.lean` | "The vocabulary is closed (`StatePred`)" — one predicate, `nonzero` | 32-bit state only |
| `Request` (op, relation, assurance) | `Evidentc/Backend/Capability.lean` | "What a caller requires of one operation." | per IR operation |

`Evidentc.Outcomes` already covers **input range** (`space`, `Covers`) and **failure conditions**
(`failures`, `FailureKind`, `Allowed`) of one implementation against one requirement. What it does
not have:
- no relation between **two** declarations (is `d₂` at least as good as `d₁` for a requirement);
- `Decl.Allowed` is an equality of failure *signatures* (`∀ p, p ∈ d.signature ↔ p ∈ req.failures`),
  not restricted to the required input space, so a failure that applies only outside the
  requirement's space still counts;
- accuracy is whatever the `success` relation says; there is no order on accuracies.

## 4. Capability

| Concept | File | Short quote |
|---|---|---|
| `Backend.Level` (native, emulated, libraryBacked, conditional, unsupported) | `Evidentc/Backend/Capability.lean` | "How a target realizes an operation." |
| `Backend.Relation` (exact, upToNaN, boundedUlps n), `Relation.satisfies` | same | "The provided relation is at least as strong as the required one" — defined on **binary32** bit patterns |
| `Backend.Assurance` (none < assumed < tested < proven), `Capability`, `Backend` | same | "Availability (the level) and assurance are separate fields" |
| `Backend.Diagnostic` | same | constructors take an `Op` of the `u32` IR, or an `Issue`: `invalidIr (issue)`, `illegal (target) (issue)`, `unsupported (target) (op)`, `relationTooWeak (op) (required available)`, `assuranceTooLow (op) ...`, `missingAssumption (op) ...` |
| `Assurance.toStatus` | `Evidentc/Backend/Status.lean` | "the greatest monotone map below it" (to `Status`) |
| `legalize` "There is no fallback" | `Evidentc/Backend/Capability.lean` | "a program is never lowered under another target's rules, and a request is never weakened" |
| Backend lifecycle policy | `docs/backend-lifecycle-policy.md` | "A feature that is not supported is refused explicitly with a refusal kind; it is never admitted with weaker evidence." |

Capabilities are indexed by **IR operation** (`Op`: xor, add, shl, ...) and **target**. A realization
of a whole declaration on a compute site is not an `Op`; `Diagnostic` cannot name a declaration or a
realization. `Relation.satisfies` is the existing "accuracy order", but only for binary32 results
(ULPs, NaN); a fixed-point or integer error bound in other units has no constructor.

## 5. Refusal

| Concept | File | Short quote |
|---|---|---|
| `Evidentc.Transform.Refusal.Kind` = capability, precondition, evidence, internal | `Evidentc/Transform/Refusal.lean` (imports only `Evidentc.Transform.Pass`, which imports nothing) | "`capability`: the target does not realize an operation, or not with the relation required; `precondition`: the program is outside the domain of the pass ...; `evidence`: ... the assurance or the assumptions that its relation rests on are below what is required or not granted; `internal`: the declarations of the pass themselves are inconsistent." |
| `Backend.Diagnostic.kind` | `Evidentc/Backend/ToChecked.lean` | "`unsupported`, `relationTooWeak` → `capability`; `invalidIr`, `illegal` → `precondition`; `assuranceTooLow`, `missingAssumption` → `evidence`; `falseDeclaration`, `extraDeclaration` → `internal`" |

`Refusal.Kind` is a plain inductive with no dependency on `Op`, so it can classify any refusal.

## 6. Overlap and gaps (summary)

- **Overlap.** Input range: `Outcomes.Decl.space` / `Covers` and `Realization.Preserves₂`'s `valid`.
  Accuracy: `Outcomes.Decl.success`, `Backend.Relation`, `approx val e`. Status: `Backend.Assurance` and
  `Assurance.Status` (bridged by `Assurance.toStatus`). Precondition: `Pass.pre` and `Decl.space`.
  These are parallel vocabularies for one idea at different granularities (IR op, pass, declaration).
- **Gap G1.** Several realizations of one declaration are not in main's library; a retained experiment
  (`exp-realization-choice`) has a selector limited to one model's table (#81 stays open).
- **Gap G2.** No *relation between two realizations* of the same declaration: neither "B may replace A"
  nor its check over input range, accuracy, failures and status. (`Converts` relates two
  representations of one domain, not two implementations with contracts.)
- **Gap G3.** Claim scope (range, accuracy) is text, so requirement checking by id cannot tell two
  realizations with the same claim id apart.
- **Gap G4.** `Backend.Diagnostic` is indexed by an IR `Op` or an `Issue` [code reading]; a
  declaration-level substitution has neither. `Refusal.Kind` itself has no such index.
- **Gap G5.** `Outcomes.Decl.Allowed` is a signature match (`↔`) by design and does not look at
  `req.space` (`Requirement.space` itself is already a restricted requirement).

These gaps are hypotheses to be tested by the prototype (PREREG.md), not conclusions.
