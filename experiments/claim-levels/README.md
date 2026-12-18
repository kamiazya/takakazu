# claim-levels

A research prototype, kept on a research branch and not meant to be merged. It asks one
question about the claims of a manifest: **what is a claim about?** A claim proven about the
exact real-number model is not a claim about the binary32 program, and a claim about a
target's AST is not a claim about what a compiler and a device compute from the printed text.
Today a requirement such as `stability=proven` names a claim by its id only, so it is met by a
proof about the exact model even when the reader needs a property of the generated code.

This experiment adds a mandatory **subject** to each claim, beside the existing placement
`Target × Layer` of `Evidentc/Report.lean`, a requirement form `id@subject=status`, and a fixed
table of **links** between subjects. A claim at one subject reaches another only along a chain
of links, and each step is `Evident.Verification.Assurance.derive` of the claim and the bridge
claims the link names, so a carried status is the meet of theirs (`combineStatus`). A missing
bridge carries nothing; it never yields a weaker or a stronger claim.

It is a Lean package that requires evidentc only (no mathlib, no other experiment).
`check.sh` enforces that boundary. wave-grid's claims are copied as data, so wave-grid gains
no dependent.

## Subjects

| Subject | What the proposition is about |
|---|---|
| `exact` | the exact model: real numbers, or exact integers and words |
| `finite:rne` | the IR program under `Binary32.rne` only |
| `finite:keeps-representable` | the IR program under every rounding that keeps representable values |
| `finite:any` | the IR program under every binary32 interface |
| `ast:rust`, `ast:wgsl` | the target AST under Evidentc's semantics of that target, over every binary32 interface |
| `text:rust`, `text:wgsl` | the printed text, and what its compiler or validator accepts |
| `env:rust`, `env:wgsl` | what the compiled code computes in a conforming implementation |

`Layer` keeps its meaning: the last step of the pipeline that a claim's scope or evidence
covers. It is not the object of the proposition: wave-grid places `stability` (the exact
model) and `reference_matches_python` (binary32 under round-to-nearest-even) both in the layer
`model`. A subject is a second placement, not a redefinition of `Layer`.

## Links

`ClaimLevels.links` is fixed data:

| From | To | Bridge claims |
|---|---|---|
| `finite:any` | `finite:keeps-representable` | none (instantiation) |
| `finite:keeps-representable` | `finite:rne` | none (instantiation) |
| `finite:any` | `ast:t` | `t_lowering_exact` |
| `ast:t` | `text:t` | `t_printer_faithful` |
| `text:t` | `env:t` | `t_semantics_faithful` |

No link leaves `exact`: there is no generic bridge from the exact model to binary32, and a
property of the exact model (decay, sign, monotonicity) can fail in binary32. No link leaves
`finite:rne` either: a WGSL implementation may round up or down, so a fact under
round-to-nearest-even only does not carry to WGSL. A property-specific bridge from `exact`
(an error bound together with an argument that the property survives it) would be a claim of
its own at the binary32 subject, not a row of this table.

## Theorems

All in `ClaimLevels/Subject.lean`, checked by `check.sh` to depend on `propext`,
`Classical.choice` and `Quot.sound` at most:

| Theorem | Statement |
|---|---|
| `Subject.parse_print` | `Subject.parse σ.print = some σ` |
| `Subject.print_parse` | `Subject.parse s = some σ → σ.print = s` |
| `carry_status_le` | `d ∈ carry cs l c → d.status ≤ c.status` |
| `carry_none_of_missing_bridge` | `p ∈ l.premises → (∀ b ∈ cs, b.id ≠ p) → carry cs l c = []` |
| `derivations_eq_leaves_of_no_link` | with no link into `σ`, the derivations at `σ` are the claims at `σ` |
| `derivations_source` | every derivation of `i` at `σ` comes from a claim of `cs` with id `i`, at a subject from which a chain of links reaches `σ`, and is not stronger than it |
| `not_satisfied_of_other_subject` | `(∀ c ∈ cs, c.id = r.claim → ¬ Reaches ls c.subject r.subject) → ¬ r.Satisfied ls cs` |
| `not_satisfied_of_fewer_claims` | `cs ⊆ cs' → ¬ r.Satisfied ls cs' → ¬ r.Satisfied ls cs` |
| `not_satisfied_of_fewer_links` | `ls.Sublist ls' → ¬ r.Satisfied ls' cs → ¬ r.Satisfied ls cs` |

`carry_status_le` follows from `Evident.Verification.Assurance.combineStatus_le`. The order
of statuses is evident's: `refuted < unknown < {tested, assumed} < proven`, with `tested` and
`assumed` incomparable, so a claim carried through an assumed printer or semantics claim
meets `assumed` and never `proven` or `tested`.

## wave-grid's claims and their subjects

`ClaimLevels/WaveGrid.lean` copies the 21 claims of wave-grid's manifest for its shipped
parameters, ids and statuses unchanged, evidence and scope shortened. The subject of each is
a reading of its scope and evidence, not something wave-grid states:

| Subject | Claims |
|---|---|
| `exact` | `stability`, `exact_step_coefficients` |
| `finite:rne` | `reference_matches_python`, `f32_error` |
| `finite:any` | `program_matches_stencil` |
| `ast:t` | `t_lowering_exact`, `t_ast_denotes_model`, `indices_in_range_*` |
| `text:t` | `t_printer_faithful`, `rust_output_parses`, `wesl_output_validates` |
| `env:t` | `t_semantics_faithful`, `cpu_matches_reference`, `cpu_gpu_agreement_*`, `gpu_values_other_platforms` |

A bridge claim is placed at the subject it leads to. `cpu_gpu_agreement_rust` and
`cpu_gpu_agreement_wesl` have the same text (the WGSL on one GPU driver against the Rust on
the CPU) and are placed by the target in their id.

## Checks

`ClaimLevels/Requirements.lean` evaluates requirements with `#guard`, and decides two of them
with `decide`, which the kernel checks:

- **Negative control:** `stability@text:rust=proven` is unmet (`stability_text_rust_unmet`).
  `stability` is also unmet at `finite:any` and `finite:rne`, and met at `exact`.
- **Positive control:** `program_matches_stencil@ast:rust=proven` is met
  (`program_matches_stencil_ast_rust_met`), carried from `finite:any` through
  `rust_lowering_exact`; this is the statement of `rust_ast_denotes_model`, itself proven at
  `ast:rust`. It is also met at `finite:rne` and `ast:wgsl`.
- At `text` and `env`, `program_matches_stencil` meets `assumed` and not `proven` or
  `tested`, and its carried assumptions name the printer and semantics claims.
- `reference_matches_python`, tested under round-to-nearest-even only, reaches no AST and no
  execution.
- With `rust_lowering_exact` or `wgsl_semantics_faithful` removed from the claims, the carries
  that rest on it are refused.
- The parser refuses a requirement without a subject, an unknown subject and an unknown
  status.

`Main.lean` prints the evaluation table (`lake env lean --run Main.lean`):

| requirement | result | claims at the subject |
|---|---|---|
| stability@exact=proven | met | proven |
| stability@finite:any=proven | unmet | no claim |
| stability@finite:rne=proven | unmet | no claim |
| stability@text:rust=proven | unmet | no claim |
| program_matches_stencil@finite:any=proven | met | proven |
| program_matches_stencil@finite:rne=proven | met | proven |
| program_matches_stencil@ast:rust=proven | met | proven |
| program_matches_stencil@ast:wgsl=proven | met | proven |
| program_matches_stencil@text:rust=proven | unmet | assumed [rust_printer_faithful] |
| program_matches_stencil@env:rust=proven | unmet | assumed [program_matches_stencil, rust_printer_faithful, rust_semantics_faithful] |
| program_matches_stencil@env:rust=assumed | met | assumed [program_matches_stencil, rust_printer_faithful, rust_semantics_faithful] |
| program_matches_stencil@env:wgsl=assumed | met | assumed [program_matches_stencil, wgsl_printer_faithful, wgsl_semantics_faithful] |
| rust_ast_denotes_model@ast:rust=proven | met | proven |
| indices_in_range_rust@env:rust=proven | unmet | assumed [indices_in_range_rust, rust_printer_faithful, rust_semantics_faithful] |
| indices_in_range_rust@env:rust=assumed | met | assumed [indices_in_range_rust, rust_printer_faithful, rust_semantics_faithful] |
| reference_matches_python@finite:rne=tested | met | tested |
| reference_matches_python@env:wgsl=tested | unmet | no claim |
| cpu_matches_reference@env:rust=tested | met | tested |

18 requirements, 11 met

`check.sh` builds evident and evidentc each on their own, checks the dependency boundary,
builds the package (the proofs and the `#guard` checks), refuses `native_decide`, checks the
axioms of the 67 theorems of `Axioms.lean` with `scripts/check-axioms.py`, and checks the
count line of the table. The `#guard` checks and `decide` controls of the second round are in
the six modules of the section above.

## Connecting claims across subjects: preconditions, domains, bounds, platforms, records, paths

The second round asks how far a claim can be carried from the exact model to an execution
environment, and what evidence a derivation across subjects needs. The conjectures, their
refutation conditions and negative controls were written down first, in `PREREG-2.md`. Each
question has one module; every composition is `Evident.Verification.Assurance.derive`, so its
status is the meet of the premises' and its assumptions the union of theirs.

| | Module | Result |
|---|---|---|
| (a) different preconditions | `Assumptions.lean` | held |
| (b) different input ranges | `Domain.lean` | held |
| (c) different error bounds | `ErrorBound.lean` | refuted as stated; held for the second stage, and for the first when κ ≥ 1 |
| (d) evidence from other environments | `Platform.lean` | held |
| (e) missing, deleted or corrupted evidence | `Integrity.lean` | held for weakenings; corruptions that are not weakenings can upgrade, and evident's own checkers are not monotone under deletion |
| (f) a CPU fallback | `Paths.lean` | held when some path could run before; from no path at all, adding one raises `unknown` |

### (a) Preconditions

A precondition is a named assumption (`Claim.assumptions`), and two claims are composed by
`derive` of both.

| Theorem | Statement |
|---|---|
| `mem_compose_assumptions` | `a ∈ (compose id c₁ c₂).assumptions ↔ a ∈ c₁.carried ∨ a ∈ c₂.carried` |
| `compose_keeps` | `a ∈ c₁.assumptions ∨ a ∈ c₂.assumptions → a ∈ (compose id c₁ c₂).assumptions` |
| `compose_not_meets` | `a ∈ c₁.assumptions ∨ a ∈ c₂.assumptions → a ∉ r.allowed → ¬ r.Meets (compose id c₁ c₂).support` |

Control: a q stage proven under `divisor_in_wgsl_range` composed with a reflectance stage proven
under `no_flush_to_zero` does not meet a `SupportRequirement` that allows `no_flush_to_zero` only
(`composed_unmet_without_range`).

### (b) Input domains

A `Box` is a set of binary32 values: the finite values whose order key (the bit pattern read as
sign and magnitude) lies in `[lo, hi]`, and any of +inf, -inf and NaN. A requirement over `D` is
met only by a claim whose domain contains `D`. Composing stage `f` with stage `g` takes a claim
that `f`'s outputs lie in `Y`, and is refused unless `Y ⊆` `g`'s domain.

| Theorem | Statement |
|---|---|
| `Box.sub_iff` | `D.sub E = true ↔ ∀ v, D.Mem v → E.Mem v` |
| `not_satisfied_of_point` | `r.domain.Mem v → (∀ c ∈ cs, c.claim.id = r.claim → ¬ c.domain.Mem v) → ¬ r.Satisfied cs` |
| `composeStages_none` | `¬ Y.Subset g.domain → composeStages id f Y range g = none` |
| `composeStages_domain` | `composeStages id f Y range g = some h → h.domain = f.domain` |
| `composeStages_status_le` | the composition is not stronger than `f`, the range claim or `g` |

Controls: a claim on positive values in `[2^-30, 2^30]` does not meet a requirement on all of
binary32 (`transmit_all_unmet`) and meets one on `[2^-20, 2^20]` (`transmit_narrow_met`); a q
stage whose range holds +inf cannot be composed with a reflectance stage over finite values
(`compose_q_inf_refused`); two claims on adjacent intervals do not meet a requirement on their
union (`#guard`).

### (c) Error bounds

A bound is a natural number of units of `u = 2^-24`. Stage `f` (bound `e_f`) followed by stage
`g` (bound `e_g`) has the first-order bound `e_g + ⌈κ e_f⌉`; `κ = num/den` bounds `g`'s condition
number, and the claim that bounds it is a premise of the `derive`.

| Theorem | Statement |
|---|---|
| `le_composeBound_right` | `eg ≤ composeBound κ ef eg` |
| `le_composeBound_left` | `κ.den ≤ κ.num → ef ≤ composeBound κ ef eg` |
| `composeBound_lt_left` | `∃ κ ef eg, composeBound κ ef eg < ef` (κ = 1/2, 4 and 1 give 3) |
| `not_meets_of_lt_right` | `r.bound < g.bound → ¬ r.Meets (compose id κ cond f g)` |
| `not_meets_dropped` | `κ.den ≤ κ.num → 0 < f.bound → ¬ ⟨s, g.bound + f.bound - 1⟩.Meets (compose id κ cond f g)` |
| `compose_status_le` | the composition is not stronger than `f`, the condition-number claim or `g` |

The pre-registered conjecture, "the composed bound is not below either stage's", is refuted for
the first stage: a well-conditioned second stage (κ < 1; the reflectance `1/((1+q)+sqrt(q(q+2)))` has
`κ = sqrt(q/(q+2)) < 1`) contracts the first stage's error. Controls on a two-stage program (q, then reflectance) with
hypothetical `proven` statuses: q 2 units, reflectance 6 units, κ ≤ 1 give 8 units, and the
requirement with q's error dropped (6 units) is unmet (`twoStage_dropped_unmet`). With the kinds of
evidence a downstream project typically has (stages `tested`, the κ claim `assumed`) the composition is `unknown`, because
the meet of `tested` and `assumed` is `unknown`, and meets no requirement at `tested` or
`assumed` (`twoStage_mixed_evidence_unmet`). The theorem checks one bound, 100; no bound can
meet the requirement because the status is `unknown`, but only that one bound is kernel-checked.

### (d) Platforms

An environment-level claim is about `Env.every` (every conforming implementation) or
`Env.on ⟨driver, version⟩`. A requirement lists environments and is met only when each is covered
by a claim with the id and status; `every` covers each platform, a platform covers itself only,
and an empty list is unmet.

| Theorem | Statement |
|---|---|
| `not_covered_other` | `p ≠ p' → ¬ (Env.on p).Covers (.on p') ∧ ¬ (Env.on p).Covers .every` |
| `not_satisfied_of_uncovered` | `e ∈ r.envs → (∀ c ∈ cs, c.claim.id = r.claim → ¬ c.env.Covers e) → ¬ r.Satisfied cs` |
| `not_satisfied_other_platform` | `p ≠ p' → .on p' ∈ r.envs → (∀ c ∈ cs, c.claim.id = r.claim → c.env = .on p) → ¬ r.Satisfied cs` |
| `not_satisfied_every_of_platforms` | `.every ∈ r.envs → (∀ c ∈ cs, ∃ p, c.env = .on p) → ¬ r.Satisfied cs` |
| `satisfied_iff_each` | `r.Satisfied cs ↔ r.envs ≠ [] ∧ ∀ e ∈ r.envs, {r with envs := [e]}.Satisfied cs` |
| `composeOn_none` | `a.env ≠ b.env → composeOn id a b = none` |

Controls: a test on lavapipe in Mesa 25.2.8 does not meet a requirement for Mesa 26.2.4
(`measured_other_version_unmet`), nor one for both, and meets one for 25.2.8; claims from the two
versions do not compose (`#guard`).

### (e) Missing, deleted or corrupted records

`Below cs' cs`: each claim of `cs'` has one in `cs` with the same id and subject and a status at
least as strong. Deleting claims and lowering statuses are such weakenings.

| Theorem | Statement |
|---|---|
| `below_of_subset` | `cs' ⊆ cs → Below cs' cs` |
| `combineStatus_mono` | `Pointwise as bs → combineStatus as ≤ combineStatus bs` |
| `derivations_below` | every derivation from `cs'` is dominated by one from `cs`, over every chain of links |
| `not_satisfied_of_below` | `Below cs' cs → ¬ r.Satisfied ls cs → ¬ r.Satisfied ls cs'` |
| `assurance_deletion_upgrades` | `Assurance.Requirement.holds` is false on `[x refuted, x proven]` and true on `[x proven]` |
| `supports_deletion_upgrades` | `SupportRequirement.holds` is false on a conclusion with a proven and a refuted support, and true without the refuted one |

Monotonicity is a property of the checker. The record still needs integrity, for two reasons
shown by the controls. First, corruptions that are not weakenings upgrade: on wave-grid's claims,
raising the printer and semantics claims to `proven` makes `program_matches_stencil@env:rust=proven`
met; moving `stability` from `exact` to `finite:any` makes `stability@env:wgsl=assumed` met; and
renaming `cpu_matches_reference` and moving it to `env:wgsl` makes `gpu_values_other_platforms@env:wgsl=tested` met. Second,
a checker that lets a refuted record block a verdict cannot be monotone under deletion, and
evident's two checkers do that (by the first claim with an id, and by failing closed on a refuted
support). This checker is monotone because it does not let a refuted claim block (see the limits).

### (f) Execution paths and a CPU fallback

An API's claim for property `x` is `deriveFrom` over the claims `x@cpu`, `x@gpu`, `x@hybrid` of
the paths that can run: the meet, refused when a path has no claim.

| Theorem | Statement |
|---|---|
| `apiClaim_le_path` | `apiClaim cs x paths = some c → p ∈ paths → ∃ d, cs.find? (·.id == pathId x p) = some d ∧ c.status ≤ d.status` |
| `apiClaim_mono` | `paths ⊆ paths' → paths ≠ [] → apiClaim … paths = some c → apiClaim … paths' = some c' → c'.status ≤ c.status` |
| `not_satisfied_of_missing_path` | `p ∈ paths → (∀ d ∈ cs, d.id ≠ pathId x p) → ¬ ApiSatisfied cs x paths s` |
| `not_satisfied_of_path_below` | `p ∈ paths → (∀ d ∈ cs, d.id = pathId x p → ¬ s ≤ d.status) → ¬ ApiSatisfied cs x paths s` |
| `apiClaim_raise_from_none` | with no path the API claim is `unknown`, with `[gpu]` it is `tested` |

Controls: a GPU claim tested on lavapipe and no CPU claim do not meet the API requirement at
`tested` when the CPU fallback can run (`fallback_without_claim_unmet`), and do when the GPU path
is the only one (`gpu_pinned_met`). A CPU claim `proven` and a GPU claim `tested` give `tested`; a
CPU claim `assumed` (Rust under round-to-nearest-even) and a GPU claim `tested` give `unknown`. A
hybrid path needs its own claim. The same GPU evidence recorded as a support of one conclusion
meets a `SupportRequirement`: supports combine with "or", which is right for one object and wrong
for alternative paths, so the path must be part of what the claim is about.

### What a derivation across subjects needs

From the six models together, a claim carried from the exact model to an execution needs, as
premises of the `derive`:

- a property-specific bridge from `exact` to binary32 (an error bound and an argument that the
  property survives it), since no generic link leaves `exact`;
- for each stage, its bound, its domain, and a claim that the previous stage's outputs lie in it,
  with the condition-number claim when bounds are composed;
- the lowering, printer and semantics bridges of the target (first round);
- for an execution claim, the environment it is about, and the same environment for every
  premise that is about one;
- one claim per path that the API can run.

Each is declared data in this model. What none of them gives is a check that the declaration is
true of the artifact; that is listed below.

## Adopting it

This prototype changes nothing outside its directory. Adopting the design would change
Evidentc's core files, each of which needs the maintainer's approval:

- `Evidentc/Report.lean`: a `subject` beside `target` and `layer` in `ManifestClaim`, with no
  default, in the JSON and in every experiment's table of placements;
- `Evidentc/Claim.lean`: the requirement grammar `id@subject=status`, `assumed` as a required
  status with a list of allowed assumptions, and the decision whether a requirement without a
  subject is refused or read as the claim at whatever subject it has;
- the table of links, kept beside each backend's semantics claims.

The second round adds, again each needing the maintainer's approval:

- in the manifest record: an input domain, an error bound with its unit, an environment
  (`every` or a driver and version) and an execution path, each with no default;
- in the requirement grammar: a domain, a bound, a list of environments and the API's list of
  paths, the last of which has to come from whatever decides which paths can run, not from
  the claims;
- in the checker: the meet over paths instead of "any support suffices" for alternative
  paths, and a decision whether a refuted record blocks a verdict (fail closed, as evident's
  checkers do, and then not monotone under deletion) or not (monotone, as here, and then
  conflicting evidence is not reported);
- in the record's handling: an integrity check of the manifest (a digest, or a signature,
  over the claims and their subjects), since the checker's monotonicity does not protect
  against a raised status, a moved subject or a renamed claim.

Claim ids would not change, so the rules of `tested-claims.txt` and existing requirement lines
keep working.

## What it does not cover

- **It does not check that a subject is right.** A subject is declared, like a status. A
  claim about the exact model declared at `finite:any` would carry to every target. Binding a
  claim to the object it is about needs proposition-indexed claims, where the subject is the
  type of the object the proposition is a predicate on.
- **Platforms are modelled apart from subjects.** `Platform.lean` gives an environment claim
  its platform, but the subjects of the first round still have `env:t` only, and the two are
  not joined: a test on one driver placed at `env:t` still meets a requirement at `env:t`.
  `composeOn` also refuses to compose a claim about every conforming implementation with one
  about a platform, which an instantiation would allow.
- **Declared, not checked, in the second round too.** A domain, a range, a bound, a
  condition number, a platform and a path list are declared like a status. Nothing checks that
  the program's outputs lie in the declared range, that the bound formula bounds the real error
  (the second-order term, the computed intermediate inside the next domain, overflow), that a
  test ran on the declared platform, or that the path list is every path the API can run.
- **Preconditions are names.** Contradictory preconditions compose without complaint, and the
  precondition of a second stage is about its own input, the first stage's output, which the
  name does not say; `Domain.lean`'s range claim is what says it.
- **Domains are one interval and three flags.** A domain cannot hold two intervals, tell +0
  from -0, or single out subnormals, so a condition that no input or intermediate is
  subnormal (for a target that may flush to zero) is not expressible. Adjacent domains are
  never joined: sound, but incomplete for pointwise properties, and joining would be unsound
  for relational ones such as monotonicity.
- **Bounds are in one unit.** A ULP bound does not convert to a fixed multiple of `u`
  (takakazu #758), so bounds in ULPs cannot be composed by this formula.
- **Paths do not give agreement.** The meet over paths gives each property on whichever path
  runs; equality between paths is a separate claim on a pair of paths, not derived here.
- **Only one source claim per derivation.** Independent supports of one proposition (a proof
  under assumptions and a test on a range) are not combined; `Assurance.Support` does that
  and is not used here.
- **Required assumptions are not checked.** A requirement `assumed` is met whatever the
  carried claim assumes; `SupportRequirement.allowed` would restrict it. `Assumptions.lean`
  uses it for two-stage compositions only, not for the carries of the first round.
- **An assumed intermediate claim is reported as an assumption.** A chain of `derive` names
  the source claim among the assumptions when the claim carried to an intermediate subject is
  `assumed`; it cannot tell an assumption from a claim that rests on one.
- **Refuted claims are carried like any other**, as `refuted`. A counterexample is better
  stored as a proven claim of the negation. A requirement is met when any one derivation
  meets it, so a refuted claim at a subject does not block a claim carried there from another
  subject: conflicting evidence is not reported.
- **One manifest only**, copied by hand. That the copy equals wave-grid's manifest is not
  checked.

## Deviations from PREREG-2.md and review notes

- **(e) renaming.** The rename control also moves the claim's subject to `env:wgsl`. A control
  that changes the id alone is not included.
- **(f) supports.** The first version of the "hazard" control was a conclusion with a single
  support, so it did not exercise `Conclusion.addSupports`, which PREREG-2.md registered. It now
  records the CPU path's `unknown` claim and the GPU path's `tested` claim as two supports of
  one conclusion: the support requirement at `tested` is met (by the GPU support alone), the
  meet over paths is not, and the CPU support alone does not meet it.
- **Mutations.** The registered mutations ((a) keep only the second stage's assumptions,
  (b) ignore the domain, (c) compose bounds with `max`, (d) ignore the platform, (e) drop the
  status condition, (f) take the best path) were run by hand. Each made a control or a theorem
  fail, and each file was restored and compared byte for byte with its original. They are not
  re-run by `check.sh` or CI.
- **Timing of the pre-registration.** PREREG-2.md is committed together with the results, so git
  does not show that it was written first. Its edits after registration are listed at its end.

## Running

```bash
bash experiments/claim-levels/check.sh
```
