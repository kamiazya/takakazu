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
axioms of the 21 theorems of `Axioms.lean` with `scripts/check-axioms.py`, and checks the
count line of the table.

## Adopting it

This prototype changes nothing outside its directory. Adopting the design would change
Evidentc's core files, each of which needs the maintainer's approval:

- `Evidentc/Report.lean`: a `subject` beside `target` and `layer` in `ManifestClaim`, with no
  default, in the JSON and in every experiment's table of placements;
- `Evidentc/Claim.lean`: the requirement grammar `id@subject=status`, `assumed` as a required
  status with a list of allowed assumptions, and the decision whether a requirement without a
  subject is refused or read as the claim at whatever subject it has;
- the table of links, kept beside each backend's semantics claims.

Claim ids would not change, so the rules of `tested-claims.txt` and existing requirement lines
keep working.

## What it does not cover

- **It does not check that a subject is right.** A subject is declared, like a status. A
  claim about the exact model declared at `finite:any` would carry to every target. Binding a
  claim to the object it is about needs proposition-indexed claims, where the subject is the
  type of the object the proposition is a predicate on.
- **Platforms are not modelled.** `env:t` means every conforming implementation; a test on one
  driver or one machine is placed there too, with its scope saying which, and nothing stops it
  from meeting a requirement meant for every implementation at the status `tested`.
- **Only one source claim per derivation.** Independent supports of one proposition (a proof
  under assumptions and a test on a range) are not combined; `Assurance.Support` does that
  and is not used here.
- **Required assumptions are not checked.** A requirement `assumed` is met whatever the
  carried claim assumes; `SupportRequirement.allowed` would restrict it.
- **An assumed intermediate claim is reported as an assumption.** A chain of `derive` names
  the source claim among the assumptions when the claim carried to an intermediate subject is
  `assumed`; it cannot tell an assumption from a claim that rests on one.
- **Refuted claims are carried like any other**, as `refuted`. A counterexample is better
  stored as a proven claim of the negation. A requirement is met when any one derivation
  meets it, so a refuted claim at a subject does not block a claim carried there from another
  subject: conflicting evidence is not reported.
- **One manifest only**, copied by hand. That the copy equals wave-grid's manifest is not
  checked.

## Running

```bash
bash experiments/claim-levels/check.sh
```
