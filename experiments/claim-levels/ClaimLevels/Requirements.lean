import ClaimLevels.WaveGrid

/-!
# Requirements on wave-grid's claims, checked against the table of links

Each check parses a requirement written `id@subject=status` and evaluates it over the claims of
`ClaimLevels.WaveGrid.claims` and the links of `ClaimLevels.links`.

* Negative control: `stability@text:rust=proven` is unmet. `stability` is proven about the
  exact step only, and no link leaves `exact`.
* Positive controls: `program_matches_stencil`, proven over every binary32 interface, meets a
  requirement at `finite:rne` (by instantiation) and at `ast:rust` (through
  `rust_lowering_exact`); that carried claim is what `rust_ast_denotes_model` states, which is
  itself a claim at `ast:rust`.
* At `text` and `env` the carried claim rests on the printer and semantics claims, which are
  `assumed`: it meets `assumed` and not `proven`.
* A claim under round-to-nearest-even only (`reference_matches_python`) reaches no AST.
* With a bridge claim removed, the carry it supports is refused.
-/

namespace ClaimLevels.Requirements

open ClaimLevels

/-- Whether the requirement written `spec` is met by wave-grid's claims and the table of links,
or the parse error. -/
def evalWith (cs : List SubjectClaim) (spec : String) : Except String Bool :=
  (Requirement.parse spec).map (·.holds links cs)

def eval (spec : String) : Except String Bool := evalWith WaveGrid.claims spec

-- Negative control.
#guard eval "stability@text:rust=proven" matches .ok false
-- `stability` against the exact model and against binary32.
#guard eval "stability@exact=proven" matches .ok true
#guard eval "stability@finite:any=proven" matches .ok false
#guard eval "stability@finite:rne=proven" matches .ok false
#guard eval "stability@finite:rne=unknown" matches .ok false
#guard eval "stability@env:wgsl=assumed" matches .ok false

-- Positive controls.
#guard eval "program_matches_stencil@finite:any=proven" matches .ok true
#guard eval "program_matches_stencil@finite:rne=proven" matches .ok true
#guard eval "program_matches_stencil@ast:rust=proven" matches .ok true
#guard eval "program_matches_stencil@ast:wgsl=proven" matches .ok true
#guard eval "rust_ast_denotes_model@ast:rust=proven" matches .ok true

-- Text and execution: the printer and semantics claims are assumed.
#guard eval "program_matches_stencil@text:rust=proven" matches .ok false
#guard eval "program_matches_stencil@text:rust=assumed" matches .ok true
#guard eval "program_matches_stencil@env:rust=proven" matches .ok false
#guard eval "program_matches_stencil@env:rust=assumed" matches .ok true
#guard eval "program_matches_stencil@env:wgsl=assumed" matches .ok true
#guard eval "program_matches_stencil@env:rust=tested" matches .ok false
#guard eval "indices_in_range_rust@env:rust=proven" matches .ok false
#guard eval "indices_in_range_rust@env:rust=assumed" matches .ok true
#guard eval "cpu_matches_reference@env:rust=tested" matches .ok true

-- Round-to-nearest-even only: no link to an AST or an execution.
#guard eval "reference_matches_python@finite:rne=tested" matches .ok true
#guard eval "reference_matches_python@finite:any=tested" matches .ok false
#guard eval "reference_matches_python@ast:rust=tested" matches .ok false
#guard eval "reference_matches_python@env:wgsl=tested" matches .ok false

-- A missing bridge claim: without `rust_lowering_exact`, nothing reaches `ast:rust` from
-- `finite:any`.
#guard evalWith (WaveGrid.claims.filter (·.id != "rust_lowering_exact"))
    "program_matches_stencil@ast:rust=proven" matches .ok false
#guard evalWith (WaveGrid.claims.filter (·.id != "rust_lowering_exact"))
    "program_matches_stencil@env:rust=assumed" matches .ok false
#guard evalWith (WaveGrid.claims.filter (·.id != "wgsl_semantics_faithful"))
    "program_matches_stencil@env:wgsl=assumed" matches .ok false

-- The assumptions a carried claim rests on are named. The intermediate claim at `text:rust`
-- is itself `assumed`, so `Evident.Verification.Assurance.Claim.carried` names it too, by
-- the id of the source claim: a chain of `derive` cannot tell an assumption from a claim that
-- rests on one.
#guard (Requirement.parse "program_matches_stencil@env:rust=assumed").toOption.map (fun r =>
    (derivationsAt links WaveGrid.claims r.claim r.subject).map (·.assumptions)) =
  some [["program_matches_stencil", "rust_printer_faithful", "rust_semantics_faithful"]]

-- The parser: a requirement without a subject, an unknown subject or status is refused.
#guard eval "stability=proven" matches .error "no subject in stability=proven"
#guard eval "stability@gpu=proven" matches .error "unknown subject gpu"
#guard eval "stability@exact=certain" matches .error "unknown status certain"
#guard (Requirement.parse "stability@finite:keeps-representable=assumed").toOption.map
    Requirement.print = some "stability@finite:keeps-representable=assumed"

/-- The negative control, decided by the kernel. -/
theorem stability_text_rust_unmet :
    ¬ Requirement.Satisfied links WaveGrid.claims
      { claim := "stability", subject := .text .rust, required := .proven } := by
  decide

/-- The positive control at `ast:rust`, decided by the kernel. -/
theorem program_matches_stencil_ast_rust_met :
    Requirement.Satisfied links WaveGrid.claims
      { claim := "program_matches_stencil", subject := .ast .rust, required := .proven } := by
  decide

end ClaimLevels.Requirements
