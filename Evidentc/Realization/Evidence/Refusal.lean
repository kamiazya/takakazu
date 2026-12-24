import Evidentc.Realization.Evidence.Derive

/-!
# Evidence: why generation from evidence refuses, as text

`EvidenceRefusal` is why generation from derived claims refuses
(`Evidentc.Realization.Evidence.Gate`). `Internal.refusalText` writes one, with why
`Offer.generate` refused and the reasons of each run (private) when it did.
`Internal.escapeControl` writes a text with each `escaped` character written `\u{XXXX}`, so
that a value read from a file or a constant's name cannot break or recolour the line a refusal
is printed on.

Everything here is rendering, and no theorem states it: `EvidenceRefusal.text` (with
`DeriveRefusal.text` and `Mismatch.text` of the earlier stages) stays outside `Internal` so that
dot notation (`e.text`) reaches it, and the `Examples` controls pin what they print. The public
part of this module is the type `EvidenceRefusal`, whose constructors the gate's theorems name.
-/

namespace Evidentc.Realization.Evidence

open Evidentc Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
  {input : GenerationInput m need conv}

/-- **Why generation from evidence refuses.** -/
inductive EvidenceRefusal where
  /-- The derivation refused. -/
  | derivation (rs : List DeriveRefusal)
  /-- A verdict of the report is `fail` or `unchecked`. -/
  | unverified (failing : List String)
  /-- No outside inventory, and more than one environment asked at some site. -/
  | inventoryRequired
  /-- The claims passed are not the derived claims: their numbers. -/
  | audit (passed derived : Nat)
  /-- `Offer.generate` refused. -/
  | generation (r : Offer.GenerationRefusal)
  /-- Records refuted outside the derivation have the ids of requirements asked: those ids. -/
  | refutedOutside (claims : List String)
  /-- The derived claims are not complete against the outside inventory. -/
  | incomplete (failing : List Assurance.Requirement)

/-- A part of a fit as text. -/
private def fitReasonText : FitReason → String
  | .domain => "domain"
  | .accuracy => "accuracy"
  | .site => "site"

/-- A refusal of a plan as text. -/
private def planRefusalText : Refusal → String
  | .siteUnavailable s => s!"site {siteName s} unavailable"
  | .unmetAssurance r => s!"unmet {r.claim}"
  | .notLowerable msg => s!"not lowerable: {msg}"
  | .siteMismatch p r => s!"planned for {siteName p}, asked for {siteName r}"
  | .invalidName n => s!"invalid name {n}"

/-- Why an offer was dropped, as text. -/
private def dropReasonText : DropReason → String
  | .reservedClaim id => s!"an entry has the code link's claim id {id}"
  | .unfit why => s!"unfit ({fitReasonText why})"
  | .fitUnknown why => s!"fit unknown ({fitReasonText why})"
  | .noFit => "no entry fits"
  | .ambiguous n => s!"{n} entries fit"
  | .siteUnavailable s => s!"site {siteName s} unavailable"
  | .noProof => "no proof"
  | .notGenerated r => s!"not generated: {planRefusalText r}"
  | .unmetAssurance f => s!"unmet {f.map (·.claim)}"

/-- Why the selection chose nothing, as text. -/
private def selectionReasonText : Offer.RefusalReason → String
  | .profileUnsupported => "the profile is not empty"
  | .reservedClaim id => s!"a further requirement has the code link's claim id {id}"
  | .missingObjective mt => s!"no value of {mt.name} for a feasible offer"
  | .notChosen => "no candidate chosen"

/-- Why `Offer.generate` refused, as text. -/
private def generationRefusalText : Offer.GenerationRefusal → String
  | .collisions cs => s!"offers share one candidate: {cs.map (·.labels)}"
  | .selection _ dropped reason =>
    s!"{selectionReasonText reason}; dropped: {dropped.map (dropReasonText ·.2)}"
  | .profileUnsupported => "the profile is not empty"

/-- A refusal as text. -/
def EvidenceRefusal.text : EvidenceRefusal → String
  | .derivation rs => "no claims derived: " ++ "; ".intercalate (rs.map (·.text))
  | .unverified f => "not verified: " ++ "; ".intercalate f
  | .inventoryRequired =>
    "an outside inventory is required when more than one environment is asked"
  | .audit p d => s!"the claims passed ({p}) are not the derived claims ({d})"
  | .generation g => s!"generation refused ({generationRefusalText g})"
  | .refutedOutside ids => s!"refuted outside the derivation: {ids}"
  | .incomplete f => s!"incomplete against the inventory: {f.map (·.claim)}"

/-- **Why each run's claims do not support generation**: for each run asked whose derived
claims are not all `tested`, the offer, the environment and each such claim with its status
and evidence (the failure, the mismatches, or why the file is unreadable). -/
private def Derived.reasons (d : Derived input) : List String :=
  d.sets.filterMap fun (k, cs) =>
    match cs.filter (·.status != .tested) with
    | [] => none
    | bad => some (s!"{k.offer.label} in {k.environment}: " ++
        "; ".intercalate (bad.map fun c =>
          s!"{c.id} {Evidentc.Status.text c.status}: {c.evidence}"))

/-- A refusal with the reasons of each run when the generation refused. -/
def Internal.refusalText (d : Derived input) : EvidenceRefusal → String
  | .generation r =>
    (EvidenceRefusal.generation r).text ++
      (match d.reasons with
        | [] => ""
        | rs => ": " ++ " | ".intercalate rs)
  | e => e.text

/-- Whether a character is escaped before a refusal is printed: a control character
(U+0000–U+001F, U+007F) or a line or paragraph separator (U+2028, U+2029). -/
def escaped (c : Char) : Bool :=
  c.toNat < 0x20 || c.toNat == 0x7F || c.toNat == 0x2028 || c.toNat == 0x2029

/-- A text with each `escaped` character written `\u{XXXX}` (four hex digits), so a value read
from a file cannot break or recolour the line it is printed on. -/
def Internal.escapeControl (s : String) : String :=
  s.foldl (fun acc c =>
    if escaped c then
      let ds := Nat.toDigits 16 c.toNat
      acc ++ "\\u{" ++ String.ofList (List.replicate (4 - ds.length) '0' ++ ds) ++ "}"
    else acc.push c) ""

end Evidentc.Realization.Evidence
