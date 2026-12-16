import Evidentc.Backend.Capability
import Evident.Verification.Assurance

/-!
# The assurance of a capability as the status of a claim

The assurance of a capability (`Backend.Assurance`) is totally ordered by `Assurance.rank`:
`none < assumed < tested < proven`. The status of a claim in evident
(`Evident.Verification.Assurance.Status`) is only partially ordered: `tested` and `assumed` are
incomparable (`Status.tested_assumed_incomparable`), with `unknown` below both and `proven`
above both.

The map by name, `Assurance.status` (`none` to `unknown`, each other assurance to the status of
the same name), is therefore not monotone: `assumed ≤ tested` by rank, and
`¬ Status.assumed ≤ Status.tested` (`Assurance.status_not_monotone`,
`assumed_le_tested_control`).

`Assurance.toStatus` is the greatest monotone map below it (`Assurance.toStatus_monotone`,
`Assurance.toStatus_le_status`, `Assurance.toStatus_greatest`): it differs from the map by name
only at `assumed`, which it sends to `unknown`. A monotone map below the map by name must send
`assumed` below both `assumed` and `tested`, that is to `unknown` or `refuted`; `unknown` is the
greater. The image is `unknown`, `tested` and `proven` only: `none` and `assumed` both become
`unknown`, no claim, and a requirement of `Status.assumed` is met only by `proven`. Reading a
capability's assurance as a claim's status this way never claims more than the name says, and
keeps the order of the backend.

This module depends on Lean core and evident.
-/

namespace Evidentc.Backend

open Evident.Verification.Assurance

/-- The status of the same name; `none` is `unknown`. Not monotone
(`Assurance.status_not_monotone`). -/
def Assurance.status : Assurance → Status
  | .none => .unknown
  | .assumed => .assumed
  | .tested => .tested
  | .proven => .proven

/-- The greatest monotone map below `Assurance.status`: `none` and `assumed` are `unknown`,
`tested` and `proven` their own status. `assumed` is sent to `unknown` because the backend's
order puts it below `tested`, and the only statuses below both `assumed` and `tested` are
`unknown` and `refuted`.

What is lost: the image is only `unknown`, `tested` and `proven`, so `none` and `assumed`
become the same status, `unknown`, which means no claim (it establishes nothing). A requirement
of `Status.assumed` is then met only by an assurance of `proven`, not by `assumed`. -/
def Assurance.toStatus : Assurance → Status
  | .none | .assumed => .unknown
  | .tested => .tested
  | .proven => .proven

/-- `toStatus` is monotone from the backend's order to the order of statuses. -/
theorem Assurance.toStatus_monotone {a b : Assurance} (h : a.rank ≤ b.rank) :
    a.toStatus ≤ b.toStatus := by
  cases a <;> cases b <;> revert h <;> decide

/-- `toStatus` claims no more than the name of the assurance. -/
theorem Assurance.toStatus_le_status (a : Assurance) : a.toStatus ≤ a.status := by
  cases a <;> decide

/-- Every monotone map below `status` is below `toStatus`. -/
theorem Assurance.toStatus_greatest (f : Assurance → Status)
    (hm : ∀ a b : Assurance, a.rank ≤ b.rank → f a ≤ f b) (hle : ∀ a, f a ≤ a.status)
    (a : Assurance) : f a ≤ a.toStatus := by
  have h1 := hm .assumed .tested (by decide)
  have h2 := hle .assumed
  have h3 := hle .tested
  have h4 := hle .none
  cases a with
  | none => exact h4
  | assumed =>
    revert h1 h2 h3
    cases f .assumed <;> cases f .tested <;> decide
  | tested => exact h3
  | proven => exact hle .proven

/-- The map by name is not monotone: `assumed` is below `tested` for the backend, and the
statuses `assumed` and `tested` are incomparable. -/
theorem Assurance.status_not_monotone :
    ¬ ∀ a b : Assurance, a.rank ≤ b.rank → a.status ≤ b.status := fun h =>
  Status.tested_assumed_incomparable.2 (h .assumed .tested (by decide))

/-- Control: the backend's total order relates `assumed ≤ tested`, the order of statuses does
not, and `toStatus` relates their images. -/
theorem assumed_le_tested_control :
    Assurance.assumed.rank ≤ Assurance.tested.rank ∧ ¬ Status.assumed ≤ Status.tested ∧
      Assurance.assumed.toStatus ≤ Assurance.tested.toStatus :=
  ⟨by decide, Status.tested_assumed_incomparable.2, by decide⟩

end Evidentc.Backend
