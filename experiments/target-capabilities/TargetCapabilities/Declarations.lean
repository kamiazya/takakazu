import TargetCapabilities.Adapter

/-!
# Extra prerequisites

`Backend.declarationDiagnostics` flags a capability that omits a reason of its target. It does
not flag one that lists a reason too many: a prerequisite that does not apply to the target
(a WGSL backend that lists a Rust lint) or that the table `opReasons` does not raise for the
operation. `Backend.extraDiagnostics` flags those. Together the two checks make the declared
prerequisites of every realized operation exactly the reasons of the table that apply to the
target (`prerequisites_exact`). `legalize` does not call this check; its legality stays fixed
by the target.
-/

namespace TargetCapabilities

open Evidentc Evidentc.Ir

/-- The prerequisites that do not apply to the backend's target or that `opReasons` does not
list for their operation. -/
def Backend.extraDiagnostics (b : Backend) : List Diagnostic :=
  allOps.flatMap fun op => (b.support op).prerequisites.filterMap fun r =>
    if r.appliesTo b.target && (opReasons op).contains r then none
    else some (.extraDeclaration op r)

/-- **H9.** For a backend that passes both checks, the prerequisites of every operation it
realizes are exactly the reasons of the table that apply to its target. -/
theorem prerequisites_exact (b : Backend) (hd : b.declarationDiagnostics = [])
    (he : b.extraDiagnostics = []) (op : Op) (hl : (b.support op).level ≠ .unsupported)
    (r : Reason) :
    r ∈ (b.support op).prerequisites ↔ r.appliesTo b.target = true ∧ r ∈ opReasons op := by
  constructor
  · intro hr
    simp only [Backend.extraDiagnostics, List.flatMap_eq_nil_iff] at he
    have := he op (mem_allOps op)
    rw [List.filterMap_eq_nil_iff] at this
    have h := this r hr
    by_cases ha : r.appliesTo b.target = true
    · by_cases ht : r ∈ opReasons op
      · exact ⟨ha, ht⟩
      · simp [ha, ht] at h
    · simp [ha] at h
  · intro ⟨ha, ht⟩
    refine Classical.byContradiction fun hn => ?_
    simp only [Backend.declarationDiagnostics, List.flatMap_eq_nil_iff] at hd
    have := hd op (mem_allOps op)
    rw [if_neg hl, List.filterMap_eq_nil_iff] at this
    have hr := this r ht
    simp [ha, hn] at hr

theorem rustBackend_noExtra : rustBackend.extraDiagnostics = [] := by decide

theorem wgslBackend_noExtra : wgslBackend.extraDiagnostics = [] := by decide

/-- A WGSL backend whose `select` lists Rust's `unused_comparisons` lint as a prerequisite. -/
def Negative.wgslRustReason : Backend :=
  { wgslBackend with
    support := fun op => if op = .select then wgslCap .native [.rustUselessComparison]
      else wgslBackend.support op }

/-- The declaration check of the first phase does not see the extra reason; the new check
flags it. -/
theorem Negative.wgslRustReason_flagged :
    Negative.wgslRustReason.declarationDiagnostics = [] ∧
      Negative.wgslRustReason.extraDiagnostics =
        [.extraDeclaration .select .rustUselessComparison] := by
  decide

end TargetCapabilities
