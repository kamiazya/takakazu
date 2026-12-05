import FailureOutcomes.Examples

/-!
# The whole check decided on a finite input type

On `BitVec 4 × BitVec 4` the inputs and the values can be enumerated, so the kernel decides
the whole check (`checkAll`, with `satisfies_of_checkAll`) and justification (`justifiedAll`,
with `justified_of_justifiedAll`) by `decide`, without a proof per example. The declaration is
checked division as in `Examples.divDecl`, at width 4; the implementation uses `BitVec`
division directly, since the `u32` IR is fixed at width 32. The same check rejects the
always-error implementation by enumeration.
-/

namespace FailureOutcomes.Finite

open Evidentc.Outcomes FailureOutcomes.Examples

abbrev U4 := BitVec 4

/-- Every `BitVec 4`. -/
def allU4 : List U4 := (List.range 16).map (BitVec.ofNat 4)

theorem mem_allU4 (x : U4) : x ∈ allU4 :=
  List.mem_map.2 ⟨x.toNat, List.mem_range.2 x.isLt,
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])⟩

def allPairs : List (U4 × U4) := allU4.flatMap fun a => allU4.map fun b => (a, b)

theorem mem_allPairs (x : U4 × U4) : x ∈ allPairs := by
  simp only [allPairs, List.mem_flatMap, List.mem_map]
  exact ⟨x.1, mem_allU4 _, x.2, mem_allU4 _, rfl⟩

def div4Decl : Decl (U4 × U4) U4 U4 where
  space := fun _ => true
  failures := [⟨"zeroDivisor", .mathematical, fun x => x.2 == 0, fun x => x.1, (1, 0)⟩]
  success := fun x q => decide (IsQuot x.1.toNat x.2.toNat q.toNat)
  successWitness := some ((7, 2), 3)

def div4Req : Requirement (U4 × U4) := ⟨fun _ => true, [("zeroDivisor", .mathematical)], true⟩

def div4Impl (x : U4 × U4) : Outcome U4 U4 :=
  if x.2 == 0 then .err "zeroDivisor" x.1 else .ok (x.1 / x.2)

set_option maxRecDepth 100000 in
theorem div4_checkAll : checkAll div4Req div4Decl div4Impl allPairs = true := by decide

set_option maxRecDepth 100000 in
theorem div4_justifiedAll : justifiedAll div4Decl allU4 allPairs = true := by decide

theorem div4_certified : Certified div4Req div4Decl div4Impl :=
  ⟨satisfies_of_checkAll _ _ _ _ (fun x _ => mem_allPairs x) div4_checkAll,
   justified_of_justifiedAll _ _ _ mem_allU4 (fun x _ => mem_allPairs x) div4_justifiedAll⟩

def alwaysErr4 (x : U4 × U4) : Outcome U4 U4 := .err "zeroDivisor" x.1

set_option maxRecDepth 100000 in
theorem alwaysErr4_rejected : checkAll div4Req div4Decl alwaysErr4 allPairs = false := by decide

/-- Without the zero-divisor case (and without it in the requirement), the enumeration finds
the first counterexample of the implementation that returns `BitVec`'s `x / 0 = 0`. -/
theorem missing4_counterexample :
    counterexample (⟨fun _ => true, [], true⟩ : Requirement (U4 × U4))
      ({ div4Decl with failures := [] } : Decl (U4 × U4) U4 U4)
      (fun x => (.ok (x.1 / x.2) : Outcome U4 U4)) allPairs = some (0, 0) := by decide

end FailureOutcomes.Finite
