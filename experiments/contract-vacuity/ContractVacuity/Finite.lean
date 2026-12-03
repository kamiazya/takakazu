import ContractVacuity.Spec

/-!
# A finite domain: vacuity decided by the kernel

On a finite domain the kernel decides vacuity itself (`Spec.decideVacuous`): the contract
"nonzero in, nonzero out", its unsatisfiable variant and a trivial postcondition over
`BitVec 6` (`smallSpec`, `smallUnsat`, `smallTrivial`).
-/

namespace ContractVacuity.Finite

/-- "Nonzero in, nonzero out" over `BitVec 6`. -/
def smallSpec : Spec (BitVec 6) (BitVec 6) := ⟨fun x => x ≠ 0, fun _ y => y ≠ 0⟩

/-- Its precondition made unsatisfiable: `x > 63`. -/
def smallUnsat : Spec (BitVec 6) (BitVec 6) := ⟨fun x => x.toNat > 63, fun _ y => y ≠ 0⟩

instance : DecidablePred smallSpec.pre := fun x => inferInstanceAs (Decidable (x ≠ 0))
instance (x y : BitVec 6) : Decidable (smallSpec.post x y) := inferInstanceAs (Decidable (y ≠ 0))
instance : DecidablePred smallUnsat.pre := fun x => inferInstanceAs (Decidable (x.toNat > 63))
instance (x y : BitVec 6) : Decidable (smallUnsat.post x y) := inferInstanceAs (Decidable (y ≠ 0))

/-- The kernel decides that `smallSpec` is not vacuous (the enumeration stops at the input
1 and the output 0). -/
theorem smallSpec_not_vacuous : ¬ smallSpec.Vacuous := by
  rw [← Spec.decideVacuous_iff]
  decide +kernel

/-- The kernel decides that `smallUnsat` is vacuous, by enumerating the 64 inputs (none
satisfies the precondition, so no output is enumerated). -/
theorem smallUnsat_vacuous : smallUnsat.Vacuous := by
  rw [← Spec.decideVacuous_iff]
  decide +kernel

/-- A trivial postcondition over `BitVec 6`: `y ≠ 0 ∨ y = 0`. -/
def smallTrivial : Spec (BitVec 6) (BitVec 6) := ⟨fun x => x ≠ 0, fun _ y => y ≠ 0 ∨ y = 0⟩

instance : DecidablePred smallTrivial.pre := fun x => inferInstanceAs (Decidable (x ≠ 0))
instance (x y : BitVec 6) : Decidable (smallTrivial.post x y) :=
  inferInstanceAs (Decidable (y ≠ 0 ∨ y = 0))

/-- The kernel decides that `smallTrivial` is vacuous, by enumerating the inputs and, at
each of the 63 inputs that satisfy the precondition, the 64 outputs. -/
theorem smallTrivial_vacuous : smallTrivial.Vacuous := by
  rw [← Spec.decideVacuous_iff]
  decide +kernel

end ContractVacuity.Finite
