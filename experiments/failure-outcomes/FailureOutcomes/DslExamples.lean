import Evidentc.Outcomes.Dsl
import FailureOutcomes.Controls

/-!
# The notation against the hand-written declarations

Each declaration written with `declare_outcomes` is proven equal, by `rfl`, to the hand-written
object of `FailureOutcomes/Examples.lean`, so every theorem about that object holds for it. The
negative controls are written with the same notation: a wrong predicate, a missing case and
reordered overlapping failures each give an object that is proven different from the intended
one and that the check rejects; an unknown kind is refused by the macro.
-/

namespace FailureOutcomes.DslExamples

open Evidentc.Outcomes FailureOutcomes.Examples

declare_outcomes dslDiv : Decl (U32 × U32) U32 U32 where
  space (fun _ => true)
  fail zeroDivisor mathematical when (fun x => x.2 == 0) payload (fun x => x.1) witness ((1, 0))
  success (fun x q => decide (IsQuot x.1.toNat x.2.toNat q.toNat)) witness (((7, 2), 3))

theorem dslDiv_eq : dslDiv = divDecl := rfl

theorem dslDiv_certified : Certified divReq dslDiv divImpl := dslDiv_eq ▸ div_certified

declare_outcomes dslClamp : Decl (U32 × U32 × U32) U32 (U32 × U32) where
  space (fun _ => true)
  fail invalidBounds mathematical when (fun x => decide (x.2.2.toNat < x.2.1.toNat))
    payload (fun x => x.2) witness ((5, 7, 3))
  success (fun x v => decide (IsClamp x.1.toNat x.2.1.toNat x.2.2.toNat v.toNat))
    witness (((9, 3, 7), 7))

theorem dslClamp_eq : dslClamp = clampDecl := rfl

declare_outcomes dslAddDiv : Decl (U32 × U32 × U32) U32 Nat where
  space (fun _ => true)
  fail overflow realization when (fun x => decide (2 ^ 32 ≤ x.1.toNat + x.2.1.toNat))
    payload (fun x => x.1.toNat + x.2.1.toNat) witness ((0xFFFFFFFF, 1, 1))
  fail zeroDivisor mathematical when (fun x => x.2.2 == 0)
    payload (fun x => x.1.toNat + x.2.1.toNat) witness ((1, 1, 0))
  success (fun x q => decide (x.1.toNat + x.2.1.toNat < 2 ^ 32 ∧
    IsQuot (x.1.toNat + x.2.1.toNat) x.2.2.toNat q.toNat)) witness (((3, 4, 2), 3))

theorem dslAddDiv_eq : dslAddDiv = addDivDecl := rfl

/-! ## Negative controls -/

-- The zero-divisor predicate written as `b ≠ 0`.
declare_outcomes dslDivWrongPred : Decl (U32 × U32) U32 U32 where
  space (fun _ => true)
  fail zeroDivisor mathematical when (fun x => x.2 != 0) payload (fun x => x.1) witness ((1, 0))
  success (fun x q => decide (IsQuot x.1.toNat x.2.toNat q.toNat)) witness (((7, 2), 3))

theorem dslDivWrongPred_ne : dslDivWrongPred ≠ divDecl := by
  intro h
  have := congrArg (fun d => d.failures.map (·.applies (1, 0))) h
  revert this
  decide

theorem dslDivWrongPred_unmet :
    unmet divReq dslDivWrongPred =
      ["every failure case is selected at its witness", "success is witnessed where required"] := by
  decide

theorem dslDivWrongPred_checkAll (impl : U32 × U32 → Outcome U32 U32) (xs : List (U32 × U32)) :
    checkAll divReq dslDivWrongPred impl xs = false :=
  checkAll_eq_false_of_unmet impl xs (by rw [dslDivWrongPred_unmet]; simp)

theorem dslDivWrongPred_rejected : checkAt divReq dslDivWrongPred divImpl (1, 0) = false := by
  decide

theorem dslDivWrongPred_not_satisfies : ¬ Satisfies divReq dslDivWrongPred divImpl :=
  Controls.not_satisfies_of_checkAt _ dslDivWrongPred_rejected

-- The zero-divisor case left out.
declare_outcomes dslDivMissing : Decl (U32 × U32) U32 U32 where
  space (fun _ => true)
  success (fun x q => decide (IsQuot x.1.toNat x.2.toNat q.toNat)) witness (((7, 2), 3))

theorem dslDivMissing_ne : dslDivMissing ≠ divDecl := by
  intro h
  have := congrArg (fun d => d.failures.length) h
  revert this
  decide

theorem dslDivMissing_unmet :
    unmet divReq dslDivMissing = ["every allowed failure is declared"] := by decide

theorem dslDivMissing_checkAll (impl : U32 × U32 → Outcome U32 U32) (xs : List (U32 × U32)) :
    checkAll divReq dslDivMissing impl xs = false :=
  checkAll_eq_false_of_unmet impl xs (by rw [dslDivMissing_unmet]; simp)

theorem dslDivMissing_not_allowed : ¬ dslDivMissing.Allowed divReq :=
  Controls.not_allowed_of ("zeroDivisor", .mathematical)
    (by simp [Decl.signature, dslDivMissing, divReq])

-- The overlapping failures of `addDivDecl` written in the other order.
declare_outcomes dslAddDivSwapped : Decl (U32 × U32 × U32) U32 Nat where
  space (fun _ => true)
  fail zeroDivisor mathematical when (fun x => x.2.2 == 0)
    payload (fun x => x.1.toNat + x.2.1.toNat) witness ((1, 1, 0))
  fail overflow realization when (fun x => decide (2 ^ 32 ≤ x.1.toNat + x.2.1.toNat))
    payload (fun x => x.1.toNat + x.2.1.toNat) witness ((0xFFFFFFFF, 1, 1))
  success (fun x q => decide (x.1.toNat + x.2.1.toNat < 2 ^ 32 ∧
    IsQuot (x.1.toNat + x.2.1.toNat) x.2.2.toNat q.toNat)) witness (((3, 4, 2), 3))

theorem dslAddDivSwapped_ne : dslAddDivSwapped ≠ addDivDecl := by
  intro h
  have := congrArg (fun d => d.failures.map (·.name)) h
  revert this
  decide

theorem dslAddDivSwapped_rejected :
    checkAt addDivReq dslAddDivSwapped addDivImpl (0xFFFFFFFF, 1, 0) = false := by decide

theorem dslAddDivSwapped_not_satisfies : ¬ Satisfies addDivReq dslAddDivSwapped addDivImpl :=
  Controls.not_satisfies_of_checkAt _ dslAddDivSwapped_rejected

-- An unknown kind is refused when the macro expands.
/-- error: unknown failure kind arithmetic: expected mathematical, realization or resource -/
#guard_msgs in
declare_outcomes dslBadKind : Decl (U32 × U32) U32 U32 where
  space (fun _ => true)
  fail zeroDivisor arithmetic when (fun x => x.2 == 0) payload (fun x => x.1) witness ((1, 0))
  success (fun x q => decide (IsQuot x.1.toNat x.2.toNat q.toNat)) witness (((7, 2), 3))

end FailureOutcomes.DslExamples
