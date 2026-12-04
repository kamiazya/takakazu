import Metamorphic.U32
import Metamorphic.F32

/-!
# Negative controls: mutants that the relations catch, and mutants that they cannot catch

Each mutant is a function of the model that differs from a kernel. A theorem fixes, for each
mutant that a relation catches, the test case on which the relation fails; `generate rows`
emits these test cases, and `check.sh` requires that the corresponding mutant of the emitted
Rust fails the relation on that row.

A relation-based test has no reference output, so it accepts every function that satisfies the
relation. Three kinds of wrong function are accepted, each with a theorem:

* a function that satisfies the relation on every test case: the constant `2^32 - 1` satisfies
  the symmetry and the monotonicity of the saturating sum (`constMax_blind`, an instance of
  `Spec.holds_const`), and the sum that returns `0` on overflow satisfies the symmetry
  (`satZero_comm_blind`) and is caught only by the monotonicity (`satZero_caught`);
* a function that differs from the kernel only outside the precondition: the identity as the
  encoder satisfies the round trip on every word below `2^31` and differs from the encoder at
  `2^31` (`encId_blind`);
* an output within the tolerance: `Metamorphic.tolerance_accepts_two_outputs`.

`sample_not_proof` is the reminder that a passing run is about its test cases: the mutant
`satFirst` passes the symmetry on two test cases and does not satisfy it.
-/

namespace Metamorphic

open Evidentc.Binary32

/-! ## Mutants of the u32 kernels -/

/-- The saturating sum with the first operand in place of `2^32 - 1` on overflow. -/
def satFirst : Fn
  | [a, b] => some (if a.toNat + b.toNat < 2 ^ 32 then a + b else a)
  | _ => none

/-- The saturating sum with `0` in place of `2^32 - 1` on overflow. -/
def satZero : Fn
  | [a, b] => some (if a.toNat + b.toNat < 2 ^ 32 then a + b else 0)
  | _ => none

/-- The constant `2^32 - 1`. -/
def constMax : Fn := fun _ => some 0xFFFFFFFF

/-- The encoder with the lowest bit set on the words below `2^31`. -/
def encOr1 : Fn
  | [x] => some (if x.toNat < 2 ^ 31 then x ||| 1 else 0x7FFFFFFF)
  | _ => none

/-- The identity in place of the encoder. -/
def encId : Fn
  | [x] => some x
  | _ => none

/-- `satFirst` fails the symmetry on `(1, 2^32 - 1)`: it returns `1`, and `2^32 - 1` on the
swapped arguments. -/
theorem satFirst_caught : comm.check satFirst satFirst (1, 0xFFFFFFFF) = false := by decide

/-- `satZero` satisfies the symmetry on every pair. -/
theorem satZero_comm_blind : comm.Holds satZero satZero := by
  intro i _
  simp only [Spec.check, comm, sameValue, satZero, Nat.add_comm i.2.toNat, BitVec.add_comm i.2,
    Option.isSome_some, beq_self_eq_true, Bool.and_self]

/-- `satZero` fails the monotonicity on `(1, 2^32 - 1, 1)`: `2` and then `0`; and it differs
from the kernel there, which returns `2^32 - 1`. -/
theorem satZero_caught :
    (mono always).check satZero satZero (1, 0xFFFFFFFF, 1) = false ∧
      satAdd [0xFFFFFFFF, 1] = some 0xFFFFFFFF ∧ satZero [0xFFFFFFFF, 1] = some 0 := by
  refine ⟨by decide, ?_, by decide⟩
  rw [satAdd_toNat]; decide

/-- **A mutant that the relations of the saturating sum cannot catch**: the constant `2^32 - 1`
satisfies the symmetry and the monotonicity on every test case, and differs from the kernel on
`(0, 0)`, where the kernel returns `0`. -/
theorem constMax_blind :
    comm.Holds constMax constMax ∧ (mono always).Holds constMax constMax ∧
      satAdd [0, 0] = some 0 ∧ constMax [0, 0] = some 0xFFFFFFFF :=
  ⟨Spec.holds_const comm _ (fun _ => rfl), Spec.holds_const (mono always) _ (fun _ => by simp [mono, valueLe]),
    by rw [satAdd_toNat]; decide, rfl⟩

/-- `encOr1` fails the round trip on `2`: it encodes `2` as `3`. -/
theorem encOr1_caught : roundTrip.check encOr1 decode 2 = false := by
  simp only [Spec.check, roundTrip, encOr1, Option.toList_some, decode_eq]
  decide

/-- **A mutant that differs only outside the precondition**: the identity as the encoder
satisfies the round trip on every word below `2^31`, and differs from the encoder on `2^31`. -/
theorem encId_blind :
    roundTrip.Holds encId decode ∧ encode [0x80000000] = some 0x7FFFFFFF ∧
      encId [0x80000000] = some 0x80000000 := by
  refine ⟨?_, roundTrip_needs_pre.2.1, rfl⟩
  intro x h
  simp only [roundTrip, decide_eq_true_eq] at h
  simp only [Spec.check, roundTrip, encId, Option.toList_some, decode_eq, if_pos h, beq_self_eq_true]

/-- **A passing run is not a proof**: `satFirst` passes the symmetry on the two test cases
`(1, 2)` and `(0, 2^32 - 1)`, and does not satisfy it. -/
theorem sample_not_proof :
    comm.violations satFirst satFirst [(1, 2), (0, 0xFFFFFFFF)] = [] ∧
      ¬ comm.Holds satFirst satFirst := by
  refine ⟨by decide, fun h => ?_⟩
  have := h (1, 0xFFFFFFFF) rfl
  rw [satFirst_caught] at this
  cases this

/-! ## Mutants of the binary32 kernels -/

/-- The sum with the second operand added twice: `a + (b + b)`. -/
def addTwice (a b : BitVec 32) : Option (BitVec 32) := some (add a (add b b))

/-- The difference with the second operand subtracted twice: `a - (b + b)`. -/
def subTwice (a b : BitVec 32) : Option (BitVec 32) := some (sub a (add b b))

/-- `addTwice` fails the symmetry on `(1, 2)` (`0x3F800000`, `0x40000000`): `5` and `4`. -/
theorem addTwice_caught :
    addTwice 0x3F800000 0x40000000 = some 0x40A00000 ∧
      addTwice 0x40000000 0x3F800000 = some 0x40800000 ∧
      addComm.check (fun i => addTwice i.1 i.2) (fun i => addTwice i.1 i.2)
        (0x3F800000, 0x40000000) = false := by
  decide +kernel

/-- `subTwice` fails the round trip with the tolerance on `(1, 2)`: the result is `-1`
(`0xBF800000`). -/
theorem subTwice_caught :
    bothInRange (0x3F800000, 0x40000000) = true ∧
      subTwice 0x40400000 0x40000000 = some 0xBF800000 ∧
      (addSub bothInRange within).check (fun i => addFn i.1 i.2) (fun i => subTwice i.1 i.2)
        (0x3F800000, 0x40000000) = false := by
  simp only [Spec.check, addSub, addFn_eq]
  decide +kernel

end Metamorphic
