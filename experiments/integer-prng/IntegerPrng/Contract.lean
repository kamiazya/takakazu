import IntegerPrng.Model

/-!
# A user-facing contract, separate from the computational model

The computational model (`step`) is defined on every 32-bit state. The contract states
what the generated API promises and what it requires:

* input: the state is nonzero (a zero seed makes the sequence stay at zero);
* output: the next state is nonzero.

The output promise is not checked at run time. It is discharged by a theorem about the
model, so the generator may emit a type that encodes it (`NonZeroU32` in Rust) without
a runtime branch. The input requirement is enforced at the API boundary by the type.
-/

namespace IntegerPrng

/-- A property of a 32-bit state that the contract can name. -/
inductive StatePred where
  | nonzero
  deriving Repr, DecidableEq

def StatePred.holds : StatePred → BitVec 32 → Prop
  | .nonzero, x => x ≠ 0

structure Contract where
  requires : StatePred
  ensures : StatePred
  deriving Repr

/-- The contract the generated API exposes. -/
def stepContract : Contract := ⟨.nonzero, .nonzero⟩

/-- Claim `contract_discharged`: whenever the input satisfies `requires`, the model's
output satisfies `ensures`. The generator only emits an unchecked output type when such
a theorem exists. -/
theorem stepContract_sound (x : BitVec 32) (h : stepContract.requires.holds x) :
    stepContract.ensures.holds (step x) :=
  step_ne_zero x h

end IntegerPrng
