import RefinementApi

/-!
Must NOT elaborate. A step request carries a proof that its contract is sound for its operation
list. The first request, for the model, elaborates. The second claims the theorem of the model as
the evidence for `badOps`, the step that does not preserve the refinement; check.sh requires
exactly one error, a type mismatch at the line of that term.
-/

open RefinementApi IntegerPrng

example : StepRequest :=
  ⟨"xorshift32_step", "xorshift32_state", "xorshift32_next", xorshift32, stepContract,
    .proven "IntegerPrng.stepContract_sound" stepContract_sound⟩

example : StepRequest :=
  ⟨"xorshift32_step", "xorshift32_state", "xorshift32_next", badOps, stepContract,
    .proven "IntegerPrng.stepContract_sound" stepContract_sound⟩
