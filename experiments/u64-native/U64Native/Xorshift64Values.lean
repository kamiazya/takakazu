import U64Native.Xorshift64

/-!
# The predicted values of the xorshift64 step

The five rows of the pre-registration (section 5, H2), each decided by the kernel for `step`,
for the native function `stepNative` and for the pair program `stepProgram` on the halves.
-/

namespace U64Native.Xorshift64

theorem step_predicted :
    step 0 = 0 ∧ step 1 = 0x0000000040822041 ∧ step 0x8000000000000000 = 0x8100000000000000 ∧
      step 0x00000000FFFFFFFF = 0x3F81E3C0C1801FC0 ∧
      step 0xFFFFFFFFFFFFFFFF = 0x000000003F801FC0 := by
  decide

theorem stepNative_predicted :
    stepNative.eval [0] = some [0] ∧
      stepNative.eval [1] = some [0x0000000040822041] ∧
      stepNative.eval [0x8000000000000000] = some [0x8100000000000000] ∧
      stepNative.eval [0x00000000FFFFFFFF] = some [0x3F81E3C0C1801FC0] ∧
      stepNative.eval [0xFFFFFFFFFFFFFFFF] = some [0x000000003F801FC0] := by
  decide

theorem stepProgram_predicted :
    stepProgram.eval (halves [0]) = some (halves [0]) ∧
      stepProgram.eval (halves [1]) = some (halves [0x0000000040822041]) ∧
      stepProgram.eval (halves [0x8000000000000000]) = some (halves [0x8100000000000000]) ∧
      stepProgram.eval (halves [0x00000000FFFFFFFF]) = some (halves [0x3F81E3C0C1801FC0]) ∧
      stepProgram.eval (halves [0xFFFFFFFFFFFFFFFF]) = some (halves [0x000000003F801FC0]) := by
  decide

end U64Native.Xorshift64
