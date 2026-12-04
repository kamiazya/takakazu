import LogDomain.Defs

/-!
# Concrete instances and negative controls of the model

Each statement is evaluated by the kernel (`decide`, `decide +kernel`) and pins the value that
the model returns. `one = 2^0`, `two = 2^(64/64)`, `four = 2^(128/64)`.

This module depends on Lean core only.
-/

namespace LogDomain

/-- The exceptional cases of the product and the quotient at the ends of the range: one step
above the largest magnitude overflows, one step below the smallest underflows (the result is
not replaced by zero), and both ends are reached without a report. -/
theorem range_controls :
    mul (.nz false 32767) (.nz false 1) = .overflow ∧
      mul (.nz false (-32767)) (.nz true (-1)) = .underflow ∧
      mul (.nz false 32766) (.nz true 1) = .ok (.nz true 32767) ∧
      mul (.nz true (-32766)) (.nz true (-1)) = .ok (.nz false (-32767)) ∧
      div (.nz false 32767) (.nz false (-1)) = .overflow ∧
      div (.nz false (-32767)) (.nz false 1) = .underflow ∧
      div (.nz false 0) (.nz true 32767) = .ok (.nz true (-32767)) := by
  decide

/-- A division by zero is reported, also for a zero dividend; zero divided by a non-zero value
is zero. -/
theorem zero_controls :
    div (.nz false 0) .zero = .divByZero ∧ div .zero .zero = .divByZero ∧
      div .zero (.nz true 5) = .ok .zero ∧ mul .zero (.nz true 5) = .ok .zero ∧
      add .zero (.nz true 5) = .ok (.nz true 5) := by
  decide

/-- Sums of two values: `1 + 1 = 2` (`addTable[0] = 64`, exact), `1 + (-1) = 0`,
`2 - 1 = 1` (`subTable[64] = 64`, exact), `1 + 2 = 2^(101/64)` (`addTable[64] = 37`; `101`
is the nearest exponent of `3`, `encode_controls`), `1 - 2 = -1` (the sum has the sign of the
larger magnitude), and a sum above the range overflows. -/
theorem add_controls :
    add (.nz false 0) (.nz false 0) = .ok (.nz false 64) ∧
      add (.nz false 0) (.nz true 0) = .ok .zero ∧
      add (.nz false 64) (.nz true 0) = .ok (.nz false 0) ∧
      add (.nz false 0) (.nz false 64) = .ok (.nz false 101) ∧
      add (.nz false 0) (.nz true 64) = .ok (.nz true 0) ∧
      add (.nz false 32767) (.nz false 32767) = .overflow := by
  decide

/-- A term 482 or more steps below the running sum is absorbed (`addTable[482] = 0`,
`addTable[481] = 1`): `1 + 2^(-482/64) = 1` in the model. So `1 + 2^(-8) - 1` is zero in the model, where the exact sum is `2^(-8)`: with
operands of both signs the error of a sum is not bounded relative to the exact sum. -/
theorem absorption_controls :
    add (.nz false 0) (.nz false (-482)) = .ok (.nz false 0) ∧
      add (.nz false 0) (.nz false (-481)) = .ok (.nz false 1) ∧
      sum [.nz false 0, .nz false (-512), .nz true 0] = .ok .zero ∧
      sum [.nz false 0, .nz true 0, .nz false (-512)] = .ok (.nz false (-512)) := by
  decide +kernel

/-- The error of a sum of three accumulates and depends on the order: `1 + 4 + 1` is
`2^(166/64)` in the model, which is not a nearest exponent of the exact sum `6` (`165` is),
and `1 + 1 + 4` is `2^(165/64)`. -/
theorem sum_order_controls :
    sum [.nz false 0, .nz false 128, .nz false 0] = .ok (.nz false 166) ∧
      sum [.nz false 0, .nz false 0, .nz false 128] = .ok (.nz false 165) ∧
      nearestExp 6 1 166 = false ∧ nearestExp 6 1 165 = true := by
  decide +kernel

/-- A product is exact and overflows where its exponent leaves the range; the first
exceptional case of a kernel is kept. -/
theorem prod_controls :
    prod [.nz false 100, .nz true 200, .nz true (-50)] = .ok (.nz false 250) ∧
      prod [.nz false 30000, .nz false 30000, .zero] = .overflow ∧
      prod [.nz false 30000, .zero, .nz false 30000] = .ok .zero := by
  decide

/-- Conversion of rationals: `3` is `2^(101/64)` to the nearest exponent, `1/3` is
`2^(-101/64)`, `1` is `2^0`; `102` is not a nearest exponent of `3`. -/
theorem encode_controls :
    nearestExp 3 1 101 = true ∧ nearestExp 3 1 102 = false ∧ nearestExp 3 1 100 = false ∧
      nearestExp 1 3 (-101) = true ∧ nearestExp 1 1 0 = true ∧ nearestExp 1 1 1 = false := by
  decide +kernel

end LogDomain
