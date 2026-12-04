import IntegerSqrt.Kernel

/-!
# Negative controls, decided by the kernel

Each statement is about concrete inputs and is evaluated by Lean's kernel (`decide +kernel`).

* **The floating-point shortcut is wrong.** `floatShortcut n` is `floor(sqrt(f32(n)))` converted
  back to `u32`, in the model of IEEE 754 binary32 with round-to-nearest-even of the shared
  library (`Evidentc.Binary32.rne`): the conversion, the square root and the truncation, each
  rounded once. On `n = 16785408 = 4097² - 1` it returns `4097`, not `4096`
  (`float_shortcut_wrong_exact`): `n` is a binary32 value, so the conversion is exact, and the
  error is the rounding of the square root alone (`√n = 4097 - 1.22 · 10^-4`, nearer to `4097`
  than to its binary32 predecessor `4097 - 4.88 · 10^-4`). On `n = 2^32 - 1` it returns `65536`,
  not `65535` (`float_shortcut_wrong_max`): the conversion rounds `n` up to `2^32`. The model is
  not the hardware; that a CPU computes the same shortcut values is tested on the vectors.
* **One iteration too few is wrong.** The program with 15 iterations in place of 16 never
  tries the last bit: it returns `0` for `n = 1` and `65534` for `n = 2^32 - 1`
  (`too_few_iterations`). The recurrence with 15 result bits in place of 16 (starting one bit
  lower) returns `32767` for `n = 2^30`, whose root `32768` needs 16 bits (`too_few_bits`).
* **The range of the composite kernel is needed.** On a window of 24 samples `0` and 25 samples
  `255` with the gain factor `65536`, far outside `g ≤ 256`, `g · g` wraps to `0` and the kernel
  stores `0`, where the model's gain is `8` (`gain_out_of_range`). This shows that the
  hypothesis on `g` cannot be dropped, not that `256` is the largest admissible factor.
-/

namespace IntegerSqrt

open Evidentc

/-- `floor(sqrt(f32(n)))` as a `u32`, each operation in binary32 with round-to-nearest-even. -/
def floatShortcut (n : BitVec 32) : Option (BitVec 32) :=
  Binary32.rne.toU32 (Binary32.rne.trunc (Binary32.rne.sqrt (Binary32.rne.ofU32 n)))

/-- `n = 4097² - 1` is converted exactly, and the shortcut returns `4097`; the root is `4096`. -/
theorem float_shortcut_wrong_exact :
    Binary32.ofU32Exact 16785408 = true ∧ floatShortcut 16785408 = some 4097 ∧
      isqrt 16785408 = 4096 := by
  decide +kernel

/-- On `u32::MAX` the shortcut returns `65536`; the root is `65535`. -/
theorem float_shortcut_wrong_max :
    floatShortcut 4294967295 = some 65536 ∧ isqrt 4294967295 = 65535 := by
  decide +kernel

/-- With 15 iterations the program is wrong on `1` and on `u32::MAX`. -/
theorem too_few_iterations :
    (isqrtProgramOf 15).eval [1] = some 0 ∧ isqrt 1 = 1 ∧
      (isqrtProgramOf 15).eval [4294967295] = some 65534 ∧ isqrt 4294967295 = 65535 := by
  decide +kernel

/-- With 15 result bits the recurrence is wrong on `2^30`. -/
theorem too_few_bits : isqrtBits (2 ^ 30) 15 0 = 32767 ∧ isqrt (2 ^ 30) = 32768 := by
  decide +kernel

/-- A window of 24 samples `0` and 25 samples `255`, the gain factor `g`, and a result word. -/
def splitWindow (g : Nat) : List (BitVec 32) :=
  List.replicate 24 0 ++ List.replicate 25 255 ++ [BitVec.ofNat 32 g, 0]

/-- Outside the range (`g = 65536`) the kernel stores `0` where the model's gain is `8`; inside
it (`g = 256`) the kernel stores the model's gain, `8`. -/
theorem gain_out_of_range :
    gainProgram.run (splitWindow 65536) = some ((splitWindow 65536).set 50 0) ∧
      windowGain (samples (splitWindow 65536)) 65536 = 8 ∧
      gainProgram.run (splitWindow 256) = some ((splitWindow 256).set 50 8) := by
  decide +kernel

end IntegerSqrt
