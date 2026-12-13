import ComplexPairs.Proof.Error

/-!
# What survives the lowering to Rust and WGSL

The Rust and WGSL ASTs of `ComplexPairs.Defs` return the components of the pair operations
over every scalar interface (`addReRust_evalF32` and the like). Instantiating the interface
gives what each proof says about the lowered code:

* over exact real scalars (`rust_exact`, `wgsl_exact`, `rust_div_exact`, `wgsl_div_exact`):
  the ASTs compute the components of `+`, `·` and, for a divisor other than `(0, 0)`, `/` of
  mathlib's `ℂ` (each branch of Smith's algorithm where its pivot is not zero);
* over binary32 with round-to-nearest-even (`rust_add_error`, `rust_mul_error`,
  `wgsl_add_error`, `wgsl_mul_error`): the ASTs return finite values within the bounds of
  `add_error` and `mul_error`.

These are statements about the ASTs evaluated in a scalar interface. Whether a target's `f32`
operations are that interface is not proven here: it is assumed for Rust and unknown for WGSL
(the README). The WGSL theorems therefore say what the WGSL code computes if its operations
are `Evidentc.Binary32.rne`, which the WGSL specification does not guarantee.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace ComplexPairs

open Evidentc Evidentc.Binary32 Binary32Real

/-- Over exact real scalars the Rust ASTs of the sum and the product return the components of
`+` and `·` of `ℂ`. -/
theorem rust_exact (a b c d : ℝ) :
    addReRust.evalF32 realOps [.inr a, .inr c] = some (toC (a, b) + toC (c, d)).re ∧
      addImRust.evalF32 realOps [.inr b, .inr d] = some (toC (a, b) + toC (c, d)).im ∧
      mulReRust.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) * toC (c, d)).re ∧
      mulImRust.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) * toC (c, d)).im := by
  rw [addReRust_evalF32 realOps a b c d, addImRust_evalF32 realOps a b c d,
    mulReRust_evalF32 realOps a b c d, mulImRust_evalF32 realOps a b c d, ← toC_add, ← toC_mul]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Over exact real scalars the WGSL ASTs of the sum and the product return the components of
`+` and `·` of `ℂ`. -/
theorem wgsl_exact (a b c d : ℝ) :
    addReWgsl.evalF32 realOps [.inr a, .inr c] = some (toC (a, b) + toC (c, d)).re ∧
      addImWgsl.evalF32 realOps [.inr b, .inr d] = some (toC (a, b) + toC (c, d)).im ∧
      mulReWgsl.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) * toC (c, d)).re ∧
      mulImWgsl.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) * toC (c, d)).im := by
  rw [addReWgsl_evalF32 realOps a b c d, addImWgsl_evalF32 realOps a b c d,
    mulReWgsl_evalF32 realOps a b c d, mulImWgsl_evalF32 realOps a b c d, ← toC_add, ← toC_mul]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Over exact real scalars, for a divisor `(c, d) ≠ (0, 0)`, the Rust ASTs of the textbook
division return the components of `/` of `ℂ`, and so do those of the branch of Smith's
algorithm for `|d| ≤ |c|` where `c ≠ 0` and of the other branch where `d ≠ 0`. -/
theorem rust_div_exact (a b c d : ℝ) (hw : (c, d) ≠ ((0, 0) : ℝ × ℝ)) :
    (divNaiveReRust.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).re ∧
      divNaiveImRust.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).im) ∧
    (c ≠ 0 →
      smithCReRust.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).re ∧
      smithCImRust.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).im) ∧
    (d ≠ 0 →
      smithDReRust.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).re ∧
      smithDImRust.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).im) := by
  rw [divNaiveReRust_evalF32 realOps a b c d, divNaiveImRust_evalF32 realOps a b c d,
    smithCReRust_evalF32 realOps a b c d, smithCImRust_evalF32 realOps a b c d,
    smithDReRust_evalF32 realOps a b c d, smithDImRust_evalF32 realOps a b c d]
  refine ⟨?_, fun hc => ?_, fun hd => ?_⟩
  · rw [← toC_divNaive (a, b) (c, d) hw]; exact ⟨rfl, rfl⟩
  · rw [← toC_smithC (a, b) (c, d) hw hc]; exact ⟨rfl, rfl⟩
  · rw [← toC_smithD (a, b) (c, d) hw hd]; exact ⟨rfl, rfl⟩

/-- As `rust_div_exact`, for the WGSL ASTs. -/
theorem wgsl_div_exact (a b c d : ℝ) (hw : (c, d) ≠ ((0, 0) : ℝ × ℝ)) :
    (divNaiveReWgsl.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).re ∧
      divNaiveImWgsl.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).im) ∧
    (c ≠ 0 →
      smithCReWgsl.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).re ∧
      smithCImWgsl.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).im) ∧
    (d ≠ 0 →
      smithDReWgsl.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).re ∧
      smithDImWgsl.evalF32 realOps [.inr a, .inr b, .inr c, .inr d] = some (toC (a, b) / toC (c, d)).im) := by
  rw [divNaiveReWgsl_evalF32 realOps a b c d, divNaiveImWgsl_evalF32 realOps a b c d,
    smithCReWgsl_evalF32 realOps a b c d, smithCImWgsl_evalF32 realOps a b c d,
    smithDReWgsl_evalF32 realOps a b c d, smithDImWgsl_evalF32 realOps a b c d]
  refine ⟨?_, fun hc => ?_, fun hd => ?_⟩
  · rw [← toC_divNaive (a, b) (c, d) hw]; exact ⟨rfl, rfl⟩
  · rw [← toC_smithC (a, b) (c, d) hw hc]; exact ⟨rfl, rfl⟩
  · rw [← toC_smithD (a, b) (c, d) hw hd]; exact ⟨rfl, rfl⟩

/-- In binary32 with round-to-nearest-even, under the hypotheses of `add_error`, the Rust ASTs
of the sum return finite values within the bounds of `add_error`. -/
theorem rust_add_error (a b c d : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true)
    (hc : isFinite c = true) (hd : isFinite d = true)
    (hre : |toReal a + toReal c| < overflowThreshold)
    (him : |toReal b + toReal d| < overflowThreshold) :
    ∃ re im, addReRust.evalF32 rne [.inr a, .inr c] = some re ∧
      addImRust.evalF32 rne [.inr b, .inr d] = some im ∧
      isFinite re = true ∧ isFinite im = true ∧
      |toReal re - (toReal a + toReal c)| ≤ u * |toReal a + toReal c| ∧
      |toReal im - (toReal b + toReal d)| ≤ u * |toReal b + toReal d| :=
  ⟨_, _, addReRust_evalF32 rne a b c d, addImRust_evalF32 rne a b c d,
    add_error a b c d ha hb hc hd hre him⟩

/-- As `rust_add_error`, for the WGSL ASTs evaluated in `Evidentc.Binary32.rne`. -/
theorem wgsl_add_error (a b c d : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true)
    (hc : isFinite c = true) (hd : isFinite d = true)
    (hre : |toReal a + toReal c| < overflowThreshold)
    (him : |toReal b + toReal d| < overflowThreshold) :
    ∃ re im, addReWgsl.evalF32 rne [.inr a, .inr c] = some re ∧
      addImWgsl.evalF32 rne [.inr b, .inr d] = some im ∧
      isFinite re = true ∧ isFinite im = true ∧
      |toReal re - (toReal a + toReal c)| ≤ u * |toReal a + toReal c| ∧
      |toReal im - (toReal b + toReal d)| ≤ u * |toReal b + toReal d| :=
  ⟨_, _, addReWgsl_evalF32 rne a b c d, addImWgsl_evalF32 rne a b c d,
    add_error a b c d ha hb hc hd hre him⟩

/-- In binary32 with round-to-nearest-even, under the hypotheses of `mul_error`, the Rust ASTs
of the product return finite values within the bounds of `mul_error`. -/
theorem rust_mul_error (a b c d : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true)
    (hc : isFinite c = true) (hd : isFinite d = true)
    (hac : NoUnderflow (toReal a * toReal c)) (hbd : NoUnderflow (toReal b * toReal d))
    (had : NoUnderflow (toReal a * toReal d)) (hbc : NoUnderflow (toReal b * toReal c))
    (hre : |toReal a * toReal c| + |toReal b * toReal d| ≤ 2 ^ 127)
    (him : |toReal a * toReal d| + |toReal b * toReal c| ≤ 2 ^ 127) :
    ∃ re im, mulReRust.evalF32 rne [.inr a, .inr b, .inr c, .inr d] = some re ∧
      mulImRust.evalF32 rne [.inr a, .inr b, .inr c, .inr d] = some im ∧
      isFinite re = true ∧ isFinite im = true ∧
      |toReal re - (toReal a * toReal c - toReal b * toReal d)| ≤
        (2 * u + u ^ 2) * (|toReal a * toReal c| + |toReal b * toReal d|) ∧
      |toReal im - (toReal a * toReal d + toReal b * toReal c)| ≤
        (2 * u + u ^ 2) * (|toReal a * toReal d| + |toReal b * toReal c|) :=
  ⟨_, _, mulReRust_evalF32 rne a b c d, mulImRust_evalF32 rne a b c d,
    mul_error a b c d ha hb hc hd hac hbd had hbc hre him⟩

/-- As `rust_mul_error`, for the WGSL ASTs evaluated in `Evidentc.Binary32.rne`. -/
theorem wgsl_mul_error (a b c d : BitVec 32) (ha : isFinite a = true) (hb : isFinite b = true)
    (hc : isFinite c = true) (hd : isFinite d = true)
    (hac : NoUnderflow (toReal a * toReal c)) (hbd : NoUnderflow (toReal b * toReal d))
    (had : NoUnderflow (toReal a * toReal d)) (hbc : NoUnderflow (toReal b * toReal c))
    (hre : |toReal a * toReal c| + |toReal b * toReal d| ≤ 2 ^ 127)
    (him : |toReal a * toReal d| + |toReal b * toReal c| ≤ 2 ^ 127) :
    ∃ re im, mulReWgsl.evalF32 rne [.inr a, .inr b, .inr c, .inr d] = some re ∧
      mulImWgsl.evalF32 rne [.inr a, .inr b, .inr c, .inr d] = some im ∧
      isFinite re = true ∧ isFinite im = true ∧
      |toReal re - (toReal a * toReal c - toReal b * toReal d)| ≤
        (2 * u + u ^ 2) * (|toReal a * toReal c| + |toReal b * toReal d|) ∧
      |toReal im - (toReal a * toReal d + toReal b * toReal c)| ≤
        (2 * u + u ^ 2) * (|toReal a * toReal d| + |toReal b * toReal c|) :=
  ⟨_, _, mulReWgsl_evalF32 rne a b c d, mulImWgsl_evalF32 rne a b c d,
    mul_error a b c d ha hb hc hd hac hbd had hbc hre him⟩

end ComplexPairs
