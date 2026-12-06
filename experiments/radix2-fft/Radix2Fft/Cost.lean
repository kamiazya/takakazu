/-!
# The number of butterflies

`butterflies s` is the number of butterflies of the recursion of `Radix2Fft.fft` for the length
`2^s`: the two half transforms, and one butterfly for each of the `2^(s-1)` pairs of outputs.
Each butterfly has one product by a twiddle factor (the products by `w^0 = 1` are counted) and
two sums modulo `m`. The direct transform `NttConvolution.ntt` has `n` products for each of its
`n` outputs: `2^s * 2^s` products.

* `two_mul_butterflies`: `2 * butterflies s = s * 2^s`, that is `(n/2) log2 n` butterflies.
* `butterflies_lt`: fewer butterflies than products of the direct transform, for every `s`.

These count the structure of the definition, not an execution: how often a compiled program
evaluates a product depends on how it shares the half transforms. The generated program
`fft8` (`Radix2Fft.Kernel`) is counted separately, on its code (`Evidentc.Cost`).

This module depends on Lean core only.
-/

namespace Radix2Fft

/-- The number of butterflies of the radix-2 recursion for the length `2^s`. -/
def butterflies : Nat → Nat
  | 0 => 0
  | s + 1 => 2 * butterflies s + 2 ^ s

/-- `2 * butterflies s = s * 2^s`: `(n/2) log2 n` butterflies for `n = 2^s`. -/
theorem two_mul_butterflies (s : Nat) : 2 * butterflies s = s * 2 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have e1 : (s + 1) * 2 ^ (s + 1) = 2 * (s * 2 ^ s) + 2 * 2 ^ s := by
      rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ s) 2, Nat.mul_left_comm]
    rw [butterflies, e1]
    omega

/-- Fewer butterflies, hence fewer twiddle products, than the `n^2` products of the direct
transform, for every length `n = 2^s`. -/
theorem butterflies_lt (s : Nat) : butterflies s < 2 ^ s * 2 ^ s := by
  have h := two_mul_butterflies s
  have hs : s < 2 ^ s := Nat.lt_two_pow_self
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  have : s * 2 ^ s < 2 ^ s * 2 ^ s := Nat.mul_lt_mul_of_pos_right hs hp
  omega

end Radix2Fft
