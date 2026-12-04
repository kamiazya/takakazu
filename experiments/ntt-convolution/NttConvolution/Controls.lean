import NttConvolution.Kernel

/-!
# Negative controls, decided by the kernel

The theorems of `NttConvolution.Transform` and `NttConvolution.Kernel` hold under hypotheses.
These controls show, on concrete inputs and by evaluation in the kernel (`decide +kernel`),
what happens without each of them; every control states the values, not only that they differ.

* A root that is not principal (`root_of_order_four`): `W^2 = 41224` satisfies `w^8 = 1` modulo
  `M` but has order 4; the sum of its powers `w^(4*i)` is `8`, not `0`, the parameters are not
  admissible, and the inverse transform of the transform of `0, 1, 0, 0, 0, 0, 0, 0` is
  `0, 1, 0, 0, 0, 1, 0, 0`.
* A modulus with a root of unity that is not principal (`composite_modulus`): modulo `15`,
  `4^2 = 1` and `2 * 8 = 1`, but `1 + 4 = 5`, not `0`; the parameters are not admissible and
  the inverse transform of the transform of `0, 1` is `10, 1`. `w^n = 1` with `w ≠ 1` is not
  enough when the residues are not a field.
* Rejected parameters (`rejected`): `kernels?` returns no program for the root of order 4,
  for a wrong inverse of the root, and for a wrong inverse of the length. For the modulus
  `998244353` with `w = 372528824`, `winv = 509520358` and `ninv = 873463809`, the parameters
  are admissible for the length 8 and `winv = w^7` modulo the modulus, so the only condition
  of `Accepts` that fails is `m ≤ 2^16`, and `kernels?` returns no program.
* The bound of the exact convolution is used (`bound_sharp`): with
  all sixteen inputs `90`, every coefficient is `64800 = 8 * 90 * 90`, below `M`, and `conv8`
  returns it; with all inputs `91` the coefficient is `66248`, above `M`, and `conv8` returns
  `727 = 66248 - M`.
* Insufficient padding (`padding_insufficient`): for two sequences of five ones and three
  zeros, `5 + 5 > 8 + 1`, and the coefficient of index `0` of the cyclic convolution is `2`
  where the linear convolution has `1`; with five and four ones (`5 + 4 = 8 + 1`) the two
  agree on every index, as `cconv_eq_lconv_of_padded` proves.
* A word that is not a residue (`word_out_of_range`): `ntt8` on the word `2^32 - 1` in
  position 1 returns `224, 58077, 24522, 57715, 226, 7894, 41449, 8256`, where the transform
  of its residue `224` is `224, 14310, 61236, 29877, 65297, 51211, 4285, 35644`: the products
  `x * c` wrap (the first agrees, its constant is `1`).
* The one-product multiplication above `2^16` (`one_product_wrong_998244353`): for
  `p = 998244353` and `a = b = p - 1`, `(a * b) % p` with the `u32` product returns `0`, where
  the product of the residues is `1`. This is why the instance has a modulus below `2^16`.

Each is a single input: a control shows that a hypothesis is used, not how often it matters.
-/

namespace NttConvolution

open Evidentc Evidentc.Ir

/-- The sequence of the eight numbers of a list (zero elsewhere). -/
def seq (l : List Nat) (j : Nat) : Nat := l.getD j 0

/-- The words of a list of numbers. -/
def words (l : List Nat) : List (BitVec 32) := l.map (BitVec.ofNat 32)

theorem root_of_order_four :
    W ^ 2 % M = 41224 ∧ 41224 ^ 8 % M = 1 ∧ 41224 ^ 4 % M = 1 ∧
      sum 8 (fun i => 41224 ^ (i * 4)) % M = 8 ∧
      ¬ Admissible M 8 41224 NINV ∧
      41224 ^ 7 % M = 24297 ∧
      (List.range 8).map (intt M 8 24297 NINV (ntt M 8 41224 (seq [0, 1, 0, 0, 0, 0, 0, 0]))) =
        [0, 1, 0, 0, 0, 1, 0, 0] := by
  decide +kernel

theorem composite_modulus :
    4 ^ 2 % 15 = 1 ∧ 2 * 8 % 15 = 1 ∧ sum 2 (fun i => 4 ^ (i * 1)) % 15 = 5 ∧
      ¬ Admissible 15 2 4 8 ∧
      (List.range 2).map (intt 15 2 4 8 (ntt 15 2 4 (seq [0, 1]))) = [10, 1] := by
  decide +kernel

theorem rejected :
    kernels? M 41224 24297 NINV = none ∧ kernels? M W (WINV + 1) NINV = none ∧
      kernels? M W WINV (NINV + 1) = none ∧
      Admissible 998244353 8 372528824 873463809 ∧
      509520358 % 998244353 = 372528824 ^ 7 % 998244353 ∧ 0 < 998244353 ∧
      ¬ 998244353 ≤ 2 ^ 16 ∧
      kernels? 998244353 372528824 509520358 873463809 = none := by
  decide +kernel

theorem bound_sharp :
    8 * (90 * 90) = 64800 ∧ 64800 < M ∧ 8 * (91 * 91) = 66248 ∧ M ≤ 66248 ∧
      (List.range 8).map (cconv 8 (fun _ => 90) (fun _ => 90)) = List.replicate 8 64800 ∧
      (convProg M W WINV NINV).eval (words (List.replicate 16 90)) =
        some (words (List.replicate 8 64800)) ∧
      (List.range 8).map (cconv 8 (fun _ => 91) (fun _ => 91)) = List.replicate 8 66248 ∧
      (convProg M W WINV NINV).eval (words (List.replicate 16 91)) =
        some (words (List.replicate 8 727)) ∧
      66248 - M = 727 := by
  decide +kernel

theorem padding_insufficient :
    (List.range 8).map (cconv 8 (seq [1, 1, 1, 1, 1]) (seq [1, 1, 1, 1, 1])) =
        [2, 2, 3, 4, 5, 4, 3, 2] ∧
      (List.range 8).map (lconv 8 (seq [1, 1, 1, 1, 1]) (seq [1, 1, 1, 1, 1])) =
        [1, 2, 3, 4, 5, 4, 3, 2] ∧
      (List.range 8).map (cconv 8 (seq [1, 1, 1, 1, 1]) (seq [1, 1, 1, 1])) =
        [1, 2, 3, 4, 4, 3, 2, 1] ∧
      (List.range 8).map (lconv 8 (seq [1, 1, 1, 1, 1]) (seq [1, 1, 1, 1])) =
        [1, 2, 3, 4, 4, 3, 2, 1] := by
  decide +kernel

theorem word_out_of_range :
    (fwdProg M W).eval (words [0, 2 ^ 32 - 1, 0, 0, 0, 0, 0, 0]) =
        some (words [224, 58077, 24522, 57715, 226, 7894, 41449, 8256]) ∧
      (2 ^ 32 - 1) % M = 224 ∧
      (List.range 8).map (ntt M 8 W (seq [0, 224, 0, 0, 0, 0, 0, 0])) =
        [224, 14310, 61236, 29877, 65297, 51211, 4285, 35644] := by
  decide +kernel

theorem one_product_wrong_998244353 :
    (ModularArithmetic.mulSmallProg 998244353).eval
        [BitVec.ofNat 32 998244352, BitVec.ofNat 32 998244352] = some (BitVec.ofNat 32 0) ∧
      998244352 * 998244352 % 998244353 = 1 := by
  decide +kernel

end NttConvolution
