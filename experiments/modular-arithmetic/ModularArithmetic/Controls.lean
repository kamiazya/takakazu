import ModularArithmetic.Kernel

/-!
# Negative controls, decided by the kernel

The programs of `ModularArithmetic.Kernel` are proven on every input of their ranges. These
controls show, on concrete inputs and by evaluation in the kernel (`decide +kernel`), that what
they avoid is wrong:

* reducing a wrapped `u32` sum: `(a + b) % p` with the `u32` sum, for `p = 2^32 - 5` and
  `a = b = p - 1`, returns `4294967284` where the sum of the residues is `p - 2`
  (`naive_add_wrong`); `add_p` returns `p - 2` on the same words;
* reducing a wrapped `u32` product: `(a * b) % m`, the program `mulSmallProg m` outside its
  range `m ≤ 2^16`, returns `0` for `m = 65537` and `a = b = 65536`, where the product of the
  residues is `1` (`naive_mul_wrong_65537`: the bound `2^16` cannot be raised by one), and `36`
  for `p = 2^32 - 5` and `a = b = p - 1`, where it is `1` (`naive_mul_wrong_p`); the
  double-and-add programs return `1` on the same words;
* neither modulus divides `2^32` (`moduli_not_dvd`), so by `reduce_wrapped_iff` reduction after
  wrapping is not the residue of the integer on some integer; the two items above are operands
  below the modulus where it fails;
* residues of moduli that are not coprime do not determine a number below the product: `0` and
  `12` are below `6 * 4` and have the same residues modulo `6` and `4` (`noncoprime_collide`);
* a number outside the range is not reconstructed: on the residues of `M1 * M2 + 5`,
  `crt_reconstruct` returns `5` (`out_of_range_reduced`);
* a wrong inverse reconstructs a wrong number: with `U + 1` in place of `U`, the residues of
  `65521` give `196563` (`wrong_inverse`), and `U + 1` is not an inverse.

Each is a single input: a control shows that a hypothesis is used, not how often it matters.
-/

namespace ModularArithmetic

open Evidentc Evidentc.Ir

/-- `(a + b) % m` with the `u32` sum. -/
def naiveAddProg (m : Nat) : Program := binProg fun x y => .rem (.add x y) (nat m)

theorem naive_add_wrong :
    (naiveAddProg P).eval [BitVec.ofNat 32 (P - 1), BitVec.ofNat 32 (P - 1)] =
        some (BitVec.ofNat 32 4294967284) ∧
      (addProg P).eval [BitVec.ofNat 32 (P - 1), BitVec.ofNat 32 (P - 1)] =
        some (BitVec.ofNat 32 (P - 2)) ∧
      (P - 1 + (P - 1)) % P = P - 2 := by
  decide +kernel

theorem naive_mul_wrong_65537 :
    (mulSmallProg 65537).eval [BitVec.ofNat 32 65536, BitVec.ofNat 32 65536] =
        some (BitVec.ofNat 32 0) ∧
      (mulLadderProg 65537).eval [BitVec.ofNat 32 65536, BitVec.ofNat 32 65536] =
        some (BitVec.ofNat 32 1) ∧
      65536 * 65536 % 65537 = 1 := by
  decide +kernel

theorem naive_mul_wrong_p :
    (mulSmallProg P).eval [BitVec.ofNat 32 (P - 1), BitVec.ofNat 32 (P - 1)] =
        some (BitVec.ofNat 32 36) ∧
      (mulLadderProg P).eval [BitVec.ofNat 32 (P - 1), BitVec.ofNat 32 (P - 1)] =
        some (BitVec.ofNat 32 1) ∧
      (P - 1) * (P - 1) % P = 1 := by
  decide +kernel

theorem moduli_not_dvd : ¬ P ∣ 2 ^ 32 ∧ ¬ 65537 ∣ 2 ^ 32 ∧ ¬ M1 * M2 ∣ 2 ^ 32 := by
  decide +kernel

theorem noncoprime_collide :
    Nat.gcd 6 4 = 2 ∧ 0 < 6 * 4 ∧ 12 < 6 * 4 ∧ 0 % 6 = 12 % 6 ∧ 0 % 4 = 12 % 4 := by
  decide +kernel

theorem out_of_range_reduced :
    (crtReconstructProg M1 M2 U).eval
        [BitVec.ofNat 32 ((M1 * M2 + 5) % M1), BitVec.ofNat 32 ((M1 * M2 + 5) % M2)] =
      some (BitVec.ofNat 32 5) := by
  decide +kernel

theorem wrong_inverse :
    M1 * (U + 1) % M2 ≠ 1 ∧
      (crtReconstructProg M1 M2 (U + 1)).eval
          [BitVec.ofNat 32 (65521 % M1), BitVec.ofNat 32 (65521 % M2)] =
        some (BitVec.ofNat 32 196563) ∧
      (crtReconstructProg M1 M2 U).eval
          [BitVec.ofNat 32 (65521 % M1), BitVec.ofNat 32 (65521 % M2)] =
        some (BitVec.ofNat 32 65521) := by
  decide +kernel

end ModularArithmetic
