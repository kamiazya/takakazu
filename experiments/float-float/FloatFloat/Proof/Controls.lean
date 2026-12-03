import FloatFloat.Defs

/-!
# Negative controls, and float-float against binary64

Each theorem decides a statement about concrete bit patterns in the kernel
(`decide +kernel`, no `Lean.ofReduceBool`). `Within k z s` is `|z − s| ≤ 2^-k · |s|` on the
values in units of `2^-149`; the error bound of the addition (`FloatFloat.add_error`) is
`k = 45`, that of the product (`FloatFloat.mulWith_error`) `k = 44`.

| Control | Changed | Pairs | Effect |
|---|---|---|---|
| `sloppy_breaks` | the low parts added with one rounding (`addSloppy`) | `(1, 2^-30) + (−1, 2^-60)` | the result is `2^-30`, the sum `2^-30 + 2^-60`: relative error about `2^-30` |
| `naive_breaks` | no renormalization (`addNaive`) | `(2, 2^-23) + (−1, 2^-25)` | the pair `(1, 5·2^-25)` is not normalized |
| `reassoc_breaks` | TwoSum after the rewrite `(a + b) − b ↦ a` (`addReassoc`) | `(2^-30, 0) + (1, 0)` | the result is `1`, the sum `2^-30 + 1` |
| `unfused_breaks` | TwoProd by a rounded product and a rounded sum (`TwoSum.twoProdUnfused`) | `(1 + 2^-12, 0) · (1 + 2^-12, 0)` | the product error `2^-24` is lost |

In each, the operands are normalized and the operations of the model (`add`, `mulFma`,
`mulDekker`) meet the bound on the same pairs.

Float-float is not binary64, in either direction:

* `beyond_binary64`: `(1, 0) + (2^-60, 0)` is the pair `(1, 2^-60)`, exactly the sum
  `1 + 2^-60`, which has 61 significant bits and is no binary64 value: binary64 rounds the sum
  to `1`.
* `binary64_not_reached`: no normalized pair has the value `1 + 2^-24 + 2^-52`, a binary64
  value (`no_pair`): its `hi` must be `rn(1 + 2^-24 + 2^-52) = 1 + 2^-23`, and then
  `lo = −2^-24 + 2^-52` needs 28 bits. So `(1, 2^-24) + (2^-52, 0)`, whose exact sum it is,
  cannot be exact in float-float, while the binary64 sum of the same two values is.

This module depends on Lean core, evidentc and `experiments/two-sum` only.
-/

set_option exponentiation.threshold 512

namespace FloatFloat

open Evidentc Evidentc.Binary32

/-- The accurate addition with TwoSum's error term after the rewrite `(a + b) − b ↦ a`
(`TwoSum.twoSumReassoc`), the rewrite that WGSL allows. -/
def addReassoc (ops : Binary32Ops (BitVec 32)) (xh xl yh yl : BitVec 32) : BitVec 32 × BitVec 32 :=
  let ts := fun a b => (ops.add a b, TwoSum.twoSumReassoc ops a b)
  let s := ts xh yh
  let t := ts xl yl
  let c := ops.add s.2 t.1
  let v := ts s.1 c
  let w := ops.add t.2 v.2
  ts v.1 w

/-- The value of a pair of bit patterns, in units of `2^-149`. -/
def pval (z : BitVec 32 × BitVec 32) : Int := value z.1 z.2

/-- The sloppy addition loses the low part under cancellation: a relative error of about
`2^-30`, far above the bound `2^-45` that the accurate addition meets (exactly, here). -/
theorem sloppy_breaks :
    Normalized 0x3F800000 0x30800000 = true ∧ Normalized 0xBF800000 0x21800000 = true ∧
      Within 45 (pval (addSloppy rne 0x3F800000 0x30800000 0xBF800000 0x21800000))
        (value 0x3F800000 0x30800000 + value 0xBF800000 0x21800000) = false ∧
      pval (add rne 0x3F800000 0x30800000 0xBF800000 0x21800000) =
        value 0x3F800000 0x30800000 + value 0xBF800000 0x21800000 := by
  decide +kernel

/-- Without renormalization the result is not normalized; the accurate addition's is. -/
theorem naive_breaks :
    Normalized 0x40000000 0x34000000 = true ∧ Normalized 0xBF800000 0x33000000 = true ∧
      Normalized (addNaive rne 0x40000000 0x34000000 0xBF800000 0x33000000).1
        (addNaive rne 0x40000000 0x34000000 0xBF800000 0x33000000).2 = false ∧
      Normalized (add rne 0x40000000 0x34000000 0xBF800000 0x33000000).1
        (add rne 0x40000000 0x34000000 0xBF800000 0x33000000).2 = true := by
  decide +kernel

/-- After the rewrite `(a + b) − b ↦ a` inside TwoSum the error terms vanish, and the sum
loses its low part. -/
theorem reassoc_breaks :
    Normalized 0x30800000 0 = true ∧ Normalized 0x3F800000 0 = true ∧
      Within 45 (pval (addReassoc rne 0x30800000 0 0x3F800000 0))
        (value 0x30800000 0 + value 0x3F800000 0) = false ∧
      pval (add rne 0x30800000 0 0x3F800000 0) = value 0x30800000 0 + value 0x3F800000 0 := by
  decide +kernel

/-- TwoProd without a fused multiply-add (one rounded product, one rounded sum) loses the
product error of `(1 + 2^-12)^2`, which is `2^-24`; with the fused multiply-add and with
Dekker's TwoProd the product is exact. -/
theorem unfused_breaks :
    Within 44 (pval (mulWith rne TwoSum.twoProdUnfused 0x3F800800 0 0x3F800800 0))
        (signedUnits 0x3F800800 * signedUnits 0x3F800800 / 2 ^ 149) = false ∧
      (signedUnits 0x3F800800 * signedUnits 0x3F800800) % 2 ^ 149 = 0 ∧
      pval (mulFma 0x3F800800 0 0x3F800800 0) = signedUnits 0x3F800800 * signedUnits 0x3F800800 / 2 ^ 149 ∧
      mulDekker rne 0x3F800800 0 0x3F800800 0 = mulFma 0x3F800800 0 0x3F800800 0 := by
  decide +kernel

/-- Float-float holds `1 + 2^-60` exactly, which binary64 cannot. -/
theorem beyond_binary64 :
    add rne 0x3F800000 0 0x21800000 0 = (0x3F800000, 0x21800000) ∧
      pval (add rne 0x3F800000 0 0x21800000 0) = value 0x3F800000 0 + value 0x21800000 0 ∧
      RepB64 (value 0x3F800000 0 + value 0x21800000 0) = false := by
  decide +kernel

/-- The binary64 value `1 + 2^-24 + 2^-52`, in units of `2^-149`. -/
def v64 : Int := 2 ^ 149 + 2 ^ 125 + 2 ^ 97

/-- No normalized pair has the value `1 + 2^-24 + 2^-52`: `hi` must be its rounding, and the
rest is not a binary32 value. -/
theorem no_pair (h l : BitVec 32) (hn : Normalized h l = true) : value h l ≠ v64 := by
  intro hv
  simp only [Normalized, Bool.and_eq_true, beq_iff_eq] at hn
  obtain ⟨⟨⟨hh, hl⟩, hs⟩, hr⟩ := hn
  have hL := (TwoSum.finite_rep hl).1
  have hrn := TwoSum.add_rn hh hl hs
  rw [hr] at hrn
  -- The spacing at `v64` is `2^126`, so `rn v64 = 2^149 + 2^126`.
  have hE : TwoSum.ulpExp v64.natAbs = 126 :=
    Nat.le_antisymm (TwoSum.ulpExp_le_of_lt (by decide +kernel)) (TwoSum.le_ulpExp_of_le (by decide +kernel))
  have hv' : TwoSum.rn v64 = 2 ^ 149 + 2 ^ 126 := by
    unfold TwoSum.rn TwoSum.rnNat TwoSum.rnQuot
    rw [hE]
    decide +kernel
  have hl' : signedUnits l = -(2 ^ 125 - 2 ^ 97) := by
    unfold value at hv
    rw [hv, hv'] at hrn
    have : v64 = 2 ^ 149 + 2 ^ 125 + 2 ^ 97 := rfl
    omega
  -- The spacing at `2^125 − 2^97` is `2^101`, which does not divide it.
  have hE' : TwoSum.ulpExp (2 ^ 125 - 2 ^ 97 : Int).natAbs = 101 :=
    Nat.le_antisymm (TwoSum.ulpExp_le_of_lt (by decide +kernel)) (TwoSum.le_ulpExp_of_le (by decide +kernel))
  rw [hl'] at hL
  unfold TwoSum.RepI TwoSum.Rep at hL
  rw [Int.natAbs_neg, hE'] at hL
  revert hL
  decide +kernel

/-- `1 + 2^-24 + 2^-52` is a binary64 value and the exact sum of the normalized pairs
`(1, 2^-24)` and `(2^-52, 0)`; the float-float sum is not exact (`no_pair`). -/
theorem binary64_not_reached :
    Normalized 0x3F800000 0x33800000 = true ∧ Normalized 0x25800000 0 = true ∧
      value 0x3F800000 0x33800000 + value 0x25800000 0 = v64 ∧ RepB64 v64 = true ∧
      pval (add rne 0x3F800000 0x33800000 0x25800000 0) ≠ v64 := by
  decide +kernel

end FloatFloat
