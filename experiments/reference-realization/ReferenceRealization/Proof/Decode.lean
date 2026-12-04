import ReferenceRealization.Proof.Enclosure
import Evidentc.Target.Binary32

/-!
# The reference reads bit patterns as evidentc does

`decode`, written from IEEE 754 § 3.4 without evidentc, has a value exactly on the finite bit
patterns (`decode_finite`), and that value is `Evidentc.Binary32.signedUnits x · 2^-149`, the
reading of the program's semantics (`decode_val`). This is the one definition the reference and
the fixed-precision realization must agree on; it is proven here, not assumed.
-/

namespace ReferenceRealization

open Evidentc Evidentc.Binary32

theorem decode_finite (x : BitVec 32) : (decode x.toNat).isSome = isFinite x := by
  unfold decode isFinite expField
  generalize x.toNat / 2 ^ 23 % 2 ^ 8 = E
  by_cases h : E = 255 <;> simp [h]

theorem decode_val (x : BitVec 32) {d : D} (h : decode x.toNat = some d) :
    d.val = (signedUnits x : ℝ) * 2 ^ (-149 : ℤ) := by
  unfold decode at h
  unfold signedUnits units signBit expField fracField
  generalize x.toNat / 2 ^ 23 % 2 ^ 8 = E at h ⊢
  generalize x.toNat % 2 ^ 23 = T at h ⊢
  by_cases h255 : E = 255
  · simp [h255] at h
  · simp only [h255, if_false, Option.some.injEq] at h
    subst h
    simp only [D.val]
    by_cases he : E = 0
    · subst he
      by_cases hs : 2 ^ 31 ≤ x.toNat <;> simp [hs]
    · have hpow : (2 : ℝ) ^ ((E : Int) - 150) = (2 : ℝ) ^ (E - 1) * 2 ^ (-149 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 1
        omega
      by_cases hs : 2 ^ 31 ≤ x.toNat <;> simp [he, hs, hpow] <;> ring_nf

end ReferenceRealization
