import LeanNativeFrontend.CPrime
import LeanNativeFrontend.Entries
import F1.Probe
-- F1 corpus R-07 (expect: reject). Unbounded, well-founded recursion with no runtime
-- replacement.
namespace F1.R07
def spec (x : BitVec 32) : BitVec 32 := if h : x = 0 then 0 else spec (x >>> 1) + 1
termination_by x.toNat
decreasing_by
  have : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simp [h']))
  simp [BitVec.toNat_ushiftRight]; omega
cprime_frontend R07 from spec
#f1_report R07
end F1.R07
