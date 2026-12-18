import F4.Cpu
import F4.Gpu

/-!
# Needs (consumer side) and the compatibility proofs

* `needExact`: below the overflow bound, within 0.9. Only `cpu` is compatible (`gpu` may be one
  above the model).
* `needApprox`: every 32-bit input, within 1.0. Only `gpu` is compatible (`cpu` does not cover
  `7 x ≥ 2^32`).
-/

namespace F4.Needs
open F2 F4.Shared F4.Model F4.Cpu F4.Gpu
open Evidentc.Outcomes

def need (name : String) (space : Nat → Bool) (t : Nat) : Need Nat Nat :=
  { name, req := ⟨space, [], true⟩, accept := fun x v => within t x v, status := .proven }

def needExact := need "exact/0.9" (fun x => decide (7 * x < word)) 9
def needApprox := need "all/1.0" (fun x => decide (x < word)) 10

theorem cpu_compat_exact : Compatible needExact cpu where
  covers _ h := h
  failures _ _ _ h := by simp [cpu, firstCase] at h
  accuracy x _ _ v h := by
    simp only [cpu, beq_iff_eq] at h; subst h; exact scale_within x
  status := by decide

theorem gpu_compat_approx : Compatible needApprox gpu where
  covers _ h := h
  failures _ _ _ h := by simp [gpu, firstCase] at h
  accuracy x _ _ v h := h
  status := by decide

end F4.Needs
