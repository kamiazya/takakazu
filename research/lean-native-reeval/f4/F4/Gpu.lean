import F2.Base
import F4.Model

/-!
# The GPU realization, with a WGSL-only helper

`mulHi a b` is the high word of the 64-bit product. WGSL has no 64-bit integers, so on the GPU
it is a WGSL helper function (`mul_hi` in `tools/targets.json`). The CPU target has no entry for
it: it is GPU-only. `gpuScaleFn` multiplies by `gpuK = ⌈0.7 · 2^32⌉` and keeps the high word, so
it is within one of the model.
-/

namespace F4.Gpu
open F2 F4.Shared F4.Model
open Evidentc.Outcomes
open Evident.Verification.Assurance (Claim Status)

/-- The WGSL-only helper (its Lean definition is the reference semantics). -/
def mulHi (a b : Nat) : Nat := a * b / word

def gpuK : Nat := 3006477108

def gpuScaleFn (p : Px) : Px := ⟨mulHi (p.v % word) gpuK⟩

theorem gpuScaleFn_near (x : Nat) (h : x < word) :
    (gpuScaleFn ⟨x⟩).v ≤ scale x + 1 ∧ scale x ≤ (gpuScaleFn ⟨x⟩).v := by
  simp only [word] at h
  simp only [gpuScaleFn, mulHi, word, gpuK, Nat.mod_eq_of_lt h, scale]
  omega

def gpu : Realization Nat Nat Unit where
  name := "gpu"
  claim := { id := "scale_7_10", status := .proven, evidence := "F4.Gpu.gpuScaleFn_near",
             scope := "x < 2^32; within 1", premises := [], assumptions := [] }
  decl := { space := fun x => decide (x < word), failures := [], success := fun x v => within 10 x v,
            successWitness := some (0, 0) }
  impl x := .ok (gpuScaleFn ⟨x⟩).v

theorem gpu_within (x : Nat) (h : x < word) : within 10 x (gpuScaleFn ⟨x⟩).v = true := by
  have := gpuScaleFn_near x h
  simp only [within, scale, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; omega

theorem gpu_sound : gpu.Sound :=
  ⟨fun _ _ _ _ he => by simp [gpu] at he,
   fun x hx v hv => by
    simp only [gpu, Outcome.ok.injEq] at hv; subst hv
    simp only [gpu, decide_eq_true_eq] at hx
    simp [gpu, Decl.expected, firstCase, gpu_within x hx]⟩

theorem gpu_rel : RealizesR scale gpu 1 := by
  intro x hx v hv
  simp only [gpu, decide_eq_true_eq] at hx
  simp only [gpu, Outcome.ok.injEq] at hv
  subst hv; have := gpuScaleFn_near x hx; omega

end F4.Gpu
