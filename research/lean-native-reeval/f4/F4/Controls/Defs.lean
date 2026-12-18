import F4.Needs

/-!
# Negative-control realizations (each is a sound realization of `scale`; the registry accepts it)

* `cpuGpuLeak` (T2 control): a CPU realization whose runtime function also calls the GPU-only
  helper `Gpu.mulHi` (with a zero argument, so the value is unchanged).
* `cpuProofLeak` (T3 control): a CPU realization whose runtime function uses the proof-only
  definition `Model.bound` (`bound - 9 = 0`).

Each has its own need (same content as `needExact`, another name), so that its plan does not
collide with the plan of `cpu`.
-/

namespace F4.Controls
open F2 F4.Shared F4.Model F4.Gpu F4.Needs
open Evidentc.Outcomes

def gpuLeakFn (p : Px) : Px := ⟨mulDiv 7 (p.v % word) 10 + mulHi 0 p.v⟩
def proofLeakFn (p : Px) : Px := ⟨mulDiv 7 (p.v % word) 10 + (bound - 9)⟩

theorem gpuLeakFn_eq (x : Nat) (h : 7 * x < word) : (gpuLeakFn ⟨x⟩).v = scale x := by
  have hx : x < word := by simp [word] at h ⊢; omega
  simp only [gpuLeakFn, mulDiv, mulHi, Nat.mod_eq_of_lt hx, scale, Nat.zero_mul, Nat.zero_div, Nat.add_zero]

theorem proofLeakFn_eq (x : Nat) (h : 7 * x < word) : (proofLeakFn ⟨x⟩).v = scale x := by
  have hx : x < word := by simp [word] at h ⊢; omega
  simp only [proofLeakFn, mulDiv, bound, Nat.mod_eq_of_lt hx, scale, Nat.sub_self, Nat.add_zero]

def mk (name : String) (f : Px → Px) : Realization Nat Nat Unit where
  name := name
  claim := { id := "scale_7_10", status := .proven, evidence := name, scope := "7 x < 2^32",
             premises := [], assumptions := [] }
  decl := { space := fun x => decide (7 * x < word), failures := [], success := fun x v => v == scale x,
            successWitness := some (0, 0) }
  impl x := .ok (f ⟨x⟩).v

def cpuGpuLeak : Realization Nat Nat Unit := mk "cpuGpuLeak" gpuLeakFn
def cpuProofLeak : Realization Nat Nat Unit := mk "cpuProofLeak" proofLeakFn

theorem mk_sound (name : String) (f : Px → Px) (hf : ∀ x, 7 * x < word → (f ⟨x⟩).v = scale x) :
    (mk name f).Sound :=
  ⟨fun _ _ _ _ he => by simp [mk] at he,
   fun x hx v hv => by
    simp only [mk, Outcome.ok.injEq] at hv; subst hv
    simp only [mk, decide_eq_true_eq] at hx
    simp [mk, Decl.expected, firstCase, hf x hx]⟩

theorem mk_rel (name : String) (f : Px → Px) (hf : ∀ x, 7 * x < word → (f ⟨x⟩).v = scale x) :
    RealizesR scale (mk name f) 0 := by
  intro x hx v hv
  simp only [mk, decide_eq_true_eq] at hx
  simp only [mk, Outcome.ok.injEq] at hv
  subst hv; rw [hf x hx]; omega

theorem cpuGpuLeak_sound : cpuGpuLeak.Sound := mk_sound _ _ gpuLeakFn_eq
theorem cpuProofLeak_sound : cpuProofLeak.Sound := mk_sound _ _ proofLeakFn_eq
theorem cpuGpuLeak_rel : RealizesR scale cpuGpuLeak 0 := mk_rel _ _ gpuLeakFn_eq
theorem cpuProofLeak_rel : RealizesR scale cpuProofLeak 0 := mk_rel _ _ proofLeakFn_eq

def needGpuLeak := need "exact/0.9/ctl-gpu-leak" (fun x => decide (7 * x < word)) 9
def needProofLeak := need "exact/0.9/ctl-proof-leak" (fun x => decide (7 * x < word)) 9

theorem mk_compat (name : String) (f : Px → Px) (t : String) :
    Compatible (need t (fun x => decide (7 * x < word)) 9) (mk name f) where
  covers _ h := h
  failures _ _ _ h := by simp [mk, firstCase] at h
  accuracy x _ _ v h := by
    simp only [mk, beq_iff_eq] at h; subst h; exact scale_within x
  status := by simp only [need, mk]; decide

theorem cpuGpuLeak_compat : Compatible needGpuLeak cpuGpuLeak := mk_compat _ _ _
theorem cpuProofLeak_compat : Compatible needProofLeak cpuProofLeak := mk_compat _ _ _

/-! ## POST HOC (added after the first run): a proof-only definition that Lean does not inline

In the first run the Lean IR of `proofLeakFn` did not reference `Model.bound` (the compiler folded
the constant), so the T3 control was not caught in the Lean-IR view. `slack` is recursive, so
the compiler keeps a call to it. It occurs only in the statement of `slack_eq_zero` (proof-only
before selection, through the claim of `ctlProofLeakIr`), and `proofLeakIrFn` calls it at run time.
-/

def slack : Nat → Nat
  | 0 => 0
  | n + 1 => slack n

theorem slack_eq_zero (n : Nat) : slack n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [slack, ih]

def proofLeakIrFn (p : Px) : Px := ⟨mulDiv 7 (p.v % word) 10 + slack p.v⟩

theorem proofLeakIrFn_eq (x : Nat) (h : 7 * x < word) : (proofLeakIrFn ⟨x⟩).v = scale x := by
  have hx : x < word := by simp [word] at h ⊢; omega
  simp only [proofLeakIrFn, mulDiv, slack_eq_zero, Nat.mod_eq_of_lt hx, scale, Nat.add_zero]

def cpuProofLeakIr : Realization Nat Nat Unit := mk "cpuProofLeakIr" proofLeakIrFn
theorem cpuProofLeakIr_sound : cpuProofLeakIr.Sound := mk_sound _ _ proofLeakIrFn_eq
theorem cpuProofLeakIr_rel : RealizesR scale cpuProofLeakIr 0 := mk_rel _ _ proofLeakIrFn_eq
def needProofLeakIr := need "exact/0.9/ctl-proof-leak-ir" (fun x => decide (7 * x < word)) 9
theorem cpuProofLeakIr_compat : Compatible needProofLeakIr cpuProofLeakIr := mk_compat _ _ _

end F4.Controls
