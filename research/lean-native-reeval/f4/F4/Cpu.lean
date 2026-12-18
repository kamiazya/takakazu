import F2.Base
import F4.Model

/-!
# The CPU realization

`cpuScaleFn` is the runtime function. It calls the shared helper `mulDiv`, which Lean's compiler
replaces by `mulDivImpl` (`@[csimp]`, `Shared.lean`). `cpu` is the F2 `Realization` whose `impl`
calls `cpuScaleFn`; `cpu_rel` names the model in its statement (F2 mechanism E).
-/

namespace F4.Cpu
open F2 F4.Shared F4.Model
open Evidentc.Outcomes
open Evident.Verification.Assurance (Claim Status)

def cpuScaleFn (p : Px) : Px := ⟨mulDiv 7 (p.v % word) 10⟩

theorem cpuScaleFn_eq (x : Nat) (h : 7 * x < word) : (cpuScaleFn ⟨x⟩).v = scale x := by
  have hx : x < word := by simp [word] at h ⊢; omega
  simp only [cpuScaleFn, mulDiv, Nat.mod_eq_of_lt hx, scale]

def cpu : Realization Nat Nat Unit where
  name := "cpu"
  claim := { id := "scale_7_10", status := .proven, evidence := "F4.Cpu.cpuScaleFn_eq",
             scope := "7 x < 2^32", premises := [], assumptions := [] }
  decl := { space := fun x => decide (7 * x < word), failures := [], success := fun x v => v == scale x,
            successWitness := some (0, 0) }
  impl x := .ok (cpuScaleFn ⟨x⟩).v

theorem cpu_sound : cpu.Sound :=
  ⟨fun _ _ _ _ he => by simp [cpu] at he,
   fun x hx v hv => by
    simp only [cpu, Outcome.ok.injEq] at hv; subst hv
    simp only [cpu, decide_eq_true_eq] at hx
    simp [cpu, Decl.expected, firstCase, cpuScaleFn_eq x hx]⟩

theorem cpu_rel : RealizesR scale cpu 0 := by
  intro x hx v hv
  simp only [cpu, decide_eq_true_eq] at hx
  simp only [cpu, Outcome.ok.injEq] at hv
  subst hv; rw [cpuScaleFn_eq x hx]; omega

end F4.Cpu
