import F3.Registry
import F3.Emit
import F3.Tools

/-!
# Case B: one model, a Rust realization and a WGSL realization (CPU / GPU)

The model `mixB` is a function on `BitVec 32`; it names no target. One `Ir.Program` computes it
(`mixProgram_eval`). Each realization is defined through a **target AST**, produced from the
program by Evidentc's existing lowering (`Ir.Program.toRust`, `Ir.Program.toWgsl`), and its
relation to the model is derived from Evidentc's theorems `Ir.Program.toRust?_eval` and
`Ir.Program.toWgsl?_eval`. The target is a property of the realization, not of the model.

The plan chooses per need: `needCpu` → `rustReal`, `needGpu` → `wgslReal`. The emitter prints
each planned realization's AST (`F3/Emit.lean`). As in #765, nothing runs on a GPU; the texts are
written to `out/` and the Rust text is compiled by `tools/run.sh`.

No realization here uses `implemented_by` or `extern`; the evaluators `Rust.U32FnDef.eval` and
`Wgsl.U32FnDef.eval` are plain definitions (`grep` in `out/caseB-extern.txt`). The binding does
not check this: an `implemented_by` would pass every R check (F2 review M3).
-/

namespace F3.CaseB

open Evidentc Evidentc.Outcomes
open Evident.Verification.Assurance (Claim Status)

/-! ## The model: no target in it -/

def mixB (v : BitVec 32 × BitVec 32) : BitVec 32 := (v.1 ^^^ (v.2 <<< 3)) + v.2

/-! ## One IR program, two target ASTs from the existing lowerings -/

def mixProgram : Ir.Program :=
  { params := ["x", "y"], body := [], result := .add (.xor (.var "x") (.shl (.var "y") 3)) (.var "y") }

theorem mixProgram_checked : mixProgram.checked = true := by decide

theorem mixProgram_eval (x y : BitVec 32) : mixProgram.eval [x, y] = some (mixB (x, y)) := by
  simp [mixProgram, mixB, Ir.Program.eval, Ir.execStmts, Ir.paramEnv, Ir.Expr.eval, Ir.Env.lookup]

def mixRust : Rust.U32FnDef := mixProgram.toRust "mix"
def mixWgsl : Wgsl.U32FnDef := mixProgram.toWgsl "mix"

theorem mixRust_lowered : mixProgram.toRust? "mix" = .ok mixRust := by
  simp [Ir.Program.toRust?, mixProgram_checked, mixRust]
theorem mixWgsl_lowered : mixProgram.toWgsl? "mix" = .ok mixWgsl := by
  simp [Ir.Program.toWgsl?, mixProgram_checked, mixWgsl]

theorem mixRust_eval (v : BitVec 32 × BitVec 32) : mixRust.eval [v.1, v.2] = some (mixB v) :=
  (Ir.Program.toRust?_eval _ _ _ mixRust_lowered _).trans (mixProgram_eval _ _)
theorem mixWgsl_eval (v : BitVec 32 × BitVec 32) : mixWgsl.eval [v.1, v.2] = some (mixB v) :=
  (Ir.Program.toWgsl?_eval _ _ _ mixWgsl_lowered _).trans (mixProgram_eval _ _)

/-! ## Two realizations, each through its target AST -/

def claimOf (ev : String) : Claim :=
  { id := "mix", status := .proven, evidence := ev, scope := "every input", premises := [], assumptions := [] }

def decl : Decl (BitVec 32 × BitVec 32) (BitVec 32) Unit :=
  { space := fun _ => true, failures := [], success := fun v x => x == mixB v,
    successWitness := some ((0, 0), 0) }

def rustReal : Realization (BitVec 32 × BitVec 32) (BitVec 32) Unit where
  name := "rust"
  claim := claimOf "Evidentc Ir.Program.toRust?_eval"
  decl := decl
  impl v := match mixRust.eval [v.1, v.2] with | some w => .ok w | none => .err "arity" ()

def wgslReal : Realization (BitVec 32 × BitVec 32) (BitVec 32) Unit where
  name := "wgsl"
  claim := claimOf "Evidentc Ir.Program.toWgsl?_eval"
  decl := decl
  impl v := match mixWgsl.eval [v.1, v.2] with | some w => .ok w | none => .err "arity" ()

theorem rustReal_impl (v) : rustReal.impl v = .ok (mixB v) := by simp only [rustReal, mixRust_eval]
theorem wgslReal_impl (v) : wgslReal.impl v = .ok (mixB v) := by simp only [wgslReal, mixWgsl_eval]

/-- The facts every exact, total realization of `mixB` with declaration `decl` gives. -/
theorem total_rel (r : Realization (BitVec 32 × BitVec 32) (BitVec 32) Unit)
    (h : ∀ v, r.impl v = .ok (mixB v)) : Realizes mixB r Rel.exact := by
  intro v _ x hx; rw [h, Outcome.ok.injEq] at hx; exact hx.symm

theorem total_sound (r : Realization (BitVec 32 × BitVec 32) (BitVec 32) Unit) (hd : r.decl = decl)
    (h : ∀ v, r.impl v = .ok (mixB v)) : r.Sound := by
  refine ⟨fun v _ _ _ he => ?_, fun v _ x hx => ?_⟩
  · rw [h] at he; exact nomatch he
  · rw [h, Outcome.ok.injEq] at hx; subst hx; simp [hd, decl, Decl.expected, firstCase]

@[f3_realizes mixB] theorem rustReal_rel : Realizes mixB rustReal Rel.exact := total_rel _ rustReal_impl
@[f3_realizes mixB] theorem wgslReal_rel : Realizes mixB wgslReal Rel.exact := total_rel _ wgslReal_impl

/-! ## Needs: the consumer of a CPU product and of a GPU product

Their contents are the same; nothing in a `Need` names a target (the #766 layer has no field for
it). -/

def needOf (name : String) : Need (BitVec 32 × BitVec 32) (BitVec 32) :=
  { name, req := ⟨fun _ => true, [], true⟩, accept := fun v x => x == mixB v, status := .proven }

def needCpu := needOf "cpu"
def needGpu := needOf "gpu"

theorem total_compat (n : String) (r : Realization (BitVec 32 × BitVec 32) (BitVec 32) Unit)
    (hd : r.decl = decl) (hs : r.claim.status = .proven) : Compatible (needOf n) r where
  covers _ _ := by rw [hd]; rfl
  failures _ _ _ h := by rw [hd] at h; simp [decl, firstCase] at h
  accuracy _ _ _ _ h := by rw [hd] at h; exact h
  status := by rw [hs]; exact (by decide : Status.proven ≤ Status.proven)

@[f3_compat] theorem rustReal_cpu : Compatible needCpu rustReal := total_compat _ _ rfl rfl
@[f3_compat] theorem wgslReal_gpu : Compatible needGpu wgslReal := total_compat _ _ rfl rfl
/-- Control: the Rust realization is also compatible with the GPU need, because the need cannot
say "GPU". -/
@[f3_compat] theorem rustReal_gpu : Compatible needGpu rustReal := total_compat _ _ rfl rfl

/-! ## The plan: one line per (model, need); the target follows from the realization -/

/--
info: plan `F3.CaseB.planCpu`: F3.CaseB.mixB for F3.CaseB.needCpu uses F3.CaseB.rustReal under Rel.exact; other registered candidates: []
-/
#guard_msgs in
@[f3_plan] def planCpu : Candidate mixB needCpu :=
  ⟨rustReal, Rel.exact, rustReal_rel, total_sound _ rfl rustReal_impl, rustReal_cpu⟩

/--
info: plan `F3.CaseB.planGpu`: F3.CaseB.mixB for F3.CaseB.needGpu uses F3.CaseB.wgslReal under Rel.exact; other registered candidates: [F3.CaseB.rustReal]
-/
#guard_msgs in
@[f3_plan] def planGpu : Candidate mixB needGpu :=
  ⟨wgslReal, Rel.exact, wgslReal_rel, total_sound _ rfl wgslReal_impl, wgslReal_gpu⟩

/-! ## Emission per need -/

/--
info: // F3.CaseB.rustReal via F3.CaseB.mixRust (Evidentc.Rust.U32FnDef)
pub fn mix(x: u32, y: u32) -> u32 {
    (x ^ (y << 3u32)).wrapping_add(y)
}
-/
#guard_msgs in
#eval Emit.printPlan ``mixB ``needCpu .rust "mix"
/--
info: // F3.CaseB.wgslReal via F3.CaseB.mixWgsl (Evidentc.Wgsl.U32FnDef)
fn mix(x: u32, y: u32) -> u32 {
    return (x ^ (y << 3u)) + y;
}
-/
#guard_msgs in
#eval Emit.printPlan ``mixB ``needGpu .wgsl "mix"
-- The target is checked at emission, by the type of the AST, not by the plan.
/--
info: refused (capability): the code F3.CaseB.mixWgsl is a WGSL AST, not for F3.Emit.Target.rust
-/
#guard_msgs in
#eval Emit.printPlan ``mixB ``needGpu .rust "mix"
/--
info: refused (capability): the code F3.CaseB.mixRust is a Rust AST, not for F3.Emit.Target.wgsl
-/
#guard_msgs in
#eval Emit.printPlan ``mixB ``needCpu .wgsl "mix"

/-! ## The model mentions no target (checked over its definitional closure) -/

/--
info: "F3.CaseB.mixB reaches 16 constants; Evidentc.Rust: 0, Evidentc.Wgsl: 0, Evidentc.Ir: 0"
-/
#guard_msgs in
#eval Tools.mentions ``mixB [`Evidentc.Rust, `Evidentc.Wgsl, `Evidentc.Ir]
/--
info: "F3.CaseB.rustReal reaches 60 constants; Evidentc.Rust: 2, Evidentc.Wgsl: 0, Evidentc.Ir: 8"
-/
#guard_msgs in
#eval Tools.mentions ``rustReal [`Evidentc.Rust, `Evidentc.Wgsl, `Evidentc.Ir]
/--
info: "F3.CaseB.wgslReal reaches 60 constants; Evidentc.Rust: 0, Evidentc.Wgsl: 2, Evidentc.Ir: 8"
-/
#guard_msgs in
#eval Tools.mentions ``wgslReal [`Evidentc.Rust, `Evidentc.Wgsl, `Evidentc.Ir]

end F3.CaseB
