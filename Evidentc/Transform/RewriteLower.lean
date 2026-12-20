import Evidentc.Ir.F32DivRecip
import Evidentc.Ir.IndexedRewrite
import Evidentc.Transform.After

/-!
# Rewrite, then lower: the `f32` and indexed lowerings as checked passes

The checked lowerings of two families of the shared IR as instances of `Checked`
(`Evidentc.Transform.Pass`), each built from its existing theorem and no new proof about its
semantics:

- `f32Rust ops name` and `f32Wgsl ops name`: `Ir.F32Program.toRust?` and
  `Ir.F32Program.toWgsl?`, from `Ir.F32Program.toRust?_eval` and `Ir.F32Program.toWgsl?_eval`.
  The languages (`irF32 ops`, `rustF32 ops`, `wgslF32 ops`) are over a binary32 interface
  `ops`, kept generic: every statement below holds for every `Binary32Ops`, as the existing ones
  do. That a WGSL implementation realizes some `ops` is not claimed (see
  `Evidentc.Ir.F32DivRecip`, "On WGSL").
- `indexedRust name state`: `Ir.IndexedProgram.toRust?`, from `Ir.IndexedProgram.toRust?_run`.
- `indexedWgsl name state`: `Ir.IndexedProgram.toWgsl?`, from `Ir.IndexedProgram.toWgsl?_run`.
  The WGSL language `wgslIndexed` takes the behaviour of an access out of range (`Oob`) as part
  of its input, and the relation of inputs projects it away: the source, which traps, is related
  to the target under **every** such behaviour. This is a statement about the target's model;
  it says nothing about the execution on actual hardware.

Each relation of observations is equality, and each relation of inputs is equality (or, for
`indexedWgsl`, equality of the array).

The existing rewrite-then-lower theorems are rederived from `Checked.eval_after`
(`Evidentc.Transform.After`), with statements identical to the existing ones (each `example`
after a theorem checks, at reducible transparency, that the two types are the same):

| here | existing |
| --- | --- |
| `F32Program.rewrite_toRust?_eval'` | `Ir.F32Program.rewrite_toRust?_eval` |
| `F32Program.rewrite_toWgsl?_eval'` | `Ir.F32Program.rewrite_toWgsl?_eval` |
| `F32Program.rewriteDivPow2_toRust?_eval'` | `Ir.F32Program.rewriteDivPow2_toRust?_eval` |
| `F32Program.rewriteDivPow2_toWgsl?_eval'` | `Ir.F32Program.rewriteDivPow2_toWgsl?_eval` |
| `F32Program.rewriteDivRecip_toRust?_eval'` | `Ir.F32Program.rewriteDivRecip_toRust?_eval` |
| `F32Program.rewriteDivRecip_toWgsl?_eval'` | `Ir.F32Program.rewriteDivRecip_toWgsl?_eval` |
| `IndexedProgram.rewrite_toRust?_run'` | `Ir.IndexedProgram.rewrite_toRust?_run` |
| `IndexedProgram.rewrite_toWgsl?_run'` | `Ir.IndexedProgram.rewrite_toWgsl?_run` |

The exact rewrites take the reference `spec = id`; `rewriteDivPow2` too, under its assumption
`DivByReciprocalLit ops`, which enters through the hypothesis `hr` of `Checked.eval_after` (its
`rewriteDivPow2_evalWith`). `rewriteDivRecip` changes the rounding: it takes the reference
program `spec = Ir.F32Program.divRecipResult`, under `RecipLitOk ops` (again through `hr`), and
its statements are correctness relative to that reference, not equivalence to the original
program.

**Negative control.** `rewriteDivRecip` with `spec = id` is refuted: `hr` itself fails
(`divRecip_id_hr_refuted`), and so does the end-to-end statement it would give
(`divRecip_id_refuted`): for `divRecipThird`, `x / 3` with one `f32` parameter, the Rust
function lowered from the rewritten program returns `0x3FD55556` on `x = 5` (`0x40A00000`) in
`Binary32.rne`, where the program returns `0x3FD55555`. The values are computed by the kernel
(`decide`).

This module depends on Lean core and evident.
-/

namespace Evidentc.Transform

open Evidentc

/-! ## The languages -/

/-- The `f32` programs of the shared IR, over the binary32 interface `ops`. -/
abbrev irF32 {F : Type} (ops : Binary32Ops F) : Lang (List (BitVec 32 ⊕ F)) (Option F) :=
  ⟨Ir.F32Program, fun p => p.evalWith ops⟩

/-- The `f32` functions of the Rust AST, over the binary32 interface `ops`. -/
abbrev rustF32 {F : Type} (ops : Binary32Ops F) : Lang (List (BitVec 32 ⊕ F)) (Option F) :=
  ⟨Rust.F32FnDef, fun f => f.evalF32 ops⟩

/-- The `f32` functions of the WGSL AST, over the binary32 interface `ops`. -/
abbrev wgslF32 {F : Type} (ops : Binary32Ops F) : Lang (List (BitVec 32 ⊕ F)) (Option F) :=
  ⟨Wgsl.F32FnDef, fun f => f.evalF32 ops⟩

/-- The indexed programs of the shared IR: the words they leave in the array. -/
abbrev irIndexed : Lang (List (BitVec 32)) (Option (List (BitVec 32))) :=
  ⟨Ir.IndexedProgram, Ir.IndexedProgram.run⟩

/-- The indexed functions of the Rust AST. -/
abbrev rustIndexed : Lang (List (BitVec 32)) (Option (List (BitVec 32))) :=
  ⟨Rust.IndexedFnDef, Rust.IndexedFnDef.run⟩

/-- The indexed functions of the WGSL AST; the input is the behaviour of an access out of
range, with the words of the array. -/
abbrev wgslIndexed : Lang (Oob × List (BitVec 32)) (Option (List (BitVec 32))) :=
  ⟨Wgsl.IndexedFnDef, fun f y => f.run y.1 y.2⟩

/-! ## The checked lowerings -/

/-- `Ir.F32Program.toRust?`, from `Ir.F32Program.toRust?_eval`. -/
def f32Rust {F : Type} (ops : Binary32Ops F) (name : String) :
    Checked (irF32 ops) (rustF32 ops) where
  run p := p.toRust? name
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by subst hyx; exact (Ir.F32Program.toRust?_eval ops name p q hq y).symm

/-- `Ir.F32Program.toWgsl?`, from `Ir.F32Program.toWgsl?_eval`. -/
def f32Wgsl {F : Type} (ops : Binary32Ops F) (name : String) :
    Checked (irF32 ops) (wgslF32 ops) where
  run p := p.toWgsl? name
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by subst hyx; exact (Ir.F32Program.toWgsl?_eval ops name p q hq y).symm

/-- `Ir.IndexedProgram.toRust?`, from `Ir.IndexedProgram.toRust?_run`. -/
def indexedRust (name state : String) : Checked irIndexed rustIndexed where
  run p := p.toRust? name state
  inRel y x := y = x
  outRel a b := a = b
  sound p q hq y x hyx := by
    subst hyx; exact (Ir.IndexedProgram.toRust?_run name state p q hq y).symm

/-- `Ir.IndexedProgram.toWgsl?`, from `Ir.IndexedProgram.toWgsl?_run`: the target's input
carries the behaviour out of range, which the relation of inputs projects away. -/
def indexedWgsl (name state : String) : Checked irIndexed wgslIndexed where
  run p := p.toWgsl? name state
  inRel y x := y.2 = x
  outRel a b := a = b
  sound p q hq y x hyx := by
    subst hyx; exact (Ir.IndexedProgram.toWgsl?_run name state p q hq y.1 y.2).symm

/-! ## The existing rewrite-then-lower theorems, rederived -/

/-- `Ir.F32Program.rewrite_toRust?_eval`, from `Checked.eval_after` with `spec = id`. -/
theorem F32Program.rewrite_toRust?_eval' {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32Program) (f : Rust.F32FnDef) (hf : p.rewrite.1.toRust? name = .ok f)
    (args : List (BitVec 32 ⊕ F)) : f.evalF32 ops args = p.evalWith ops args :=
  (f32Rust ops name).eval_after (fun p => p.rewrite.1) id
    (fun p x => Ir.F32Program.rewrite_evalWith ops p x) (fun _ _ h => h) (p := p) hf rfl

example : type_of% @Ir.F32Program.rewrite_toRust?_eval =
    type_of% @F32Program.rewrite_toRust?_eval' := by with_reducible rfl

/-- `Ir.F32Program.rewrite_toWgsl?_eval`, from `Checked.eval_after` with `spec = id`. -/
theorem F32Program.rewrite_toWgsl?_eval' {F : Type} (ops : Binary32Ops F) (name : String)
    (p : Ir.F32Program) (f : Wgsl.F32FnDef) (hf : p.rewrite.1.toWgsl? name = .ok f)
    (args : List (BitVec 32 ⊕ F)) : f.evalF32 ops args = p.evalWith ops args :=
  (f32Wgsl ops name).eval_after (fun p => p.rewrite.1) id
    (fun p x => Ir.F32Program.rewrite_evalWith ops p x) (fun _ _ h => h) (p := p) hf rfl

example : type_of% @Ir.F32Program.rewrite_toWgsl?_eval =
    type_of% @F32Program.rewrite_toWgsl?_eval' := by with_reducible rfl

/-- `Ir.F32Program.rewriteDivPow2_toRust?_eval`, from `Checked.eval_after` with `spec = id`;
`DivByReciprocalLit ops` enters through `hr`. -/
theorem F32Program.rewriteDivPow2_toRust?_eval' {F : Type} (ops : Binary32Ops F)
    (h : Ir.DivByReciprocalLit ops) (name : String) (p : Ir.F32Program) (f : Rust.F32FnDef)
    (hf : p.rewriteDivPow2.1.toRust? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.evalWith ops args :=
  (f32Rust ops name).eval_after (fun p => p.rewriteDivPow2.1) id
    (fun p x => Ir.F32Program.rewriteDivPow2_evalWith ops h p x) (fun _ _ h => h) (p := p) hf rfl

example : type_of% @Ir.F32Program.rewriteDivPow2_toRust?_eval =
    type_of% @F32Program.rewriteDivPow2_toRust?_eval' := by with_reducible rfl

/-- `Ir.F32Program.rewriteDivPow2_toWgsl?_eval`, from `Checked.eval_after` with `spec = id`;
`DivByReciprocalLit ops` enters through `hr`. -/
theorem F32Program.rewriteDivPow2_toWgsl?_eval' {F : Type} (ops : Binary32Ops F)
    (h : Ir.DivByReciprocalLit ops) (name : String) (p : Ir.F32Program) (f : Wgsl.F32FnDef)
    (hf : p.rewriteDivPow2.1.toWgsl? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.evalWith ops args :=
  (f32Wgsl ops name).eval_after (fun p => p.rewriteDivPow2.1) id
    (fun p x => Ir.F32Program.rewriteDivPow2_evalWith ops h p x) (fun _ _ h => h) (p := p) hf rfl

example : type_of% @Ir.F32Program.rewriteDivPow2_toWgsl?_eval =
    type_of% @F32Program.rewriteDivPow2_toWgsl?_eval' := by with_reducible rfl

/-- `Ir.F32Program.rewriteDivRecip_toRust?_eval`, from `Checked.eval_after` with the reference
`spec = Ir.F32Program.divRecipResult`; `RecipLitOk ops` enters through `hr`. Correctness
relative to the reference program, not equivalence to `p`. -/
theorem F32Program.rewriteDivRecip_toRust?_eval' {F : Type} (ops : Binary32Ops F)
    (h : Ir.RecipLitOk ops) (name : String) (p : Ir.F32Program) (f : Rust.F32FnDef)
    (hf : p.rewriteDivRecip.1.toRust? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.divRecipResult.evalWith ops args :=
  (f32Rust ops name).eval_after (fun p => p.rewriteDivRecip.1) Ir.F32Program.divRecipResult
    (fun p x => Ir.F32Program.rewriteDivRecip_evalWith ops h p x) (fun _ _ h => h) (p := p) hf rfl

example : type_of% @Ir.F32Program.rewriteDivRecip_toRust?_eval =
    type_of% @F32Program.rewriteDivRecip_toRust?_eval' := by with_reducible rfl

/-- `Ir.F32Program.rewriteDivRecip_toWgsl?_eval`, from `Checked.eval_after` with the reference
`spec = Ir.F32Program.divRecipResult`; `RecipLitOk ops` enters through `hr`. Correctness
relative to the reference program, not equivalence to `p`. -/
theorem F32Program.rewriteDivRecip_toWgsl?_eval' {F : Type} (ops : Binary32Ops F)
    (h : Ir.RecipLitOk ops) (name : String) (p : Ir.F32Program) (f : Wgsl.F32FnDef)
    (hf : p.rewriteDivRecip.1.toWgsl? name = .ok f) (args : List (BitVec 32 ⊕ F)) :
    f.evalF32 ops args = p.divRecipResult.evalWith ops args :=
  (f32Wgsl ops name).eval_after (fun p => p.rewriteDivRecip.1) Ir.F32Program.divRecipResult
    (fun p x => Ir.F32Program.rewriteDivRecip_evalWith ops h p x) (fun _ _ h => h) (p := p) hf rfl

example : type_of% @Ir.F32Program.rewriteDivRecip_toWgsl?_eval =
    type_of% @F32Program.rewriteDivRecip_toWgsl?_eval' := by with_reducible rfl

/-- `Ir.IndexedProgram.rewrite_toRust?_run`, from `Checked.eval_after` with `spec = id`. -/
theorem IndexedProgram.rewrite_toRust?_run' (name state : String) (p : Ir.IndexedProgram)
    (f : Rust.IndexedFnDef) (hf : (p.rewrite state).1.toRust? name state = .ok f)
    (s : List (BitVec 32)) : f.run s = p.run s :=
  (indexedRust name state).eval_after (fun p => (p.rewrite state).1) id
    (fun p x => Ir.IndexedProgram.rewrite_run state p x) (fun _ _ h => h) (p := p) hf rfl

example : type_of% @Ir.IndexedProgram.rewrite_toRust?_run =
    type_of% @IndexedProgram.rewrite_toRust?_run' := by with_reducible rfl

/-- `Ir.IndexedProgram.rewrite_toWgsl?_run`, from `Checked.eval_after` with `spec = id`: the
behaviour out of range `o` is the target's part of the input. -/
theorem IndexedProgram.rewrite_toWgsl?_run' (name state : String) (p : Ir.IndexedProgram)
    (f : Wgsl.IndexedFnDef) (hf : (p.rewrite state).1.toWgsl? name state = .ok f) (o : Oob)
    (s : List (BitVec 32)) : f.run o s = p.run s :=
  (indexedWgsl name state).eval_after (fun p => (p.rewrite state).1) id
    (fun p x => Ir.IndexedProgram.rewrite_run state p x) (fun _ _ h => h) (p := p)
    (y := (o, s)) hf rfl

example : type_of% @Ir.IndexedProgram.rewrite_toWgsl?_run =
    type_of% @IndexedProgram.rewrite_toWgsl?_run' := by with_reducible rfl

/-! ## Negative control: `rewriteDivRecip` with `spec = id` -/

/-- `x / 3`, with one `f32` parameter `x`. -/
def divRecipThird : Ir.F32Program := ⟨[("x", .f32)], [], [], .div (.var "x") (.lit 3 0)⟩

-- The kernel evaluates the division and the product in `Binary32.rne`, and `recipLit? 3 0`.
set_option maxRecDepth 10000 in
/-- `5 / 3` in `Binary32.rne` is `0x3FD55555`. -/
theorem divRecipThird_evalWith_five :
    divRecipThird.evalWith Binary32.rne [.inr 0x40A00000] = some 0x3FD55555 := by decide

set_option maxRecDepth 10000 in
/-- The reference program of `rewriteDivRecip`, `5 * rne(1 / 3)`, gives `0x3FD55556`. -/
theorem divRecipThird_divRecipResult_evalWith_five :
    divRecipThird.divRecipResult.evalWith Binary32.rne [.inr 0x40A00000] = some 0x3FD55556 := by
  decide

/-- The hypothesis `hr` of `Checked.sound_after` for `rewriteDivRecip` with `spec = id` is
false, in `Binary32.rne`. -/
theorem divRecip_id_hr_refuted :
    ¬ ∀ (p : Ir.F32Program) (x : List (BitVec 32 ⊕ BitVec 32)),
      (irF32 Binary32.rne).eval p.rewriteDivRecip.1 x = (irF32 Binary32.rne).eval (id p) x := by
  intro h
  have := h divRecipThird [.inr 0x40A00000]
  simp only [id, Ir.F32Program.rewriteDivRecip_evalWith Binary32.rne Ir.rne_recipLitOk,
    divRecipThird_divRecipResult_evalWith_five, divRecipThird_evalWith_five] at this
  exact absurd (Option.some.inj this) (by decide)

/-- `rewriteDivRecip`, then the Rust lowering, does not keep the value of the original program:
on `divRecipThird`, at `x = 5` in `Binary32.rne`. -/
theorem divRecip_id_refuted :
    ∃ (p : Ir.F32Program) (name : String) (f : Rust.F32FnDef),
      p.rewriteDivRecip.1.toRust? name = .ok f ∧
        ∃ args : List (BitVec 32 ⊕ BitVec 32),
          f.evalF32 Binary32.rne args ≠ p.evalWith Binary32.rne args := by
  have hc : divRecipThird.rewriteDivRecip.1.checked = true :=
    Ir.F32Program.rewriteDivRecip_checked _ (by decide)
  have hf : divRecipThird.rewriteDivRecip.1.toRust? "f" =
      .ok (divRecipThird.rewriteDivRecip.1.toRust "f") := by
    simp only [Ir.F32Program.toRust?, Target.checkName_of_valid (name := "f") _ (by decide), hc,
      ite_true]
  refine ⟨divRecipThird, "f", _, hf, [.inr 0x40A00000], ?_⟩
  rw [Ir.F32Program.rewriteDivRecip_toRust?_eval Binary32.rne Ir.rne_recipLitOk "f" _ _ hf,
    divRecipThird_divRecipResult_evalWith_five, divRecipThird_evalWith_five]
  decide

end Evidentc.Transform
