import Evidentc.Ir.Exp
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Two Gaussian bumps: two copies of the exponential in one `f32` program of the IR

`Bumps.program` computes `bumps_f32(a, b) = 0.7 * exp(-a²) + 0.6 * exp(-b²)`. It is the core's
example `Evidentc.Ir.Exp.twoBumps`: the declarations of `Exp.program` spliced twice by
`Exp.decls`, with the prefixes `ea_` and `eb_` and the argument expressions `0 - a*a` and
`0 - b*b`, and the results `Exp.result "ea_"` and `Exp.result "eb_"` weighted and added. This
module uses that splicing as a caller does: it proves the program's value from
`Exp.decls_evalWith` and lowers it by the shared checked lowerings.

* **Checked.** `program_checked`, by `decide`.
* **Value.** Over every binary32 interface, the program returns the weighted sum of the two
  `Exp.value`s at `0 - a*a` and `0 - b*b`, and none when either has none (`program_evalWith`);
  so the sum whenever both have values (`program_evalWith_of_values`). The proof runs the two
  copies one after the other: `Exp.decls_evalWith` gives the value of each copy, and the names
  of the second copy (prefix `eb_`) do not hide those that the first result reads (`ea_p`,
  `ea_t`), which `FExpr.evalWith_rename` with the identity renaming carries over.
* **Lowerings.** The Rust and WGSL ASTs return that value (`bumpsRust_evalF32`,
  `bumpsWgsl_evalF32`).

Nothing here bounds the error against `0.7·e^(-a²) + 0.6·e^(-b²)`: `Exp.value` is within `6·u`
relative of `e^x` on `|x| ≤ 87` (`Binary32Real.exp_f32_error`, with mathlib, in
`experiments/binary32-real`), but no bound of the composition is proven. For `a² > 87` (as
rounded) the argument leaves that interval, and the program may return none.

This module depends on Lean core and evidentc only.
-/

namespace F32Transcendentals.Bumps

open Evidentc Evidentc.Ir

/-- The kernel: the core's two Gaussian bumps. -/
def program : F32Program := Exp.twoBumps

theorem program_checked : program.checked = true := by decide

section Value

variable {F : Type} (ops : Binary32Ops F)

/-- The argument of a bump, `0 - y*y`, over `ops`. -/
def argVal (y : F) : F := ops.sub (ops.ofDecimal 0 1) (ops.mul y y)

/-- The kernel's value over `ops`: `0.7 * exp(-a²) + 0.6 * exp(-b²)` with `Exp.value` for each
exponential, none when either has none. -/
def value (a b : F) : Option F :=
  (Exp.value ops (argVal ops a)).bind fun u => (Exp.value ops (argVal ops b)).bind fun w =>
    some (ops.add (ops.mul (ops.ofDecimal 7 1) u) (ops.mul (ops.ofDecimal 6 1) w))

/-- Declarations run one list after the other. -/
theorem execFDecls_append (env : Env) : ∀ (ds₁ ds₂ : List (String × FExpr))
    (fenv : List (String × F)),
    execFDecls ops env (ds₁ ++ ds₂) fenv = (execFDecls ops env ds₁ fenv).bind (execFDecls ops env ds₂)
  | [], _, _ => rfl
  | (n, e) :: ds, ds₂, fenv => by
    simp only [List.cons_append, execFDecls]
    cases e.evalWith ops env fenv with
    | none => rfl
    | some v => exact execFDecls_append env ds ds₂ _

/-- Declarations that do not declare `m` keep its value. -/
theorem execFDecls_lookup (env : Env) (m : String) : ∀ (ds : List (String × FExpr))
    (fenv fenv' : List (String × F)), (ds.all fun d => d.1 != m) = true →
    execFDecls ops env ds fenv = some fenv' → fenv'.lookup m = fenv.lookup m
  | [], fenv, fenv', _, h => by
    simp only [execFDecls, Option.some.injEq] at h
    rw [h]
  | (n, e) :: ds, fenv, fenv', hm, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hm
    simp only [execFDecls] at h
    cases hv : e.evalWith ops env fenv with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      rw [execFDecls_lookup env m ds _ fenv' hm.2 h]
      have hnm : (m == n) = false := by
        have := hm.1
        simp only [bne_iff_ne, ne_eq] at this
        exact beq_false_of_ne (Ne.symm this)
      simp only [List.lookup_cons, hnm]

/-- The argument expression of the first bump. -/
def argA : FExpr := .sub (.lit 0 1) (.mul (.var "a") (.var "a"))

/-- The argument expression of the second bump. -/
def argB : FExpr := .sub (.lit 0 1) (.mul (.var "b") (.var "b"))

/-- The kernel's value over every binary32 interface is `value`, on every argument. -/
theorem program_evalWith (a b : F) : program.evalWith ops [.inr a, .inr b] = value ops a b := by
  have h0 : program.evalWith ops [.inr a, .inr b] =
      (execFDecls ops [] (Exp.decls "ea_" argA ++ Exp.decls "eb_" argB) [("a", a), ("b", b)]).bind
        (program.result.evalWith ops []) := rfl
  rw [h0, execFDecls_append, Option.bind_assoc]
  have hA := Exp.decls_evalWith ops "ea_" argA [] [("a", a), ("b", b)] (argVal ops a) rfl
  cases h1 : execFDecls ops [] (Exp.decls "ea_" argA) [("a", a), ("b", b)] with
  | none =>
    rw [h1] at hA
    simp only [Option.bind_none] at hA ⊢
    simp only [value, ← hA, Option.bind_none]
  | some f1 =>
    rw [h1] at hA
    simp only [Option.bind_some] at hA ⊢
    have hb : argB.evalWith ops [] f1 = some (argVal ops b) := by
      have hl := execFDecls_lookup ops [] "b" (Exp.decls "ea_" argA) _ f1 (by decide) h1
      simp only [argB, FExpr.evalWith, hl, List.lookup_cons]
      rfl
    have hB := Exp.decls_evalWith ops "eb_" argB [] f1 (argVal ops b) hb
    cases h2 : execFDecls ops [] (Exp.decls "eb_" argB) f1 with
    | none =>
      rw [h2] at hB
      simp only [Option.bind_none] at hB ⊢
      simp only [value, ← hB, Option.bind_none]
      cases Exp.value ops (argVal ops a) <;> rfl
    | some f2 =>
      rw [h2] at hB
      simp only [Option.bind_some] at hB ⊢
      have ha2 : (Exp.result "ea_").evalWith ops [] f2 = (Exp.result "ea_").evalWith ops [] f1 := by
        have hl : ∀ n ∈ ["ea_p", "ea_t"], f2.lookup (id n) = f1.lookup n := by
          intro n hn
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · exact execFDecls_lookup ops [] _ (Exp.decls "eb_" argB) f1 f2 (by decide) h2
          · exact execFDecls_lookup ops [] _ (Exp.decls "eb_" argB) f1 f2 (by decide) h2
        have hr := FExpr.evalWith_rename ops id [] ["ea_p", "ea_t"] [] f1 f2 hl (Exp.result "ea_")
          (by decide)
        have hid : (Exp.result "ea_").rename id = Exp.result "ea_" := by decide
        rw [hid] at hr
        exact hr
      show (FExpr.add (.mul (.lit 7 1) (Exp.result "ea_")) (.mul (.lit 6 1) (Exp.result "eb_"))).evalWith
        ops [] f2 = _
      simp only [FExpr.evalWith, ha2, hA, hB, value]
      cases Exp.value ops (argVal ops a) <;> cases Exp.value ops (argVal ops b) <;> rfl

/-- Whenever both exponentials have values `u` and `w`, the kernel returns
`0.7 * u + 0.6 * w`, each operation of `ops`. -/
theorem program_evalWith_of_values (a b u w : F) (hu : Exp.value ops (argVal ops a) = some u)
    (hw : Exp.value ops (argVal ops b) = some w) :
    program.evalWith ops [.inr a, .inr b] =
      some (ops.add (ops.mul (ops.ofDecimal 7 1) u) (ops.mul (ops.ofDecimal 6 1) w)) := by
  rw [program_evalWith, value, hu, hw]
  rfl

end Value

/-- The IR's value of the kernel, on every pair of bit patterns. -/
theorem program_eval (a b : BitVec 32) : program.eval [.inr a, .inr b] = value Binary32.rne a b :=
  program_evalWith Binary32.rne a b

/-! ## Rust and WGSL -/

/-- The name of the emitted function. -/
def name : String := "bumps_f32"

def bumpsRust : Rust.F32FnDef := program.toRust name
def bumpsWgsl : Wgsl.F32FnDef := program.toWgsl name

theorem program_toRust? : program.toRust? name = .ok bumpsRust := by
  unfold Ir.F32Program.toRust?; rw [if_pos program_checked]; rfl
theorem program_toWgsl? : program.toWgsl? name = .ok bumpsWgsl := by
  unfold Ir.F32Program.toWgsl?; rw [if_pos program_checked]; rfl

/-- The Rust AST of `bumps_f32` returns the kernel's value over every binary32 interface. -/
theorem bumpsRust_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    bumpsRust.evalF32 ops [.inr a, .inr b] = value ops a b := by
  rw [Ir.F32Program.toRust?_eval ops name program bumpsRust program_toRust?, program_evalWith]

/-- The WGSL AST of `bumps_f32` returns the kernel's value over every binary32 interface. -/
theorem bumpsWgsl_evalF32 {F : Type} (ops : Binary32Ops F) (a b : F) :
    bumpsWgsl.evalF32 ops [.inr a, .inr b] = value ops a b := by
  rw [Ir.F32Program.toWgsl?_eval ops name program bumpsWgsl program_toWgsl?, program_evalWith]

/-- No `+`, `-`, `*` or `trunc` of the WGSL AST is a const-expression. -/
theorem bumpsWgsl_noConstArith : bumpsWgsl.noConstArith = true :=
  program.toWgsl?_noConstArith name bumpsWgsl program_toWgsl?

-- At `(0, 0)` both bumps are `e^0 = 1`, and the kernel is `0.7 + 0.6`, rounded; at `a = 10` the
-- argument `-100` leaves the interval of `exp`, and the kernel has no value.
#guard value Binary32.rne 0x00000000 0x00000000 =
  some (Binary32.rne.add (Binary32.rne.ofDecimal 7 1) (Binary32.rne.ofDecimal 6 1))
#guard value Binary32.rne 0x41200000 0x00000000 = none

end F32Transcendentals.Bumps
