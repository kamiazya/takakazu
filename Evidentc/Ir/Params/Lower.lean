import Evidentc.Ir.F32IndexedLower
import Evidentc.Ir.Params
import Evidentc.Ir.Params.Target

/-!
# Lowering `f32` indexed programs with scalar parameters to Rust and WGSL

`ParamProgram.toRust` and `ParamProgram.toWgsl` lower the core program with the library's
lowerings (`Ir.F32IndexedProgram.toRust`, `Ir.F32IndexedProgram.toWgsl`) and each parameter to
a function parameter of the lowered type (`Ir.Ty.toRust`, `Ir.Ty.toWgsl`), after the arrays.

* `ParamProgram.toRust_runWith`: for every checked program, every binary32 interface `ops`, all
  parameter values and all arrays, the Rust function leaves the arrays that the IR program
  leaves over `ops` with `OobOf.trap` (both `none` included).
* `ParamProgram.toWgsl_runWith`: the same for WGSL, for every behavior `o` of an access out of
  range.
* `ParamProgram.toWgsl_noConstArith`: no `+`, `-`, `*` or `/` of the WGSL function is a
  const-expression.

The proofs reuse the library's: the statements of the body are lowered by the library's
lowering, whose theorems (`Ir.execFIStmts_toRust`, `Ir.execFIStmts_toWgsl`) hold from every
state, in particular from the environments that bind the parameters; the binding of the
parameters is the library's, lowered by `Ir.bindParams_toRust` and `Ir.bindParams_toWgsl`.
`toRust?`, `toWgsl?` and their `_runWith` theorems are the checked lowerings.

Incubated in experiments/scalar-params (as `ScalarParams.Lower`, namespace `ScalarParams`).
-/

namespace Evidentc.Ir

open Evidentc Evidentc.Ir

/-! ## Rust -/

/-- A program with parameters as a Rust function: the library's lowering of the core program,
with the parameters after the arrays.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toRust?`. -/
def ParamProgram.toRust (name : String) (p : ParamProgram) : Rust.PFnDef where
  fn := p.core.toRust name
  params := p.params.map fun (n, t) => (n, t.toRust)

theorem paramNames_toRust (ps : List (String × Ty)) :
    (ps.map fun (n, t) => (n, t.toRust)).map (·.1) = ps.map (·.1) := by
  simp [List.map_map, Function.comp_def]

theorem paramNames_toWgsl (ps : List (String × Ty)) :
    (ps.map fun (n, t) => (n, t.toWgsl)).map (·.1) = ps.map (·.1) := by
  simp [List.map_map, Function.comp_def]

/-- For every checked program, every binary32 interface `ops`, all parameter values `args`
and all arrays, the Rust function leaves the arrays that the IR program leaves over `ops` (both
`none` included). An index out of range panics in Rust and has no value in the IR with
`OobOf.trap`, so whenever the IR program returns arrays, no index of the Rust function is out
of range. -/
theorem ParamProgram.toRust_runWith {F : Type} (ops : Binary32Ops F) (name : String)
    (p : ParamProgram) (h : p.checked = true) (args : List (BitVec 32 ⊕ F)) (arrs : List (List F)) :
    (p.toRust name).run ops args arrs = p.runWith ops OobOf.trap args arrs := by
  obtain ⟨-, hb, hnd⟩ := ParamProgram.checked_parts h
  obtain ⟨hp, hpa, -, hdecl⟩ := ParamProgram.names_parts hnd
  simp only [Rust.PFnDef.run, ParamProgram.runWith, ParamProgram.toRust, F32IndexedProgram.toRust,
    fDeclNames_toRust, paramNames_toRust, bindParams_toRust]
  by_cases hs : arrs.length = p.core.arrays.length ∧ arrs.all (·.length == p.core.len)
  · rw [if_pos ⟨hs.1, hs.2, hpa, hdecl⟩, if_pos ⟨hp, hs.1, hs.2⟩]
    cases bindParams p.params args with
    | none => rfl
    | some ef =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [execFIStmts_toRust ops p.core.len _ [] p.core.body hb]
  · rw [if_neg (fun h' => hs ⟨h'.1, h'.2.1⟩), if_neg (fun h' => hs ⟨h'.2.1, h'.2.2⟩)]

/-- The case of the IR's semantics, `Binary32.rne`. -/
theorem ParamProgram.toRust_run (name : String) (p : ParamProgram) (h : p.checked = true)
    (args : List (BitVec 32 ⊕ BitVec 32)) (arrs : List (List (BitVec 32))) :
    (p.toRust name).run Binary32.rne args arrs = p.run args arrs :=
  p.toRust_runWith Binary32.rne name h args arrs

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `ParamProgram.checked`. -/
def ParamProgram.toRust? (name : String) (p : ParamProgram) : Except String Rust.PFnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toRust name) else .error ParamProgram.uncheckedMessage

/-- What `toRust?` emits has a `Target.validName` function name. -/
theorem ParamProgram.toRust?_validName {name : String} {p} {f}
    (h : ParamProgram.toRust? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold ParamProgram.toRust? at h; exact h)

theorem ParamProgram.toRust?_runWith {F : Type} (ops : Binary32Ops F) (name : String)
    (p : ParamProgram) (f : Rust.PFnDef) (hf : p.toRust? name = .ok f) (args : List (BitVec 32 ⊕ F))
    (arrs : List (List F)) : f.run ops args arrs = p.runWith ops OobOf.trap args arrs := by
  unfold ParamProgram.toRust? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toRust_runWith ops name h args arrs
  · cases hf

/-! ## WGSL -/

/-- A program with parameters as a WGSL function: the library's lowering of the core program,
with the parameters after the array pointers.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toWgsl?`. -/
def ParamProgram.toWgsl (name : String) (p : ParamProgram) : Wgsl.PFnDef where
  fn := p.core.toWgsl name
  params := p.params.map fun (n, t) => (n, t.toWgsl)

/-- For every checked program, every binary32 interface `ops`, every behavior `o` of an access
out of range, all parameter values `args` and all arrays, the WGSL function leaves the arrays
that the IR program leaves over `ops` with `OobOf.trap` (both `none` included); the result does
not depend on `o` (`ParamProgram.runWith_eq_run`). -/
theorem ParamProgram.toWgsl_runWith {F : Type} (ops : Binary32Ops F) (name : String)
    (p : ParamProgram) (h : p.checked = true) (o : OobOf F) (args : List (BitVec 32 ⊕ F))
    (arrs : List (List F)) :
    (p.toWgsl name).run ops o args arrs = p.runWith ops OobOf.trap args arrs := by
  obtain ⟨hpos, hb, hnd⟩ := ParamProgram.checked_parts h
  obtain ⟨hp, -, hall, -⟩ := ParamProgram.names_parts hnd
  rw [← p.runWith_eq_run ops o h]
  simp only [Wgsl.PFnDef.run, ParamProgram.runWith, ParamProgram.toWgsl, F32IndexedProgram.toWgsl,
    fDeclNames_toWgsl, paramNames_toWgsl, bindParams_toWgsl, List.length_map]
  by_cases hs : arrs.length = p.core.arrays.length ∧ arrs.all (·.length == p.core.len)
  · rw [if_pos ⟨hs.1, hs.2, hpos, hall⟩, if_pos ⟨hp, hs.1, hs.2⟩]
    cases bindParams p.params args with
    | none => rfl
    | some ef =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [execFIStmts_toWgsl ops o p.core.len _ [] p.core.body hb]
  · rw [if_neg (fun h' => hs ⟨h'.1, h'.2.1⟩), if_neg (fun h' => hs ⟨h'.2.1, h'.2.2⟩)]

/-- The case of the IR's semantics, `Binary32.rne`, for every behavior out of range. -/
theorem ParamProgram.toWgsl_run (name : String) (p : ParamProgram) (h : p.checked = true)
    (o : OobOf (BitVec 32)) (args : List (BitVec 32 ⊕ BitVec 32)) (arrs : List (List (BitVec 32))) :
    (p.toWgsl name).run Binary32.rne o args arrs = p.run args arrs :=
  p.toWgsl_runWith Binary32.rne name h o args arrs

/-- In the WGSL function lowered from a checked program, no `+`, `-`, `*` or `/` is a
const-expression. -/
theorem ParamProgram.toWgsl_noConstArith (name : String) (p : ParamProgram) (h : p.checked = true) :
    (p.toWgsl name).noConstArith = true := by
  obtain ⟨-, hb, -⟩ := ParamProgram.checked_parts h
  exact fStmts_toWgsl_noConstArith p.core.len _ [] p.core.body hb

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that is not `ParamProgram.checked`. -/
def ParamProgram.toWgsl? (name : String) (p : ParamProgram) : Except String Wgsl.PFnDef :=
  Target.checkName name <|
    if p.checked then .ok (p.toWgsl name) else .error ParamProgram.uncheckedMessage

/-- What `toWgsl?` emits has a `Target.validName` function name. -/
theorem ParamProgram.toWgsl?_validName {name : String} {p} {f}
    (h : ParamProgram.toWgsl? name p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold ParamProgram.toWgsl? at h; exact h)

theorem ParamProgram.toWgsl?_runWith {F : Type} (ops : Binary32Ops F) (name : String)
    (p : ParamProgram) (f : Wgsl.PFnDef) (hf : p.toWgsl? name = .ok f) (o : OobOf F)
    (args : List (BitVec 32 ⊕ F)) (arrs : List (List F)) :
    f.run ops o args arrs = p.runWith ops OobOf.trap args arrs := by
  unfold ParamProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_runWith ops name h o args arrs
  · cases hf

theorem ParamProgram.toWgsl?_noConstArith (name : String) (p : ParamProgram) (f : Wgsl.PFnDef)
    (hf : p.toWgsl? name = .ok f) : f.noConstArith = true := by
  unfold ParamProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_noConstArith name h
  · cases hf

/-! ## Examples -/

-- `b[i] = a[i] * s + f32(k)` with an `f32` parameter `s` and a `u32` parameter `k`.
private def scaleShift : ParamProgram :=
  ⟨[("s", .f32), ("k", .u32)], ⟨2, [("a", false), ("b", true)],
    [.loop "i" 2 [.load "x" 0 (.var "i"), .store 1 (.var "i") (.add (.mul (.var "x") (.var "s")) (.ofU32 (.var "k")))]]⟩⟩

#guard scaleShift.checked
#guard (scaleShift.toRust "scale_shift").print =
  "pub fn scale_shift(a: &[f32; 2], b: &mut [f32; 2], s: f32, k: u32) {\n" ++
  "    for i in 0..2u32 {\n" ++
  "        let x = a[i as usize];\n" ++
  "        b[i as usize] = ((x) * (s)) + (k as f32);\n" ++
  "    }\n}"
#guard (scaleShift.toWgsl "scale_shift").print =
  "fn scale_shift(a: ptr<function, array<f32, 2>>, b: ptr<function, array<f32, 2>>, s: f32, k: u32) {\n" ++
  "    for (var i = 0u; i < 2u; i++) {\n" ++
  "        let x = (*a)[i];\n" ++
  "        (*b)[i] = ((x) * (s)) + (f32(k));\n" ++
  "    }\n}"
-- 1.0 * 2.0 + 3 = 5.0 and 2.0 * 2.0 + 3 = 7.0.
#guard scaleShift.run [.inr 0x40000000, .inl 3] [[0x3F800000, 0x40000000], [0, 0]] =
  some [[0x3F800000, 0x40000000], [0x40A00000, 0x40E00000]]
#guard (scaleShift.toRust "f").run Binary32.rne [.inr 0x40000000, .inl 3] [[0x3F800000, 0x40000000], [0, 0]] =
  scaleShift.run [.inr 0x40000000, .inl 3] [[0x3F800000, 0x40000000], [0, 0]]
-- Arguments of the wrong type or number: no value.
#guard scaleShift.run [.inl 3, .inr 0x40000000] [[0, 0], [0, 0]] = none
#guard scaleShift.run [.inr 0x40000000] [[0, 0], [0, 0]] = none
-- A parameter that is read by nothing, named like an array or a declaration, or read as an
-- index without a bound: refused.
#guard (ParamProgram.mk [("t", .f32)] scaleShift.core).checked = false
#guard (ParamProgram.mk (scaleShift.params ++ [("t", .f32)]) scaleShift.core).checked = false
#guard (ParamProgram.mk [("s", .f32), ("a", .u32)] scaleShift.core).checked = false
#guard (ParamProgram.mk [("x", .f32), ("k", .u32), ("s", .f32)] scaleShift.core).checked = false
#guard (ParamProgram.mk [("k", .u32)] ⟨2, [("a", true)], [.load "x" 0 (.var "k"),
  .store 0 (.lit 0) (.var "x")]⟩).checked = false
-- An `f32` parameter that is not declared as one is not in scope.
#guard (ParamProgram.mk [("s", .u32), ("k", .u32)] scaleShift.core).checked = false


/-! ## Refused function names

The function name is printed verbatim, so the checked lowerings refuse a name that is not
`Target.validName` (`Target.checkName`), before they check the program. Each `example` below
is checked by the kernel, on a program that the lowering accepts with a valid name: a name
that would end the function and start another, the empty name, two keywords and a name with
upper case letters are refused with `Target.invalidNameMessage`, and with a valid name the
checked lowering returns the unchecked one. -/

example : ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
    (match scaleShift.toRust? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match scaleShift.toWgsl? n with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false)) = true := by
  decide +kernel
example : scaleShift.toRust? "scale_shift" = .ok (scaleShift.toRust "scale_shift") := rfl
example : scaleShift.toWgsl? "scale_shift" = .ok (scaleShift.toWgsl "scale_shift") := rfl

end Evidentc.Ir
