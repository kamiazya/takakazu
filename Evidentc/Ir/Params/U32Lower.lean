import Evidentc.Ir.IndexedLower
import Evidentc.Ir.Params.U32
import Evidentc.Ir.Params.U32Target

/-!
# Lowering `u32` indexed programs with `u32` parameters to Rust and WGSL

`U32ParamProgram.toRust` and `U32ParamProgram.toWgsl` lower the core program with the library's
lowerings of indexed programs (`Ir.IndexedProgram.toRust`, `Ir.IndexedProgram.toWgsl`) and print
each parameter as a function parameter `NAME: u32` after the array.

* `U32ParamProgram.toRust_runWith`: for every program that passes the check with the array named
  `state`, all parameter values and all arrays, the Rust function leaves the words that the IR
  program leaves with `Oob.trap` (both `none` included).
* `U32ParamProgram.toWgsl_runWith`: the same for WGSL, for every behavior `o` of an access out of
  range.
* `U32ParamProgram.toWgsl_noConstArith`: no `+` or `*` of the WGSL function is a
  const-expression.
* `U32ParamProgram.toRust_nil`, `toWgsl_nil`: without parameters these are the library's
  theorems `Ir.IndexedProgram.toRust_run` and `toWgsl_run`, derived here from the theorems with
  parameters and `runWith_nil`, `stateChecked_nil`, `run_nil`.

The proofs reuse the library's: the statements of the body are lowered by the library's lowering,
whose theorems (`Ir.execIStmts_iStmtsToRust`, `Ir.execIStmts_iStmtsToWgsl`, `Ir.execILet_words`)
hold from every state, in particular from the environment that binds the parameters; the binding
of the parameters is the library's, lowered by `Ir.bindParams_toRust` and `Ir.bindParams_toWgsl`.
`toRust?`, `toWgsl?` and their `_runWith` theorems are the checked lowerings.

Incubated in experiments/scalar-params (as `ScalarParams.U32Lower`, namespace `ScalarParams`).
-/

namespace Evidentc.Ir

open Evidentc Evidentc.Ir

theorem U32ParamProgram.typed_toRust (ps : List String) :
    ps.map (·, Rust.Ty.u32) = (U32ParamProgram.typed ps).map fun (n, t) => (n, t.toRust) := by
  simp [U32ParamProgram.typed, List.map_map, Function.comp_def, Ir.Ty.toRust]

theorem U32ParamProgram.typed_toWgsl (ps : List String) :
    ps.map (·, Wgsl.Ty.u32) = (U32ParamProgram.typed ps).map fun (n, t) => (n, t.toWgsl) := by
  simp [U32ParamProgram.typed, List.map_map, Function.comp_def, Ir.Ty.toWgsl]

/-! ## Rust -/

/-- A program with parameters as a Rust function: the library's lowering of the core program,
with the parameters after the array.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toRust?`. -/
def U32ParamProgram.toRust (name state : String) (p : U32ParamProgram) : Rust.U32PFnDef where
  fn := p.core.toRust name state
  params := p.params

/-- For every program that passes the check with the array named `state`, all parameter values
`args` and all arrays `s`, the Rust function leaves the words that the IR program leaves (both
`none` included). An index out of range panics in Rust and has no value in the IR with
`Oob.trap`, so whenever the IR program returns words, no index of the Rust function is out of
range. -/
theorem U32ParamProgram.toRust_runWith (name state : String) (p : U32ParamProgram)
    (h : p.stateChecked state = true) (args s : List (BitVec 32)) :
    (p.toRust name state).run args s = p.runWith Oob.trap args s := by
  obtain ⟨hc, hp, hps, -, hdecl⟩ := U32ParamProgram.stateChecked_parts h
  obtain ⟨-, hb, -⟩ := U32ParamProgram.checked_parts hc
  simp only [Rust.U32PFnDef.run, U32ParamProgram.runWith, U32ParamProgram.toRust,
    Ir.IndexedProgram.toRust, Ir.iDeclNames_iStmtsToRust, U32ParamProgram.typed_toRust,
    Ir.bindParams_toRust, U32ParamProgram.args]
  by_cases hs : s.length = p.core.len
  · rw [if_pos ⟨hs, hps, hdecl⟩, if_pos ⟨hp, hs⟩]
    cases bindParams (U32ParamProgram.typed p.params) (args.map (Sum.inl (β := Empty))) with
    | none => rfl
    | some ef =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [Ir.execIStmts_iStmtsToRust p.core.len [] [] p.core.body hb, Ir.execILet_words]
  · rw [if_neg (fun h' => hs h'.1), if_neg (fun h' => hs h'.2)]

/-- The case of the IR's semantics. -/
theorem U32ParamProgram.toRust_run (name state : String) (p : U32ParamProgram)
    (h : p.stateChecked state = true) (args s : List (BitVec 32)) :
    (p.toRust name state).run args s = p.run args s :=
  p.toRust_runWith name state h args s

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that does not pass `U32ParamProgram.stateChecked`. -/
def U32ParamProgram.toRust? (name state : String) (p : U32ParamProgram) : Except String Rust.U32PFnDef :=
  Target.checkName name <|
    if p.stateChecked state then .ok (p.toRust name state) else .error U32ParamProgram.uncheckedMessage

/-- What `toRust?` emits has a `Target.validName` function name. -/
theorem U32ParamProgram.toRust?_validName {name state : String} {p} {f}
    (h : U32ParamProgram.toRust? name state p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold U32ParamProgram.toRust? at h; exact h)

theorem U32ParamProgram.toRust?_runWith (name state : String) (p : U32ParamProgram)
    (f : Rust.U32PFnDef) (hf : p.toRust? name state = .ok f) (args s : List (BitVec 32)) :
    f.run args s = p.runWith Oob.trap args s := by
  unfold U32ParamProgram.toRust? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toRust_runWith name state h args s
  · cases hf

/-- Without parameters, the theorem is the library's `Ir.IndexedProgram.toRust_run`. -/
theorem U32ParamProgram.toRust_nil (name state : String) (c : IndexedProgram)
    (h : c.stateChecked state = true) (s : List (BitVec 32)) :
    (c.toRust name state).run s = c.run s := by
  have h' : (U32ParamProgram.mk [] c).stateChecked state = true := by
    rw [U32ParamProgram.stateChecked_nil]; exact h
  have := (U32ParamProgram.mk [] c).toRust_runWith name state h' [] s
  rw [U32ParamProgram.runWith_nil] at this
  rw [← Rust.U32PFnDef.run_nil]
  exact this

/-! ## WGSL -/

/-- A program with parameters as a WGSL function: the library's lowering of the core program,
with the parameters after the array pointer.
Unchecked: prints `name` verbatim; pass a `Target.validName` name, or use `toWgsl?`. -/
def U32ParamProgram.toWgsl (name state : String) (p : U32ParamProgram) : Wgsl.U32PFnDef where
  fn := p.core.toWgsl name state
  params := p.params

/-- For every program that passes the check with the array named `state`, every behavior `o` of
an access out of range, all parameter values and all arrays, the WGSL function leaves the words
that the IR program leaves with `Oob.trap` (both `none` included); the result does not depend on
`o` (`U32ParamProgram.runWith_eq_run`). -/
theorem U32ParamProgram.toWgsl_runWith (name state : String) (p : U32ParamProgram)
    (h : p.stateChecked state = true) (o : Oob) (args s : List (BitVec 32)) :
    (p.toWgsl name state).run o args s = p.runWith Oob.trap args s := by
  obtain ⟨hc, hp, -, hall, -⟩ := U32ParamProgram.stateChecked_parts h
  obtain ⟨hpos, hb, -⟩ := U32ParamProgram.checked_parts hc
  rw [← U32ParamProgram.run, ← p.runWith_eq_run o hc]
  simp only [Wgsl.U32PFnDef.run, U32ParamProgram.runWith, U32ParamProgram.toWgsl,
    Ir.IndexedProgram.toWgsl, Ir.iDeclNames_iStmtsToWgsl, U32ParamProgram.typed_toWgsl,
    Ir.bindParams_toWgsl, U32ParamProgram.args]
  by_cases hs : s.length = p.core.len
  · rw [if_pos ⟨hs, hpos, hall⟩, if_pos ⟨hp, hs⟩]
    cases bindParams (U32ParamProgram.typed p.params) (args.map (Sum.inl (β := Empty))) with
    | none => rfl
    | some ef =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [Ir.execIStmts_iStmtsToWgsl o p.core.len [] [] p.core.body hb, Ir.execILet_words]
  · rw [if_neg (fun h' => hs h'.1), if_neg (fun h' => hs h'.2)]

/-- The case of the IR's semantics, for every behavior out of range. -/
theorem U32ParamProgram.toWgsl_run (name state : String) (p : U32ParamProgram)
    (h : p.stateChecked state = true) (o : Oob) (args s : List (BitVec 32)) :
    (p.toWgsl name state).run o args s = p.run args s :=
  p.toWgsl_runWith name state h o args s

/-- In the WGSL function lowered from a checked program, no `+` or `*` is a const-expression. -/
theorem U32ParamProgram.toWgsl_noConstArith (name state : String) (p : U32ParamProgram)
    (h : p.checked = true) : (p.toWgsl name state).noConstArith = true := by
  obtain ⟨-, hb, -⟩ := U32ParamProgram.checked_parts h
  exact Ir.iStmtsToWgsl_noConstArith p.core.len [] [] p.core.body hb

/-- The checked lowering: refuses a function name that is not `Target.validName`
(`Target.checkName`), and a program that does not pass `U32ParamProgram.stateChecked`. -/
def U32ParamProgram.toWgsl? (name state : String) (p : U32ParamProgram) : Except String Wgsl.U32PFnDef :=
  Target.checkName name <|
    if p.stateChecked state then .ok (p.toWgsl name state) else .error U32ParamProgram.uncheckedMessage

/-- What `toWgsl?` emits has a `Target.validName` function name. -/
theorem U32ParamProgram.toWgsl?_validName {name state : String} {p} {f}
    (h : U32ParamProgram.toWgsl? name state p = .ok f) : Target.validName name = true :=
  Target.checkName_validName (by unfold U32ParamProgram.toWgsl? at h; exact h)

theorem U32ParamProgram.toWgsl?_runWith (name state : String) (p : U32ParamProgram)
    (f : Wgsl.U32PFnDef) (hf : p.toWgsl? name state = .ok f) (o : Oob) (args s : List (BitVec 32)) :
    f.run o args s = p.runWith Oob.trap args s := by
  unfold U32ParamProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_runWith name state h o args s
  · cases hf

theorem U32ParamProgram.toWgsl?_noConstArith (name state : String) (p : U32ParamProgram)
    (f : Wgsl.U32PFnDef) (hf : p.toWgsl? name state = .ok f) : f.noConstArith = true := by
  unfold U32ParamProgram.toWgsl? at hf
  replace hf := (Target.checkName_eq_ok.1 hf).2
  split at hf
  · next h =>
    cases hf
    exact p.toWgsl_noConstArith name state (U32ParamProgram.stateChecked_parts h).1
  · cases hf

/-- Without parameters, the theorem is the library's `Ir.IndexedProgram.toWgsl_run`. -/
theorem U32ParamProgram.toWgsl_nil (name state : String) (c : IndexedProgram)
    (h : c.stateChecked state = true) (o : Oob) (s : List (BitVec 32)) :
    (c.toWgsl name state).run o s = c.run s := by
  have h' : (U32ParamProgram.mk [] c).stateChecked state = true := by
    rw [U32ParamProgram.stateChecked_nil]; exact h
  have := (U32ParamProgram.mk [] c).toWgsl_runWith name state h' o [] s
  rw [U32ParamProgram.runWith_nil] at this
  rw [← Wgsl.U32PFnDef.run_nil]
  exact this

/-! ## Examples -/

-- `state[i] = (state[i] * m) + k` for `i < 2`, with the parameters `m` and `k`.
private def scaleShift : U32ParamProgram :=
  ⟨["m", "k"], ⟨2, [.loop "i" 2 [.load "x" (.var "i"),
    .store (.var "i") (.add (.mul (.var "x") (.var "m")) (.var "k"))]]⟩⟩

#guard scaleShift.stateChecked "state"
#guard (scaleShift.toRust "scale_shift" "state").print =
  "pub fn scale_shift(state: &mut [u32; 2], m: u32, k: u32) {\n" ++
  "    for i in 0..2u32 {\n" ++
  "        let x = state[i as usize];\n" ++
  "        state[i as usize] = x.wrapping_mul(m).wrapping_add(k);\n" ++
  "    }\n}"
#guard (scaleShift.toWgsl "scale_shift" "state").print =
  "fn scale_shift(state: ptr<function, array<u32, 2>>, m: u32, k: u32) {\n" ++
  "    for (var i = 0u; i < 2u; i++) {\n" ++
  "        let x = (*state)[i];\n" ++
  "        (*state)[i] = (x * m) + k;\n" ++
  "    }\n}"
-- 5 * 3 + 2 = 17 and 7 * 3 + 2 = 23.
#guard scaleShift.run [3, 2] [5, 7] = some [17, 23]
#guard (scaleShift.toRust "f" "state").run [3, 2] [5, 7] = some [17, 23]
#guard (scaleShift.toWgsl "f" "state").run Oob.trap [3, 2] [5, 7] = some [17, 23]
-- A wrong number of arguments: no value.
#guard scaleShift.run [3] [5, 7] = none
#guard scaleShift.run [3, 2, 1] [5, 7] = none
-- A parameter read by nothing, named like a declaration or the state, assigned, or read as an
-- index without a bound: refused.
#guard (U32ParamProgram.mk ["m", "k", "t"] scaleShift.core).checked = false
#guard (U32ParamProgram.mk ["m", "x"] scaleShift.core).checked = false
#guard scaleShift.stateChecked "k" = false
#guard (U32ParamProgram.mk ["k"] ⟨2, [.stmt (.assign "k" (.lit 1)),
  .store (.lit 0) (.var "k")]⟩).checked = false
#guard (U32ParamProgram.mk ["k"] ⟨2, [.load "x" (.var "k"), .store (.lit 0) (.var "x")]⟩).checked = false
-- Through the clamp `min(k, 1)`, the same read is accepted.
#guard (U32ParamProgram.mk ["k"] ⟨2, [.load "x" (.select .lt (.var "k") (.lit 2) (.var "k") (.lit 1)),
  .store (.lit 0) (.var "x")]⟩).checked


/-! ## Refused function names

The function name is printed verbatim, so the checked lowerings refuse a name that is not
`Target.validName` (`Target.checkName`), before they check the program. Each `example` below
is checked by the kernel, on a program that the lowering accepts with a valid name: a name
that would end the function and start another, the empty name, two keywords and a name with
upper case letters are refused with `Target.invalidNameMessage`, and with a valid name the
checked lowering returns the unchecked one. -/

example : ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
    (match scaleShift.toRust? n "state" with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false) &&
    (match scaleShift.toWgsl? n "state" with
      | .error m => m == Target.invalidNameMessage
      | .ok _ => false)) = true := by
  decide +kernel
example : scaleShift.toRust? "scale_shift" "state" = .ok (scaleShift.toRust "scale_shift" "state") := rfl
example : scaleShift.toWgsl? "scale_shift" "state" = .ok (scaleShift.toWgsl "scale_shift" "state") := rfl

end Evidentc.Ir
