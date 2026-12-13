import AssumedOps.Channel

/-!
# H1: the polynomial realization is the channel with its call replaced by the exp program

`AssumedOps.Channel.polyProgram` is the Beer–Lambert channel with the library's proven `exp`
program (`Evidentc.Ir.Exp.program`) inlined in place of the assumed call. This module states
that relation instead of assuming it:

* `expProgramContract ops`: the deterministic contract that permits, for `exp` at `x`, exactly
  `Evidentc.Ir.Exp.value ops x` (none where the program has no value), and nothing for any other
  operation;
* `polyProgram_eq`: the renaming of `polyProgram` written out (`polyExplicit`), by `decide`;
* `polyProgram_evalWith`: the value of `polyProgram` on four `f32` arguments, written with the
  operations of `ops`;
* **H1** `poly_iff_permits`: over every binary32 interface and every argument list,
  `polyProgram` returns `z` exactly when `Channel.program` permits `z` under `expProgramContract`.

This module depends on Lean core, evident-std, evidentc and the core of assumed-ops only.
-/

namespace ExpRealizationChoice

open Evidentc Evidentc.Ir Evidentc.Assumed AssumedOps AssumedOps.Channel

variable {F : Type} (ops : Binary32Ops F)

/-- The contract of the inlined program: `exp` at `x` returns exactly `Exp.value ops x`. -/
def expProgramContract : Contract F where
  allowed op xs y := op = expOp ∧ ∃ x, xs = [x] ∧ Exp.value ops x = some y

/-- The argument of the call, `0.0 - v * k`, over `ops`. -/
def yVal (v k : F) : F := ops.sub (ops.ofDecimal 0 1) (ops.mul v k)

/-- Horner's form in the variable `e_r`: `Exp.horner` after the renaming of the inlining. -/
def hornerR : List FExpr → FExpr
  | [] => .lit 0 0
  | [c] => c
  | c :: cs => .add c (.mul (.var "e_r") (hornerR cs))

/-- `polyProgram` written out: the declarations of `Exp.program` with the prefix `e_` and the
argument `y`. -/
def polyExplicit : F32Program where
  params := Channel.params
  body := []
  decls := [("a", aExpr), ("y", yExpr),
    ("e_t", .add (.mul (.var "y") Exp.log2e) Exp.shift),
    ("e_k", .sub (.trunc (.var "e_t")) Exp.bias),
    ("e_r", .sub (.sub (.var "y") (.mul (.var "e_k") Exp.ln2Hi)) (.mul (.var "e_k") Exp.ln2Lo)),
    ("e_p", hornerR Exp.coeffs),
    ("ex", .mul (.var "e_p") (.ofBits (.shl (.ofF32 "e_t") 23))), ("pw", pwExpr)]
  result := resultExpr

/-- The renaming of `Channel.polyProgram` gives exactly `polyExplicit`. -/
theorem polyProgram_eq : polyProgram = polyExplicit := by decide

theorem polyExplicit_nodup : (polyExplicit.params.map (·.1)).Nodup := by decide

/-- The value of the inlined channel over `ops`: `paper * wash` times the value of the `exp`
program at `y = 0.0 - v * k`. -/
theorem polyProgram_evalWith (paper wash v k : F) :
    polyProgram.evalWith ops [.inr paper, .inr wash, .inr v, .inr k] =
      (Exp.value ops (yVal ops v k)).map (ops.mul (ops.mul paper wash)) := by
  rw [polyProgram_eq, F32Program.evalWith, if_pos polyExplicit_nodup]
  simp only [polyExplicit, Channel.params, bindParams, execStmts, execFDecls, FExpr.evalWith,
    List.lookup, aExpr, yExpr, pwExpr, resultExpr, hornerR, Exp.coeffs, FWord.evalWith,
    Exp.log2e, Exp.shift, Exp.bias, Exp.ln2Hi, Exp.ln2Lo, Exp.tVal, Exp.kVal, Exp.rVal, Exp.pVal,
    Exp.hornerVal, Exp.litVal, Exp.value, Exp.sVal, yVal, List.map, Option.bind, Option.map, bind,
    pure, Option.pure_def, Option.bind_eq_bind, beq_iff_eq, String.reduceEq, if_true, if_false,
    reduceIte]
  cases h1 : ops.toU32 (ops.add (ops.mul (ops.sub (ops.ofDecimal 0 1) (ops.mul v k))
    (ops.ofDecimal 14426950408889634 16)) (ops.ofDecimal 1275 1)) with
  | none => simp [h1]
  | some w => cases h2 : ops.ofBits (w <<< 23) <;> simp [h1, h2, List.lookup]

/-- The channel's parameters bind only four `f32` arguments. -/
theorem bindParams_params {args : List (BitVec 32 ⊕ F)} {env : Env} {fenv : List (String × F)}
    (h : bindParams Channel.params args = some (env, fenv)) :
    ∃ paper wash v k : F, args = [.inr paper, .inr wash, .inr v, .inr k] := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;>
    (try rcases a with _ | a) <;> (try rcases b with _ | b) <;> (try rcases c with _ | c) <;>
    (try rcases d with _ | d) <;> (try rcases e with _ | e) <;>
    simp_all [bindParams, Channel.params]

/-- `polyProgram` has a value only on four `f32` arguments. -/
theorem polyProgram_args {args : List (BitVec 32 ⊕ F)} {z : F}
    (h : polyProgram.evalWith ops args = some z) :
    ∃ paper wash v k : F, args = [.inr paper, .inr wash, .inr v, .inr k] := by
  simp only [F32Program.evalWith] at h
  split at h
  · cases hb : bindParams polyProgram.params args with
    | none => simp [hb] at h
    | some ef => exact bindParams_params (env := ef.1) (fenv := ef.2) hb
  · cases h

/-- `Channel.program` permits a result only on four `f32` arguments. -/
theorem program_args {C : Contract F} {args : List (BitVec 32 ⊕ F)} {z : F}
    (h : Channel.program.Permits ops C args z) :
    ∃ paper wash v k : F, args = [.inr paper, .inr wash, .inr v, .inr k] := by
  obtain ⟨-, env, fenv, -, -, hb, -⟩ := h
  exact bindParams_params hb

/-- **H1, inlining.** Over every binary32 interface and every argument list, the channel with
the library's `exp` program inlined returns `z` exactly when the channel with the call permits
`z` under the contract whose `exp` is that program. -/
theorem poly_iff_permits (args : List (BitVec 32 ⊕ F)) (z : F) :
    polyProgram.evalWith ops args = some z ↔
      Channel.program.Permits ops (expProgramContract ops) args z := by
  constructor
  · intro h
    obtain ⟨paper, wash, v, k, rfl⟩ := polyProgram_args ops h
    rw [polyProgram_evalWith, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact (Channel.program_permits ops _ paper wash v k _).2 ⟨e, ⟨rfl, _, rfl, he⟩, rfl⟩
  · intro h
    obtain ⟨paper, wash, v, k, rfl⟩ := program_args ops h
    obtain ⟨e, ⟨-, x, hx, he⟩, rfl⟩ := (Channel.program_permits ops _ paper wash v k z).1 h
    cases hx
    rw [polyProgram_evalWith, yVal, he]
    rfl

end ExpRealizationChoice
