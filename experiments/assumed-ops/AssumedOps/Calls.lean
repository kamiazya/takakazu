import AssumedOps.Binary
import AssumedOps.Channel
import Evidentc.Json

/-!
# The assumed calls of a program, and `sin` with `pow`

* `assumedCalls`: the assumed calls of a program in declaration order, each as the declared
  name, the operation and the argument names. `mem_assumedCalls`: a triple is listed exactly when
  the program declares that call; `assumedCalls_eq_nil_iff`: the listing is empty exactly when the
  program has no call; `assumedCalls_ofCore`: a library program read as one without calls
  (`AProgram.ofCore`) lists none.
* `assumedOps`, `assumedOpsJson`: the distinct operations of a program's calls, in the order of
  their first call, and their names and references as a JSON array, for a manifest. Nothing
  writes it into the experiment's manifest.
* `sinPow`: `s = sin(x); z = pow(s, x)`, a unary and a binary assumed call in one program,
  checked by the extended check (`sinPow_checked`); its printed Rust and WGSL are fixed by
  `#guard`.

This module depends on Lean core, evident-std and evidentc only.
-/

namespace AssumedOps.Calls

open Evidentc Evidentc.Ir Evidentc.Assumed AssumedOps.Binary

/-! ## The listing of the assumed calls -/

/-- A call `y = op(x, …)` as `(y, op, [x, …])`; a core declaration is none. -/
def callOf : Decl → Option (String × AssumedOp × List String)
  | .core _ _ => none
  | .call n op args => some (n, op, args)

/-- The assumed calls of a program in declaration order: the declared name, the operation and
the argument names. -/
def assumedCalls (p : AProgram) : List (String × AssumedOp × List String) :=
  p.decls.filterMap callOf

/-- A call is listed exactly when the program declares it. -/
theorem mem_assumedCalls (p : AProgram) (n : String) (op : AssumedOp) (args : List String) :
    (n, op, args) ∈ assumedCalls p ↔ Decl.call n op args ∈ p.decls := by
  simp only [assumedCalls, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    cases d with
    | core => simp [callOf] at h
    | call =>
      simp only [callOf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hd
  · exact fun hd => ⟨_, hd, rfl⟩

/-- The listing is empty exactly when the program has no call. -/
theorem assumedCalls_eq_nil_iff (p : AProgram) :
    assumedCalls p = [] ↔ ∀ n op args, Decl.call n op args ∉ p.decls := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · exact fun h n op args hd => h _ ((mem_assumedCalls p n op args).2 hd)
  · rintro h ⟨n, op, args⟩ hm
    exact h n op args ((mem_assumedCalls p n op args).1 hm)

/-- A library program read as one without calls lists no call. -/
theorem assumedCalls_ofCore (q : F32Program) : assumedCalls (AProgram.ofCore q) = [] :=
  (assumedCalls_eq_nil_iff _).2 fun n op args hd => by simp [AProgram.ofCore] at hd

/-- The distinct operations of a program's calls, in the order of their first call. -/
def assumedOps (p : AProgram) : List AssumedOp :=
  ((assumedCalls p).map (·.2.1)).eraseDups

/-- The distinct operations of a program's calls as a JSON array on one line, each with its
name and reference, as in the manifest's `assumed_operations` (`AssumedOps.Claims`). -/
def assumedOpsJson (p : AProgram) : String :=
  "[" ++ ", ".intercalate ((assumedOps p).map fun op =>
    Json.inlineObject [("operation", Json.str op.name), ("reference", Json.str op.reference)]) ++ "]"

/-! ## Example: `sin` and `pow` in one program -/

/-- `s = sin(x); z = pow(s, x)`: a call of one argument and a call of two. -/
def sinPow : AProgram where
  params := [("x", .f32)]
  body := []
  decls := [.call "s" sinOp ["x"], .call "z" powOp ["s", "x"]]
  result := .var "z"

theorem sinPow_checked : checked sinPow = true := by decide

#guard printed rustPrint (toRust? "sin_pow" sinPow) ==
  "pub fn sin_pow(x: f32) -> f32 {\n    let s: f32 = x.sin();\n    let z: f32 = s.powf(x);\n    z\n}"

#guard printed wgslPrint (toWgsl? "sin_pow" sinPow) ==
  "fn sin_pow(x: f32) -> f32 {\n    let s: f32 = sin(x);\n    let z: f32 = pow(s, x);\n    return z;\n}"

/-! ## The listing on the examples -/

#guard assumedCalls sinPow == [("s", sinOp, ["x"]), ("z", powOp, ["s", "x"])]
#guard assumedCalls powNative == [("p", powOp, ["x", "y"])]
#guard assumedCalls Channel.program == [("ex", expOp, ["y"])]
#guard assumedCalls (AProgram.ofCore Channel.polyProgram) == []

#guard assumedOpsJson sinPow ==
  "[{\"operation\": \"sin\", \"reference\": \"Real.sin\"}, " ++
    "{\"operation\": \"pow\", \"reference\": \"Real.rpow\"}]"
#guard assumedOpsJson powNative == "[{\"operation\": \"pow\", \"reference\": \"Real.rpow\"}]"
#guard assumedOpsJson Channel.program == "[{\"operation\": \"exp\", \"reference\": \"Real.exp\"}]"
#guard assumedOpsJson (AProgram.ofCore Channel.polyProgram) == "[]"

/-- `sinPow` with a second call of `sin`: each operation is listed once, in the order of its
first call. -/
def sinPowSin : AProgram :=
  { sinPow with decls := sinPow.decls ++ [.call "t" sinOp ["z"]], result := .var "t" }

#guard (assumedCalls sinPowSin).length == 3
#guard assumedOps sinPowSin == [sinOp, powOp]

end AssumedOps.Calls
