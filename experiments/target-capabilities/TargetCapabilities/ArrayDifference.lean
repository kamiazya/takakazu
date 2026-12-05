import TargetCapabilities.Array

/-!
# A capability difference of the second family

`emptyResults` returns no word. Rust's `[u32; 0]` is a type and an empty array literal its
value, so the program is legal for Rust and the Rust lowering returns what the IR returns (the
empty list of words); WGSL's array type needs at least one element, so the program is not legal
for WGSL, with the single issue `Reason.wgslEmptyArray`. The existing check
`Ir.ArrayProgram.checked` rejects it for both targets. The `u32` family cannot express this
difference: its programs return exactly one word.

`shadowParam` declares a name of a parameter. Its only issue is `Reason.wgslRedeclaration`,
which the lowering theorems of the `u32` family do not need (`shadowParamU32_wgsl_value`: the
WGSL AST of the one-result program gives the IR's value, and only naga rejects the text) and
those of this family do (`wgslRedeclaration_needed`: the WGSL AST of the array function gives
no value).
-/

namespace TargetCapabilities.ArrayDifference

open Evidentc Evidentc.Ir TargetCapabilities

/-- A program of no result word. -/
def emptyResults : Ir.ArrayProgram where
  params := []
  body := []
  results := []

theorem emptyResults_not_checked : emptyResults.checked = false := by decide

/-- The only issue of `emptyResults` is WGSL's empty array. -/
theorem emptyResults_issues :
    ArrayProgram.issues emptyResults = [⟨.results, .wgslEmptyArray⟩] := by decide

/-- **H8.** The Rust lowering of the family accepts `emptyResults`, and what it emits returns
what the program returns: no word. -/
theorem emptyResults_rust :
    ArrayProgram.rustLower? "empty_results" emptyResults =
        .ok (emptyResults.toRust "empty_results") ∧
      (emptyResults.toRust "empty_results").eval [] = some [] ∧ emptyResults.eval [] = some [] :=
  ⟨if_pos (by decide), by decide, by decide⟩

/-- **H8.** The WGSL lowering of the family rejects `emptyResults` with one issue: the empty
array. -/
theorem emptyResults_wgsl :
    ArrayProgram.wgslLower? "empty_results" emptyResults =
      .error [⟨.results, .wgslEmptyArray⟩] := by
  rw [ArrayProgram.wgslLower?, if_neg (by decide)]
  exact congrArg Except.error (by decide)

/-- The WGSL lowering is not value-preserving without the empty-array reason: `emptyResults`
has no other issue that applies to WGSL, and the WGSL AST lowered from it gives no value where
the IR gives the empty list of words. -/
theorem wgslEmptyArray_needed :
    ArrayProgram.issues emptyResults = [⟨.results, .wgslEmptyArray⟩] ∧
      (emptyResults.toWgsl "empty_results").eval [] = none ∧ emptyResults.eval [] = some [] := by
  decide

/-- `a` declared again as `a + 1`, returned as one word. -/
def shadowParam : Ir.ArrayProgram where
  params := ["a"]
  body := [.decl "a" (.add (.var "a") (.lit 1))]
  results := [.var "a"]

/-- The same, as a program of the `u32` family. -/
def shadowParamU32 : Ir.Program where
  params := ["a"]
  body := [.decl "a" (.add (.var "a") (.lit 1))]
  result := .var "a"

/-- The WGSL lowering of this family is not value-preserving without the redeclaration
reason: `shadowParam` has no other issue, the IR returns a word, and the WGSL AST lowered from
it gives no value. Rust's lowering accepts it. -/
theorem wgslRedeclaration_needed :
    ArrayProgram.issues shadowParam = [⟨.bindings, .wgslRedeclaration⟩] ∧
      (shadowParam.toWgsl "shadow_param").eval [1] = none ∧ shadowParam.eval [1] = some [2] ∧
      ArrayProgram.legalFor .rust shadowParam = true := by
  decide

/-- In the `u32` family the same program has the same single issue, and the WGSL AST gives the
IR's value: there the redeclaration rule is the tool's only. -/
theorem shadowParamU32_wgsl_value :
    Program.issues shadowParamU32 = [⟨.bindings, .wgslRedeclaration⟩] ∧
      (shadowParamU32.toWgsl "shadow_param").eval [1] = some 2 ∧
      shadowParamU32.eval [1] = some 2 := by
  decide

end TargetCapabilities.ArrayDifference
