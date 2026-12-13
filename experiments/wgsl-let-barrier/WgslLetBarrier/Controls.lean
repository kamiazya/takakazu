import WgslLetBarrier.Exposure

/-!
# H2: the controls C1 and C3, decided in the kernel

PREREGISTRATION.md, section 7. C1: on the seven unexposed functions of `examined`, the split
returns the program itself (so its WGSL is unchanged). C3: a mutant of the core that leaves its
first binding in place (`letSplitDrop`: the declaration `ord_0` removed and its use replaced by
its initializer, `FExpr.replace`) is exposed on F1, so the check of H2 fails on it; the mutant
keeps the value, so it is caught by exposure, not by bits.
-/

namespace WgslLetBarrier

open Evidentc Evidentc.Ir WgslReassociation

/-- The programs of the seven unexposed functions of `examined`. -/
def unexposedPrograms : List F32Program :=
  [TwoSum.fastProgram, TwoSum.twoProgram, PosterizeF32.program, PosterizeF32.floorProgram,
    PosterizeF32.fractProgram, Dimensioned.rayleighIr, Ir.Exp.program]

/-- C1: the split returns each of the seven programs unchanged, with no `let` bound. -/
theorem c1 : ∀ p ∈ unexposedPrograms, p.letSplit = (p, 0) := by
  have h : unexposedPrograms.all (·.letSplitCore.2.isEmpty) = true := by decide +kernel
  intro p hp
  exact letSplit_eq_self p (List.isEmpty_iff.mp (List.all_eq_true.mp h p hp))

/-- The mutant of C3: the core with its first binding (`ord_0`) left in place. -/
def letSplitDrop (p : F32Program) : F32Program :=
  let q := p.letSplitCore.1
  match q.decls.find? (·.1 == letSplitName 0) with
  | some (t, e) =>
    { q with decls := (q.decls.filter (·.1 != t)).map (fun d => (d.1, d.2.replace (.var t) e)),
             result := q.result.replace (.var t) e }
  | none => q

/-- C3: the mutant is exposed on F1, where the split is not. -/
theorem c3 : fnExposed ((letSplitDrop f1).toWgsl "cube_lit_diff") = true ∧
    fnExposed (f1.letSplit.1.toWgsl "cube_lit_diff") = false :=
  ⟨by decide +kernel, unexposed_exposed.1.2⟩

end WgslLetBarrier
