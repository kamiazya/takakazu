import F32ArrayProgram.Oklab

/-!
# Controls of the sharing (C1–C6, C10), kernel-decided

Mutated sharings, run through the same driver (`F32ArrayProgram.shareAllBy`), and the limits
and refusals of `F32ArrayProgram.share`.
-/

namespace F32ArrayExp

open Evidentc Evidentc.Ir

/-- C1's mutant: `e` replaced in the first result only, applied only when it contains `e`. -/
def shareFirst (p : F32ArrayProgram) (e : FExpr) (t : String) : F32ArrayProgram :=
  match p.results with
  | r :: rs =>
    if !e.mentions t && p.decls.all (fun d => d.1 != t && !d.2.mentions t) && r.contains e then
      { p with decls := p.decls ++ [(t, e)], results := r.replace e (.var t) :: rs }
    else p
  | [] => p

/-- C3's pass: the candidates of the results only, and the results only rewritten. -/
def shareResults (p : F32ArrayProgram) (e : FExpr) (t : String) : F32ArrayProgram :=
  if !e.mentions t && p.decls.all (fun d => d.1 != t && !d.2.mentions t) &&
      p.results.all (!·.mentions t) && p.results.any (·.contains e) then
    { p with decls := p.decls ++ [(t, e)], results := p.results.map (·.replace e (.var t)) }
  else p

/-- The driver of `shareAll` on a sharing `sh` and a choice of candidates, from `cse_0`. -/
def passWith (sh : F32ArrayProgram → FExpr → String → F32ArrayProgram)
    (cands : F32ArrayProgram → List FExpr) (p : F32ArrayProgram) : F32ArrayProgram :=
  (F32ArrayProgram.shareAllBy sh cands p 0 (p.shareable.flatMap FExpr.subterms).length).1

/-- C1: sharing in the first result only leaves 36 `sqrt` nodes of R, more than 12. -/
theorem c1_first_result_only :
    progSqrts (passWith shareFirst (fun q => f32ArrayShareCandidates q.shareable) oklabR) = 36 := by
  decide +kernel

/-- C3: the pass restricted to the results leaves D at 36 `sqrt` nodes and brings R to 12. -/
theorem c3_results_only :
    progSqrts (passWith shareResults (fun q => f32ArrayShareCandidates q.results) oklabD) = 36 ∧
      progSqrts (passWith shareResults (fun q => f32ArrayShareCandidates q.results) oklabR) = 12 := by
  decide +kernel

/-- `(x + y) + z` as `x + (y + z)`. -/
def reassoc : FExpr → FExpr
  | .add (.add a b) c => .add a (.add b c)
  | e => e

/-- C2's mutant: `share`, then the reassociated `e` replaced by `t` too, as if it were `e`. -/
def shareAssoc (p : F32ArrayProgram) (e : FExpr) (t : String) : F32ArrayProgram :=
  let q := p.share e t
  { q with results := q.results.map (·.replace (reassoc e) (.var t)) }

def xyz : FExpr := .add (.add (v "x") (v "y")) (v "z")

/-- C2's program: both associations of `x + y + z`. -/
def assocProgram : F32ArrayProgram :=
  ⟨[("x", .f32), ("y", .f32), ("z", .f32)], [], [], [xyz, reassoc xyz]⟩

def assocMutant : F32ArrayProgram := shareAssoc assocProgram xyz (shareName 0)

/-- C2: under `rne`, on `x = 1`, `y = z = 2^-24`, the mutant gives `[1, 1]` and the program
`[1, 1 + 2^-23]`. -/
theorem c2_reassociation :
    assocProgram.eval [.inr 0x3F800000, .inr 0x33800000, .inr 0x33800000] =
        some [0x3F800000, 0x3F800001] ∧
      assocMutant.eval [.inr 0x3F800000, .inr 0x33800000, .inr 0x33800000] =
        some [0x3F800000, 0x3F800000] := by decide +kernel

/-- C4's program: a chain `y1 = x * x`, `y2 = y1 + 1` spliced under the prefixes `p_`, `q_`. -/
def chainProgram : F32ArrayProgram :=
  let one : FExpr := .lit 1 0
  ⟨[("x", .f32)], [], [("p_y1", .mul (v "x") (v "x")), ("p_y2", .add (v "p_y1") one),
    ("q_y1", .mul (v "x") (v "x")), ("q_y2", .add (v "q_y1") one)], [v "p_y2", v "q_y2"]⟩

/-- C4 (a limit, not a failure): the rewrite shares `x * x` and not `y1 + 1`, whose two copies
differ in the name they read. -/
theorem c4_chains :
    chainProgram.rewrite.1.decls = [("cse_0", .mul (v "x") (v "x")), ("p_y1", v "cse_0"),
      ("p_y2", .add (v "p_y1") (.lit 1 0)), ("q_y1", v "cse_0"), ("q_y2", .add (v "q_y1") (.lit 1 0))] ∧
      chainProgram.rewrite.2.shared = ["cse_0"] := by decide +kernel

/-- C5: a program with no results is not checked. -/
theorem c5_no_results : ({ oklabR with results := [] } : F32ArrayProgram).checked = false := by
  decide +kernel

/-- C6: `share e t` with `t` a declaration name, or mentioned by a result, returns the program
unchanged; with a fresh name it changes it. -/
theorem c6_capture :
    oklabD.share rl "l_l" = oklabD ∧ roots.share (.sqrt (v "m")) "l" = roots ∧
      oklabD.share rl "t0" ≠ oklabD ∧ roots.share (.sqrt (v "m")) "t0" ≠ roots := by decide +kernel

/-- C10's program: `x = a; y = x + 1; x = b; z = x + 1`, results `[y, z]`. -/
def redeclProgram : F32ArrayProgram :=
  let x1 : FExpr := .add (v "x") (.lit 1 0)
  ⟨[("a", .f32), ("b", .f32)], [], [("x", v "a"), ("y", x1), ("x", v "b"), ("z", x1)], [v "y", v "z"]⟩

/-- C10: the program is not checked (`declNamesFresh`), and `share (x + 1) "t0"` returns it
unchanged: `x` is declared again after the first declaration that contains `x + 1`. -/
theorem c10_redeclaration :
    redeclProgram.checked = false ∧
      redeclProgram.share (.add (v "x") (.lit 1 0)) "t0" = redeclProgram := by decide +kernel

end F32ArrayExp
