import Evidentc.Ir.F32Rewrite
import Evidentc.Ir.F32ArrayProgram.Lower

/-!
# Sharing a subexpression across the results and the trailing declarations

`F32ArrayProgram.share p e t` computes `e` once, by a declaration `t = e` inserted before the
first declaration whose right-hand side contains `e` (after all of them when only results
contain it), and reads `t` in place of `e` in that declaration, in every later one and in every
result (`shareFBlock`, as the `u32` `shareBlock`). It applies only when `e` does not mention
`t`, no declaration is named `t` or mentions it, no result mentions it, some declaration or
result contains `e`, and no declaration from the inserted one onward declares a name that `e`
reads; otherwise the program is unchanged. Where `e` has no value, the first declaration or
result that contains it has none either (`FExpr.evalWith_eq_none_of_contains`).

The pass (`shareAll`) takes the candidates as `f32ShareCandidates` does, outermost first and
unsorted, from the declarations' right-hand sides followed by the results, and keeps a sharing
only when the program stays checked and changes. `rewrite` expands the powers of the
declarations and the results first, as `F32Program.rewrite` does.
-/

namespace Evidentc.Ir

section F32ArrayShare

variable {F : Type} (ops : Binary32Ops F)

/-- Two environments with the same lookups give a word the same value. -/
theorem FWord.evalWith_congr {f g : List (String × F)} (h : ∀ m, f.lookup m = g.lookup m) :
    ∀ w : FWord, w.evalWith ops f = w.evalWith ops g
  | .ofF32 _ => by simp only [FWord.evalWith, h]
  | .shl w _ => by simp only [FWord.evalWith, FWord.evalWith_congr h w]

/-- Two environments with the same lookups give an expression the same value. -/
theorem FExpr.evalWith_congr (env : Env) {f g : List (String × F)} (h : ∀ m, f.lookup m = g.lookup m) :
    ∀ r : FExpr, r.evalWith ops env f = r.evalWith ops env g
  | .var _ | .pow _ _ | .exponentField _ => by simp only [FExpr.evalWith, h]
  | .lit _ _ | .ofU32 _ => rfl
  | .add a b | .sub a b | .mul a b | .div a b => by
    simp only [FExpr.evalWith, FExpr.evalWith_congr env h a, FExpr.evalWith_congr env h b]
  | .neg a | .sqrt a | .trunc a | .floor a => by
    simp only [FExpr.evalWith, FExpr.evalWith_congr env h a]
  | .ofBits w => by simp only [FExpr.evalWith, FWord.evalWith_congr ops h w]
  | .selectLt a b c d => by
    simp only [FExpr.evalWith, FExpr.evalWith_congr env h a, FExpr.evalWith_congr env h b,
      FExpr.evalWith_congr env h c, FExpr.evalWith_congr env h d]

/-- The values of the results `rs` after the declarations `ds`. -/
def fdeclsEval (env : Env) (ds : List (String × FExpr)) (rs : List FExpr)
    (fenv : List (String × F)) : Option (List F) :=
  (execFDecls ops env ds fenv).bind fun f => rs.mapM (·.evalWith ops env f)

theorem fdeclsEval_cons (env : Env) (n : String) (x : FExpr) (ds : List (String × FExpr))
    (rs : List FExpr) (fenv : List (String × F)) :
    fdeclsEval ops env ((n, x) :: ds) rs fenv =
      (x.evalWith ops env fenv).bind fun v => fdeclsEval ops env ds rs ((n, v) :: fenv) := by
  simp only [fdeclsEval, execFDecls]
  cases x.evalWith ops env fenv <;> rfl

/-- The declarations and results with `e` replaced by `t`, in an environment that looks up
`t` as the value `v` of `e` and every other name as `fc` does, have the values of the original
ones in `fc`, provided that no declaration declares `t` or a name that `e` reads, and that
nothing mentions `t`. -/
theorem fdeclsEval_replace {e : FExpr} {t : String} {v : F} (env : Env) :
    ∀ (ds : List (String × FExpr)) (rs : List FExpr) (fenv fc : List (String × F)),
      (∀ m, fenv.lookup m = ((t, v) :: fc).lookup m) → e.evalWith ops env fc = some v →
      (∀ d ∈ ds, d.1 ≠ t ∧ d.2.mentions t = false ∧ e.mentions d.1 = false) →
      (∀ r ∈ rs, r.mentions t = false) →
      fdeclsEval ops env (ds.map fun d => (d.1, d.2.replace e (.var t)))
        (rs.map (·.replace e (.var t))) fenv = fdeclsEval ops env ds rs fc
  | [], rs, fenv, fc, hl, he, _, hr => by
    simp only [fdeclsEval, List.map_nil, execFDecls, Option.bind_some]
    exact mapM_map_congr rs fun r hm => by
      rw [FExpr.evalWith_congr ops env hl, FExpr.evalWith_replace ops env fc he r (hr r hm)]
  | (n, x) :: ds, rs, fenv, fc, hl, he, hd, hr => by
    obtain ⟨hnt, hxt, hen⟩ := hd (n, x) (List.mem_cons_self ..)
    simp only [List.map_cons, fdeclsEval_cons, FExpr.evalWith_congr ops env hl,
      FExpr.evalWith_replace ops env fc he x hxt]
    cases x.evalWith ops env fc with
    | none => rfl
    | some w =>
      refine fdeclsEval_replace (v := v) env ds rs _ _ (fun m => ?_) ?_
        (fun d hm => hd d (List.mem_cons_of_mem _ hm)) hr
      · by_cases hmn : m = n
        · subst hmn; simp [List.lookup, beq_eq_false_iff_ne.mpr hnt]
        · have h2 : (m == n) = false := beq_eq_false_iff_ne.mpr hmn
          rw [show ((n, w) :: fenv).lookup m = fenv.lookup m by simp [List.lookup, h2], hl m]
          by_cases hmt : m = t
          · subst hmt; simp [List.lookup, h2]
          · simp [List.lookup, h2, beq_eq_false_iff_ne.mpr hmt]
      · rw [FExpr.evalWith_cons_of_not_mentions ops env fc e hen]; exact he

end F32ArrayShare

/-- `e` computed once by `t = e` before the first declaration of `ds` that contains it (after
all of them if only the results `rs` contain it), and read from `t` by every later
declaration and every result. `none` if nothing contains `e`, or if a declaration from the
inserted one onward declares a name that `e` reads. -/
def shareFBlock (e : FExpr) (t : String) : List (String × FExpr) → List FExpr →
    Option (List (String × FExpr) × List FExpr)
  | [], rs =>
    if rs.any (·.contains e) then some ([(t, e)], rs.map (·.replace e (.var t))) else none
  | (n, x) :: ds, rs =>
    if x.contains e then
      if ((n, x) :: ds).all (fun d => !e.mentions d.1) then
        some ((t, e) :: ((n, x) :: ds).map (fun d => (d.1, d.2.replace e (.var t))),
          rs.map (·.replace e (.var t)))
      else none
    else (shareFBlock e t ds rs).map fun r => ((n, x) :: r.1, r.2)

theorem fdeclsEval_shareFBlock {F : Type} (ops : Binary32Ops F) (e : FExpr) (t : String)
    (he : e.mentions t = false) (env : Env) :
    ∀ (ds : List (String × FExpr)) (rs : List FExpr) (r : List (String × FExpr) × List FExpr)
      (fenv : List (String × F)),
      (∀ d ∈ ds, d.1 ≠ t ∧ d.2.mentions t = false) → (∀ r ∈ rs, r.mentions t = false) →
      shareFBlock e t ds rs = some r → fdeclsEval ops env r.1 r.2 fenv = fdeclsEval ops env ds rs fenv
  | [], rs, r, fenv, _, hr, h => by
    simp only [shareFBlock] at h
    split at h
    · next hc =>
      cases h
      simp only [List.any_eq_true] at hc
      obtain ⟨x, hxm, hxc⟩ := hc
      rw [fdeclsEval_cons]
      cases hv : e.evalWith ops env fenv with
      | none =>
        simp only [Option.bind_none, fdeclsEval, execFDecls, Option.bind_some]
        rw [mapM_eq_none_of_mem rs x hxm (FExpr.evalWith_eq_none_of_contains ops hv x hxc)]
      | some v =>
        exact fdeclsEval_replace ops env [] rs _ fenv (fun _ => rfl) hv (by simp) hr
    · cases h
  | (n, x) :: ds, rs, r, fenv, hd, hr, h => by
    simp only [shareFBlock] at h
    split at h
    · next hc =>
      split at h
      · next hg =>
        cases h
        simp only [List.all_eq_true, Bool.not_eq_true'] at hg
        rw [fdeclsEval_cons]
        cases hv : e.evalWith ops env fenv with
        | none => rw [fdeclsEval_cons, FExpr.evalWith_eq_none_of_contains ops hv x hc]; rfl
        | some v =>
          exact fdeclsEval_replace ops env ((n, x) :: ds) rs _ fenv (fun _ => rfl) hv
            (fun d hm => ⟨(hd d hm).1, (hd d hm).2, hg d hm⟩) hr
      · cases h
    · cases h' : shareFBlock e t ds rs with
      | none => simp [h'] at h
      | some r' =>
        simp only [h', Option.map_some, Option.some.injEq] at h
        subst h
        simp only [fdeclsEval_cons]
        congr 1
        funext v
        exact fdeclsEval_shareFBlock ops e t he env ds rs r' _
          (fun d hm => hd d (List.mem_cons_of_mem _ hm)) hr h'

theorem shareFBlock_length (e : FExpr) (t : String) :
    ∀ (ds : List (String × FExpr)) (rs : List FExpr) (r : List (String × FExpr) × List FExpr),
      shareFBlock e t ds rs = some r → r.2.length = rs.length
  | [], rs, r, h | (n, x) :: ds, rs, r, h => by
    simp only [shareFBlock] at h
    repeat' split at h
    all_goals first
      | (cases h; simp)
      | cases h
      | (cases h' : shareFBlock e t ds rs with
          | none => simp [h'] at h
          | some r' =>
            simp only [h', Option.map_some, Option.some.injEq] at h
            subst h; exact shareFBlock_length e t ds rs r' h')

/-- See the module docstring. -/
def F32ArrayProgram.share (p : F32ArrayProgram) (e : FExpr) (t : String) : F32ArrayProgram :=
  if !e.mentions t && p.decls.all (fun d => d.1 != t && !d.2.mentions t) &&
      p.results.all (!·.mentions t) then
    match shareFBlock e t p.decls p.results with
    | some r => { p with decls := r.1, results := r.2 }
    | none => p
  else p

/-- The value depends on the declarations and results only through `fdeclsEval`. -/
theorem F32ArrayProgram.evalWith_congr {F : Type} (ops : Binary32Ops F) (p q : F32ArrayProgram)
    (hp : q.params = p.params) (hb : q.body = p.body)
    (h : ∀ env fenv, fdeclsEval ops env q.decls q.results fenv = fdeclsEval ops env p.decls p.results fenv)
    (args : List (BitVec 32 ⊕ F)) : q.evalWith ops args = p.evalWith ops args := by
  simp only [F32ArrayProgram.evalWith, hp, hb]
  split
  · cases bindParams p.params args with
    | none => rfl
    | some ef =>
      obtain ⟨env, fenv⟩ := ef
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases execStmts env p.body with
      | none => rfl
      | some env' => exact h env' fenv
  · rfl

/-- **Sharing keeps the value**, for every program, `e` and `t`, over every interface. -/
theorem F32ArrayProgram.evalWith_share {F : Type} (ops : Binary32Ops F) (p : F32ArrayProgram)
    (e : FExpr) (t : String) (args : List (BitVec 32 ⊕ F)) :
    (p.share e t).evalWith ops args = p.evalWith ops args := by
  unfold F32ArrayProgram.share
  split
  · next h =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
    split
    · next r hr =>
      exact F32ArrayProgram.evalWith_congr ops p { p with decls := r.1, results := r.2 } rfl rfl
        (fun env fenv => fdeclsEval_shareFBlock ops e t h.1.1 env _ _ r fenv (fun d hm => h.1.2 d hm) h.2 hr) args
    · rfl
  · rfl

theorem F32ArrayProgram.length_share (p : F32ArrayProgram) (e : FExpr) (t : String) :
    (p.share e t).results.length = p.results.length := by
  unfold F32ArrayProgram.share
  split
  · split
    · next r hr => exact shareFBlock_length e t _ _ r hr
    · rfl
  · rfl

/-- The expressions that sharing rewrites: the declarations' right-hand sides, then the
results. -/
def F32ArrayProgram.shareable (p : F32ArrayProgram) : List FExpr := p.decls.map (·.2) ++ p.results

/-- The non-leaf subexpressions of `rs` that occur at least twice among them, outermost first
in each expression, unsorted (with repeats; the pass takes the first it can share). -/
def f32ArrayShareCandidates (rs : List FExpr) : List FExpr :=
  let all := rs.flatMap FExpr.subterms
  all.filter fun e => 2 ≤ all.count e

/-- The driver of `shareAll`, for a sharing `sh` and candidates `cands` (also run on mutated
sharings in `F32ArrayProgram.Controls`): repeatedly the first candidate whose sharing gives a
checked, changed program, bound to `shareName k`, `shareName (k + 1)`, ...; at most `fuel`
times. -/
def F32ArrayProgram.shareAllBy (sh : F32ArrayProgram → FExpr → String → F32ArrayProgram)
    (cands : F32ArrayProgram → List FExpr) (p : F32ArrayProgram) (k : Nat) :
    Nat → F32ArrayProgram × List String
  | 0 => (p, [])
  | fuel + 1 =>
    let t := shareName k
    match (cands p).find? (fun e => (sh p e t).checked && sh p e t != p) with
    | some e =>
      let r := F32ArrayProgram.shareAllBy sh cands (sh p e t) (k + 1) fuel
      (r.1, t :: r.2)
    | none => (p, [])

def F32ArrayProgram.shareAll (p : F32ArrayProgram) (k fuel : Nat) : F32ArrayProgram × List String :=
  F32ArrayProgram.shareAllBy F32ArrayProgram.share (fun q => f32ArrayShareCandidates q.shareable)
    p k fuel

theorem F32ArrayProgram.shareAllBy_inv (P : F32ArrayProgram → Prop) {sh}
    (hsh : ∀ p e t, P p → P (sh p e t)) (cands) :
    ∀ (fuel : Nat) (p : F32ArrayProgram) (k : Nat), P p → P (F32ArrayProgram.shareAllBy sh cands p k fuel).1
  | 0, _, _, h => h
  | fuel + 1, p, k, h => by
    simp only [F32ArrayProgram.shareAllBy]
    split
    · exact F32ArrayProgram.shareAllBy_inv P hsh cands fuel _ _ (hsh _ _ _ h)
    · exact h

/-- When a sharing was applied, the program is checked: each is kept only then. -/
theorem F32ArrayProgram.checked_shareAllBy (sh cands) :
    ∀ (fuel : Nat) (p : F32ArrayProgram) (k : Nat),
      (F32ArrayProgram.shareAllBy sh cands p k fuel).2 ≠ [] →
        (F32ArrayProgram.shareAllBy sh cands p k fuel).1.checked = true
  | 0, _, _, h => absurd rfl h
  | fuel + 1, p, k, _ => by
    simp only [F32ArrayProgram.shareAllBy]
    split
    · next e he =>
      have hc := List.find?_some he
      simp only [Bool.and_eq_true] at hc
      by_cases hn : (F32ArrayProgram.shareAllBy sh cands (sh p e (shareName k)) (k + 1) fuel).2 = []
      · cases fuel with
        | zero => exact hc.1
        | succ fuel' =>
          simp only [F32ArrayProgram.shareAllBy] at hn ⊢
          split
          · next e' he' => simp [F32ArrayProgram.shareAllBy, he'] at hn
          · exact hc.1
      · exact F32ArrayProgram.checked_shareAllBy sh cands fuel _ _ hn
    · next h => simp_all [F32ArrayProgram.shareAllBy]

/-! ## The rewrite -/

/-- Powers expanded in the declarations and the results, then `shareAll`, bounded by the
number of non-leaf subexpressions; if nothing is shared, the program unchanged. -/
def F32ArrayProgram.rewriteCore (p : F32ArrayProgram) : F32ArrayProgram × Log :=
  let q := { p with decls := p.decls.map (fun (d : String × FExpr) => (d.1, d.2.expandPow)),
                    results := p.results.map FExpr.expandPow }
  let r := q.shareAll 0 (q.shareable.flatMap FExpr.subterms).length
  if r.2 = [] then (p, {}) else (r.1, ⟨0, r.2, 0⟩)

def F32ArrayProgram.rewritten (p : F32ArrayProgram) : F32ArrayProgram := p.rewriteCore.1

def F32ArrayProgram.rewrite (p : F32ArrayProgram) : F32ArrayProgram × Log :=
  (p.rewritten, p.rewriteCore.2)

theorem execFDecls_expandPow {F : Type} (ops : Binary32Ops F) (env : Env) :
    ∀ (ds : List (String × FExpr)) (fenv : List (String × F)),
      execFDecls ops env (ds.map fun d => (d.1, d.2.expandPow)) fenv = execFDecls ops env ds fenv
  | [], _ => rfl
  | (n, x) :: ds, fenv => by
    simp only [List.map_cons, execFDecls, FExpr.evalWith_expandPow]
    cases x.evalWith ops env fenv with
    | none => rfl
    | some v => exact execFDecls_expandPow ops env ds _

/-- **The rewritten program returns what the program returns**, over every binary32
interface and on every list of arguments. -/
theorem F32ArrayProgram.rewrite_evalWith {F : Type} (ops : Binary32Ops F) (p : F32ArrayProgram)
    (args : List (BitVec 32 ⊕ F)) : p.rewrite.1.evalWith ops args = p.evalWith ops args := by
  simp only [F32ArrayProgram.rewrite, F32ArrayProgram.rewritten, F32ArrayProgram.rewriteCore]
  split
  · rfl
  · refine F32ArrayProgram.shareAllBy_inv (fun q => q.evalWith ops args = p.evalWith ops args)
      (fun q e t h => (F32ArrayProgram.evalWith_share ops q e t args).trans h) _ _ _ _ ?_
    refine F32ArrayProgram.evalWith_congr ops p _ ?_ ?_ (fun env fenv => ?_) args
    any_goals rfl
    simp only [fdeclsEval, execFDecls_expandPow]
    cases execFDecls ops env p.decls fenv with
    | none => rfl
    | some f => exact mapM_map_congr _ fun r _ => FExpr.evalWith_expandPow ops env f r

/-- **The rewrite keeps every bit** in `Binary32.rne` (NaN results are the model's one NaN). -/
theorem F32ArrayProgram.rewrite_eval (p : F32ArrayProgram) (args : List (BitVec 32 ⊕ BitVec 32)) :
    p.rewrite.1.eval args = p.eval args :=
  F32ArrayProgram.rewrite_evalWith Binary32.rne p args

/-- A checked program stays checked. -/
theorem F32ArrayProgram.rewrite_checked (p : F32ArrayProgram) (h : p.checked = true) :
    p.rewrite.1.checked = true := by
  simp only [F32ArrayProgram.rewrite, F32ArrayProgram.rewritten, F32ArrayProgram.rewriteCore]
  split
  · exact h
  · next hn => exact F32ArrayProgram.checked_shareAllBy _ _ _ _ _ hn

/-- The number of results is kept. -/
theorem F32ArrayProgram.length_rewrite (p : F32ArrayProgram) :
    p.rewrite.1.results.length = p.results.length := by
  simp only [F32ArrayProgram.rewrite, F32ArrayProgram.rewritten, F32ArrayProgram.rewriteCore]
  split
  · rfl
  · exact F32ArrayProgram.shareAllBy_inv (fun q => q.results.length = p.results.length)
      (fun q e t h => (F32ArrayProgram.length_share q e t).trans h) _ _ _ _ (by simp)

/-- Composed with the checked Rust lowering. -/
theorem F32ArrayProgram.rewrite_toRust?_eval {F : Type} (ops : Binary32Ops F) (name : String)
    (p : F32ArrayProgram) (f : Rust.F32ArrayFnDef) (hf : p.rewrite.1.toRust? name = .ok f)
    (args : List (BitVec 32 ⊕ F)) : f.evalF32 ops args = p.evalWith ops args := by
  rw [F32ArrayProgram.toRust?_eval ops name _ f hf, F32ArrayProgram.rewrite_evalWith]

/-- Composed with the checked WGSL lowering. -/
theorem F32ArrayProgram.rewrite_toWgsl?_eval {F : Type} (ops : Binary32Ops F) (name : String)
    (p : F32ArrayProgram) (f : Wgsl.F32ArrayFnDef) (hf : p.rewrite.1.toWgsl? name = .ok f)
    (args : List (BitVec 32 ⊕ F)) : f.evalF32 ops args = p.evalWith ops args := by
  rw [F32ArrayProgram.toWgsl?_eval ops name _ f hf, F32ArrayProgram.rewrite_evalWith]

end Evidentc.Ir
