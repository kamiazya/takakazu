import Evidentc.Ir.Storage.Fold

/-!
# Running the kernel once for every id gives the arrays of the loop program

`toKernel?_dispatch`: whenever the checked lowering `toKernel?` accepts a program `p` and
returns the kernel `k`, then for every binary32 interface `ops`, every behavior `o` of an
access out of range, all arrays of the program's shape, and every list `ids` of
`global_invocation_id`s that holds each id of the grid exactly once (in any order) and any
number of ids past the grid (`(ids.filter k.inGrid).Perm (gridIds k.counters)`), running the
invocations of `ids` (`Kernel.dispatch`) leaves the arrays that the loop program leaves
(`F32IndexedProgram.runWith ops OobOf.trap`), both `none` included.

The proof:

1. the loop program is the run of its innermost body once per id of the grid, in the order
   of the loops (`execFIStmts_nestBody`);
2. on an id of the grid the kernel's invocation runs the lowered body, which runs as the
   IR body does (`Evidentc.Ir.execFIStmts_toWgsl`), and an id past the grid changes nothing,
   by the bounds check (`foldlM_filter`);
3. the per-cell check gives that each invocation frames (`frame_stmts`) at its own cell, and
   that the own cells of distinct ids differ, so the result does not depend on the order
   (`fold_eq`).

What it does not say: that a GPU runs the invocations so (the modelled semantics of
`Kernel.dispatch`, see `Evidentc.Ir.Storage.Kernel`), that the printer prints this AST
faithfully, and that a WGSL implementation computes `ops`.
-/

namespace Evidentc.Ir.Storage

open Evidentc

/-! ## Loops as runs over the ids of the grid -/

theorem forRange_foldlM {α : Type} (step : Nat → α → Option α) :
    ∀ (n : Nat) (a : α), forRange step n a = (List.range n).foldlM (fun a k => step k a) a
  | 0, _ => rfl
  | n + 1, a => by
    rw [forRange_succ, forRange_foldlM step n a, List.range_succ, List.foldlM_append]
    simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.pure_def, Option.bind_fun_some]

theorem foldlM_flatMap {α β γ : Type} (f : α → List β) (step : γ → β → Option γ) :
    ∀ (l : List α) (a : γ), (l.flatMap f).foldlM step a = l.foldlM (fun a x => (f x).foldlM step a) a
  | [], _ => rfl
  | x :: l, a => by
    rw [List.flatMap_cons, List.foldlM_append, List.foldlM_cons]
    simp only [Option.bind_eq_bind]
    cases (f x).foldlM step a with
    | none => rfl
    | some b => exact foldlM_flatMap f step l b

theorem foldlM_congr {α β : Type} (f g : α → β → Option α) :
    ∀ (l : List β), (∀ x ∈ l, ∀ a, f a x = g a x) → ∀ a, l.foldlM f a = l.foldlM g a
  | [], _, _ => rfl
  | x :: l, h, a => by
    rw [List.foldlM_cons, List.foldlM_cons, h x (List.mem_cons_self) a]
    cases g a x with
    | none => rfl
    | some b => exact foldlM_congr f g l (fun y hy => h y (List.mem_cons_of_mem _ hy)) b

theorem foldlM_const {α β γ ε : Type} (e : ε) (f : γ) (step : β → ε × γ × α → Option (ε × γ × α))
    (g : β → α → Option α) (h : ∀ k c, step k (e, f, c) = (g k c).map (e, f, ·)) :
    ∀ (l : List β) (c : α),
      l.foldlM (fun s k => step k s) (e, f, c) = (l.foldlM (fun c k => g k c) c).map (e, f, ·)
  | [], _ => rfl
  | k :: l, c => by
    rw [List.foldlM_cons, List.foldlM_cons, h k c]
    cases g k c with
    | none => rfl
    | some c' => exact foldlM_const e f step g h l c'

section Nest

variable {F : Type} (ops : Binary32Ops F) (o : OobOf F)

/-- The innermost body run once per id of the grid of `cs`, in the order of the loops, with
the counters bound around `env`. -/
def nestRun (cs : List (String × Nat)) (inner : List Ir.FIStmt) (env : Ir.Env) (fenv : List (String × F))
    (B : List (List F)) : Option (List (List F)) :=
  (lexIds cs).foldlM (fun B g =>
    (Ir.execFIStmts ops o (bindCounters cs (g.map (BitVec.ofNat 32)) env, fenv, B) inner).map (·.2.2)) B

theorem execFIStmts_nestBody (inner : List Ir.FIStmt) :
    ∀ (cs : List (String × Nat)) (env : Ir.Env) (fenv : List (String × F)) (B : List (List F)),
      (Ir.execFIStmts ops o (env, fenv, B) (nestBody cs inner)).map (·.2.2) = nestRun ops o cs inner env fenv B
  | [], env, fenv, B => by
    simp only [nestRun, lexIds, nestBody, List.foldlM_cons, List.foldlM_nil, List.map_nil, bindCounters]
    cases (Ir.execFIStmts ops o (env, fenv, B) inner) <;> rfl
  | (c, n) :: cs, env, fenv, B => by
    have hstep : ∀ k (B' : List (List F)), Ir.fLoopIter ops o c (nestBody cs inner) k (env, fenv, B') =
        (nestRun ops o cs inner ((c, false, BitVec.ofNat 32 k) :: env) fenv B').map (env, fenv, ·) := by
      intro k B'
      rw [← execFIStmts_nestBody inner cs, Ir.fLoopIter, Option.map_map]
      rfl
    simp only [nestBody, Ir.execFIStmts, Ir.FIStmt.exec_loop, Option.bind_eq_bind, Option.bind_fun_some]
    rw [forRange_foldlM, foldlM_const env fenv _ _ hstep, Option.map_map]
    simp only [nestRun, lexIds, foldlM_flatMap, List.foldlM_map]
    show Option.map id _ = _
    rw [Option.map_id]
    rfl

end Nest

/-! ## The ids of the grid -/

/-- Each value is below the count of its counter. -/
inductive Fits : List (String × Nat) → List Nat → Prop
  | nil : Fits [] []
  | cons {c : String × Nat} {k : Nat} {cs : List (String × Nat)} {g : List Nat} :
    k < c.2 → Fits cs g → Fits (c :: cs) (k :: g)

theorem Fits.length_eq : ∀ {cs : List (String × Nat)} {g : List Nat}, Fits cs g → g.length = cs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp only [List.length_cons, h.length_eq]

theorem mem_lexIds : ∀ (cs : List (String × Nat)) (g : List Nat), g ∈ lexIds cs → Fits cs g
  | [], g, h => by simp only [lexIds, List.mem_singleton] at h; subst h; exact .nil
  | (c, n) :: cs, g, h => by
    simp only [lexIds, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨k, hk, g', hg', rfl⟩ := h
    exact .cons hk (mem_lexIds cs g' hg')

theorem zip_all_lt : ∀ {cs : List (String × Nat)} {g : List Nat}, Fits cs g →
    (∀ c ∈ cs, c.2 < 2 ^ 32) →
    (cs.zip (g.map (BitVec.ofNat 32))).all (fun (c, v) => decide (v.toNat < c.2)) = true
  | _, _, .nil, _ => rfl
  | c :: _, k :: _, .cons hk hrest, hc => by
    have h32 : c.2 < 2 ^ 32 := hc c (List.mem_cons_self)
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
      BitVec.toNat_ofNat]
    exact ⟨by rw [Nat.mod_eq_of_lt (by omega)]; exact hk,
      zip_all_lt hrest (fun c' h' => hc c' (List.mem_cons_of_mem _ h'))⟩

/-- On an id of the grid, the kernel reads the counters' values back, and the unused
components are `0`. -/
theorem gidOf_props (cs : List (String × Nat)) (g : List Nat) (hlen : g.length = cs.length)
    (h3 : cs.length ≤ 3) :
    counterValuesOf cs (gidOf g) = g.map (BitVec.ofNat 32) ∧
      ((gidOf g).comps.drop cs.length).all (· == 0) = true := by
  simp only [counterValuesOf]
  rw [← hlen]
  rw [← hlen] at h3
  match g, h3 with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ =>
    exact ⟨by simp [gidOf, Gid.ofComps, Gid.comps],
      by simp [gidOf, Gid.ofComps, Gid.comps]⟩

/-! ## The parts of the check -/

theorem fDeclNames_nestBody (inner : List Ir.FIStmt) : ∀ cs : List (String × Nat),
    Ir.fDeclNames (nestBody cs inner) = cs.map (·.1) ++ Ir.fDeclNames inner
  | [] => rfl
  | (c, n) :: cs => by
    simp only [nestBody, Ir.fDeclNames, Ir.FIStmt.declNames, fDeclNames_nestBody inner cs, List.map_cons,
      List.append_nil, List.cons_append]

theorem checked_inner (len : Nat) (ws : List Bool) (inner : List Ir.FIStmt) :
    ∀ (cs : List (String × Nat)) (ctx : Ir.Ctx), Ir.fStmtsChecked len ws ctx (nestBody cs inner) = true →
      ∃ ctx', Ir.fStmtsChecked len ws ctx' inner = true
  | [], ctx, h => ⟨ctx, h⟩
  | (c, n) :: cs, ctx, h => by
    simp only [nestBody, Ir.fStmtsChecked, Ir.FIStmt.checked, Bool.and_eq_true] at h
    exact checked_inner len ws inner cs _ h.1.2

theorem storedArrays_toWgsl : ∀ ss : List Ir.FIStmt, storedArrays (ss.map Ir.FIStmt.toWgsl) = irStored ss
  | [] => rfl
  | .load _ _ _ :: ss => by simp only [List.map_cons, Ir.FIStmt.toWgsl, storedArrays, irStored, storedArrays_toWgsl ss]
  | .store _ _ _ :: ss => by simp only [List.map_cons, Ir.FIStmt.toWgsl, storedArrays, irStored, storedArrays_toWgsl ss]
  | .loop _ _ _ :: ss => by simp only [List.map_cons, Ir.FIStmt.toWgsl, storedArrays, irStored, storedArrays_toWgsl ss]

/-- The facts that the proof takes from the per-cell check. -/
structure CheckFacts (p : Ir.F32IndexedProgram) (e₀ : Ir.Expr) : Prop where
  checked : p.checked = true
  len1 : 1 ≤ (PerCell.counters p).length
  len3 : (PerCell.counters p).length ≤ 3
  counts : ∀ c ∈ PerCell.counters p, c.2 < 2 ^ 32
  own : ownCellOnly (irStored (PerCell.inner p)) e₀ (PerCell.inner p) = true
  cells : cellsOk (PerCell.counters p) e₀ p.len = true
  writable : (irStored (PerCell.inner p)).all (fun a => (p.arrays.map (·.2))[a]? == some true) = true
  gid : p.names.contains "gid" = false

theorem checkFacts {p : Ir.F32IndexedProgram} (h : perCellChecked p = true) :
    ∃ e₀, CheckFacts p e₀ := by
  unfold perCellChecked at h
  split at h
  · next e₀ _ =>
    simp only [perCellWith, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hc, h1⟩, h3⟩, hn⟩, ho⟩, hcells⟩, hw⟩, hg⟩ := h
    exact ⟨e₀, hc, h1, h3, fun c hc' => by simpa using List.all_eq_true.mp hn c hc', ho, hcells, hw, hg⟩
  · cases h

theorem toKernel_valid {p : Ir.F32IndexedProgram} {e₀ : Ir.Expr} (h : CheckFacts p e₀) (name : String) :
    (toKernel name p).valid = true := by
  obtain ⟨hpos, -, -, hnd⟩ := Ir.F32IndexedProgram.checked_parts h.checked
  have hnames : p.names = p.arrays.map (·.1) ++ ((PerCell.counters p).map (·.1) ++ Ir.fDeclNames (PerCell.inner p)) := by
    rw [Ir.F32IndexedProgram.names, ← fDeclNames_nestBody, PerCell.counters, PerCell.inner, nestBody_nest]
  have hgid : "gid" ∉ p.names := by
    intro hm
    have := List.contains_iff_mem.mpr hm
    rw [h.gid] at this
    cases this
  simp only [Kernel.valid, toKernel, Bool.and_eq_true, decide_eq_true_eq, Ir.fDeclNames_toWgsl,
    storedArrays_toWgsl]
  refine ⟨⟨⟨⟨decide_eq_true hpos, decide_eq_true h.len1⟩, decide_eq_true h.len3⟩, ?_⟩, h.writable⟩
  have hl : p.arrays.map (·.1) ++ (PerCell.counters p).map (·.1) ++ Ir.fDeclNames (PerCell.inner p) ++ ["gid"] =
      p.names ++ ["gid"] := by
    rw [hnames]; simp only [List.append_assoc]
  rw [hl]
  unfold List.Nodup
  rw [List.pairwise_append]
  refine ⟨hnd, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton] at hb
  subst hb
  intro hab; subst hab; exact hgid ha

/-! ## The theorem -/

section Main

variable {F : Type} (ops : Binary32Ops F) (o : OobOf F)

/-- The main theorem (see the module documentation). -/
theorem toKernel?_dispatch (name : String) (p : Ir.F32IndexedProgram) (k : Kernel)
    (hk : toKernel? name p = .ok k) (arrs : List (List F)) (hl : arrs.length = p.arrays.length)
    (hs : ∀ a ∈ arrs, a.length = p.len) (ids : List Gid)
    (hids : (ids.filter k.inGrid).Perm (gridIds k.counters)) :
    k.dispatch ops o arrs ids = p.runWith ops OobOf.trap arrs := by
  unfold toKernel? at hk
  split at hk
  · next hc =>
    cases hk
    simp only [Bool.and_eq_true] at hc
    obtain ⟨e₀, hf⟩ := checkFacts hc.1
    have hvalid := toKernel_valid hf name
    obtain ⟨hchecked, -, h3, hcounts, hown, hcellsOk, -, -⟩ := hf
    -- Names for the parts of the program.
    generalize hcs : PerCell.counters p = cs at h3 hcounts hown hcellsOk hids
    generalize hin : PerCell.inner p = inner at hown
    have hbody : p.body = nestBody cs inner := by
      rw [← hcs, ← hin, PerCell.counters, PerCell.inner, nestBody_nest]
    have hkc : (toKernel name p).counters = cs := hcs
    rw [hkc] at hids
    obtain ⟨hpos, -, hb, -⟩ := Ir.F32IndexedProgram.checked_parts hchecked
    rw [hbody] at hb
    obtain ⟨ctx, hchk⟩ := checked_inner p.len _ inner cs [] hb
    -- The own cells of the grid.
    let G := gridIds cs
    let W := irStored inner
    let cell : Gid → Nat := fun t => (cellOf cs e₀ t).getD 0
    have hcells := hcellsOk
    unfold cellsOk at hcells
    split at hcells
    · next l hl' =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcells
      obtain ⟨hinc, hlt⟩ := hcells
      obtain ⟨hlmap, hsome⟩ := mapM_some (cellOf cs e₀) G l hl'
      have hpw : G.Pairwise (fun t t' => cell t < cell t') := by
        have := increasing_pairwise l hinc
        rw [hlmap, List.pairwise_map] at this
        exact this
      obtain ⟨hGnd, hGd⟩ := pairwise_lt_distinct cell G hpw
      have hA : Shape p.arrays.length p.len arrs := ⟨hl, hs⟩
      -- An id of the grid runs the IR body with its counters bound.
      have hinv : ∀ t ∈ G, ∀ S, (toKernel name p).invoke ops o S t =
          (Ir.execFIStmts ops o (bindCounters cs (counterValuesOf cs t) [], [], S) inner).map (·.2.2) := by
        intro t ht S
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
        have hfit := mem_lexIds cs g hg
        obtain ⟨hcv, hz⟩ := gidOf_props cs g hfit.length_eq h3
        have hgrid : (toKernel name p).inGrid (gidOf g) = true := by
          simp only [Kernel.inGrid, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · show ((toKernel name p).counters.zip (counterValuesOf (toKernel name p).counters (gidOf g))).all _ = true
            rw [hkc, hcv]
            exact zip_all_lt hfit hcounts
          · rw [hkc]; exact hz
        simp only [Kernel.invoke, hgrid, Bool.not_true, Bool.and_false, if_false]
        show (Wgsl.execFIStmts ops o (bindCounters (toKernel name p).counters
          (counterValuesOf (toKernel name p).counters (gidOf g)) [], [], S) ((PerCell.inner p).map Ir.FIStmt.toWgsl)).map _ = _
        rw [hkc, hin, Ir.execFIStmts_toWgsl ops o p.len _ ctx inner hchk]
      -- Every id of the grid frames at its own cell.
      have hframes : Frames ((toKernel name p).invoke ops o) cell W p.arrays.length p.len arrs G := by
        intro t ht S hS hag
        obtain ⟨n, hn, hnl⟩ := hsome t ht
        have hnlen : n < p.len := hlt n hnl
        unfold cellOf at hn
        cases he : e₀.eval (bindCounters cs (counterValuesOf cs t) []) with
        | none => rw [he] at hn; cases hn
        | some c =>
          rw [he] at hn
          simp only [Option.map_some, Option.some.injEq] at hn
          have hcell : cell t = c.toNat := by
            show (cellOf cs e₀ t).getD 0 = _
            rw [cellOf, he]; rfl
          rw [hcell] at hag ⊢
          rw [hinv t ht arrs, hinv t ht S]
          exact Ir.rel_map (frame_stmts ops o W e₀ _ c he p.arrays.length p.len (by omega) arrs S hag inner
            hown [] arrs S hA hS (Framed.start hag)) (fun r r' h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      -- The run of the loops, as the run of the invocations of the grid in the order of the loops.
      have hloop : p.runWith ops o arrs = G.foldlM ((toKernel name p).invoke ops o) arrs := by
        rw [Ir.F32IndexedProgram.runWith, if_pos ⟨hl, List.all_eq_true.mpr (fun a ha => by simp [hs a ha])⟩,
          hbody, execFIStmts_nestBody, nestRun]
        show _ = ((lexIds cs).map gidOf).foldlM _ arrs
        rw [List.foldlM_map]
        apply foldlM_congr
        intro g hg S
        rw [hinv (gidOf g) (List.mem_map_of_mem hg) S, (gidOf_props cs g (mem_lexIds cs g hg).length_eq h3).1]
      -- Ids past the grid change nothing.
      have hpast : ∀ S t, (toKernel name p).inGrid t = false → (toKernel name p).invoke ops o S t = some S := by
        intro S t ht
        rw [Kernel.invoke, ht]
        rfl
      rw [Kernel.dispatch, if_pos ⟨hl, List.all_eq_true.mpr (fun a ha => by simp [toKernel, hs a ha]),
        hvalid⟩, foldlM_filter _ _ hpast,
        ← p.runWith_eq_run ops o hchecked, hloop]
      apply fold_eq _ cell W p.arrays.length p.len arrs G hframes hA
      · exact fun t => hids.mem_iff
      · exact fun t ht => hids.mem_iff.mp ht
      · exact hids.nodup_iff.mpr hGnd
      · exact hGnd
      · exact fun t ht t' ht' => hGd t (hids.mem_iff.mp ht) t' (hids.mem_iff.mp ht')
    · cases hcells
  · cases hk

end Main

end Evidentc.Ir.Storage
