import Evidentc.Ir.Storage.Theorem
import Evidentc.Ir.Storage.Uniform

/-!
# The kernel with a uniform binding leaves the arrays of the program with parameters

`toUKernel?_dispatch`: whenever the checked lowering `toUKernel?` accepts a program `p` with
parameters and returns the kernel `k`, then for every binary32 interface `ops`, every behavior
`o` of an access out of range, all parameter values `args`, all arrays of the program's shape
and every list `ids` whose ids in the grid are a permutation of the grid, the dispatch with
`args` in the uniform binding (`UKernel.dispatch`) leaves the arrays that the program leaves
with those values (`UProgram.runWith ops OobOf.trap`), both `none` included.

The proof is the one of `toKernel?_dispatch`, from the environments that bind the parameters
instead of empty ones: the lemmas it uses (`execFIStmts_nestBody`, `frame_stmts`, `fold_eq`,
`Evidentc.Ir.execFIStmts_toWgsl`, `Evidentc.Ir.execFIStmts_inRange`) hold from every
environment, and the members of the struct are bound as the IR binds the parameters
(`Evidentc.Ir.bindParams_toWgsl`). The own cell of an invocation is computed by the check
without the parameters; it has the same value with them bound below the counters
(`eval_append`).
-/

namespace Evidentc.Ir.Storage

open Evidentc

/-! ## An expression keeps its value when bindings are added below -/

theorem lookup_append_of_some : ∀ (l₁ l₂ : Ir.Env) (n : String) (v : Bool × BitVec 32),
    l₁.lookup n = some v → (l₁ ++ l₂).lookup n = some v
  | [], _, _, _, h => by cases h
  | (m, mu, w) :: l₁, l₂, n, v, h => by
    simp only [Ir.Env.lookup, List.cons_append] at h ⊢
    split
    · next hm => rw [if_pos hm] at h; exact h
    · next hm => rw [if_neg hm] at h; exact lookup_append_of_some l₁ l₂ n v h

theorem eval_append (l₁ l₂ : Ir.Env) :
    ∀ (e : Ir.Expr) (c : BitVec 32), e.eval l₁ = some c → e.eval (l₁ ++ l₂) = some c
  | .var n, c, h => by
    simp only [Ir.Expr.eval] at h ⊢
    cases hl : l₁.lookup n with
    | none => rw [hl] at h; cases h
    | some v => rw [hl] at h; rw [lookup_append_of_some l₁ l₂ n v hl]; exact h
  | .lit _, _, h => h
  | .xor a b, c, h | .and a b, c, h | .or a b, c, h | .add a b, c, h | .sub a b, c, h | .mul a b, c, h
  | .rem a b, c, h | .div a b, c, h | .shlBy a b, c, h | .shrBy a b, c, h => by
    simp only [Ir.Expr.eval] at h ⊢
    cases ha : a.eval l₁ with
    | none => rw [ha] at h; cases h
    | some x =>
      cases hb : b.eval l₁ with
      | none => rw [ha, hb] at h; cases h
      | some y =>
        rw [ha, hb] at h
        rw [eval_append l₁ l₂ a x ha, eval_append l₁ l₂ b y hb]
        exact h
  | .not a, c, h | .shl a _, c, h | .shr a _, c, h | .rotl a _, c, h => by
    simp only [Ir.Expr.eval] at h ⊢
    cases ha : a.eval l₁ with
    | none => rw [ha] at h; cases h
    | some x => rw [ha] at h; rw [eval_append l₁ l₂ a x ha]; exact h
  | .select _ a b t f, c, h => by
    simp only [Ir.Expr.eval] at h ⊢
    cases ha : a.eval l₁ with
    | none => rw [ha] at h; cases h
    | some x =>
      cases hb : b.eval l₁ with
      | none => rw [ha, hb] at h; cases h
      | some y =>
        cases ht : t.eval l₁ with
        | none => rw [ha, hb, ht] at h; cases h
        | some z =>
          cases hf : f.eval l₁ with
          | none => rw [ha, hb, ht, hf] at h; cases h
          | some w =>
            rw [ha, hb, ht, hf] at h
            rw [eval_append l₁ l₂ a x ha, eval_append l₁ l₂ b y hb,
              eval_append l₁ l₂ t z ht, eval_append l₁ l₂ f w hf]
            exact h

theorem bindCounters_append : ∀ (cs : List (String × Nat)) (vs : List (BitVec 32)) (l₁ l₂ : Ir.Env),
    bindCounters cs vs (l₁ ++ l₂) = bindCounters cs vs l₁ ++ l₂
  | (c, _) :: cs, v :: vs, l₁, l₂ => by
    simp only [bindCounters]
    exact bindCounters_append cs vs ((c, false, v) :: l₁) l₂
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl

/-! ## The parts of the check -/

/-- The facts that the proof takes from the check of a program with parameters. -/
structure UCheckFacts (p : UProgram) (e₀ : Ir.Expr) : Prop where
  checked : p.checked = true
  len1 : 1 ≤ (PerCell.counters p.core).length
  len3 : (PerCell.counters p.core).length ≤ 3
  counts : ∀ c ∈ PerCell.counters p.core, c.2 < 2 ^ 32
  own : ownCellOnly (irStored (PerCell.inner p.core)) e₀ (PerCell.inner p.core) = true
  cells : cellsOk (PerCell.counters p.core) e₀ p.core.len = true
  writable : (irStored (PerCell.inner p.core)).all (fun a => (p.core.arrays.map (·.2))[a]? == some true) = true
  gid : p.names.contains "gid" = false
  uname : p.names.contains uniformName = false
  utype : p.names.contains uniformType = false
  nonempty : p.params.isEmpty = false

theorem uCheckFacts {p : UProgram} (h : uPerCellChecked p = true) : ∃ e₀, UCheckFacts p e₀ := by
  unfold uPerCellChecked at h
  split at h
  · next e₀ _ =>
    simp only [uPerCellWith, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, h1⟩, h3⟩, hn⟩, ho⟩, hcells⟩, hw⟩, hg⟩, hu⟩, ht⟩, he⟩ := h
    exact ⟨e₀, hc, h1, h3, fun c hc' => by simpa using List.all_eq_true.mp hn c hc', ho, hcells, hw, hg, hu,
      ht, he⟩
  · cases h

theorem not_mem_of_contains_false {l : List String} {n : String} (h : l.contains n = false) : n ∉ l := by
  intro hm
  have := List.contains_iff_mem.mpr hm
  rw [h] at this
  cases this

theorem toUKernel_valid {p : UProgram} {e₀ : Ir.Expr} (h : UCheckFacts p e₀) (name : String) :
    (toUKernel name p).valid = true := by
  obtain ⟨hpos, -, hnd⟩ := UProgram.checked_parts h.checked
  have hnames : p.names = p.paramNames ++ (p.core.arrays.map (·.1) ++
      ((PerCell.counters p.core).map (·.1) ++ Ir.fDeclNames (PerCell.inner p.core))) := by
    rw [UProgram.names, Ir.F32IndexedProgram.names, ← fDeclNames_nestBody, PerCell.counters, PerCell.inner,
      nestBody_nest]
  have hpn : (p.params.map fun (n, t) => (n, t.toWgsl)).map (·.1) = p.paramNames := by
    simp [UProgram.paramNames, List.map_map, Function.comp_def]
  simp only [UKernel.valid, toUKernel, toKernel, Bool.and_eq_true, decide_eq_true_eq, Ir.fDeclNames_toWgsl,
    storedArrays_toWgsl, hpn, Bool.not_eq_true']
  have hne : (p.params.map fun (n, t) => (n, t.toWgsl)).isEmpty = false := by
    have := h.nonempty
    cases hp : p.params with
    | nil => rw [hp] at this; cases this
    | cons _ _ => rfl
  -- Under Lean v4.36 `decide_eq_true_eq` may leave a `decide (…) = true` in place (as for
  -- `len1` and `len3` in `toKernel_valid`), so each bound is given in either form.
  refine ⟨⟨⟨⟨⟨(by first | exact hpos | exact decide_eq_true hpos),
    (by first | exact h.len1 | exact decide_eq_true h.len1)⟩,
    (by first | exact h.len3 | exact decide_eq_true h.len3)⟩, ?_⟩, h.writable⟩, hne⟩
  have hl : p.paramNames ++ p.core.arrays.map (·.1) ++ (PerCell.counters p.core).map (·.1) ++
      Ir.fDeclNames (PerCell.inner p.core) ++ ["gid", uniformName, uniformType] =
      p.names ++ ["gid", uniformName, uniformType] := by
    rw [hnames]; simp only [List.append_assoc]
  rw [hl]
  have hg := not_mem_of_contains_false h.gid
  have hu := not_mem_of_contains_false h.uname
  have ht := not_mem_of_contains_false h.utype
  unfold List.Nodup
  rw [List.pairwise_append]
  refine ⟨hnd, by decide, fun a ha b hb => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  intro hab
  subst hab
  rcases hb with rfl | rfl | rfl
  · exact hg ha
  · exact hu ha
  · exact ht ha

/-! ## The theorem -/

section Main

variable {F : Type} (ops : Binary32Ops F) (o : OobOf F)

/-- The main theorem (see the module documentation). -/
theorem toUKernel?_dispatch (name : String) (p : UProgram) (k : UKernel)
    (hk : toUKernel? name p = .ok k) (args : List (BitVec 32 ⊕ F)) (arrs : List (List F))
    (hl : arrs.length = p.core.arrays.length) (hs : ∀ a ∈ arrs, a.length = p.core.len) (ids : List Gid)
    (hids : (ids.filter k.kernel.inGrid).Perm (gridIds k.kernel.counters)) :
    k.dispatch ops o args arrs ids = p.runWith ops OobOf.trap args arrs := by
  unfold toUKernel? at hk
  split at hk
  · next hc =>
    cases hk
    simp only [Bool.and_eq_true] at hc
    obtain ⟨e₀, hf⟩ := uCheckFacts hc.1
    have hvalid := toUKernel_valid hf name
    obtain ⟨hchecked, -, h3, hcounts, hown, hcellsOk, -, -, -, -, -⟩ := hf
    obtain ⟨hpos, hb, hnd⟩ := UProgram.checked_parts hchecked
    have hpnd : p.paramNames.Nodup := hnd.sublist (List.sublist_append_left _ _)
    have hall : arrs.all (·.length == p.core.len) = true :=
      List.all_eq_true.mpr (fun a ha => by simp [hs a ha])
    -- Bind the parameters, in the kernel and in the program.
    have hbind : Wgsl.bindParams (toUKernel name p).params args = Ir.bindParams p.params args :=
      Ir.bindParams_toWgsl p.params args
    rw [UKernel.dispatch, if_pos ⟨hl, by simpa [toUKernel, toKernel] using hall, hvalid⟩, hbind,
      UProgram.runWith, if_pos ⟨hpnd, hl, hall⟩]
    cases hef : Ir.bindParams p.params args with
    | none => rfl
    | some ef =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    obtain ⟨env₀, fenv₀⟩ := ef
    -- Names for the parts of the program.
    generalize hcs : PerCell.counters p.core = cs at h3 hcounts hown hcellsOk hids
    generalize hin : PerCell.inner p.core = inner at hown
    have hbody : p.core.body = nestBody cs inner := by
      rw [← hcs, ← hin, PerCell.counters, PerCell.inner, nestBody_nest]
    have hkc : (toUKernel name p).kernel.counters = cs := hcs
    rw [hkc] at hids
    rw [hbody] at hb
    obtain ⟨ctx, hchk⟩ := checked_inner p.core.len _ inner cs [] hb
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
      have hA : Shape p.core.arrays.length p.core.len arrs := ⟨hl, hs⟩
      -- An id of the grid runs the IR body with its counters bound above the parameters.
      have hinv : ∀ t ∈ G, ∀ S, (toUKernel name p).invoke ops o (env₀, fenv₀) S t =
          (Ir.execFIStmts ops o (bindCounters cs (counterValuesOf cs t) env₀, fenv₀, S) inner).map (·.2.2) := by
        intro t ht S
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
        have hfit := mem_lexIds cs g hg
        obtain ⟨hcv, hz⟩ := gidOf_props cs g hfit.length_eq h3
        have hgrid : (toUKernel name p).kernel.inGrid (gidOf g) = true := by
          simp only [Kernel.inGrid, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · show ((toUKernel name p).kernel.counters.zip
              (counterValuesOf (toUKernel name p).kernel.counters (gidOf g))).all _ = true
            rw [hkc, hcv]
            exact zip_all_lt hfit hcounts
          · rw [hkc]; exact hz
        simp only [UKernel.invoke, hgrid, Bool.not_true, Bool.and_false, if_false]
        show (Wgsl.execFIStmts ops o (bindCounters (toUKernel name p).kernel.counters
          (counterValuesOf (toUKernel name p).kernel.counters (gidOf g)) env₀, fenv₀, S)
            ((PerCell.inner p.core).map Ir.FIStmt.toWgsl)).map _ = _
        rw [hkc, hin, Ir.execFIStmts_toWgsl ops o p.core.len _ ctx inner hchk]
      -- Every id of the grid frames at its own cell.
      have hframes : Frames ((toUKernel name p).invoke ops o (env₀, fenv₀)) cell W p.core.arrays.length
          p.core.len arrs G := by
        intro t ht S hS hag
        obtain ⟨n, hn, hnl⟩ := hsome t ht
        have hnlen : n < p.core.len := hlt n hnl
        unfold cellOf at hn
        cases he : e₀.eval (bindCounters cs (counterValuesOf cs t) []) with
        | none => rw [he] at hn; cases hn
        | some c =>
          rw [he] at hn
          simp only [Option.map_some, Option.some.injEq] at hn
          have hcell : cell t = c.toNat := by
            show (cellOf cs e₀ t).getD 0 = _
            rw [cellOf, he]; rfl
          have he' : e₀.eval (bindCounters cs (counterValuesOf cs t) env₀) = some c := by
            have := eval_append (bindCounters cs (counterValuesOf cs t) []) env₀ e₀ c he
            rwa [← bindCounters_append, List.nil_append] at this
          rw [hcell] at hag ⊢
          rw [hinv t ht arrs, hinv t ht S]
          exact Ir.rel_map (frame_stmts ops o W e₀ _ c he' p.core.arrays.length p.core.len (by omega) arrs S hag
            inner hown fenv₀ arrs S hA hS (Framed.start hag)) (fun r r' h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      -- The run of the loops, as the run of the invocations of the grid in the order of the loops.
      have hloop : (Ir.execFIStmts ops o (env₀, fenv₀, arrs) p.core.body).map (·.2.2) =
          G.foldlM ((toUKernel name p).invoke ops o (env₀, fenv₀)) arrs := by
        rw [hbody, execFIStmts_nestBody, nestRun]
        show _ = ((lexIds cs).map gidOf).foldlM _ arrs
        rw [List.foldlM_map]
        apply foldlM_congr
        intro g hg S
        rw [hinv (gidOf g) (List.mem_map_of_mem hg) S, (gidOf_props cs g (mem_lexIds cs g hg).length_eq h3).1]
      -- The program has the same result under every behavior out of range.
      have hoob : Ir.execFIStmts ops o (env₀, fenv₀, arrs) p.core.body =
          Ir.execFIStmts ops OobOf.trap (env₀, fenv₀, arrs) p.core.body := by
        rw [hbody]
        exact (Ir.execFIStmts_inRange ops o OobOf.trap p.core.len _ [] _ hb (env₀, fenv₀, arrs)
          ⟨fun n c hc => by simp at hc, hs⟩).1
      -- Ids past the grid change nothing.
      have hpast : ∀ S t, (toUKernel name p).kernel.inGrid t = false →
          (toUKernel name p).invoke ops o (env₀, fenv₀) S t = some S := by
        intro S t ht
        rw [UKernel.invoke, ht]
        rfl
      rw [foldlM_filter _ _ hpast, ← hoob, hloop]
      apply fold_eq _ cell W p.core.arrays.length p.core.len arrs G hframes hA
      · exact fun t => hids.mem_iff
      · exact fun t ht => hids.mem_iff.mp ht
      · exact hids.nodup_iff.mpr hGnd
      · exact hGnd
      · exact fun t ht t' ht' => hGd t (hids.mem_iff.mp ht) t' (hids.mem_iff.mp ht')
    · cases hcells
  · cases hk

end Main

end Evidentc.Ir.Storage
