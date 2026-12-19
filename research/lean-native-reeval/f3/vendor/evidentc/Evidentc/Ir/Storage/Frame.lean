import Evidentc.Ir.Storage.Lower

/-!
# One invocation touches only its own cell

`frame_stmts`: a straight-line body that stores only at the index `e₀` and loads from a
stored array only at `e₀` (`ownCellOnly`), run with the same environments on arrays `B` and
`S` that agree on the cell `c = e₀` of the stored arrays and on every other array, behaves
the same on both: both runs fail, or both succeed, loading the same values, and the results
differ from the arrays they started from only at the cell `c` of the stored arrays, where
they agree.
-/

namespace Evidentc.Ir.Storage

open Evidentc

/-- Element `k` of array `a`. -/
def cellAt {F : Type} (S : List (List F)) (a k : Nat) : Option F := S[a]?.bind (·[k]?)

/-- `m` arrays of `len` values each. -/
def Shape {F : Type} (m len : Nat) (S : List (List F)) : Prop :=
  S.length = m ∧ ∀ x ∈ S, x.length = len

theorem ext_of_cellAt {F : Type} {m len : Nat} {R₁ R₂ : List (List F)} (h₁ : Shape m len R₁)
    (h₂ : Shape m len R₂) (h : ∀ a k, cellAt R₁ a k = cellAt R₂ a k) : R₁ = R₂ := by
  apply List.ext_getElem?
  intro a
  by_cases ha : a < m
  · have ha1 : a < R₁.length := h₁.1 ▸ ha
    have ha2 : a < R₂.length := h₂.1 ▸ ha
    rw [List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2]
    congr 1
    apply List.ext_getElem?
    intro k
    have := h a k
    simp only [cellAt, List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2, Option.bind_some] at this
    exact this
  · rw [List.getElem?_eq_none (by rw [h₁.1]; omega), List.getElem?_eq_none (by rw [h₂.1]; omega)]

theorem cellAt_set {F : Type} (S : List (List F)) (a c : Nat) (row : List F) (v : F)
    (hrow : S[a]? = some row) (hc : c < row.length) (a' k : Nat) :
    cellAt (S.set a (row.set c v)) a' k = if a' = a ∧ k = c then some v else cellAt S a' k := by
  have ha : a < S.length := by
    rcases Nat.lt_or_ge a S.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hrow; cases hrow
  simp only [cellAt, List.getElem?_set]
  by_cases h1 : a = a'
  · subst h1
    simp only [if_pos ha, Option.bind_some, List.getElem?_set, hrow, true_and]
    by_cases h2 : c = k
    · subst h2; simp [hc]
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

theorem Shape.set {F : Type} {m len : Nat} {S : List (List F)} (h : Shape m len S) (a c : Nat)
    (row : List F) (v : F) (hrow : S[a]? = some row) : Shape m len (S.set a (row.set c v)) := by
  refine ⟨by rw [List.length_set, h.1], fun x hx => ?_⟩
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h.2 x hx
  · rw [List.length_set]; exact h.2 row (List.mem_of_getElem? hrow)

/-- `B` and `S` are the results of running from `A₀` and `S₀`: outside the cell `c` of the
arrays `W` they are `A₀` and `S₀`, and at that cell they agree. -/
def Framed {F : Type} (W : List Nat) (c : Nat) (A₀ S₀ B S : List (List F)) : Prop :=
  ∀ a k, (a ∈ W → k = c → cellAt S a k = cellAt B a k) ∧
    (¬(a ∈ W ∧ k = c) → cellAt S a k = cellAt S₀ a k ∧ cellAt B a k = cellAt A₀ a k)

/-- `A` and `S` agree on the cell `c` of the arrays `W` and on every other array. -/
def Agree {F : Type} (W : List Nat) (c : Nat) (A S : List (List F)) : Prop :=
  ∀ a k, (a ∉ W ∨ k = c) → cellAt A a k = cellAt S a k

theorem Framed.start {F : Type} {W : List Nat} {c : Nat} {A S : List (List F)} (h : Agree W c A S) :
    Framed W c A S A S :=
  fun a k => ⟨fun _ hk => (h a k (.inr hk)).symm, fun _ => ⟨rfl, rfl⟩⟩

section Frame

variable {F : Type} (ops : Binary32Ops F) (o : OobOf F)

/-- Loading element `k` of array `a` gives the same result from `B` and `S` when `a` is not
stored, or `k` is the own cell. -/
theorem load_same {W : List Nat} {c : BitVec 32} {m len : Nat} (hc : c.toNat < len)
    {A₀ S₀ B S : List (List F)} (hag : Agree W c.toNat A₀ S₀) (hB : Shape m len B) (hS : Shape m len S)
    (hF : Framed W c.toNat A₀ S₀ B S) (a : Nat) (k : BitVec 32) (hk : a ∈ W → k = c) :
    (B[a]?).bind (fun arr => o.load arr k) = (S[a]?).bind (fun arr => o.load arr k) := by
  by_cases ha : a < m
  · have ha1 : a < B.length := hB.1 ▸ ha
    have ha2 : a < S.length := hS.1 ▸ ha
    rw [List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2, Option.bind_some, Option.bind_some]
    by_cases hw : a ∈ W
    · have hkc := hk hw
      subst hkc
      have hl1 : B[a].length = len := hB.2 _ (List.getElem_mem ha1)
      have hl2 : S[a].length = len := hS.2 _ (List.getElem_mem ha2)
      rw [o.load_eq (by omega), o.load_eq (by omega)]
      have := (hF a k.toNat).1 hw rfl
      simp only [cellAt, List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2, Option.bind_some,
        List.getElem?_eq_getElem (show k.toNat < B[a].length by omega),
        List.getElem?_eq_getElem (show k.toNat < S[a].length by omega)] at this
      rw [this]
    · have heq : B[a] = S[a] := by
        apply List.ext_getElem?
        intro k'
        have h1 := (hF a k').2 (fun h => hw h.1)
        have h2 := hag a k' (.inl hw)
        have : cellAt B a k' = cellAt S a k' := by rw [h1.2, h2, h1.1]
        simpa only [cellAt, List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2, Option.bind_some]
          using this
      rw [heq]
  · rw [List.getElem?_eq_none (by rw [hB.1]; omega), List.getElem?_eq_none (by rw [hS.1]; omega)]

/-- The frame of a body that touches only its own cell (see the module documentation). -/
theorem frame_stmts (W : List Nat) (e₀ : Ir.Expr) (env : Ir.Env) (c : BitVec 32)
    (he : e₀.eval env = some c) (m len : Nat) (hc : c.toNat < len) (A₀ S₀ : List (List F))
    (hag : Agree W c.toNat A₀ S₀) :
    ∀ ss, ownCellOnly W e₀ ss = true → ∀ fenv B S, Shape m len B → Shape m len S →
      Framed W c.toNat A₀ S₀ B S →
      Option.Rel (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Shape m len r.2.2 ∧ Shape m len r'.2.2 ∧
          Framed W c.toNat A₀ S₀ r.2.2 r'.2.2)
        (Ir.execFIStmts ops o (env, fenv, B) ss) (Ir.execFIStmts ops o (env, fenv, S) ss)
  | [], _, _, _, _, hB, hS, hF => .some ⟨rfl, rfl, hB, hS, hF⟩
  | .load n a e :: ss, h, fenv, B, S, hB, hS, hF => by
    simp only [ownCellOnly, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    have ih := frame_stmts W e₀ env c he m len hc A₀ S₀ hag ss h.2
    simp only [Ir.execFIStmts, Ir.FIStmt.exec, Option.bind_eq_bind]
    cases hk : e.eval env with
    | none => exact .none
    | some k =>
      have hsame := load_same o hc hag hB hS hF a k (fun hw => by
        rcases h.1 with h1 | h1
        · simp [List.contains_iff_mem, hw] at h1
        · subst h1; rw [he] at hk; cases hk; rfl)
      simp only [Option.bind_some]
      revert hsame
      cases B[a]? <;> cases S[a]? <;> simp only [Option.bind_none, Option.bind_some] <;> intro hsame
      · exact .none
      · rw [← hsame]; exact .none
      · rw [hsame]; exact .none
      · rw [hsame]
        cases o.load _ k with
        | none => exact .none
        | some v => exact ih ((n, v) :: fenv) B S hB hS hF
  | .store a e x :: ss, h, fenv, B, S, hB, hS, hF => by
    simp only [ownCellOnly, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨⟨hw, hee⟩, hrest⟩ := h
    have he' : e.eval env = some c := hee ▸ he
    have ih := frame_stmts W e₀ env c he m len hc A₀ S₀ hag ss hrest
    simp only [Ir.execFIStmts, Ir.FIStmt.exec, Option.bind_eq_bind, he', Option.bind_some]
    cases x.evalWith ops env fenv with
    | none => exact .none
    | some v =>
      simp only [Option.bind_some]
      by_cases ha : a < m
      · have ha1 : a < B.length := hB.1 ▸ ha
        have ha2 : a < S.length := hS.1 ▸ ha
        have hl1 : B[a].length = len := hB.2 _ (List.getElem_mem ha1)
        have hl2 : S[a].length = len := hS.2 _ (List.getElem_mem ha2)
        rw [List.getElem?_eq_getElem ha1, List.getElem?_eq_getElem ha2, Option.bind_some, Option.bind_some,
          o.store_eq (by omega), o.store_eq (by omega), Option.bind_some, Option.bind_some]
        simp only [Option.pure_def, Option.bind_some]
        apply ih fenv _ _ (hB.set a _ _ v (List.getElem?_eq_getElem ha1))
          (hS.set a _ _ v (List.getElem?_eq_getElem ha2))
        intro a' k
        rw [cellAt_set B a _ _ v (List.getElem?_eq_getElem ha1) (by omega),
          cellAt_set S a _ _ v (List.getElem?_eq_getElem ha2) (by omega)]
        refine ⟨fun hw' hk => ?_, fun hn => ?_⟩
        · by_cases h1 : a' = a
          · simp [h1, hk]
          · simp only [h1, false_and, if_false]; exact (hF a' k).1 hw' hk
        · have : ¬(a' = a ∧ k = c.toNat) := fun h' => hn ⟨h'.1 ▸ hw, h'.2⟩
          simp only [this, if_false]; exact (hF a' k).2 hn
      · rw [List.getElem?_eq_none (by rw [hB.1]; omega), List.getElem?_eq_none (by rw [hS.1]; omega)]
        exact .none
  | .loop .. :: _, h, _, _, _, _, _, _ => by simp [ownCellOnly] at h

end Frame

end Evidentc.Ir.Storage
