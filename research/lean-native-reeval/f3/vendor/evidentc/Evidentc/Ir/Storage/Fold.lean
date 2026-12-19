import Evidentc.Ir.Storage.Frame

/-!
# Invocations at distinct own cells, in any order

For a function `inv` that runs one invocation `t` on arrays, with an own cell `cell t`, and
that frames (`Frames`: run on arrays that agree with `A` on its own cell of the stored arrays
`W` and on every other array, it does what it does on `A` at its own cell and leaves
everything else), running a list `L` of distinct invocations with distinct own cells from
`A` leaves, at the own cell of each `t ∈ L` of every stored array, what `inv A t` leaves
there, and `A` everywhere else (`fold_frames`). So the result depends on the members of the
list only, not on its order (`fold_eq`).
-/

namespace Evidentc.Ir.Storage

open Evidentc

section Fold

variable {F τ : Type} (inv : List (List F) → τ → Option (List (List F))) (cell : τ → Nat)
  (W : List Nat) (m len : Nat) (A : List (List F))

/-- Every invocation of `G` frames (see the module documentation). -/
def Frames (G : List τ) : Prop :=
  ∀ t ∈ G, ∀ S, Shape m len S → Agree W (cell t) A S →
    Option.Rel (fun B S' => Shape m len B ∧ Shape m len S' ∧ Framed W (cell t) A S B S') (inv A t) (inv S t)

/-- `R` is what running `L` from `S` leaves: at the own cell of each `t ∈ L` of every stored
array, what `inv A t` leaves; elsewhere, `S`. -/
def Leaves (L : List τ) (S R : List (List F)) : Prop :=
  Shape m len R ∧ ∀ a k,
    (a ∈ W → ∀ t ∈ L, k = cell t → ∀ B, inv A t = some B → cellAt R a k = cellAt B a k) ∧
    ((a ∈ W → ∀ t ∈ L, k ≠ cell t) → cellAt R a k = cellAt S a k)

theorem fold_frames (G : List τ) (hG : Frames inv cell W m len A G) :
    ∀ L : List τ, (∀ t ∈ L, t ∈ G) → L.Nodup → (∀ t ∈ L, ∀ t' ∈ L, t ≠ t' → cell t ≠ cell t') →
      ∀ S, Shape m len S → (∀ t ∈ L, Agree W (cell t) A S) →
        (L.foldlM inv S = none ↔ ∃ t ∈ L, inv A t = none) ∧
          ∀ R, L.foldlM inv S = some R → Leaves inv cell W m len A L S R
  | [], _, _, _, S, hS, _ => by
    refine ⟨by simp, fun R hR => ?_⟩
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hR
    subst hR
    refine ⟨hS, fun a k => ⟨fun _ t ht => ?_, fun _ => rfl⟩⟩
    cases ht
  | t :: L, hsub, hnd, hd, S, hS, hag => by
    have htL : t ∉ L := (List.nodup_cons.mp hnd).1
    have hrel := hG t (hsub t (List.mem_cons_self ..)) S hS (hag t (List.mem_cons_self ..))
    simp only [List.foldlM_cons]
    generalize hx : inv A t = x at hrel
    generalize hy : inv S t = y at hrel
    cases hrel with
    | none =>
      refine ⟨⟨fun _ => ⟨t, List.mem_cons_self, hx⟩, fun _ => rfl⟩, fun R hR => ?_⟩
      cases hR
    | some h =>
      rename_i B S'
      obtain ⟨hB, hS', hF⟩ := h
      have hne : ∀ t' ∈ L, cell t' ≠ cell t := fun t' ht' =>
        hd t' (List.mem_cons_of_mem _ ht') t (List.mem_cons_self ..) (fun h => htL (h ▸ ht'))
      have hag' : ∀ t' ∈ L, Agree W (cell t') A S' := by
        intro t' ht' a k hak
        have hn : ¬(a ∈ W ∧ k = cell t) := by
          rintro ⟨hw, hk⟩
          rcases hak with ha | ha
          · exact ha hw
          · exact hne t' ht' (ha ▸ hk)
        rw [(hF a k).2 hn |>.1]
        exact hag t' (List.mem_cons_of_mem _ ht') a k hak
      have ih := fold_frames G hG L (fun t' ht' => hsub t' (List.mem_cons_of_mem _ ht'))
        (List.nodup_cons.mp hnd).2
        (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) S' hS' hag'
      simp only [Option.bind_eq_bind, Option.bind_some]
      refine ⟨?_, fun R hR => ?_⟩
      · rw [ih.1]
        constructor
        · rintro ⟨t', ht', h'⟩; exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩
        · rintro ⟨t', ht', h'⟩
          rcases List.mem_cons.mp ht' with rfl | ht'
          · rw [hx] at h'; cases h'
          · exact ⟨t', ht', h'⟩
      · obtain ⟨hR', hL⟩ := ih.2 R hR
        refine ⟨hR', fun a k => ⟨fun hw t0 ht0 hk B0 hB0 => ?_, fun hn => ?_⟩⟩
        · rcases List.mem_cons.mp ht0 with rfl | ht0
          · rw [hx] at hB0
            cases hB0
            rw [(hL a k).2 (fun _ t' ht' h' => hne t' ht' (h'.symm.trans hk))]
            exact (hF a k).1 hw hk
          · exact (hL a k).1 hw t0 ht0 hk B0 hB0
        · rw [(hL a k).2 (fun hw t' ht' => hn hw t' (List.mem_cons_of_mem _ ht'))]
          exact ((hF a k).2 (fun h => hn h.1 t (List.mem_cons_self ..) h.2)).1

/-- Two lists of the same members, each of distinct invocations with distinct own cells, run
from `A`, leave the same arrays. -/
theorem fold_eq (G : List τ) (hG : Frames inv cell W m len A G) (hA : Shape m len A)
    (L₁ L₂ : List τ) (hmem : ∀ t, t ∈ L₁ ↔ t ∈ L₂) (hsub : ∀ t ∈ L₁, t ∈ G) (hnd₁ : L₁.Nodup)
    (hnd₂ : L₂.Nodup) (hd : ∀ t ∈ L₁, ∀ t' ∈ L₁, t ≠ t' → cell t ≠ cell t') :
    L₁.foldlM inv A = L₂.foldlM inv A := by
  have hsub₂ : ∀ t ∈ L₂, t ∈ G := fun t ht => hsub t ((hmem t).mpr ht)
  have hd₂ : ∀ t ∈ L₂, ∀ t' ∈ L₂, t ≠ t' → cell t ≠ cell t' :=
    fun t ht t' ht' => hd t ((hmem t).mpr ht) t' ((hmem t').mpr ht')
  have hself : ∀ (L : List τ) (t : τ), t ∈ L → Agree W (cell t) A A := fun _ _ _ _ _ _ => rfl
  have h₁ := fold_frames inv cell W m len A G hG L₁ hsub hnd₁ hd A hA (hself L₁)
  have h₂ := fold_frames inv cell W m len A G hG L₂ hsub₂ hnd₂ hd₂ A hA (hself L₂)
  cases e₁ : L₁.foldlM inv A with
  | none =>
    obtain ⟨t, ht, hn⟩ := h₁.1.mp e₁
    exact (h₂.1.mpr ⟨t, (hmem t).mp ht, hn⟩).symm
  | some R₁ =>
    cases e₂ : L₂.foldlM inv A with
    | none =>
      obtain ⟨t, ht, hn⟩ := h₂.1.mp e₂
      have := h₁.1.mpr ⟨t, (hmem t).mpr ht, hn⟩
      rw [e₁] at this; cases this
    | some R₂ =>
      obtain ⟨hR₁, hL₁⟩ := h₁.2 R₁ e₁
      obtain ⟨hR₂, hL₂⟩ := h₂.2 R₂ e₂
      congr 1
      apply ext_of_cellAt hR₁ hR₂
      intro a k
      by_cases hc : a ∈ W ∧ ∃ t ∈ L₁, k = cell t
      · obtain ⟨hw, t, ht, hk⟩ := hc
        cases hB : inv A t with
        | none =>
          have := h₁.1.mpr ⟨t, ht, hB⟩
          rw [e₁] at this; cases this
        | some B =>
          rw [(hL₁ a k).1 hw t ht hk B hB, (hL₂ a k).1 hw t ((hmem t).mp ht) hk B hB]
      · have hn₁ : a ∈ W → ∀ t ∈ L₁, k ≠ cell t := fun hw t ht hk => hc ⟨hw, t, ht, hk⟩
        have hn₂ : a ∈ W → ∀ t ∈ L₂, k ≠ cell t := fun hw t ht => hn₁ hw t ((hmem t).mpr ht)
        rw [(hL₁ a k).2 hn₁, (hL₂ a k).2 hn₂]

end Fold

/-- Invocations that leave the arrays unchanged can be dropped. -/
theorem foldlM_filter {F τ : Type} (inv : List (List F) → τ → Option (List (List F))) (p : τ → Bool)
    (h : ∀ S t, p t = false → inv S t = some S) :
    ∀ (L : List τ) (S : List (List F)), L.foldlM inv S = (L.filter p).foldlM inv S
  | [], _ => rfl
  | t :: L, S => by
    cases hp : p t with
    | false =>
      rw [List.foldlM_cons, h S t hp, List.filter_cons_of_neg (by simp [hp])]
      exact foldlM_filter inv p h L S
    | true =>
      rw [List.foldlM_cons, List.filter_cons_of_pos hp, List.foldlM_cons]
      cases inv S t with
      | none => rfl
      | some S' => exact foldlM_filter inv p h L S'

/-- In a list whose images strictly increase, distinct members have distinct images, and no
member occurs twice. -/
theorem pairwise_lt_distinct {τ : Type} (f : τ → Nat) :
    ∀ (l : List τ), l.Pairwise (fun a b => f a < f b) →
      l.Nodup ∧ ∀ a ∈ l, ∀ b ∈ l, a ≠ b → f a ≠ f b
  | [], _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨ih1, ih2⟩ := pairwise_lt_distinct f l h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl _ (h.1 x hx), ih1⟩, fun a ha b hb hab => ?_⟩
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · subst ha'; exact Nat.ne_of_lt (h.1 b hb')
    · subst hb'; exact Nat.ne_of_gt (h.1 a ha')
    · exact ih2 a ha' b hb' hab

theorem increasingFrom_pairwise : ∀ (a : Nat) (l : List Nat), increasingFrom a l = true →
    (∀ x ∈ l, a < x) ∧ l.Pairwise (· < ·)
  | _, [], _ => ⟨fun _ h => (by cases h), List.Pairwise.nil⟩
  | a, b :: l, h => by
    simp only [increasingFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb, hl⟩ := increasingFrom_pairwise b l h.2
    refine ⟨fun x hx => ?_, List.Pairwise.cons hb hl⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (hb x hx)

theorem increasing_pairwise : ∀ l : List Nat, increasing l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := increasingFrom_pairwise a l h
    exact List.Pairwise.cons ha hl

theorem mapM_some {α : Type} (f : α → Option Nat) :
    ∀ (xs : List α) (ys : List Nat), xs.mapM f = some ys →
      ys = xs.map (fun x => (f x).getD 0) ∧ ∀ x ∈ xs, ∃ y, f x = some y ∧ y ∈ ys
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ h => by cases h⟩
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hx : f x with
    | none => rw [hx] at h; cases h
    | some y =>
      rw [hx, Option.bind_some] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; cases h
      | some ys' =>
        rw [hxs, Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := mapM_some f xs ys' hxs
        refine ⟨by rw [List.map_cons, hx, h1]; rfl, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨y, hx, List.mem_cons_self ..⟩
        · obtain ⟨w, hw, hw'⟩ := h2 z hz
          exact ⟨w, hw, List.mem_cons_of_mem _ hw'⟩

end Evidentc.Ir.Storage
