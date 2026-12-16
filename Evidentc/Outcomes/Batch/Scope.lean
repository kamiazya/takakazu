import Evidentc.Outcomes.Batch.Batch

/-!
# Invalidation scope and dependency-aware propagation

A cell of a batch observation (`Cell`) is either the scalar outcome of its element (`done`) or
invalidated, with the index that caused it (`invalidated`): an invalidation refers to its
cause, it does not replace a failure or invent a new scalar failure. Under a scope the cause
is a failed element of the batch, whose own cell keeps the failure's identity and payload. In
a dependent stage the cause is an input of the output, either such a failed element or an
index outside the previous stage (a missing input).

Invalidation scope (`Scope`): a successful element is invalidated when an element in its
scope failed. `element` scope is each element alone; `group g` is the elements with the same
group id `g i` (a workgroup, a tile); `dispatch` is the whole batch. For every scope
(`underScope_*`): an observed success is a success of the reference; every failure of the
reference is observed as itself; an invalidation names a failed element in scope; and a
success with no failure in its scope is observed. Under `element` scope the observation is
the reference (`underScope_element`).

A dependent stage (`stage`) computes output `j` from the values of the inputs `deps j` of the
previous stage (`gather`). If one of them failed, output `j` is invalidated and not observed
as a result: a failed contribution is never dropped silently nor replaced by a default
(`stage_no_silent_drop`). The cause is an input in `deps j` that is not a success: either a
failed element, whose identity and payload the previous stage keeps, or an index outside the
previous stage, which `gather` reports as missing (`stage_invalidated_cause`). By the
definition of `gather` it is the first such input in the order of `deps j`, so it need not be
the failed input in question. An output whose inputs all succeeded is computed
(`stage_done`), and its value depends only on those inputs (`stage_local`): partial success
is mathematically valid for exactly the outputs whose inputs succeeded, and each equals the
output of a batch in which every element succeeded with the same values at those inputs.
-/

namespace Evidentc.Outcomes.Batch

open Evidentc.Outcomes

variable {β γ ε : Type}

/-- A cell of a batch observation. -/
inductive Cell (β ε : Type) where
  | done (o : Outcome β ε)
  | invalidated (cause : Nat)
  deriving DecidableEq, Repr

/-- The element at `i` failed. -/
def failedAt (rs : List (Outcome β ε)) (i : Nat) : Bool :=
  match rs[i]? with
  | some (.err _ _) => true
  | _ => false

/-- The scope of invalidation. -/
inductive Scope where
  | element
  | group (g : Nat → Nat)
  | dispatch

/-- `j` is in the scope of `i`. -/
def Scope.has : Scope → Nat → Nat → Bool
  | .element, i, j => i == j
  | .group g, i, j => g i == g j
  | .dispatch, _, _ => true

/-- The smallest failed index of the batch in the scope of `i`. -/
def failedInScope (s : Scope) (rs : List (Outcome β ε)) (i : Nat) : Option Nat :=
  (List.range rs.length).find? fun j => s.has i j && failedAt rs j

/-- The cell of index `i` under scope `s`. -/
def scopedAt (s : Scope) (rs : List (Outcome β ε)) (i : Nat) : Cell β ε :=
  match rs[i]? with
  | some (.err n e) => .done (.err n e)
  | some (.ok v) =>
    match failedInScope s rs i with
    | some j => .invalidated j
    | none => .done (.ok v)
  | none => .invalidated i

/-- The observation of the batch under scope `s`. -/
def underScope (s : Scope) (rs : List (Outcome β ε)) : List (Cell β ε) :=
  (List.range rs.length).map (scopedAt s rs)

theorem underScope_get (s : Scope) (rs : List (Outcome β ε)) (i : Nat) (h : i < rs.length) :
    (underScope s rs)[i]? = some (scopedAt s rs i) := by
  simp [underScope, h]

/-- An observed success is a success of the reference, under every scope. -/
theorem underScope_ok_sound (s : Scope) (rs : List (Outcome β ε)) (i : Nat) (v : β)
    (h : (underScope s rs)[i]? = some (.done (.ok v))) : rs[i]? = some (.ok v) := by
  by_cases hi : i < rs.length
  · rw [underScope_get s rs i hi, Option.some.injEq, scopedAt] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; assumption
    · cases h
  · have : (List.range rs.length)[i]? = none := List.getElem?_eq_none_iff.2 (by simp; omega)
    simp [underScope, List.getElem?_map, this] at h

/-- Every failure of the reference is observed as itself, under every scope. -/
theorem underScope_err_kept (s : Scope) (rs : List (Outcome β ε)) (i : Nat) (n : String) (e : ε)
    (h : rs[i]? = some (.err n e)) : (underScope s rs)[i]? = some (.done (.err n e)) := by
  have hi : i < rs.length := by
    rcases List.getElem?_eq_some_iff.1 h with ⟨hi, _⟩; exact hi
  rw [underScope_get s rs i hi, scopedAt, h]

/-- An invalidation names a failed element in scope, and only a success is invalidated. -/
theorem underScope_invalidated_cause (s : Scope) (rs : List (Outcome β ε)) (i j : Nat)
    (hi : i < rs.length) (h : (underScope s rs)[i]? = some (.invalidated j)) :
    s.has i j = true ∧ failedAt rs j = true ∧ ∃ v, rs[i]? = some (.ok v) := by
  rw [underScope_get s rs i hi, Option.some.injEq, scopedAt] at h
  split at h
  · cases h
  · rename_i v hv
    split at h
    · rename_i k hk
      cases h
      have := List.find?_some hk
      simp only [Bool.and_eq_true] at this
      exact ⟨this.1, this.2, v, hv⟩
    · cases h
  · rename_i hn
    rw [List.getElem?_eq_getElem hi] at hn
    cases hn

/-- A success with no failed element in its scope is observed with its value. -/
theorem underScope_ok_complete (s : Scope) (rs : List (Outcome β ε)) (i : Nat) (v : β)
    (h : rs[i]? = some (.ok v)) (hs : ∀ j, s.has i j = true → failedAt rs j = false) :
    (underScope s rs)[i]? = some (.done (.ok v)) := by
  have hi : i < rs.length := by
    rcases List.getElem?_eq_some_iff.1 h with ⟨hi, _⟩; exact hi
  rw [underScope_get s rs i hi, scopedAt, h]
  have : failedInScope s rs i = none := by
    rw [failedInScope, List.find?_eq_none]
    intro j _ hj
    simp only [Bool.and_eq_true] at hj
    rw [hs j hj.1] at hj
    exact Bool.false_ne_true hj.2
  rw [this]

/-- Under element scope, the observation is the reference. -/
theorem underScope_element (rs : List (Outcome β ε)) : underScope .element rs = rs.map .done := by
  apply List.ext_getElem?
  intro i
  cases h : rs[i]? with
  | none =>
    have : rs.length ≤ i := List.getElem?_eq_none_iff.1 h
    simp [underScope, List.getElem?_map, h, this]
  | some o =>
    cases o with
    | err n e => rw [underScope_err_kept _ rs i n e h]; simp [h]
    | ok v =>
      rw [underScope_ok_complete _ rs i v h]
      · simp [h]
      · intro j hj
        simp only [Scope.has, beq_iff_eq] at hj
        subst hj
        simp [failedAt, h]

/-! ## Dependent stage -/

/-- The values of the inputs `ds`, or the first of them that failed or is missing. -/
def gather (rs : List (Outcome β ε)) : List Nat → Except Nat (List β)
  | [] => .ok []
  | i :: is =>
    match rs[i]? with
    | some (.ok v) => (gather rs is).map (v :: ·)
    | _ => .error i

/-- A dependent stage of `m` outputs: output `j` reads the inputs `deps j`. -/
def stage (deps : Nat → List Nat) (h : List β → Outcome γ ε) (rs : List (Outcome β ε))
    (m : Nat) : List (Cell γ ε) :=
  (List.range m).map fun j =>
    match gather rs (deps j) with
    | .ok vs => .done (h vs)
    | .error i => .invalidated i

/-- `gather` reads only the inputs it is given. -/
theorem gather_congr (rs rs' : List (Outcome β ε)) (ds : List Nat)
    (h : ∀ i, i ∈ ds → rs[i]? = rs'[i]?) : gather rs ds = gather rs' ds := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    simp only [gather, h i (List.mem_cons_self ..),
      ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

/-- With a failed input, `gather` reports a failure, at an input that is not a success. -/
theorem gather_error_of_failed (rs : List (Outcome β ε)) (ds : List Nat) (i : Nat) (n : String)
    (e : ε) (hi : i ∈ ds) (h : rs[i]? = some (.err n e)) : ∃ k, gather rs ds = .error k := by
  induction ds with
  | nil => cases hi
  | cons d ds ih =>
    simp only [gather]
    cases hd : rs[d]? with
    | none => exact ⟨d, rfl⟩
    | some o =>
      cases o with
      | err => exact ⟨d, rfl⟩
      | ok v =>
        rcases List.mem_cons.1 hi with rfl | hm
        · rw [h] at hd; cases hd
        · obtain ⟨k, hk⟩ := ih hm
          exact ⟨k, by rw [hk]; rfl⟩

/-- The cause that `gather` reports is one of its inputs, and not a success. -/
theorem gather_error_cause (rs : List (Outcome β ε)) (ds : List Nat) (k : Nat)
    (h : gather rs ds = .error k) : k ∈ ds ∧ ∀ v, rs[k]? ≠ some (.ok v) := by
  induction ds with
  | nil => cases h
  | cons d ds ih =>
    simp only [gather] at h
    split at h
    · rename_i v _
      cases hg : gather rs ds with
      | ok vs => rw [hg] at h; cases h
      | error k' =>
        rw [hg] at h; cases h
        obtain ⟨hm, hn⟩ := ih hg
        exact ⟨List.mem_cons_of_mem _ hm, hn⟩
    · rename_i hn
      cases h
      exact ⟨List.mem_cons_self .., fun v hv => hn v hv⟩

/-- With every input a success, `gather` returns their values: the list `vs` it returns is,
in the order of `ds`, the value of each input. -/
theorem gather_ok (rs : List (Outcome β ε)) (ds : List Nat)
    (h : ∀ i, i ∈ ds → ∃ v, rs[i]? = some (.ok v)) :
    ∃ vs, gather rs ds = .ok vs ∧ ds.map (rs[·]?) = vs.map fun v => some (.ok v) := by
  induction ds with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨v, hv⟩ := h d (List.mem_cons_self ..)
    obtain ⟨vs, hvs, hm⟩ := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    exact ⟨v :: vs, by simp only [gather, hv, hvs]; rfl,
      by rw [List.map_cons, List.map_cons, hv, hm]⟩

theorem stage_get (deps : Nat → List Nat) (h : List β → Outcome γ ε) (rs : List (Outcome β ε))
    (m j : Nat) (hj : j < m) :
    (stage deps h rs m)[j]? = some (match gather rs (deps j) with
      | .ok vs => .done (h vs)
      | .error i => .invalidated i) := by
  simp [stage, hj]

/-- An output that reads a failed input is never observed as a result, success or failure:
the failed contribution is neither dropped nor replaced by a default. The cause it is
invalidated with is an input that is not a success (`stage_invalidated_cause` tells which
kind). -/
theorem stage_no_silent_drop (deps : Nat → List Nat) (h : List β → Outcome γ ε)
    (rs : List (Outcome β ε)) (m j i : Nat) (n : String) (e : ε) (hj : j < m)
    (hi : i ∈ deps j) (he : rs[i]? = some (.err n e)) :
    ∃ k, (stage deps h rs m)[j]? = some (.invalidated k) ∧ k ∈ deps j ∧
      ∀ v, rs[k]? ≠ some (.ok v) := by
  obtain ⟨k, hk⟩ := gather_error_of_failed rs (deps j) i n e hi he
  exact ⟨k, by rw [stage_get deps h rs m j hj, hk], gather_error_cause rs (deps j) k hk⟩

/-- The cause of an invalidated output is one of its inputs, and either a failed element,
whose identity and payload the previous stage keeps, or an index outside the previous stage
(a missing input). -/
theorem stage_invalidated_cause (deps : Nat → List Nat) (h : List β → Outcome γ ε)
    (rs : List (Outcome β ε)) (m j k : Nat) (hj : j < m)
    (hk : (stage deps h rs m)[j]? = some (.invalidated k)) :
    k ∈ deps j ∧ ((∃ n e, rs[k]? = some (.err n e)) ∨ rs.length ≤ k) := by
  rw [stage_get deps h rs m j hj, Option.some.injEq] at hk
  split at hk
  · cases hk
  · rename_i k' hg
    cases hk
    obtain ⟨hm, hn⟩ := gather_error_cause rs (deps j) k hg
    refine ⟨hm, ?_⟩
    cases hr : rs[k]? with
    | none => exact .inr (List.getElem?_eq_none_iff.1 hr)
    | some o =>
      cases o with
      | ok v => exact absurd hr (hn v)
      | err n e => exact .inl ⟨n, e, rfl⟩

/-- An output whose inputs all succeeded is computed from their values: it is `h vs`, where
`vs` is, in the order of `deps j`, the value of each input. -/
theorem stage_done (deps : Nat → List Nat) (h : List β → Outcome γ ε) (rs : List (Outcome β ε))
    (m j : Nat) (hj : j < m) (hs : ∀ i, i ∈ deps j → ∃ v, rs[i]? = some (.ok v)) :
    ∃ vs, (stage deps h rs m)[j]? = some (.done (h vs)) ∧
      (deps j).map (rs[·]?) = vs.map fun v => some (.ok v) := by
  obtain ⟨vs, hvs, hm⟩ := gather_ok rs (deps j) hs
  exact ⟨vs, by rw [stage_get deps h rs m j hj, hvs], hm⟩

/-- An output depends only on its inputs: two batches that agree on them, whatever else
failed in either, have the same output. -/
theorem stage_local (deps : Nat → List Nat) (h : List β → Outcome γ ε)
    (rs rs' : List (Outcome β ε)) (m j : Nat) (hj : j < m)
    (ha : ∀ i, i ∈ deps j → rs[i]? = rs'[i]?) :
    (stage deps h rs m)[j]? = (stage deps h rs' m)[j]? := by
  rw [stage_get deps h rs m j hj, stage_get deps h rs' m j hj, gather_congr rs rs' _ ha]

/-- The stage read from any schedule that holds each index of the first batch is the stage of
the sequential reference. -/
theorem stage_run {α : Type} (f : α → Outcome β ε) (xs : List α) (σ : List Nat)
    (hc : Covers xs σ) (deps : Nat → List Nat) (h : List β → Outcome γ ε) (m : Nat) :
    stage deps h ((observe (run f xs σ) xs.length).filterMap id) m =
      stage deps h (reference f xs) m := by
  rw [observe_run f xs σ hc, List.filterMap_map]
  simp only [Function.comp_def, id, List.filterMap_some]

end Evidentc.Outcomes.Batch
