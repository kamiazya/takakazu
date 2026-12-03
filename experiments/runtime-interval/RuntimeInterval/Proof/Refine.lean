import RuntimeInterval.Proof.Div

/-!
# Refinement to a requested width, or an explicit report that the budget ran out

`refine F lo hi w budget` bisects the box `[lo, hi]`. For an inclusion function `F` of a real
function `f` (`Incl f F`):

* `refine_sound`: whatever the outcome, every `x` in the box lies in a returned piece whose
  enclosure contains `f x`;
* `refine_met_width`: if the outcome is `Refined.met`, every returned enclosure is empty or has
  finite endpoints with `hi - lo ≤ w` (as real numbers);
* `refine_unmet_budget`: if the outcome is `Refined.unmet`, unexamined pieces remain and the
  whole budget was used: `unmet` reports a resource limit, not a width.

`quad_incl` and `runge_incl` prove that the two example functions of `RuntimeInterval.Defs` are
inclusion functions of `x · (1 - x)` and `1 / (1 + x²)`.
-/

set_option exponentiation.threshold 512

namespace RuntimeInterval

open Evidentc Evidentc.Binary32 Binary32Real

/-- `F` is an inclusion function of `f`: it maps every interval to one that contains the value
of `f` at each member. -/
def Incl (f : ℝ → ℝ) (F : Ival → Ival) : Prop := ∀ x X, Mem x X → Mem (f x) (F X)

/-- The enclosure of a piece contains `f` on the piece's box. -/
def PieceOk (f : ℝ → ℝ) (p : Piece) : Prop := ∀ x, Mem x (.range p.lo p.hi) → Mem (f x) p.enc

/-- Every piece of a refinement, done or pending. -/
def Refined.pieces : Refined → List Piece
  | .met d => d
  | .unmet d p => d ++ p

theorem mid_not_nan (a b : BitVec 32) : isNaN (mid a b) = false := by
  unfold mid; dsimp only; split
  · decide
  · rename_i h; simpa using h

/-- Splitting a box at any value that is not a NaN keeps every member in one of the halves. -/
theorem mem_split {a b m : BitVec 32} {x : ℝ} (hm : isNaN m = false) (h : Mem x (.range a b)) :
    Mem x (.range a m) ∨ Mem x (.range m b) := by
  obtain ⟨ha, hb⟩ := h
  cases hf : isFinite m
  · rcases inf_cases hf hm with rfl | rfl
    · exact Or.inr ⟨Or.inl rfl, hb⟩
    · exact Or.inl ⟨ha, Or.inl rfl⟩
  · rcases le_total x (toReal m) with h | h
    · exact Or.inl ⟨ha, Or.inr ⟨hf, h⟩⟩
    · exact Or.inr ⟨Or.inr ⟨hf, h⟩, hb⟩

/-- The invariants of the worklist: sound enclosures, done pieces narrow enough, every member
of a piece still covered, and pieces left only when the fuel is used up. -/
theorem refineLoop_spec {f : ℝ → ℝ} {F : Ival → Ival} (hF : Incl f F) (w : BitVec 32) :
    ∀ (fuel : ℕ) (q done : List Piece), (∀ p ∈ q ++ done, PieceOk f p) →
      (∀ p ∈ done, widthOk w p.enc = true) →
      (∀ p ∈ (refineLoop F w fuel q done).1 ++ (refineLoop F w fuel q done).2.1, PieceOk f p) ∧
      (∀ p ∈ (refineLoop F w fuel q done).1, widthOk w p.enc = true) ∧
      (∀ x, (∃ p ∈ q ++ done, Mem x (.range p.lo p.hi)) →
        ∃ p ∈ (refineLoop F w fuel q done).1 ++ (refineLoop F w fuel q done).2.1,
          Mem x (.range p.lo p.hi)) ∧
      ((refineLoop F w fuel q done).2.1 ≠ [] → (refineLoop F w fuel q done).2.2 = 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q done hok hw
    cases q with
    | nil =>
      simp only [refineLoop, List.append_nil, List.nil_append] at hok ⊢
      exact ⟨hok, hw, fun x hx => by simpa using hx, by simp⟩
    | cons p q =>
      simp only [refineLoop]
      refine ⟨fun p' hp' => hok p' ?_, hw, fun x ⟨p', hp', hx⟩ => ⟨p', ?_, hx⟩, by simp⟩
      · simp only [List.mem_append, List.mem_cons] at hp' ⊢; tauto
      · simp only [List.mem_append, List.mem_cons] at hp' ⊢; tauto
  | succ n ih =>
    intro q done hok hw
    cases q with
    | nil =>
      simp only [refineLoop, List.append_nil, List.nil_append] at hok ⊢
      exact ⟨hok, hw, fun x hx => by simpa using hx, by simp⟩
    | cons p q =>
      simp only [refineLoop]
      split
      · rename_i hwp
        have := ih q (done ++ [p])
          (fun p' hp' => hok p' (by simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hp' ⊢; tauto))
          (fun p' hp' => by
            simp only [List.mem_append, List.mem_singleton] at hp'
            rcases hp' with hp' | rfl
            · exact hw p' hp'
            · exact hwp)
        refine ⟨this.1, this.2.1, fun x ⟨p', hp', hx⟩ => this.2.2.1 x ⟨p', ?_, hx⟩, this.2.2.2⟩
        simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hp' ⊢; tauto
      · have hp : PieceOk f p := hok p (by simp)
        have := ih (q ++ [⟨p.lo, mid p.lo p.hi, F (.range p.lo (mid p.lo p.hi))⟩,
            ⟨mid p.lo p.hi, p.hi, F (.range (mid p.lo p.hi) p.hi)⟩]) done
          (fun p' hp' => by
            simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
              or_false] at hp'
            rcases hp' with (hp' | rfl | rfl) | hp'
            · exact hok p' (by simp [hp'])
            · exact fun x hx => hF x _ hx
            · exact fun x hx => hF x _ hx
            · exact hok p' (by simp [hp']))
          hw
        refine ⟨this.1, this.2.1, fun x ⟨p', hp', hx⟩ => ?_, this.2.2.2⟩
        simp only [List.mem_append, List.mem_cons] at hp'
        rcases hp' with (rfl | hp') | hp'
        · rcases mem_split (mid_not_nan p'.lo p'.hi) hx with h | h
          · exact this.2.2.1 x
              ⟨⟨p'.lo, mid p'.lo p'.hi, F (.range p'.lo (mid p'.lo p'.hi))⟩, by simp, h⟩
          · exact this.2.2.1 x
              ⟨⟨mid p'.lo p'.hi, p'.hi, F (.range (mid p'.lo p'.hi) p'.hi)⟩, by simp, h⟩
        · exact this.2.2.1 x ⟨p', by simp [hp'], hx⟩
        · exact this.2.2.1 x ⟨p', by simp [hp'], hx⟩

/-- **Soundness of refinement, in both outcomes**: every member `x` of the box lies in a
returned piece whose enclosure contains `f x`. -/
theorem refine_sound {f : ℝ → ℝ} {F : Ival → Ival} (hF : Incl f F) (lo hi w : BitVec 32)
    (budget : ℕ) {x : ℝ} (hx : Mem x (.range lo hi)) :
    ∃ p ∈ (refine F lo hi w budget).pieces, Mem x (.range p.lo p.hi) ∧ Mem (f x) p.enc := by
  have h := refineLoop_spec hF w budget [⟨lo, hi, F (.range lo hi)⟩] []
    (fun p hp => by simp at hp; rw [hp]; exact fun y hy => hF y _ hy) (fun p hp => by simp at hp)
  obtain ⟨hok, -, hcov, -⟩ := h
  obtain ⟨p, hp, hpx⟩ := hcov x ⟨⟨lo, hi, F (.range lo hi)⟩, by simp, hx⟩
  refine ⟨p, ?_, hpx, hok p hp x hpx⟩
  unfold refine
  cases hr : refineLoop F w budget [⟨lo, hi, F (.range lo hi)⟩] [] with
  | mk d rest =>
    cases rest with
    | mk pd k =>
      rw [hr] at hp
      cases pd with
      | nil => simpa [Refined.pieces] using hp
      | cons y ys => simpa [Refined.pieces] using hp

/-- `widthOk` on a range: finite endpoints and `w`, and `hi - lo ≤ w` as real numbers. -/
theorem widthOk_spec {w a b : BitVec 32} (h : widthOk w (.range a b) = true) :
    isFinite a = true ∧ isFinite b = true ∧ isFinite w = true ∧ toReal b - toReal a ≤ toReal w := by
  simp only [widthOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hw⟩, h⟩ := h
  refine ⟨ha, hb, hw, ?_⟩
  unfold toReal
  rw [← sub_div, div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast h

/-- The width and budget invariants of the worklist, for every `F`: done pieces are narrow
enough, and pieces are left only when the fuel is used up. -/
theorem refineLoop_width (F : Ival → Ival) (w : BitVec 32) :
    ∀ (fuel : ℕ) (q done : List Piece), (∀ p ∈ done, widthOk w p.enc = true) →
      (∀ p ∈ (refineLoop F w fuel q done).1, widthOk w p.enc = true) ∧
      ((refineLoop F w fuel q done).2.1 ≠ [] → (refineLoop F w fuel q done).2.2 = 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q done hw
    cases q with
    | nil => simp only [refineLoop]; exact ⟨hw, by simp⟩
    | cons p q => simp only [refineLoop]; exact ⟨hw, by simp⟩
  | succ n ih =>
    intro q done hw
    cases q with
    | nil => simp only [refineLoop]; exact ⟨hw, by simp⟩
    | cons p q =>
      simp only [refineLoop]
      split
      · rename_i hwp
        exact ih q (done ++ [p]) (fun p' hp' => by
          simp only [List.mem_append, List.mem_singleton] at hp'
          rcases hp' with hp' | rfl
          · exact hw p' hp'
          · exact hwp)
      · exact ih _ done hw

/-- **A met width is proven**: if refinement reports `met`, every enclosure is empty, or has
finite endpoints whose difference is at most `w` (as real numbers). -/
theorem refine_met_width {F : Ival → Ival} {lo hi w : BitVec 32} {budget : ℕ} {ps : List Piece}
    (h : refine F lo hi w budget = .met ps) (p : Piece) (hp : p ∈ ps) :
    p.enc = .empty ∨ ∃ a b, p.enc = .range a b ∧ isFinite a = true ∧ isFinite b = true ∧
      toReal b - toReal a ≤ toReal w := by
  have hw := (refineLoop_width F w budget [⟨lo, hi, F (.range lo hi)⟩] []
    (fun p hp => by simp at hp)).1
  have hpw : widthOk w p.enc = true := by
    unfold refine at h
    cases hr : refineLoop F w budget [⟨lo, hi, F (.range lo hi)⟩] [] with
    | mk d' rest =>
      cases rest with
      | mk pd' k =>
        rw [hr] at h hw
        cases pd' with
        | nil =>
          simp only [Refined.met.injEq] at h
          subst h
          exact hw p hp
        | cons y ys => simp at h
  cases he : p.enc with
  | empty => exact Or.inl rfl
  | range a b =>
    rw [he] at hpw
    obtain ⟨ha, hb, -, hab⟩ := widthOk_spec hpw
    exact Or.inr ⟨a, b, rfl, ha, hb, hab⟩

/-- **`unmet` reports a used-up budget**: if refinement reports `unmet`, pieces not yet examined
remain (they may already meet the width) and the worklist examined all `budget` pieces it was allowed. -/
theorem refine_unmet_budget {F : Ival → Ival} {lo hi w : BitVec 32} {budget : ℕ}
    {d pd : List Piece} (h : refine F lo hi w budget = .unmet d pd) :
    pd ≠ [] ∧ (refineLoop F w budget [⟨lo, hi, F (.range lo hi)⟩] []).2.2 = 0 := by
  have hb := (refineLoop_width F w budget [⟨lo, hi, F (.range lo hi)⟩] []
    (fun p hp => by simp at hp)).2
  unfold refine at h
  cases hr : refineLoop F w budget [⟨lo, hi, F (.range lo hi)⟩] [] with
  | mk d' rest =>
    cases rest with
    | mk pd' k =>
      rw [hr] at h hb
      cases pd' with
      | nil => simp at h
      | cons y ys =>
        simp only [Refined.unmet.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨by simp, hb (by simp)⟩

/-! ## The two example functions -/

theorem toReal_one : toReal one = 1 := by
  have : signedUnits one = 2 ^ 149 := by decide +kernel
  unfold toReal; rw [this]; norm_num

theorem mem_one : Mem 1 (.range one one) := by
  have hf : isFinite one = true := by decide +kernel
  exact ⟨Or.inr ⟨hf, by rw [toReal_one]⟩, Or.inr ⟨hf, by rw [toReal_one]⟩⟩

/-- `quad` is an inclusion function of `x · (1 - x)`. -/
theorem quad_incl : Incl (fun x => x * (1 - x)) quad :=
  fun _ _ hx => mul_sound hx (sub_sound mem_one hx)

/-- `runge` is an inclusion function of `1 / (1 + x²)`. -/
theorem runge_incl : Incl (fun x => 1 / (1 + x * x)) runge := fun x _ hx =>
  memD_hull (div_sound mem_one (add_sound mem_one (mul_sound hx hx))
    (by nlinarith [mul_self_nonneg x]))

end RuntimeInterval
