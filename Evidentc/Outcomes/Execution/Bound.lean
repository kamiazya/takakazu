import Evidentc.Outcomes.Execution.Analysis

/-!
# The fuel bound, apart from safety

`boundedL ss` rejects the unbounded `whileLoop` anywhere in the statements (also in code that
the safety analysis finds unreachable), and `costL ss` is a static count of the steps: one per
statement, the larger branch of an `if`, and `m` times the body (plus one) for a loop or a budget
loop of at most `m` iterations. `exec_bound`: with fuel at least `costL ss + 1`, statements
without `whileLoop` never exhaust the fuel, under every policy, whether or not they are safe.

`Program.accepts pre p` is the conjunction of the two analyses (safety under `pre`, and the
bound); `accepts_returns` is what the two give together: from an input that meets `pre`, every
policy and every fuel at least `Program.bound p` return the same outcome.
-/

namespace Evidentc.Outcomes.Execution

open Evidentc Evidentc.Outcomes

mutual
def costSt : St → Nat
  | .cond _ _ _ th el => 1 + max (costL th) (costL el)
  | .loop _ _ m body => 1 + m * (costL body + 1)
  | .budget _ _ _ m _ body => 1 + m * (costL body + 1)
  | .set _ _ | .store _ _ _ | .fail _ _ | .abort | .whileLoop _ _ _ _ => 1

def costL : List St → Nat
  | [] => 0
  | s :: ss => costSt s + costL ss
end

mutual
/-- No `whileLoop`. -/
def boundedSt : St → Bool
  | .whileLoop _ _ _ _ => false
  | .cond _ _ _ th el => boundedL th && boundedL el
  | .loop _ _ _ body => boundedL body
  | .budget _ _ _ _ _ body => boundedL body
  | .set _ _ | .store _ _ _ | .fail _ _ | .abort => true

def boundedL : List St → Bool
  | [] => true
  | s :: ss => boundedSt s && boundedL ss
end

theorem costL_append (l₁ l₂ : List St) : costL (l₁ ++ l₂) = costL l₁ + costL l₂ := by
  induction l₁ with
  | nil => simp [costL]
  | cons s l ih => simp only [List.cons_append, costL, ih]; omega

theorem boundedL_append (l₁ l₂ : List St) :
    boundedL (l₁ ++ l₂) = (boundedL l₁ && boundedL l₂) := by
  induction l₁ with
  | nil => simp [boundedL]
  | cons s l ih => simp only [List.cons_append, boundedL, ih, Bool.and_assoc]

theorem Next.of_go {α : Type} {e : Except Abn α} {k : α → Next} {st : State} {l : List St}
    (h : Next.of e k = .go st l) : ∃ v, e = .ok v ∧ k v = .go st l := by
  cases e with
  | error a => simp [Next.of] at h
  | ok v => exact ⟨v, rfl, h⟩

theorem Next.of_done {α : Type} {e : Except Abn α} {k : α → Next} {r : Res Flow}
    (h : Next.of e k = .done r) : (∃ a, r = .abn a) ∨ ∃ v, k v = .done r := by
  cases e with
  | error a => simp only [Next.of, Next.done.injEq] at h; exact Or.inl ⟨a, h.symm⟩
  | ok v => exact Or.inr ⟨v, h⟩

/-- A step never ends with `fuel`. -/
theorem step_done_ne_fuel (p : Policy) (st : State) (s : St) (ss : List St) {r : Res Flow}
    (h : step p st s ss = .done r) : r ≠ .fuel := by
  cases s with
  | set x e =>
    rcases Next.of_done h with ⟨a, rfl⟩ | ⟨v, hv⟩
    · simp
    · cases hv
  | store arr i e =>
    rcases Next.of_done h with ⟨a, rfl⟩ | ⟨k, hk⟩
    · simp
    · rcases Next.of_done hk with ⟨a, rfl⟩ | ⟨v, hv⟩
      · simp
      · cases hl : look st.arrs arr with
        | none => simp only [hl, Next.done.injEq] at hv; subst hv; simp
        | some a =>
          cases hs : Oob.store p.oob a k v with
          | none => simp only [hl, hs, Next.done.injEq] at hv; subst hv; simp
          | some _ => simp [hl, hs] at hv
  | cond op a b th el =>
    rcases Next.of_done h with ⟨a, rfl⟩ | ⟨x, hx⟩
    · simp
    · rcases Next.of_done hx with ⟨a, rfl⟩ | ⟨y, hy⟩
      · simp
      · cases hy
  | fail n ps =>
    rcases Next.of_done h with ⟨a, rfl⟩ | ⟨v, hv⟩
    · simp
    · simp only [Next.done.injEq] at hv; subst hv; simp
  | abort => simp only [step, Next.done.injEq] at h; subst h; simp
  | loop i k m body => cases m <;> cases h
  | budget op a b m n body =>
    rcases Next.of_done h with ⟨a, rfl⟩ | ⟨x, hx⟩
    · simp
    · rcases Next.of_done hx with ⟨a, rfl⟩ | ⟨y, hy⟩
      · simp
      · revert hy
        split
        · cases m with
          | zero => intro hy; simp only [Next.done.injEq] at hy; subst hy; simp
          | succ m => intro hy; cases hy
        · intro hy; cases hy
  | whileLoop op a b body =>
    rcases Next.of_done h with ⟨a, rfl⟩ | ⟨x, hx⟩
    · simp
    · rcases Next.of_done hx with ⟨a, rfl⟩ | ⟨y, hy⟩
      · simp
      · revert hy; split <;> intro hy <;> cases hy

/-- A step of a bounded statement continues with bounded statements of smaller cost. -/
theorem step_go_cost (p : Policy) (st : State) (s : St) (ss : List St) {st' : State}
    {l : List St} (hb : boundedSt s = true) (hss : boundedL ss = true)
    (h : step p st s ss = .go st' l) : boundedL l = true ∧ costL l + 1 ≤ costSt s + costL ss := by
  cases s with
  | set x e =>
    obtain ⟨v, _, hv⟩ := Next.of_go h
    simp only [Next.go.injEq] at hv
    obtain ⟨_, rfl⟩ := hv
    exact ⟨hss, by simp [costSt]; omega⟩
  | store arr i e =>
    obtain ⟨k, _, hk⟩ := Next.of_go h
    obtain ⟨v, _, hv⟩ := Next.of_go hk
    cases hl : look st.arrs arr with
    | none => simp [hl] at hv
    | some a =>
      cases hs : Oob.store p.oob a k v with
      | none => simp [hl, hs] at hv
      | some _ =>
        simp only [hl, hs, Next.go.injEq] at hv
        obtain ⟨_, rfl⟩ := hv
        exact ⟨hss, by simp [costSt]; omega⟩
  | cond op a b th el =>
    obtain ⟨x, _, hx⟩ := Next.of_go h
    obtain ⟨y, _, hy⟩ := Next.of_go hx
    simp only [Next.go.injEq] at hy
    obtain ⟨_, rfl⟩ := hy
    simp only [boundedSt, Bool.and_eq_true] at hb
    rw [boundedL_append, costL_append]
    split
    · simp only [hb.1, hss, Bool.and_self, costSt, true_and]
      have := Nat.le_max_left (costL th) (costL el)
      omega
    · simp only [hb.2, hss, Bool.and_self, costSt, true_and]
      have := Nat.le_max_right (costL th) (costL el)
      omega
  | fail n ps =>
    obtain ⟨vs, _, hv⟩ := Next.of_go h
    cases hv
  | abort => cases h
  | loop i k m body =>
    cases m with
    | zero =>
      simp only [step, Next.go.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨hss, by simp [costSt]; omega⟩
    | succ m =>
      simp only [step, Next.go.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp only [boundedSt] at hb
      rw [boundedL_append, costL_append]
      simp only [boundedL, boundedSt, hb, hss, Bool.and_self, costL, costSt, true_and,
        Nat.succ_mul]
      omega
  | budget op a b m n body =>
    obtain ⟨x, _, hx⟩ := Next.of_go h
    obtain ⟨y, _, hy⟩ := Next.of_go hx
    revert hy
    simp only [boundedSt] at hb
    split
    · cases m with
      | zero => intro hy; cases hy
      | succ m =>
        intro hy
        simp only [Next.go.injEq] at hy
        obtain ⟨_, rfl⟩ := hy
        rw [boundedL_append, costL_append]
        simp only [boundedL, boundedSt, hb, hss, Bool.and_self, costL, costSt, true_and,
          Nat.succ_mul]
        omega
    · intro hy
      simp only [Next.go.injEq] at hy
      obtain ⟨_, rfl⟩ := hy
      exact ⟨hss, by simp [costSt]; omega⟩
  | whileLoop op a b body => simp [boundedSt] at hb

/-- Statements without `whileLoop`, with fuel at least their cost plus one, do not exhaust the
fuel, under every policy. -/
theorem exec_bound (p : Policy) :
    ∀ (n : Nat) (st : State) (ss : List St), boundedL ss = true → costL ss + 1 ≤ n →
      exec p n st ss ≠ .fuel
  | 0, _, _, _, hn => by omega
  | _ + 1, _, [], _, _ => by simp [exec]
  | n + 1, st, s :: ss, hb, hn => by
    simp only [boundedL, Bool.and_eq_true] at hb
    simp only [exec]
    cases hs : step p st s ss with
    | done r => exact step_done_ne_fuel p st s ss hs
    | go st' l =>
      obtain ⟨hl, hc⟩ := step_go_cost p st s ss hb.1 hb.2 hs
      simp only [costL] at hn
      exact exec_bound p n st' l hl (by omega)

/-! ## Programs -/

/-- The static fuel bound of a program. -/
def Program.bound (p : Program) : Nat := costL p.body + 1

/-- Both analyses: safety under the host precondition `pre`, and the fuel bound. -/
def Program.accepts (pre : List Fact) (p : Program) : Bool := p.safeUnder pre && boundedL p.body

theorem run_bound {p : Program} (h : boundedL p.body = true) (pol : Policy) (inp : Input) {n : Nat}
    (hn : p.bound ≤ n) : p.run pol n inp ≠ .fuel :=
  (run_ne_fuel_iff pol n p inp).2 (exec_bound pol n _ _ h hn)

/-- The bound holds for every input, safe or not. -/
theorem fuelBound_of_bounded {p : Program} (h : boundedL p.body = true) (pre : Input → Prop) :
    FuelBound p pre p.bound :=
  fun inp _ _ hn => run_bound h Policy.strict inp hn

/-- An accepted program, from an input that meets the host precondition, returns one outcome,
the same for every policy and every fuel at least its bound. -/
theorem accepts_returns {pre : List Fact} {p : Program} (h : p.accepts pre = true) (inp : Input)
    (hinv : Inv pre (p.init inp)) :
    ∃ o, ∀ pol n, p.bound ≤ n → p.run pol n inp = .ok o := by
  simp only [Program.accepts, Bool.and_eq_true] at h
  exact returns_of_safe (run_safe h.1) (fuelBound_of_bounded h.2 _) inp hinv

end Evidentc.Outcomes.Execution
