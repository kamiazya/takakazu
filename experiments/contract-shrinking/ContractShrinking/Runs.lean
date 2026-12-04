import ContractShrinking.Shrink

/-!
# Outcomes that differ between runs

A subject that is run, not evaluated, need not give the same verdict twice: a race, an
uninitialised value, a timeout. The model here is an oracle `α → Nat → Bool`: whether the
failure is observed on an input in the run with a given index. It is a model of what was
observed in the runs `0, …, k - 1` of each input, written here; it says nothing about why
runs differ and gives no probability to a verdict.

* `verdict oracle k x`: `reproduced` when `k ≠ 0` and all of the runs `0, …, k - 1` fail,
  `notReproduced` when none does (in particular when `k = 0`: no run, no observation), and
  `flaky` when they disagree.
* `Problem.ofRuns`: the problem whose failure predicate is "the verdict is `reproduced`".
  A candidate whose runs disagree is rejected like one that never fails.
* `shrinkRuns`: the outcome for a reported input. An input whose runs disagree is returned
  as `Outcome.flaky` and is not shrunk.

With an oracle that does not depend on the run, `shrinkRuns` with any `k ≠ 0` is the
shrinker of `ContractShrinking.Shrink` (`shrinkRuns_deterministic`). In general a report
states `k` observed failures of the original and of the shrunk input in the runs below `k`
(`shrinkRuns_sound`) and nothing about a later run: `ContractShrinking.Controls` has an
oracle for which the run with index `k` of the shrunk input does not fail.

Lean core only.
-/

namespace ContractShrinking

/-- What `k` runs of one input showed. -/
inductive Verdict where
  /-- At least one run was made, and every run failed. -/
  | reproduced
  /-- Some run failed and some run did not. -/
  | flaky
  /-- No run failed. -/
  | notReproduced
deriving DecidableEq, Repr

variable {α : Type}

/-- The verdict of the runs `0, …, k - 1` of `x`. -/
def verdict (oracle : α → Nat → Bool) (k : Nat) (x : α) : Verdict :=
  if k = 0 then .notReproduced
  else if (List.range k).all (oracle x) then .reproduced
  else if (List.range k).any (oracle x) then .flaky
  else .notReproduced

/-- `reproduced` exactly when at least one run was made and every run failed. -/
theorem verdict_reproduced_iff (oracle : α → Nat → Bool) (k : Nat) (x : α) :
    verdict oracle k x = .reproduced ↔ k ≠ 0 ∧ ∀ i, i < k → oracle x i = true := by
  unfold verdict
  by_cases hk : k = 0
  · simp [hk]
  · by_cases hall : (List.range k).all (oracle x) = true
    · rw [if_neg hk, if_pos hall]
      exact ⟨fun _ => ⟨hk, by simpa using hall⟩, fun _ => rfl⟩
    · rw [if_neg hk, if_neg hall]
      have : ¬ ∀ i, i < k → oracle x i = true := by simpa using hall
      constructor
      · intro h; split at h <;> cases h
      · intro h; exact absurd h.2 this

/-- `flaky` exactly when some run failed and some run did not. -/
theorem verdict_flaky_iff (oracle : α → Nat → Bool) (k : Nat) (x : α) :
    verdict oracle k x = .flaky ↔
      (∃ i, i < k ∧ oracle x i = true) ∧ ∃ j, j < k ∧ oracle x j = false := by
  unfold verdict
  by_cases hk : k = 0
  · simp [hk]
  · by_cases hall : (List.range k).all (oracle x) = true
    · rw [if_neg hk, if_pos hall]
      have h' : ∀ i, i < k → oracle x i = true := by simpa using hall
      constructor
      · intro h; cases h
      · rintro ⟨_, j, hj, hf⟩
        rw [h' j hj] at hf
        cases hf
    · rw [if_neg hk, if_neg hall]
      have hsome : ∃ j, j < k ∧ oracle x j = false := by simpa using hall
      by_cases hany : (List.range k).any (oracle x) = true
      · rw [if_pos hany]
        have : ∃ i, i < k ∧ oracle x i = true := by simpa using hany
        exact ⟨fun _ => ⟨this, hsome⟩, fun _ => rfl⟩
      · rw [if_neg hany]
        have : ¬ ∃ i, i < k ∧ oracle x i = true := by simpa using hany
        exact ⟨fun h => (nomatch h), fun h => absurd h.1 this⟩

/-- With an oracle that does not depend on the run and at least one run, the verdict is
the oracle's: never `flaky`. -/
theorem verdict_deterministic (d : α → Bool) (k : Nat) (hk : k ≠ 0) (x : α) :
    verdict (fun x _ => d x) k x = if d x then .reproduced else .notReproduced := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  cases hd : d x <;> simp [verdict, hd, List.range_succ]

/-- The problem that accepts on `k` agreeing runs: its failure predicate is "the verdict of
the runs `0, …, k - 1` is `reproduced`". -/
def Problem.ofRuns (pre : α → Bool) (oracle : α → Nat → Bool) (k : Nat)
    (shrinks : α → List α) : Problem α where
  pre := pre
  fails x := verdict oracle k x == .reproduced
  shrinks := shrinks
  runs := k

/-- Shrink a reported input under an oracle that may differ between runs, with `k` runs
for each verdict. An input whose runs disagree is returned as `flaky`, not shrunk. -/
def shrinkRuns (pre : α → Bool) (oracle : α → Nat → Bool) (k : Nat) (shrinks : α → List α)
    (fuel : Nat) (id : Identity) (x : α) : Outcome α :=
  if pre x then
    match verdict oracle k x with
    | .flaky => .flaky x
    | _ => (Problem.ofRuns pre oracle k shrinks).shrink fuel id x
  else .outsideDomain x

/-- Under an oracle that does not depend on the run, the rule of `k` agreeing runs, for any
`k ≠ 0`, is the shrinker of the predicate: the same outcome, with `k` recorded as the
number of runs. -/
theorem shrinkRuns_deterministic (pre d : α → Bool) (k : Nat) (hk : k ≠ 0)
    (shrinks : α → List α) (fuel : Nat) (id : Identity) (x : α) :
    shrinkRuns pre (fun x _ => d x) k shrinks fuel id x =
      ({ pre := pre, fails := d, shrinks := shrinks, runs := k } : Problem α).shrink fuel id x := by
  have hp : Problem.ofRuns pre (fun x _ => d x) k shrinks =
      { pre := pre, fails := d, shrinks := shrinks, runs := k } := by
    unfold Problem.ofRuns
    congr 1
    funext y
    rw [verdict_deterministic d k hk y]
    cases d y <;> rfl
  unfold shrinkRuns
  rw [hp, verdict_deterministic d k hk x]
  cases hpre : pre x <;> cases hd : d x <;> simp [Problem.shrink, hpre, hd]

/-- On an input in the precondition whose `k` runs all fail, the outcome is the report of
the search of `Problem.ofRuns`: such an input is never dropped. -/
theorem shrinkRuns_reproduced (pre : α → Bool) (oracle : α → Nat → Bool) (k : Nat)
    (shrinks : α → List α) (fuel : Nat) (id : Identity) (x : α) (hpre : pre x = true)
    (hv : verdict oracle k x = .reproduced) :
    shrinkRuns pre oracle k shrinks fuel id x =
      .shrunk ⟨x, ((Problem.ofRuns pre oracle k shrinks).search fuel x 0).1,
        ((Problem.ofRuns pre oracle k shrinks).search fuel x 0).2.1,
        ((Problem.ofRuns pre oracle k shrinks).search fuel x 0).2.2, k, id⟩ := by
  unfold shrinkRuns
  rw [if_pos hpre, hv]
  exact Problem.shrink_eq _ fuel id x hpre (by simp [Problem.ofRuns, hv])

/-- Without a run nothing is observed: with `k = 0` an input in the precondition is not
reproduced, whatever the oracle. -/
theorem shrinkRuns_zero (pre : α → Bool) (oracle : α → Nat → Bool) (shrinks : α → List α)
    (fuel : Nat) (id : Identity) (x : α) (hpre : pre x = true) :
    shrinkRuns pre oracle 0 shrinks fuel id x = .notReproduced x := by
  have hv : verdict oracle 0 x = .notReproduced := rfl
  unfold shrinkRuns
  rw [if_pos hpre, hv]
  exact Problem.shrink_notReproduced _ fuel id x hpre (by simp [Problem.ofRuns, hv])

/-- What a report under `k` runs states: the original input unchanged, a shrunk input that
satisfies the precondition, and, for the original and for the shrunk input, a failure in
each of the runs `0, …, k - 1`, of which there is at least one. Nothing about the runs
from `k` on. -/
theorem shrinkRuns_sound {pre : α → Bool} {oracle : α → Nat → Bool} {k : Nat}
    {shrinks : α → List α} {fuel : Nat} {id : Identity} {x : α} {r : Report α}
    (h : shrinkRuns pre oracle k shrinks fuel id x = .shrunk r) :
    r.original = x ∧ r.identity = id ∧ r.runs = k ∧ k ≠ 0 ∧ pre r.shrunk = true ∧
      (∀ i, i < k → oracle r.original i = true) ∧ ∀ i, i < k → oracle r.shrunk i = true := by
  have h' : (Problem.ofRuns pre oracle k shrinks).shrink fuel id x = .shrunk r := by
    unfold shrinkRuns at h
    split at h
    · split at h
      · cases h
      · exact h
    · cases h
  have hs := (Problem.ofRuns pre oracle k shrinks).shrink_sound h'
  have ho := (verdict_reproduced_iff oracle k r.original).mp (by simpa [Problem.ofRuns] using hs.2.2.2.2.1)
  have hr := (verdict_reproduced_iff oracle k r.shrunk).mp (by simpa [Problem.ofRuns] using hs.2.2.2.2.2.2.1)
  exact ⟨hs.1, hs.2.1, hs.2.2.1, ho.1, hs.2.2.2.2.2.1, ho.2, hr.2⟩

/-- The outcome is `flaky` exactly for an input in the precondition whose runs disagree,
and it is that input. -/
theorem shrinkRuns_flaky_iff (pre : α → Bool) (oracle : α → Nat → Bool) (k : Nat)
    (shrinks : α → List α) (fuel : Nat) (id : Identity) (x y : α) :
    shrinkRuns pre oracle k shrinks fuel id x = .flaky y ↔
      y = x ∧ pre x = true ∧ verdict oracle k x = .flaky := by
  unfold shrinkRuns
  cases hpre : pre x with
  | false => simp
  | true =>
    cases hv : verdict oracle k x with
    | flaky => simp [eq_comm]
    | reproduced =>
      simp only [if_true]
      exact ⟨fun h => absurd h (Problem.shrink_ne_flaky _ _ _ _ _), fun h => by simp at h⟩
    | notReproduced =>
      simp only [if_true]
      exact ⟨fun h => absurd h (Problem.shrink_ne_flaky _ _ _ _ _), fun h => by simp at h⟩

end ContractShrinking
