import ContractShrinking.Kernel

/-!
# Fixed examples and negative controls

Every statement here is about fixed inputs and is decided by the kernel.

* `shrinkInput_11_5`, `shrinkInput_deadbeff`: two shrinks of the instance, with their
  reports.
* `local_not_global`: the result `(2, 2)` of the first is locally minimal and is not the
  smallest counterexample: `(1, 1)` is one and is smaller in the measure. The second ends at
  `(29186941, 1)`, further from it (`deadbeff_not_global`).
* `fuel_exhausted`: with a fuel of `2` the search stops after two steps at a counterexample
  that still has an accepted candidate, and the report says so.
* `failsOnly_leaves_domain`: a shrinker that accepts a candidate by the violation alone
  returns `(0, 0)`, which is outside the precondition.
* `preOnly_loses_violation`: a shrinker that accepts a candidate by the precondition alone
  returns `(0, 1)`, on which the mutant satisfies the postcondition.
* `fading_not_persisting`: under an oracle whose failures stop after three runs, the rule of
  three agreeing runs reports a shrunk input, and the fourth run of it does not fail.
* `alternating_flaky`, `alternating_one_run`: an input whose runs alternate is `flaky` with
  two runs and is taken for a reproduced failure with one.
* `parity_rejects_flaky_candidate`: under an oracle whose runs disagree on some inputs only,
  a candidate whose runs disagree is not accepted, and the search goes elsewhere.
* `predecessor_first`, `shrink_exact_6_5`, `noPredecessor_stuck`: in the second problem
  (`exactProblem`) the predecessor `w - 1` is the first accepted candidate of `(6, 5)`, and
  without that candidate the shrink of `(6, 5)` makes no step.
-/

namespace ContractShrinking

/-! ## Two shrinks of the instance -/

theorem search_11_5 :
    problem.search (size (11, 5)) (11, 5) 0 = ((2, 2), 3, .localMinimum) := by decide +kernel

/-- `(11, 5)` shrinks to `(2, 2)` in three steps. -/
theorem shrinkInput_11_5 (id : Identity) :
    shrinkInput id (11, 5) = .shrunk ⟨(11, 5), (2, 2), 3, .localMinimum, 1, id⟩ := by
  rw [shrinkInput, problem.shrink_eq _ id _ (by decide +kernel) (by decide +kernel), search_11_5]
  rfl

theorem search_deadbeff :
    problem.search (size (0xDEADBEFF, 0xFF)) (0xDEADBEFF, 0xFF) 0 =
      ((29186941, 1), 14, .localMinimum) := by decide +kernel

/-- `(0xDEADBEFF, 0xFF)` shrinks to `(29186941, 1)` in fourteen steps. -/
theorem shrinkInput_deadbeff (id : Identity) :
    shrinkInput id (0xDEADBEFF, 0xFF) =
      .shrunk ⟨(0xDEADBEFF, 0xFF), (29186941, 1), 14, .localMinimum, 1, id⟩ := by
  rw [shrinkInput, problem.shrink_eq _ id _ (by decide +kernel) (by decide +kernel),
    search_deadbeff]
  rfl

/-! ## Local minimality is not global minimality -/

/-- The result `(2, 2)` of the shrink of `(11, 5)` has no accepted candidate, and yet
`(1, 1)` satisfies the precondition, makes the mutant violate the postcondition, and is
strictly smaller in the measure. -/
theorem local_not_global :
    (∀ c ∈ shrinkPair (2, 2), ¬ (spec.pre c ∧ ¬ spec.post c (mutant c))) ∧
      (spec.pre (1, 1) ∧ ¬ spec.post (1, 1) (mutant (1, 1))) ∧
      size ((1, 1) : Input) < size ((2, 2) : Input) := by decide +kernel

/-- The same for the result `(29186941, 1)` of the shrink of `(0xDEADBEFF, 0xFF)`. -/
theorem deadbeff_not_global :
    (∀ c ∈ shrinkPair (29186941, 1), ¬ (spec.pre c ∧ ¬ spec.post c (mutant c))) ∧
      size ((1, 1) : Input) < size ((29186941, 1) : Input) := by decide +kernel

/-! ## Bounded search -/

theorem search_fuel_2 : problem.search 2 (11, 5) 0 = ((5, 2), 2, .fuelExhausted) := by
  decide +kernel

/-- With a fuel of `2`, the shrink of `(11, 5)` stops at `(5, 2)` and reports that the fuel
was used up; `(5, 2)` is a counterexample (`Problem.shrink_sound`) with an accepted
candidate, `(2, 2)`. -/
theorem fuel_exhausted (id : Identity) :
    problem.shrink 2 id (11, 5) = .shrunk ⟨(11, 5), (5, 2), 2, .fuelExhausted, 1, id⟩ ∧
      problem.step (5, 2) = some (2, 2) := by
  refine ⟨?_, by decide +kernel⟩
  rw [problem.shrink_eq _ id _ (by decide +kernel) (by decide +kernel), search_fuel_2]
  rfl

/-! ## Negative controls: shrinkers that check one condition only -/

/-- Accepts a candidate by the violation alone. -/
def failsOnly : Problem Input := { problem with pre := fun _ => true }

/-- Accepts a candidate by the precondition alone. -/
def preOnly : Problem Input := { problem with fails := fun _ => true }

theorem search_failsOnly :
    failsOnly.search (size (11, 5)) (11, 5) 0 = ((0, 0), 3, .localMinimum) := by decide +kernel

/-- The shrinker that does not check the precondition leaves the valid domain: from
`(11, 5)` it returns `(0, 0)`, which violates the postcondition as every input with the
bound `0` does (`post_bound_zero`) and does not satisfy the precondition. -/
theorem failsOnly_leaves_domain (id : Identity) :
    failsOnly.shrink (size (11, 5)) id (11, 5) =
        .shrunk ⟨(11, 5), (0, 0), 3, .localMinimum, 1, id⟩ ∧
      ¬ spec.pre (0, 0) := by
  refine ⟨?_, by decide⟩
  rw [failsOnly.shrink_eq _ id _ rfl (by decide +kernel), search_failsOnly]
  rfl

theorem search_preOnly :
    preOnly.search (size (11, 5)) (11, 5) 0 = ((0, 1), 3, .localMinimum) := by decide +kernel

/-- The shrinker that does not check the violation loses it: from `(11, 5)` it returns
`(0, 1)`, on which the mutant satisfies the postcondition. -/
theorem preOnly_loses_violation (id : Identity) :
    preOnly.shrink (size (11, 5)) id (11, 5) =
        .shrunk ⟨(11, 5), (0, 1), 3, .localMinimum, 1, id⟩ ∧
      spec.post (0, 1) (mutant (0, 1)) := by
  refine ⟨?_, by decide +kernel⟩
  rw [preOnly.shrink_eq _ id _ (by decide +kernel) rfl, search_preOnly]
  rfl

/-! ## Oracles that differ between runs -/

/-- An oracle whose failures stop: the failure of the mutant is observed in the runs `0`,
`1` and `2` and in no later run. -/
def fadingOracle (x : Input) (i : Nat) : Bool := problem.fails x && decide (i < 3)

/-- An oracle whose runs alternate: the failure of the mutant is observed in the runs with
an even index. -/
def alternatingOracle (x : Input) (i : Nat) : Bool := problem.fails x && i % 2 == 0

theorem search_fading :
    (Problem.ofRuns problem.pre fadingOracle 3 shrinkPair).search (size (11, 5)) (11, 5) 0 =
      ((2, 2), 3, .localMinimum) := by decide +kernel

/-- No guarantee that an observed violation persists: with three agreeing runs, the shrink
of `(11, 5)` under `fadingOracle` reports `(2, 2)`, and the next run of `(2, 2)` does not
fail. -/
theorem fading_not_persisting (id : Identity) :
    shrinkRuns problem.pre fadingOracle 3 shrinkPair (size (11, 5)) id (11, 5) =
        .shrunk ⟨(11, 5), (2, 2), 3, .localMinimum, 3, id⟩ ∧
      fadingOracle (2, 2) 3 = false := by
  refine ⟨?_, by decide +kernel⟩
  rw [shrinkRuns_reproduced _ _ _ _ _ id _ (by decide +kernel) (by decide +kernel),
    search_fading]

/-- With two runs, `(11, 5)` under `alternatingOracle` is `flaky`: it is returned and not
shrunk, whatever the fuel. -/
theorem alternating_flaky (fuel : Nat) (id : Identity) :
    shrinkRuns problem.pre alternatingOracle 2 shrinkPair fuel id (11, 5) = .flaky (11, 5) :=
  (shrinkRuns_flaky_iff _ _ _ _ _ _ _ _).mpr ⟨rfl, by decide +kernel, by decide +kernel⟩

theorem search_alternating_one :
    (Problem.ofRuns problem.pre alternatingOracle 1 shrinkPair).search (size (11, 5)) (11, 5) 0 =
      ((2, 2), 3, .localMinimum) := by decide +kernel

/-- One run cannot tell: with one run the same input under the same oracle is taken for a
reproduced failure and shrunk, and the next run of the result does not fail. -/
theorem alternating_one_run (id : Identity) :
    shrinkRuns problem.pre alternatingOracle 1 shrinkPair (size (11, 5)) id (11, 5) =
        .shrunk ⟨(11, 5), (2, 2), 3, .localMinimum, 1, id⟩ ∧
      alternatingOracle (2, 2) 1 = false := by
  refine ⟨?_, by decide +kernel⟩
  rw [shrinkRuns_reproduced _ _ _ _ _ id _ (by decide +kernel) (by decide +kernel),
    search_alternating_one]

/-- An oracle whose disagreement depends on the input: the failure of the mutant is observed
in every run when the candidate `r` is odd, and in run `0` only when it is even. -/
def parityOracle (x : Input) (i : Nat) : Bool :=
  problem.fails x && (i == 0 || x.1.toNat % 2 == 1)

theorem search_parity :
    (Problem.ofRuns problem.pre parityOracle 2 shrinkPair).search (size (11, 5)) (11, 5) 0 =
      ((5, 1), 3, .localMinimum) := by decide +kernel

/-- A candidate whose runs disagree is rejected: with two runs under `parityOracle`, the
shrink of `(11, 5)` reports `(5, 1)`. On its way it is at `(5, 2)`, whose first candidate
that the predicate accepts is `(2, 2)`; the two runs of `(2, 2)` disagree, so it is not
taken. -/
theorem parity_rejects_flaky_candidate (id : Identity) :
    shrinkRuns problem.pre parityOracle 2 shrinkPair (size (11, 5)) id (11, 5) =
        .shrunk ⟨(11, 5), (5, 1), 3, .localMinimum, 2, id⟩ ∧
      problem.step (5, 2) = some (2, 2) ∧ verdict parityOracle 2 (2, 2) = .flaky := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  rw [shrinkRuns_reproduced _ _ _ _ _ id _ (by decide +kernel) (by decide +kernel),
    search_parity]

/-! ## The predecessor candidate -/

/-- In the second problem the predecessor is decisive: the candidates of `(6, 5)` are, in
order, `(0, 5)`, `(3, 5)`, `(5, 5)` and three with a smaller bound, and the first accepted
one is `(5, 5)`, the predecessor of the candidate `6`. -/
theorem predecessor_first :
    shrinkPair (6, 5) = [(0, 5), (3, 5), (5, 5), (6, 0), (6, 2), (6, 4)] ∧
      exactProblem.step (6, 5) = some (5, 5) := by decide +kernel

theorem search_exact :
    exactProblem.search (size (6, 5)) (6, 5) 0 = ((2, 2), 3, .localMinimum) := by decide +kernel

/-- In the second problem `(6, 5)` shrinks to `(2, 2)` in three steps. -/
theorem shrink_exact_6_5 (id : Identity) :
    exactProblem.shrink (size (6, 5)) id (6, 5) =
      .shrunk ⟨(6, 5), (2, 2), 3, .localMinimum, 1, id⟩ := by
  rw [exactProblem.shrink_eq _ id _ (by decide +kernel) (by decide +kernel), search_exact]
  rfl

/-- The candidates of a pair without the predecessor of a word: `0` and half of it. -/
def shrinkPairNoPredecessor (x : Input) : List Input :=
  let word (w : BitVec 32) : List (BitVec 32) :=
    ([0, w >>> 1] : List (BitVec 32)).filter (fun c => decide (c < w))
  (word x.1).map (fun c => (c, x.2)) ++ (word x.2).map (fun c => (x.1, c))

/-- The second problem with the candidates that lack the predecessor. -/
def exactNoPredecessor : Problem Input := { exactProblem with shrinks := shrinkPairNoPredecessor }

theorem search_exactNoPredecessor :
    exactNoPredecessor.search (size (6, 5)) (6, 5) 0 = ((6, 5), 0, .localMinimum) := by
  decide +kernel

/-- Negative control: without the predecessor candidate, the shrink of `(6, 5)` in the
second problem makes no step. -/
theorem noPredecessor_stuck (id : Identity) :
    exactNoPredecessor.shrink (size (6, 5)) id (6, 5) =
      .shrunk ⟨(6, 5), (6, 5), 0, .localMinimum, 1, id⟩ := by
  rw [exactNoPredecessor.shrink_eq _ id _ (by decide +kernel) (by decide +kernel),
    search_exactNoPredecessor]
  rfl

end ContractShrinking
