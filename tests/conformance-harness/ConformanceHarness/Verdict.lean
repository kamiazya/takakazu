import ConformanceHarness.Contract

/-!
# Outcomes and verdicts

Each case of a run ends in one of five outcomes:

* `unavailable`: the target cannot run on this machine (no device, no driver);
* `unsupported`: the target does not have the capability that the case's operation needs;
* `skipped`: the case was not executed (left out by a selection, or no observation was made);
* `failed`: the case was executed and its contract rejected the observation;
* `passed`: the case was executed and its contract accepted the observation.

`classify` decides the outcome in that order. `verdict` decides a run from its results and
the operations that the specification requires: `fail` when a case failed, `pass` only when
every case passed or is unsupported for an operation that is not required, and every required
operation has a passed case; otherwise `incomplete`. So no run passes with zero applicable
cases, with a skipped or unavailable case, or with a required operation that nothing covered.

Neither function reads the observation of another target: agreement between targets is not
an input of a verdict.
-/

namespace ConformanceHarness

inductive Outcome where
  | passed
  | failed
  | unsupported
  | skipped
  | unavailable
  deriving DecidableEq, Repr

/-- The name of the outcome in the table and a record (`runner/harness.rs` uses the same names). -/
def Outcome.name : Outcome → String
  | .passed => "passed"
  | .failed => "failed"
  | .unsupported => "unsupported"
  | .skipped => "skipped"
  | .unavailable => "unavailable"

/-- The outcome of one case. `got` is `none` when the case was not executed. -/
def classify (available supported selected : Bool) (c : Contract) (want : Obs)
    (got : Option Obs) : Outcome :=
  if !available then .unavailable
  else if !supported then .unsupported
  else if !selected then .skipped
  else match got with
    | none => .skipped
    | some o => if c.accepts want o then .passed else .failed

/-- The result of one case: its operation and its outcome. -/
structure Result where
  op : String
  outcome : Outcome
  deriving DecidableEq, Repr

inductive Verdict where
  | pass
  | fail
  | incomplete
  deriving DecidableEq, Repr

/-- The name of the verdict in the table and a record (`runner/harness.rs` uses the same names). -/
def Verdict.name : Verdict → String
  | .pass => "pass"
  | .fail => "fail"
  | .incomplete => "incomplete"

/-- A result that a passing run may contain. -/
def Result.admissible (required : List String) (r : Result) : Bool :=
  r.outcome == .passed || (r.outcome == .unsupported && !required.contains r.op)

/-- The required operation has a passed case. -/
def covered (rs : List Result) (op : String) : Bool :=
  rs.any fun r => r.op == op && r.outcome == .passed

def verdict (required : List String) (rs : List Result) : Verdict :=
  if rs.any (fun r => r.outcome == .failed) then .fail
  else if !required.isEmpty && rs.all (Result.admissible required)
      && required.all (covered rs) then .pass
  else .incomplete

theorem classify_passed {available supported selected : Bool} {c : Contract} {want : Obs}
    {got : Option Obs} (h : classify available supported selected c want got = .passed) :
    available = true ∧ supported = true ∧ selected = true ∧
      ∃ o, got = some o ∧ c.accepts want o = true := by
  unfold classify at h
  cases available <;> cases supported <;> cases selected <;> simp at h
  cases got with
  | none => simp at h
  | some o =>
    simp only at h
    by_cases ha : c.accepts want o = true <;> simp_all

/-- A case that was not executed is never passed. -/
theorem classify_none {available supported selected : Bool} {c : Contract} {want : Obs} :
    classify available supported selected c want none ≠ .passed := by
  intro h
  obtain ⟨_, _, _, o, ho, _⟩ := classify_passed h
  cases ho

theorem verdict_pass_iff (required : List String) (rs : List Result) :
    verdict required rs = .pass ↔
      (rs.any (fun r => r.outcome == .failed)) = false ∧ required ≠ [] ∧
        (∀ r ∈ rs, r.admissible required = true) ∧ (∀ op ∈ required, covered rs op = true) := by
  unfold verdict
  by_cases hf : rs.any (fun r => r.outcome == .failed) = true
  · simp [hf]
  · have hf' : rs.any (fun r => r.outcome == .failed) = false := by simpa using hf
    rw [if_neg hf]
    split <;> rename_i hc <;>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true] at hc
    · exact ⟨fun _ => ⟨hf', hc.1.1, hc.1.2, hc.2⟩, fun _ => rfl⟩
    · refine ⟨fun h => (nomatch h), fun h => absurd ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩ hc⟩

/-- A passing run covers every required operation with a passed case. -/
theorem verdict_pass_covers {required : List String} {rs : List Result}
    (h : verdict required rs = .pass) :
    ∀ op ∈ required, ∃ r ∈ rs, r.op = op ∧ r.outcome = .passed := by
  intro op hop
  have := ((verdict_pass_iff required rs).mp h).2.2.2 op hop
  simp only [covered, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  exact this

/-- A passing run has at least one passed case: zero applicable cases never pass. -/
theorem verdict_pass_nonempty {required : List String} {rs : List Result}
    (h : verdict required rs = .pass) : ∃ r ∈ rs, r.outcome = .passed := by
  have hne := ((verdict_pass_iff required rs).mp h).2.1
  match required, hne with
  | op :: _, _ =>
    obtain ⟨r, hr, _, hp⟩ := verdict_pass_covers h op (List.mem_cons_self ..)
    exact ⟨r, hr, hp⟩

theorem verdict_nil (required : List String) : verdict required [] ≠ .pass := by
  intro h
  obtain ⟨_, hr, _⟩ := verdict_pass_nonempty h
  cases hr

/-- Every case of a passing run passed, or is unsupported for an operation that is not
required: none failed, none was skipped, none was unavailable. -/
theorem verdict_pass_outcomes {required : List String} {rs : List Result}
    (h : verdict required rs = .pass) :
    ∀ r ∈ rs, r.outcome = .passed ∨ (r.outcome = .unsupported ∧ r.op ∉ required) := by
  intro r hr
  have := ((verdict_pass_iff required rs).mp h).2.2.1 r hr
  simp only [Result.admissible, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
  exact this

theorem verdict_skipped {required : List String} {rs : List Result} {r : Result}
    (hr : r ∈ rs) (hs : r.outcome = .skipped ∨ r.outcome = .unavailable) :
    verdict required rs ≠ .pass := by
  intro h
  rcases verdict_pass_outcomes h r hr with hp | ⟨hu, _⟩ <;> rcases hs with hs | hs <;>
    simp_all

theorem verdict_failed {required : List String} {rs : List Result} {r : Result}
    (hr : r ∈ rs) (hf : r.outcome = .failed) : verdict required rs = .fail := by
  unfold verdict
  have : rs.any (fun r => r.outcome == .failed) = true :=
    List.any_eq_true.mpr ⟨r, hr, by simp [hf]⟩
  simp [this]

end ConformanceHarness
