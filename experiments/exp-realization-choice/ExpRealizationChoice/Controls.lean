import ExpRealizationChoice.Table

/-!
# The Lean halves of the negative controls

Each mutant of `Mode` violates, on a stated request, the property that the real selector has
(`sound_select`, `noDowngrade_select`, `provenOnlySafe`, `select_monotone`,
`manifestExact_assumedOpsOf`):

1. `ignoreTrust` chooses `native` for (Rust, 30, proven only): `ignoreTrust_not_provenOnlySafe`;
2. `ignoreBound` chooses `native` (`21·u`) for (Rust, 20, assumed allowed):
   `ignoreBound_not_sound`;
3. a manifest that lists no assumed operation is not exact: `drop_not_manifestExact`;
4. `fallback` returns a row for (Rust, 20, assumed allowed), where nothing is admissible:
   `fallback_not_noDowngrade`;
5. a WGSL row whose bound (`89·u`) rests on the refuted claim that lavapipe meets WGSL's bound:
   its derived claim is refuted, and `select` refuses every requirement on WGSL with that
   premise named: `lavapipeRow_refuted`, `lavapipeTable_refuses`;
6. `requestOrder` chooses `polynomial` (`25·u`) at 26 and `native` (`21·u`) at 30:
   `requestOrder_not_monotone`.

The second half of control 5, a Rust row stated at `1·u`, is in `ExpRealizationChoice.Bound`
(it needs mathlib).

This module depends on Lean core, evident-std, evidentc and the core of assumed-ops only.
-/

namespace ExpRealizationChoice

open Evidentc Evidentc.Ir Evidentc.Assumed AssumedOps

theorem ok_of_toOption {x : Except Refusal Choice} {c : Candidate}
    (h : x.toOption.map (·.cand) = some c) : ∃ ch, x = .ok ch ∧ ch.cand = c := by
  cases x with
  | error => cases h
  | ok ch => exact ⟨ch, rfl, by simpa [Except.toOption] using h⟩

/-- Control 1. -/
theorem ignoreTrust_not_provenOnlySafe : ¬ ProvenOnlySafe (selectWith .ignoreTrust table claims) := by
  intro h
  have e : (selectWith .ignoreTrust table claims (req .rust 30 .provenOnly)).toOption.map (·.cand) =
      some rustNative := by decide
  obtain ⟨ch, hch, hc⟩ := ok_of_toOption e
  have := h .rust 30 ch hch
  rw [hc] at this
  exact absurd this (by decide)

/-- Control 2. -/
theorem ignoreBound_not_sound : ¬ Sound table claims (selectWith .ignoreBound table claims) := by
  intro h
  have e : (selectWith .ignoreBound table claims (req .rust 20 .assumedAllowed)).toOption.map
      (·.cand) = some rustNative := by decide
  obtain ⟨ch, hch, hc⟩ := ok_of_toOption e
  obtain ⟨-, -, ha⟩ := h .rust 20 .assumedAllowed ch hch
  rw [hc] at ha
  exact absurd ha (by decide)

/-- Control 3. -/
theorem drop_not_manifestExact : ¬ ManifestExact (fun _ => []) := by
  intro h
  have := (h Channel.program expOp).2 ⟨"ex", ["y"], by decide⟩
  cases this

/-- Control 4. -/
theorem fallback_not_noDowngrade :
    ¬ NoDowngrade table claims (selectWith .fallback table claims) := by
  intro h
  have hall : ∀ c ∈ table, c.target = .rust → c.admissible claims 20 .assumedAllowed = false := by
    have : table.all (fun c => c.target != .rust || !c.admissible claims 20 .assumedAllowed) = true :=
      by decide
    intro c hc ht
    have := List.all_eq_true.1 this c hc
    simpa [ht] using this
  obtain ⟨ds, hds⟩ := h .rust 20 .assumedAllowed hall
  have e : (selectWith .fallback table claims (req .rust 20 .assumedAllowed)).toOption.map
      (·.cand) = some rustNative := by decide
  obtain ⟨ch, hch, -⟩ := ok_of_toOption e
  rw [req] at hch
  rw [hch] at hds
  cases hds

/-! ### Control 5, the refuted premise -/

/-- A WGSL row whose bound rests on `lavapipe_exp_within_wgsl_bound`, the claim of assumed-ops
that lavapipe meets WGSL's `3 + 2·|x|` ULP, which is refuted. -/
def lavapipeRow : Candidate :=
  ⟨.wgsl, "native", nativeProgram, .native, some 89,
    ["channel_bound_under_wgsl_contract", "wgsl_lowering_relative",
      "lavapipe_exp_within_wgsl_bound", "target_semantics_faithful"]⟩

def lavapipeTable : List Candidate := [rustNative, rustPoly, lavapipeRow, wgslPoly]

theorem lavapipeRow_refuted : (lavapipeRow.derived claims).map (·.status) = some .refuted := by
  decide

/-- Every requirement on WGSL is refused by the table with the refuted row, for every bound and
trust level, and the row's diagnostics name the refuted premise. -/
theorem lavapipeTable_refuses (n : Nat) (tr : Trust) :
    ∃ ds, select lavapipeTable claims (req .wgsl n tr) = .error ds ∧
      ∃ e ∈ ds, e.1 = "native" ∧
        Diagnostic.weakStatus .refuted ["lavapipe_exp_within_wgsl_bound"] ∈ e.2 := by
  have hs : lavapipeRow.statusOk claims = false := by decide
  have hall : ∀ c ∈ lavapipeTable, c.target = .wgsl → c.admissible claims n tr = false := by
    intro c hc ht
    simp only [lavapipeTable, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · cases ht
    · cases ht
    · simp [Candidate.admissible, hs]
    · simp [Candidate.admissible, Candidate.boundOk, wgslPoly]
  refine ⟨_, select_error_iff.2 ⟨hall, rfl⟩, (lavapipeRow.name, lavapipeRow.diagnose claims n tr),
    ?_, rfl, ?_⟩
  · have : lavapipeTable.filter (·.target == .wgsl) = [lavapipeRow, wgslPoly] := by decide
    rw [this]; simp
  · have hd : (lavapipeRow.derived claims).map (·.status) = some .refuted := lavapipeRow_refuted
    cases hder : lavapipeRow.derived claims with
    | none => rw [hder] at hd; cases hd
    | some d =>
      rw [hder] at hd
      simp only [Option.map_some', Option.some.injEq] at hd
      have hso : statusOk .refuted = false := by decide
      have hw : (lavapipeRow.premises.filter fun i =>
          match claims.find? (·.id == i) with
          | some p => !statusOk p.status
          | none => true) = ["lavapipe_exp_within_wgsl_bound"] := by decide
      simp only [Candidate.diagnose, hder, hd, hso, hw]
      simp only [Bool.false_eq_true, if_false, List.mem_append, List.mem_cons, List.mem_map]
      exact .inr (.inl (.inl rfl))

/-- Control 6. -/
theorem requestOrder_not_monotone : ¬ Monotone (selectWith .requestOrder table claims) := by
  intro h
  have e30 : (selectWith .requestOrder table claims (req .rust 30 .assumedAllowed)).toOption.map
      (·.cand) = some rustNative := by decide
  have e26 : (selectWith .requestOrder table claims (req .rust 26 .assumedAllowed)).toOption.map
      (·.cand) = some rustPoly := by decide
  obtain ⟨x, hx, hxc⟩ := ok_of_toOption e30
  obtain ⟨y, hy, hyc⟩ := ok_of_toOption e26
  have := h .rust .assumedAllowed 30 26 x y (by decide) hy hx
  rw [hxc, hyc] at this
  exact absurd this (by decide)

end ExpRealizationChoice
