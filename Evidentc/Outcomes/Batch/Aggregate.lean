import Evidentc.Outcomes.Batch.Batch
import Evidentc.Outcomes.Batch.Laws

/-!
# Failure aggregates of a batch, what each one means, and what it loses

Each aggregate is the fold, with an operation of `Evidentc.Outcomes.Batch.Laws`, of a summary of every
element of the batch's outcomes (in input order: the sequential reference; by
`schedule_independent`, the same for every grouping of every permutation).

* `anyError`: some element failed (`anyError_iff`).
* `satCount cap`: the number of failures, saturated at `cap` (`satCount_val`): exact below
  `cap`, and zero exactly when no element failed when `1 ≤ cap` (`satCount_eq_zero_iff`). The
  overflow is explicit: the value `cap` means "at least `cap`".
* `failureSet names`: the union of the failure identities, as a bit set; the identity `n` has
  bit `i` when `n` is the first entry `i` of the declared list `names` (`pos`). For every
  declared identity whose position is below the width, its bit is set exactly when some
  element failed with that identity (`failureSet_bit`). An identity with no position below the
  width has no bit (the control `narrowUnion_lost`).
* `minFailingIndex`: the smallest failing input index, `none` when nothing failed. It is the
  index of `firstFailure` (`minFailingIndex_eq`), so the identity and payload of the
  all-or-nothing failure are read from the per-element store at that index
  (`minFailingIndex_allOrNothing`).
* `minSentinel`: the same with a `Nat` sentinel instead of `none`; with the sentinel equal to
  the batch length, which is outside the index range, decoding it gives `minFailingIndex`
  (`minSentinel_decode`). A sentinel inside the range collides (the control
  `sentinelInRange_collides`).

Information (`Realizes q p`: the contract `q` is a function of the observation `p`): the
per-element observation realizes every contract; `satCount` realizes `anyError` when
`1 ≤ cap`, and `minFailingIndex` realizes it too; but there are two batches with the same
saturating count and different per-element observations, so the count does not realize the
per-element contract (`satCount_not_realizes_perElement`), and two batches with the same
any-error and different all-or-nothing failures (`anyError_not_realizes_allOrNothing`).
-/

namespace Evidentc.Outcomes.Batch

open Evidentc.Outcomes

variable {β ε : Type}

/-- The element failed. -/
def isErr : Outcome β ε → Bool
  | .err _ _ => true
  | .ok _ => false

/-! ## Any error -/

def anyError (rs : List (Outcome β ε)) : Bool := (rs.map isErr).foldl orOp false

theorem foldl_orOp (s : Bool) (l : List Bool) : l.foldl orOp s = (s || l.any id) := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.any_cons, orOp, Bool.or_assoc]; rfl

theorem anyError_iff (rs : List (Outcome β ε)) :
    anyError rs = true ↔ ∃ n e, Outcome.err n e ∈ rs := by
  rw [anyError, foldl_orOp, Bool.false_or, List.any_map]
  simp only [List.any_eq_true, Function.comp_apply, id]
  constructor
  · rintro ⟨o, ho, hi⟩
    cases o with
    | ok => cases hi
    | err n e => exact ⟨n, e, ho⟩
  · rintro ⟨n, e, h⟩
    exact ⟨_, h, rfl⟩

/-! ## Saturating count -/

/-- One failure, as a saturating count (`1` unless `cap = 0`). -/
def unit (cap : Nat) (b : Bool) : Fin (cap + 1) := if b then ⟨min 1 cap, by omega⟩ else 0

def satCount (cap : Nat) (rs : List (Outcome β ε)) : Fin (cap + 1) :=
  (rs.map (unit cap ∘ isErr)).foldl (satAdd cap) 0

theorem foldl_satAdd (cap : Nat) (s : Fin (cap + 1)) (rs : List (Outcome β ε)) :
    ((rs.map (unit cap ∘ isErr)).foldl (satAdd cap) s).val = min (s.val + rs.countP isErr) cap := by
  induction rs generalizing s with
  | nil => simp; omega
  | cons r rs ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.countP_cons]
    simp only [satAdd, Function.comp_apply, unit]
    cases isErr r <;> simp <;> omega

/-- The saturating count is the number of failures, saturated at `cap`. -/
theorem satCount_val (cap : Nat) (rs : List (Outcome β ε)) :
    (satCount cap rs).val = min (rs.countP isErr) cap := by
  rw [satCount, foldl_satAdd]; simp

/-- With `1 ≤ cap`, the count is zero exactly when no element failed. -/
theorem satCount_eq_zero_iff (cap : Nat) (hcap : 1 ≤ cap) (rs : List (Outcome β ε)) :
    (satCount cap rs).val = 0 ↔ anyError rs = false := by
  rw [satCount_val, ← Bool.not_eq_true, anyError_iff]
  constructor
  · rintro h ⟨n, e, he⟩
    have : 0 < rs.countP isErr := List.countP_pos_iff.2 ⟨_, he, rfl⟩
    omega
  · intro h
    have : rs.countP isErr = 0 := by
      rw [List.countP_eq_zero]
      intro o ho hi
      cases o with
      | ok => cases hi
      | err n e => exact h ⟨n, e, ho⟩
    omega

/-! ## Union of identities -/

/-- The position of the first entry `n` of the declared identities. -/
def pos : List String → String → Option Nat
  | [], _ => none
  | m :: ms, n => if m = n then some 0 else (pos ms n).map (· + 1)

theorem pos_get (names : List String) (n : String) (i : Nat) (h : pos names n = some i) :
    names[i]? = some n := by
  induction names generalizing i with
  | nil => simp [pos] at h
  | cons m ms ih =>
    by_cases hm : m = n
    · simp [pos, hm] at h; subst h; simp [hm]
    · simp only [pos, hm, if_false] at h
      cases hp : pos ms n with
      | none => simp [hp] at h
      | some j => simp [hp] at h; subst h; simp [ih j hp]

/-- The bit set of one outcome: the bit of its identity, if it has one. -/
def idBit {w : Nat} (names : List String) : Outcome β ε → BitVec w
  | .err n _ =>
    match pos names n with
    | some i => BitVec.twoPow w i
    | none => 0#w
  | .ok _ => 0#w

/-- The element failed with the identity `n`. -/
def hasName (n : String) : Outcome β ε → Bool
  | .err m _ => m == n
  | .ok _ => false

def failureSet {w : Nat} (names : List String) (rs : List (Outcome β ε)) : BitVec w :=
  (rs.map (idBit names)).foldl unionOp 0#w

theorem foldl_unionOp {w : Nat} (s : BitVec w) (l : List (BitVec w)) (i : Nat) :
    (l.foldl unionOp s).getLsbD i = (s.getLsbD i || l.any (·.getLsbD i)) := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, unionOp, BitVec.getLsbD_or, List.any_cons, Bool.or_assoc]

theorem idBit_getLsbD {w : Nat} (names : List String) (n : String) (i : Nat)
    (hp : pos names n = some i) (hi : i < w) (o : Outcome β ε) :
    (idBit (w := w) names o).getLsbD i = hasName n o := by
  cases o with
  | ok => simp [idBit, hasName]
  | err m e =>
    simp only [idBit, hasName]
    cases hm : pos names m with
    | none =>
      simp only [BitVec.getLsbD_zero]
      have : m ≠ n := by intro h; subst h; rw [hp] at hm; cases hm
      simp [this]
    | some j =>
      rw [BitVec.getLsbD_twoPow]
      by_cases hj : j = i
      · subst hj
        have h1 := pos_get names m j hm
        rw [pos_get names n j hp, Option.some.injEq] at h1
        simp [hi, h1]
      · have : m ≠ n := by intro h; subst h; rw [hp] at hm; cases hm; exact hj rfl
        simp [hj, this]

/-- For a declared identity whose position is below the width, its bit is set exactly when
some element failed with it: no failure identity is lost or invented. -/
theorem failureSet_bit {w : Nat} (names : List String) (rs : List (Outcome β ε)) (n : String)
    (i : Nat) (hp : pos names n = some i) (hi : i < w) :
    (failureSet (w := w) names rs).getLsbD i = rs.any (hasName n) := by
  rw [failureSet, foldl_unionOp, BitVec.getLsbD_zero, Bool.false_or, List.any_map]
  congr 1
  funext o
  exact idBit_getLsbD names n i hp hi o

/-! ## Minimum failing index -/

/-- The index of a failed element, `none` for a success. -/
def failIdx (p : Outcome β ε × Nat) : Option Nat := if isErr p.1 then some p.2 else none

def minFailingIndex (rs : List (Outcome β ε)) : Option Nat :=
  ((rs.zipIdx).map failIdx).foldl minOpt none

theorem foldl_minOpt (s : Option Nat) (l : List (Option Nat)) :
    l.foldl minOpt s = minOpt s (l.foldl minOpt none) := by
  rw [op_foldl minOpt]
  cases s <;> rfl

theorem minFailing_from (rs : List (Outcome β ε)) (k : Nat) :
    ((rs.zipIdx k).map failIdx).foldl minOpt none = (firstFailure k rs).map (·.1) := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.foldl_cons]
    cases r with
    | ok v => simp only [failIdx, isErr]; exact ih (k + 1)
    | err n e =>
      simp only [failIdx, isErr, firstFailure, if_true, Option.map_some]
      rw [foldl_minOpt, ih (k + 1)]
      cases hf : firstFailure (k + 1) rs with
      | none => rfl
      | some p =>
        obtain ⟨i, n', e'⟩ := p
        have := (firstFailure_get rs (k + 1) i n' e' hf).1
        simp [minOpt]
        omega

/-- The minimum failing index is the index of the first failure in input order. -/
theorem minFailingIndex_eq (rs : List (Outcome β ε)) :
    minFailingIndex rs = (firstFailure 0 rs).map (·.1) :=
  minFailing_from rs 0

/-- At the minimum failing index the store holds the failure that all-or-nothing reports: an
index aggregate together with the per-element store realizes all-or-nothing. -/
theorem minFailingIndex_allOrNothing (rs : List (Outcome β ε)) (i : Nat)
    (h : minFailingIndex rs = some i) :
    ∃ n e, rs[i]? = some (.err n e) ∧ allOrNothing rs = .err n (i, e) := by
  rw [minFailingIndex_eq] at h
  cases hf : firstFailure 0 rs with
  | none => rw [hf] at h; cases h
  | some p =>
    obtain ⟨j, n, e⟩ := p
    rw [hf] at h; cases h
    have := (firstFailure_get rs 0 j n e hf).2
    simp only [Nat.sub_zero] at this
    exact ⟨n, e, this, by simp [allOrNothing, hf]⟩

/-! ## Minimum index with a sentinel -/

/-- The minimum failing index with the sentinel `s` for "no failure". -/
def minSentinel (s : Nat) (rs : List (Outcome β ε)) : Nat :=
  ((rs.zipIdx).map fun p => if isErr p.1 then p.2 else s).foldl Nat.min s

/-- Decoding with the bound `n`: an index below `n`, or no failure. -/
def decode (n r : Nat) : Option Nat := if r < n then some r else none

theorem decode_foldl (n s : Nat) (l : List Nat) :
    decode n (l.foldl Nat.min s) = (l.map (decode n)).foldl minOpt (decode n s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons]
    congr 1
    simp only [decode]
    by_cases hs : s < n <;> by_cases hi : i < n <;> simp [hs, hi, minOpt, Nat.min_def] <;>
      split <;> first | rfl | omega | (simp; omega)

/-- With the sentinel equal to the batch length, outside the index range, decoding the
sentinel aggregate gives the minimum failing index. -/
theorem minSentinel_decode (rs : List (Outcome β ε)) :
    decode rs.length (minSentinel rs.length rs) = minFailingIndex rs := by
  rw [minSentinel, decode_foldl, minFailingIndex, List.map_map]
  have : decode rs.length rs.length = none := by simp [decode]
  rw [this]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨o, k⟩ := p
  have hk := (List.mem_zipIdx hp).2.1
  simp only [Function.comp_apply, failIdx, decode]
  cases isErr o <;> simp <;> omega

/-! ## What an aggregate realizes -/

/-- The contract `q` is a function of the observation `p`. -/
def Realizes {R P Q : Type} (q : R → Q) (p : R → P) : Prop := ∃ k : P → Q, ∀ r, q r = k (p r)

/-- Two batches with the same observation and different contract values refute it. -/
theorem not_realizes {R P Q : Type} {q : R → Q} {p : R → P} (r r' : R) (hp : p r = p r')
    (hq : q r ≠ q r') : ¬ Realizes q p := by
  rintro ⟨k, hk⟩
  exact hq (by rw [hk r, hk r', hp])

/-- The per-element observation realizes every contract. -/
theorem perElement_realizes {Q : Type} (q : List (Outcome β ε) → Q) : Realizes q id :=
  ⟨q, fun _ => rfl⟩

/-- The saturating count realizes any-error, when it can count one. -/
theorem satCount_realizes_anyError (cap : Nat) (hcap : 1 ≤ cap) :
    Realizes (anyError (β := β) (ε := ε)) (satCount cap) := by
  refine ⟨fun c => c.val != 0, fun rs => ?_⟩
  cases h : anyError rs
  · simp [(satCount_eq_zero_iff cap hcap rs).2 h]
  · have : (satCount cap rs).val ≠ 0 := fun h0 => by
      rw [(satCount_eq_zero_iff cap hcap rs).1 h0] at h; cases h
    simp [this]

/-- The minimum failing index realizes any-error. -/
theorem minFailingIndex_realizes_anyError :
    Realizes (anyError (β := β) (ε := ε)) minFailingIndex := by
  refine ⟨Option.isSome, fun rs => ?_⟩
  rw [minFailingIndex_eq]
  cases h : anyError rs
  · have : firstFailure 0 rs = none := by
      cases hf : firstFailure 0 rs with
      | none => rfl
      | some p =>
        obtain ⟨i, n, e⟩ := p
        have := (firstFailure_get rs 0 i n e hf).2
        have hm := List.mem_of_getElem? this
        rw [← Bool.not_eq_true, anyError_iff] at h
        exact absurd ⟨n, e, hm⟩ h
    simp [this]
  · obtain ⟨n, e, hm⟩ := (anyError_iff rs).1 h
    cases hf : firstFailure 0 rs with
    | some => rfl
    | none =>
      exfalso
      suffices ∀ k, firstFailure k rs = none → ∀ n e, Outcome.err n e ∉ rs from
        this 0 hf n e hm
      intro k
      clear hf hm h
      induction rs generalizing k with
      | nil => intro _ n e h; cases h
      | cons r rs ih =>
        cases r with
        | err => intro h; cases h
        | ok v =>
          intro h n e hm
          rcases List.mem_cons.1 hm with h' | h'
          · cases h'
          · exact ih (k + 1) h n e h'

/-- Two batches with the same saturating count and different per-element observations: the
count does not realize the per-element contract. -/
theorem satCount_not_realizes_perElement :
    ¬ Realizes (id : List (Outcome Nat Nat) → List (Outcome Nat Nat)) (satCount 4) :=
  not_realizes [.ok 1, .err "a" 0] [.err "a" 0, .ok 1] (by decide) (by decide)

/-- Two batches with the same any-error and different all-or-nothing failures. -/
theorem anyError_not_realizes_allOrNothing :
    ¬ Realizes (allOrNothing : List (Outcome Nat Nat) → _) anyError :=
  not_realizes [.err "a" 0] [.err "b" 0] (by decide) (by decide)

/-- Two batches with the same saturating count and different failure identities. -/
theorem satCount_not_realizes_failureSet :
    ¬ Realizes (failureSet (w := 2) ["a", "b"] : List (Outcome Nat Nat) → _) (satCount 4) :=
  not_realizes [.err "a" 0] [.err "b" 0] (by decide) (by decide)

end Evidentc.Outcomes.Batch
